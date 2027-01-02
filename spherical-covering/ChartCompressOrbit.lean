module

public import ChartCompressCoefficient

@[expose] public section
namespace SphericalCovering.ChartMiddle.Cost.Compress
open ChartGaussian.Inversion ChartGaussian.Envelope Finset

variable {k : ℕ} {w : Word} {z : ℕ}

def coarse (k : ℕ) := List.replicate (k*2) 0

def numbering (k : ℕ) : Slot k ≃ Fin (coarse k).length :=
  (address k).trans (finCongr (by simp [coarse]))

abbrev setoidOf (k : ℕ) (w : Word) := part (xs := coarse k) (numbering k) w

def label (w : Word) (i : ℕ) (b : Bool) := atN w.code ((if b then 1 else 0) + 2*i)

lemma slot_label (i : Fin k) (b : Bool) :
    atN w.code (numbering k (i,b)) = label w i b := by cases b <;> rfl

/-- Each witness has a four-bit row index. For zero graphs the high bits
point to the loop or single-edge component. Otherwise they contain the
edge and vertex permutations packed as base-eight digits. -/
def tag (z : ℕ) := z%16

def digit (a i : ℕ) := a / 8^i % 8

def perm (a : ℕ) (i : Fin k) : Fin k := ⟨digit a i % k,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def bij (k a : ℕ) := decide (∀ i : Fin k, ∀ j : Fin i.val,
  perm a i ≠ perm a (⟨j,j.isLt.trans i.isLt⟩ : Fin k))

lemma bij_sound {a : ℕ} (h : bij k a = true) : Function.Bijective (perm (k := k) a) := by
  apply Finite.injective_iff_bijective.mp
  have hb := of_decide_eq_true h
  intro i j he
  rcases lt_trichotomy i.val j.val with hlt|heq|hgt
  · exact (hb j ⟨i,hlt⟩ he.symm).elim
  · exact Fin.ext heq
  · exact (hb i ⟨j,hgt⟩ he).elim

def kills (k : ℕ) (w : Word) (u : ℕ) : Bool :=
  decide (u < k) && (label w u false == label w u true ||
    decide (∀ j : Fin k, j.val ≠ u → ∀ s t, label w j s ≠ label w u t))

lemma kills_sound {u : ℕ} (h : kills k w u = true) : Vanishes (setoidOf k w) := by
  simp only [kills,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at h
  refine ⟨⟨u,h.1⟩,?_⟩
  rcases h.2 with hh|hh
  · left; rw [eq_iff,slot_label,slot_label]; exact hh
  · right; intro j hj s t; rw [eq_iff,slot_label,slot_label]; exact hh _ (fun e => hj (Fin.ext e)) s t

def route (r : Row k) (w : Word) (z : ℕ) :=
  let a := z/16
  let b := a/4096
  w.owner.length == r.vertices && bij k a && bij r.vertices b &&
    decide (∀ j : Fin k,
      let p := (digit b (label w j false)) % r.vertices
      let q := (digit b (label w j true)) % r.vertices
      let t := r.edges (perm a j)
      (t.1.val = p ∧ t.2.val = q) ∨ (t.1.val = q ∧ t.2.val = p))

lemma route_sound {r : Row k} (hw : w ∈ words (coarse k)) (h : route r w z = true) :
    Matches (setoidOf k w) r := by
  simp only [route,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlen,hσ⟩,hv⟩,hh⟩ := h
  let v := (labels (numbering k) hw).trans ((finCongr hlen).trans (Equiv.ofBijective _ (bij_sound hv)))
  refine ⟨v,Equiv.ofBijective _ (bij_sound hσ),fun j => ?_⟩
  have he (s) : (v (Quotient.mk _ (j,s))).val = digit (z/16/4096) (label w j s) % r.vertices := by
    change digit _ (labels (numbering k) hw (Quotient.mk _ (j,s))).val % _ = _
    rw [labels_mk,slot_label]
  rcases hh j with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact .inl (Prod.ext (Fin.ext (h₁.trans (he false).symm)) (Fin.ext (h₂.trans (he true).symm)))
  · exact .inr (Prod.ext (Fin.ext (h₁.trans (he true).symm)) (Fin.ext (h₂.trans (he false).symm)))

def accepts (t : Table k) (w : Word) (z : ℕ) :=
  if h : tag z < t.length then route t[tag z].1 w z else kills k w (z/16)

def paired (t : Table k) : List Word → List ℕ → Bool
  | [], [] => true
  | w::ws, z::zs => accepts t w z && paired t ws zs
  | _, _ => false

def census (t : Table k) (zs : List ℕ) :=
  paired t (words (coarse k)) zs && decide (∀ i : Fin t.length, (zs.map tag).count i.val = t[i].2.1)

end SphericalCovering.ChartMiddle.Cost.Compress
