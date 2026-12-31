module

public import GapFace

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.GapFace
open Finset
open scoped Classical

variable {k d : ℕ}

def bucket (k d : ℕ) (s : Finset ℕ) (i : Fin k) : Bool := decide (i.val % (8*d) ∈ s)

/-- Group coordinates by residue modulo 8d. Even when k is not a
    multiple of 8d, any d groups cover at most a quarter of the bits. -/
lemma mass (hk : 8*d ≤ k) (s : Finset ℕ) (hs : s.card ≤ d) :
    3*k ≤ 4*zeros (bucket k d s) := by
  let t := univ.filter fun i : Fin k => bucket k d s i = true
  have partition : t.card + zeros (bucket k d s) = k := by
    unfold t zeros
    rw [card_filter,← sum_add_distrib]
    have eq (i : Fin k) : (if bucket k d s i then 1 else 0) +
        (if bucket k d s i then 0 else 1) = (1:ℕ) := by split <;> rfl
    simp only [eq,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  have bound : t.card ≤ (s ×ˢ range (k/(8*d)+1)).card := by
    refine card_le_card_of_injOn (fun i : Fin k => (i.val % (8*d),i.val / (8*d))) ?_ ?_
    · intro i hi
      have h := (mem_filter.mp hi).2
      exact mem_product.mpr ⟨of_decide_eq_true h,mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le))⟩
    · intro i _ j _ he
      have h1 : i.val % (8*d) = j.val % (8*d) := congrArg Prod.fst he
      have h2 : i.val / (8*d) = j.val / (8*d) := congrArg Prod.snd he
      apply Fin.ext
      calc
        _ = i.val % (8*d) + (8*d) * (i.val / (8*d)) := (Nat.mod_add_div ..).symm
        _ = j.val := by rw [h1,h2,Nat.mod_add_div]
  rw [card_product,card_range] at bound
  have step := bound.trans (Nat.mul_le_mul_right _ hs)
  have room := Nat.mul_div_le k (8*d)
  rw [mul_assoc] at room
  rw [mul_add,mul_one] at step
  omega

lemma high (hd : 0 < d) (hk : 8*d ≤ k) (s : Finset ℕ) (hs : s.card ≤ d) :
    gapOr k (bucket k d s) = some true := by
  have h := mass hk s hs
  rw [gapOr,ite_eq_right (by omega),ite_eq_left (by omega)]

lemma low (hd : 0 < d) : gapOr k (bucket k d (range (8*d))) = some false := by
  have h : bucket k d (range (8*d)) = fun _ => true := by
    funext i
    exact decide_eq_true (mem_range.mpr (Nat.mod_lt _ (by omega)))
  simp [h,gapOr,zeros]

/-- Quantitative small-error obstruction for the inner promise alone. -/
theorem obstruction (hd : 0 < d) (hk : 8*d ≤ k) {p : Cube (Fin k) → ℝ}
    (hp : Deg (ordinary (Fin k)).coord d p) {ε : ℝ}
    (good : ∀ x w, gapOr k x = some w → |p x - sgn w| ≤ ε) :
    2 - ε ≤ 3^(8*d) * ε := by
  have h := hp.subst (y:=coord) (bucket k d) (a:=1) (by
    intro i
    have eq : (fun s => (ordinary (Fin k)).coord i (bucket k d s)) = coord (i.val % (8*d)) := by
      funext s
      simp [Bits.coord,ordinary,bit,sgn,bucket,coord]
    rw [eq]
    exact .var _)
  rw [mul_one] at h
  have he := extrapolate (range (8*d)) (ε:=ε) (h.sub (.constant 1))
    (fun t _ ht => good _ true (high hd hk t ht))
  rw [card_range] at he
  have hl := (abs_le.mp (good _ false (low hd))).2
  change p _ - (-1) ≤ ε at hl
  linarith only [hl,(abs_le.mp he).1]

end PartialComposition.Unbounded.GapFace
