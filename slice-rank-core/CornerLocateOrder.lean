module

public import CornerLocateGeneric
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Locate
open Classical Finset Module Block Block.Joint

variable {m n b : ℕ} {I : Finset (Fin m)}

/-- The decreasing list of (index,axis) pairs represented by its incidence
word, most significant pair first. There is one pair per axis. -/
def word (x : Positions m n) : Lex ((Fin n ×ₗ Fin m)ᵒᵈ → Fin 2) :=
  toLex fun p => if x (ofLex (OrderDual.ofDual p)).2 = (ofLex (OrderDual.ofDual p)).1 then 1 else 0

def sorted (m n : ℕ) : Positions m n ≃ Set.range (word (m := m) (n := n)) := by
  apply Equiv.ofInjective word
  intro x y h
  funext a
  have e := congrFun (congrArg ofLex h) (OrderDual.toDual (toLex (x a,a)))
  by_contra ne
  simp [word,Ne.symm ne] at e

/-- A strict loss among the high pairs precedes any changes on low axes. -/
theorem sorted_lt {x y : Positions m n} (low : ∀ a ∈ I, (x a).val + 1 < b ∧ (y a).val + 1 < b)
    (high : ∀ a ∉ I, x a ≤ y a ∧ b ≤ (y a).val + 1)
    (loss : ∃ a ∉ I, x a < y a) : sorted m n x < sorted m n y := by
  let p (a : Fin m) := toLex (y a,a)
  let s := univ.filter fun a => a ∉ I ∧ x a < y a
  obtain ⟨i,hi,lt⟩ := loss
  obtain ⟨a,ha,last⟩ := exists_max_image s p ⟨i,mem_filter.mpr ⟨mem_univ _,hi,lt⟩⟩
  obtain ⟨out,strict⟩ := (mem_filter.mp ha).2
  have size := (high a out).2
  change word x < word y
  refine ⟨OrderDual.toDual (p a),?_,?_⟩
  · intro j hj
    obtain ⟨⟨v,k⟩,rfl⟩ := (toLex.trans OrderDual.toDual).surjective j
    change p a < toLex (v,k) at hj
    have le : y a ≤ v := by
      rcases Prod.Lex.toLex_lt_toLex.mp hj with h | h
      · exact h.le
      · exact h.1.le
    change (if x k = v then (1 : Fin 2) else 0) = if y k = v then 1 else 0
    by_cases hk : k ∈ I
    · obtain ⟨u,w⟩ := low k hk
      have l : (y a).val ≤ v.val := le
      rw [ite_eq_right (show x k ≠ v by omega),ite_eq_right (show y k ≠ v by omega)]
    rcases (high k hk).1.eq_or_lt with he | h
    · rw [he]
    have pk := last k (mem_filter.mpr ⟨mem_univ _,hk,h⟩)
    have hkv : y k < v := by
      rcases Prod.Lex.toLex_lt_toLex.mp (pk.trans_lt hj) with hv | ⟨_,bad⟩
      · exact hv
      · exact (lt_irrefl k bad).elim
    rw [ite_eq_right (h.trans hkv).ne,ite_eq_right hkv.ne]
  · change (if x a = y a then (1 : Fin 2) else 0) < if y a = y a then 1 else 0
    rw [ite_eq_right strict.ne,ite_eq_left rfl]
    decide

/-- High sides end at `z`, with one-based lengths. The low axes use only
one-based indices strictly below `b`. -/
def initialBox (I : Finset (Fin m)) (z : Col I (Fin n)) (b : ℕ) : Box I (Fin n) where
  low := univ.filter fun x => ∀ a : ↥I, (x a).val + 1 < b
  side i := (z i).val + 1
  letter i := ⟨Fin.castLE (z i).isLt,fun _ _ h => Fin.ext (congrArg (@Fin.val n) h)⟩
  c i := Fin.last (z i).val

theorem initial_corner (z : Col I (Fin n)) (b : ℕ) :
    (initialBox I z b).place (initialBox I z b).c = z := by
  funext i
  exact Fin.ext rfl

theorem initial_earlier (z : Col I (Fin n)) (size : ∀ i, b ≤ (z i).val + 1) :
    (initialBox I z b).Earlier (sorted m n) := by
  intro r hr x y
  apply sorted_lt (I := I) (b := b)
  · intro a ha
    simpa [Box.point,combine,stitch,ha] using
      And.intro ((mem_filter.mp x.property).2 ⟨a,ha⟩) ((mem_filter.mp y.property).2 ⟨a,ha⟩)
  · intro a ha
    simp only [Box.point,initial_corner]
    have lt : ((initialBox I z b).place r ⟨a,ha⟩).val < (z ⟨a,ha⟩).val + 1 := (r ⟨a,ha⟩).isLt
    simpa [combine,stitch,ha] using And.intro
      (show (initialBox I z b).place r ⟨a,ha⟩ ≤ z ⟨a,ha⟩ from Nat.le_of_lt_succ lt) (size ⟨a,ha⟩)
  · obtain ⟨a,ne⟩ := Function.ne_iff.mp hr
    refine ⟨a.val,a.property,?_⟩
    have lt : (r a).val < (z a).val + 1 := (r a).isLt
    have hne : (r a).val ≠ (z a).val := fun h => ne (Fin.ext h)
    simp only [Box.point,initial_corner]
    simpa [combine,stitch,a.property] using
      (show (initialBox I z b).place r a < z a from show (r a).val < (z a).val by omega)

/-- With no further low projection, the support condition on the fibre
is already the required factorization through the low box. -/
theorem initial_factor {K : Type} [Field K] (f : Table (Fin m) (Fin n) K)
    (z : Col I (Fin n)) (small : ∀ x, f (combine I x z) ≠ 0 → ∀ a : ↥I, (x a).val + 1 < b) :
    ∃ l : Dual K (↥(initialBox I z b).low → K),
      (initialBox I z b).Factors f LinearMap.id l := by
  let B := initialBox I z b
  refine ⟨∑ x : ↥B.low, f (combine I x.val z) • LinearMap.proj x,fun v => ?_⟩
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,
    Box.point,initial_corner]
  rw [← sum_subset (subset_univ B.low)]
  · rw [sum_subtype B.low (fun _ => Iff.rfl)]
    rfl
  · intro x _ hx
    exact mul_eq_zero_of_left (by_contra fun h => hx (mem_filter.mpr ⟨mem_univ _,small x h⟩)) _

#check initial_factor
#print axioms initial_factor
#check sorted_lt
#print axioms sorted_lt
#check initial_earlier
#print axioms initial_earlier
end SliceCore.Corner.Locate
