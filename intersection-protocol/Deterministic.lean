import PromiseTree
import Packing
import Rectangle

/-! Theorem 5(a,b): two-sided depth bounds for deterministic promise protocols. -/
namespace IntersectionProtocol
open Finset Rectangle

namespace Rectangle
variable {ι X : Type*} [DecidableEq ι]

/-- Propagate an upper bound for a monochromatic leaf through a binary protocol.
The counting set may include unpromised points. -/
theorem tree_bound (S : Finset (Finset ι)) (K : ℕ) (X₀ : Finset ι → X)
    (good : Finset ι → Finset ι → Bool → Prop)
    (base : ∀ o A B, A ⊆ S → B ⊆ S → (∀ u ∈ A, ∀ v ∈ B, good u v o) → (pairs A B).card ≤ K)
    (t : Tree X X Bool) (A B : Finset (Finset ι)) (ha : A ⊆ S) (hb : B ⊆ S)
    (ok : ∀ u ∈ A, ∀ v ∈ B, good u v (t.eval (X₀ u) (X₀ v))) :
    (pairs A B).card ≤ 2^t.depth * K := by
  have add (m n k i j : ℕ) (h : m ≤ n + k) (hn : n ≤ 2^i * K) (hk : k ≤ 2^j * K) :
      m ≤ 2^(max i j + 1) * K := by
    have e := hn.trans (Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide) (le_max_left i j)))
    have f := hk.trans (Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide) (le_max_right i j)))
    rw [pow_succ, mul_right_comm]
    omega
  induction t generalizing A B with
  | leaf o => simpa [Tree.depth] using base o A B ha hb ok
  | alice f l r il ir =>
    let a := A.filter fun u => f (X₀ u) = false
    let b := A.filter fun u => f (X₀ u) = true
    have sub : pairs A B ⊆ pairs a B ∪ pairs b B := by
      rintro ⟨u,v⟩ h
      cases he : f (X₀ u) <;> simp_all only [pairs, mem_filter, mem_product, mem_union, a, b,
        Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, or_false, false_or]
    refine add _ _ _ l.depth r.depth ((card_le_card sub).trans (card_union_le _ _))
      (il a B ((filter_subset _ _).trans ha) hb ?_) (ir b B ((filter_subset _ _).trans ha) hb ?_)
    all_goals
      intro u hu v hv
      simpa [Tree.eval, (mem_filter.mp hu).2] using ok u (mem_filter.mp hu).1 v hv
  | bob f l r il ir =>
    let a := B.filter fun v => f (X₀ v) = false
    let b := B.filter fun v => f (X₀ v) = true
    have sub : pairs A B ⊆ pairs A a ∪ pairs A b := by
      rintro ⟨u,v⟩ h
      cases he : f (X₀ v) <;> simp_all only [pairs, mem_filter, mem_product, mem_union, a, b,
        Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, or_false, false_or]
    refine add _ _ _ l.depth r.depth ((card_le_card sub).trans (card_union_le _ _))
      (il A a ha ((filter_subset _ _).trans hb) ?_) (ir A b ha ((filter_subset _ _).trans hb) ?_)
    all_goals
      intro u hu v hv
      simpa [Tree.eval, (mem_filter.mp hv).2] using ok u hu v (mem_filter.mp hv).1

/-- The shared-index problem on the two halves of the cube. -/
theorem shared_index (b : ℕ) (X₀ : Finset (Bool × Fin b) → X) (t : Tree X X Bool)
    (ok : ∀ u v i, u ∩ v = {i} → t.eval (X₀ u) (X₀ v) = i.1) :
    3^b ≤ 2^t.depth * 2^b := by
  let G : Finset (Bool × Fin b) := univ
  let C := fun o : Bool => (univ : Finset (Fin b)).image (fun i => (o,i))
  have mem (o : Bool) (i : Bool × Fin b) : i ∈ C o ↔ i.1 = o := by
    rcases i with ⟨c,i⟩
    simp [C, eq_comm]
  have card (o) : (C o).card = b := by
    unfold C
    rw [card_image_of_injective _ (by intro i j h; exact (Prod.mk.inj h).2)]
    simp
  let good := fun u v : Finset (Bool × Fin b) => fun o : Bool => ∀ i, u ∩ v = {i} → o = i.1
  have bound : (pairs G.powerset G.powerset).card ≤ 2^t.depth * (3^b * 2^b) := by
    refine tree_bound G.powerset _ X₀ good ?_ t _ _ subset_rfl subset_rfl (fun u _ v _ => ok u v)
    intro o A B ha hb valid
    have dis : Disjoint (C o) (C (!o)) := by
      apply disjoint_left.mpr
      intro i hi hj
      rw [mem] at hi hj
      cases o <;> simp_all only [Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false]
    have eq : G = C o ∪ C (!o) := by
      ext i
      rw [mem_union, mem, mem]
      cases o <;> cases hi : i.1 <;> simp [G]
    rw [eq] at ha hb
    have h := leaf (C o) (C (!o)) dis A B (fun _ h => mem_powerset.mp (ha h))
      (fun _ h => mem_powerset.mp (hb h)) (by
        intro u hu v hv i hi he
        exact disjoint_left.mp dis ((mem o i).mpr (valid u hu v hv i he).symm) hi)
    rwa [card, card] at h
  have size : G.card = b+b := by simp [G, two_mul]
  rw [pairs_card, size, pow_add, ← mul_assoc, mul_comm (2^t.depth), mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_left bound (by positivity)
end Rectangle

variable {α : Type*} [DecidableEq α]

/-- Theorem 5(a), for every finite list of at least two patterns. -/
theorem promise_protocol (P : Finset (Finset α)) (col : Finset α → Bool) (hd : 2 ≤ P.card) :
    ∃ t : Tree (Finset α) (Finset α) Bool,
      (t.depth : ℝ) ≤ (8 * ((packing P col : ℝ)+1) * Real.log ((P.card : ℝ)/2) + 1) *
        (2 * (Nat.clog 2 P.card : ℝ) + 3) ∧
      ∀ x y, x ∩ y ∈ P → t.eval x y = col (x ∩ y) :=
  Pool.upper col P _ (packing_no P col) hd

/-- Theorem 5(b). The full ground set is the type `α`, e.g. `Fin n`. -/
theorem promise_lower (P : Finset (Finset α)) (col : Finset α → Bool)
    (t : Tree (Finset α) (Finset α) Bool) (ok : ∀ x y, x ∩ y ∈ P → t.eval x y = col (x ∩ y)) :
    (packing P col : ℝ) * Real.logb 2 (3/2) ≤ t.depth := by
  obtain ⟨T, l, h⟩ := packing_attained P col
  obtain ⟨X, hx⟩ := h.embed
  have hc := shared_index (packing P col) X t (fun u v i he =>
    (ok _ _ (hx u v i he).1).trans (hx u v i he).2)
  have hr : (3 : ℝ)^packing P col ≤ 2^t.depth * 2^packing P col := by exact_mod_cast hc
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hl
  rw [Real.logb, Real.log_div (by norm_num) (by norm_num), ← mul_div_assoc,
    div_le_iff₀ (Real.log_pos (by norm_num))]
  linarith

end IntersectionProtocol
