module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Maintaining slack simultaneously for every subset of the future changes.
The parameter k is the reciprocal of the marginal cap. -/
namespace Spread
open Finset
noncomputable section
variable {X V : Type} [DecidableEq X] [Fintype V]

structure Game (X V : Type) [Fintype V] where
  w : V → ℝ
  pos : ∀ v, 0 ≤ w v
  total : ∑ v, w v = 1
  patch : V → Finset X
  k : ℝ
  rate : 0 < k

namespace Game
variable (g : Game X V)

def term (S : Finset X) (v : V) := g.w v * (1+g.k)^(S ∩ g.patch v).card
def phi (S : Finset X) := ∑ v, g.term S v
def cost (S : Finset X) (x : X) :=
  ∑ v, if x ∈ g.patch v then g.term S v * g.k else 0

def Good (a : ℝ) (S : Finset X) :=
  ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T, g.cost (T.erase x) x ≤ a

theorem hereditary {a : ℝ} {S T : Finset X} (h : g.Good a S) (ht : T ⊆ S) : g.Good a T :=
  fun u hu => h u (hu.trans ht)

private theorem term_pos (S : Finset X) (v : V) : 0 ≤ g.term S v :=
  mul_nonneg (g.pos v) (pow_nonneg (by linarith [g.rate]) _)

private theorem growth {S T : Finset X} (h : S ⊆ T) (v : V) : g.term S v ≤ g.term T v :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [g.rate])
    (card_le_card (inter_subset_inter h (Subset.refl _)))) (g.pos v)

theorem extend {S : Finset X} {a : ℝ} {x : X} (h : g.Good a S) (small : g.cost S x ≤ a) :
    g.Good a (insert x S) := by
  intro T ht hn
  by_cases hx : x ∈ T
  · have sub : T.erase x ⊆ S := by
      intro y hy
      exact (mem_insert.mp (ht (mem_of_mem_erase hy))).resolve_left (mem_erase.mp hy).1
    refine ⟨x,hx,le_trans ?_ small⟩
    apply sum_le_sum; intro v _; split
    · exact mul_le_mul_of_nonneg_right (g.growth sub v) g.rate.le
    · exact le_rfl
  · apply h T _ hn
    intro y hy
    exact (mem_insert.mp (ht hy)).resolve_left (fun e => hx (e ▸ hy))

theorem increment (S : Finset X) (x : X) (hx : x ∉ S) :
    g.phi (insert x S) = g.phi S + g.cost S x := by
  unfold phi cost; rw [← sum_add_distrib]; apply sum_congr rfl
  intro v _
  by_cases h : x ∈ g.patch v
  · have e : insert x S ∩ g.patch v = insert x (S ∩ g.patch v) := by
      ext y; by_cases a : y = x <;> simp [a,h]
    have n : x ∉ S ∩ g.patch v := fun a => hx (mem_inter.mp a).1
    rw [ite_eq_left h]; unfold term; rw [e,card_insert_of_notMem n,pow_succ]; ring
  · have e : insert x S ∩ g.patch v = S ∩ g.patch v := by
      ext y; by_cases a : y = x <;> simp [a,h]
    rw [ite_eq_right h, add_zero]; unfold term; rw [e]

theorem potential {S : Finset X} {a : ℝ} (h : g.Good a S) : g.phi S ≤ 1 + S.card * a := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e | hn
    · simp [e, phi, term, g.total]
    obtain ⟨x,hx,small⟩ := h S (Subset.refl _) hn
    have old := ih (S.erase x) (erase_ssubset hx) (g.hereditary h (erase_subset _ _))
    have c : (S.card : ℝ) = ((S.erase x).card : ℝ) + 1 := by
      exact_mod_cast (card_erase_add_one hx).symm
    have inc := g.increment (S.erase x) x (notMem_erase _ _)
    rw [insert_erase hx] at inc
    rw [inc,c]; linarith

/-- The total cost of all candidate singleton extensions does not grow with
ambient address count. The candidate set need not exhaust the unused rows. -/
theorem total_cost (S A : Finset X) (U : ℕ) (bound : ∀ v, (g.patch v).card ≤ U) :
    ∑ x ∈ A, g.cost S x ≤ U * g.k * g.phi S := by
  unfold cost phi; rw [sum_comm,mul_sum]
  apply sum_le_sum; intro v _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have size : (A.filter fun x => x ∈ g.patch v).card ≤ U :=
    (card_le_card (show (A.filter fun x => x ∈ g.patch v) ⊆ g.patch v from
      fun _ hx => (mem_filter.mp hx).2)).trans (bound v)
  rw [mul_comm (g.term S v), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) g.rate.le)
    (g.term_pos S v)

omit [DecidableEq X] in
private theorem power (n : ℕ) (hn : 0 < n) : 1 + g.k^n ≤ (1+g.k)^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · simp [h]
    rw [pow_succ, pow_succ]
    have z := g.rate
    apply le_trans _ (mul_le_mul_of_nonneg_right (ih (by omega)) (by linarith))
    linarith [pow_nonneg z.le n]

/-- A single potential bounds all subset constraints, not just marginals. -/
theorem slack {S A : Finset X} (sub : A ⊆ S) (ne : A.Nonempty) (h : g.phi S < 2) :
    (∑ v, if A ⊆ g.patch v then g.w v else 0) * g.k^A.card < 1 := by
  have z : (∑ v, g.w v) + (∑ v, if A ⊆ g.patch v then g.w v else 0) * g.k^A.card ≤ g.phi S := by
    rw [sum_mul, ← sum_add_distrib]
    apply sum_le_sum; intro v _
    have k := g.rate
    split
    · rename_i hv
      have e : A ⊆ S ∩ g.patch v := subset_inter sub hv
      unfold term
      have q := mul_le_mul_of_nonneg_left ((g.power A.card (card_pos.mpr ne)).trans
        (pow_le_pow_right₀ (by linarith : 1 ≤ 1+g.k) (card_le_card e))) (g.pos v)
      rwa [mul_add, mul_one] at q
    · rw [zero_mul,add_zero]; unfold term
      exact le_mul_of_one_le_right (g.pos v) (one_le_pow₀ (by linarith))
  rw [g.total] at z
  linarith

#print axioms hereditary
#print axioms extend
#print axioms potential
#print axioms total_cost
#print axioms slack
end Game
end
end Spread
