module

public import FairMasks
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace GrowingBudget
open Real Finset

/-- A product measure, and coordinates with an available fair component
of mass `2*γ`. The off-live coordinates may be point masses. -/
structure BernoulliLayer (m : ℕ) where
  p : Fin m → Bool → ℝ
  nonneg : ∀ j b, 0 ≤ p j b
  norm : ∀ j, p j false + p j true = 1
  high : Finset (Fin m)
  γ : ℝ
  pos : 0 ≤ γ
  both : ∀ j ∈ high, ∀ b, γ ≤ p j b

namespace BernoulliLayer
variable {m : ℕ} (B : BernoulliLayer m)

def amount (i : Fin m) := if i ∈ B.high then B.γ else 0

def atom (j : Fin m) (w y : Bool) := if w then B.amount j else B.p j y - B.amount j

def prob (w y : Input m) := ∏ j, B.atom j (w j) (y j)

def fair (w : Input m) := B.high.filter fun j => w j = true

def mass (w : Input m) := ∑ y, B.prob w y

theorem atom_nonneg (j : Fin m) (w y : Bool) : 0 ≤ B.atom j w y := by
  have ha : 0 ≤ B.amount j := by unfold amount; split; exact B.pos; exact le_rfl
  have hb : B.amount j ≤ B.p j y := by
    unfold amount
    split
    · exact B.both _ (by assumption) _
    · exact B.nonneg _ _
  unfold atom
  split
  · exact ha
  · exact sub_nonneg.mpr hb

theorem prob_nonneg (w y : Input m) : 0 ≤ B.prob w y := prod_nonneg fun _ _ => B.atom_nonneg ..

theorem recover (y : Input m) : ∑ w, B.prob w y = ∏ j, B.p j (y j) := by
  unfold prob
  rw [← Fintype.prod_sum (fun j b => B.atom j b (y j))]
  exact prod_congr rfl fun j _ => by simp [atom]

theorem normalized : ∑ w, B.mass w = 1 := by
  unfold mass
  rw [sum_comm]
  simp_rw [B.recover]
  rw [← Fintype.prod_sum B.p]
  exact prod_eq_one fun j _ => by simpa [Fintype.sum_bool,add_comm] using B.norm j

theorem same_prob {w x y : Input m} {A : Finset (Fin m)} (hs : A ⊆ B.fair w)
    (he : ∀ j ∉ A, y j = x j) : B.prob w y = B.prob w x := by
  apply prod_congr rfl
  intro j _
  by_cases hj : j ∈ A
  · simp [atom,(mem_filter.mp (hs hj)).2]
  · rw [he j hj]

lemma discounted : ∑ w, B.mass w * (1/2:ℝ)^(B.fair w).card = (1-B.γ)^B.high.card := by
  let f := fun (j : Fin m) (v : Bool) => (∑ y : Bool, B.atom j v y) *
    (if j ∈ B.high ∧ v = true then (1/2:ℝ) else 1)
  have e (w : Input m) : B.mass w * (1/2:ℝ)^(B.fair w).card = ∏ j, f j (w j) := by
    unfold f mass prob
    rw [prod_mul_distrib,← Fintype.prod_sum (fun j y => B.atom j (w j) y)]
    congr 1
    rw [← prod_filter, prod_const]
    congr 2
    ext j; simp [fair]
  rw [sum_congr rfl (fun w _ => e w),← Fintype.prod_sum f]
  have e' (j : Fin m) : ∑ v, f j v = if j ∈ B.high then 1-B.γ else 1 := by
    by_cases hj : j ∈ B.high <;>
      simp [f,atom,amount,hj] <;> linarith [B.norm j]
  simp_rw [e']
  rw [← prod_filter, prod_const]
  simp

/-- A direct Chernoff estimate, avoiding any generic binomial tail axiom. -/
theorem shortage (a : ℕ) (ha : (a:ℝ) ≤ B.γ * B.high.card) :
    ∑ w : Input m, (if (B.fair w).card < a then B.mass w else 0) ≤
      exp (-(1-log 2)*a) := by
  have hstep (w : Input m) : (if (B.fair w).card < a then B.mass w else 0) ≤
      2^a * (B.mass w * (1/2:ℝ)^(B.fair w).card) := by
    have hmass : 0 ≤ B.mass w := sum_nonneg fun _ _ => B.prob_nonneg ..
    split
    · rename_i hw
      have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hw.le
      rw [one_div,inv_pow,← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left he hmass]
    · positivity
  apply (sum_le_sum (fun w _ => hstep w)).trans
  rw [← mul_sum, B.discounted]
  by_cases he : B.high.Nonempty
  · obtain ⟨j,hj⟩ := he
    have hγ := (B.both j hj false).trans (show B.p j false ≤ 1 by linarith [B.norm j,B.nonneg j true])
    have hle : 1-B.γ ≤ exp (-B.γ) := by linarith [add_one_le_exp (-B.γ)]
    calc
      _ ≤ (2:ℝ)^a * exp (-B.γ)^B.high.card := by gcongr
      _ ≤ _ := by
        rw [← exp_nat_mul, ← exp_log (show 0 < (2:ℝ)^a by positivity),log_pow,← exp_add,exp_le_exp]
        linarith
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,mul_zero] at ha
    have az : a = 0 := by exact_mod_cast le_antisymm ha (Nat.cast_nonneg _)
    simp [az,not_nonempty_iff_eq_empty.mp he]

/-- Every atom is represented by `2^a` completions once `a` of its fair
bits are selected. This is the counting identity behind the mask packing. -/
theorem cover {w x : Input m} {A : Finset (Fin m)} (hs : A ⊆ B.fair w) :
    B.prob w x ≤ ∑ y : Input m, if ∀ i ∉ A, y i = x i then B.prob w y / 2^A.card else 0 := by
  classical
  let set := fun (u : Bits A) (j : Fin m) => if h : j ∈ A then u ⟨j,h⟩ else x j
  have hin : Function.Injective set := by
    intro u v e
    funext j
    simpa [set,j.property] using congrFun e j.val
  let S := univ.filter (fun y : Input m => ∀ i ∉ A, y i = x i)
  have hc : 2^A.card ≤ S.card := by
    have hi : univ.image set ⊆ S := by
      intro y hy
      obtain ⟨u,_,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_univ _,fun i hi => by simp [set,hi]⟩
    simpa [Bits,card_image_of_injective _ hin] using card_le_card hi
  rw [← sum_filter]
  have e (y) (hy : y ∈ S) : B.prob w y / 2^A.card = B.prob w x / 2^A.card := by
    rw [B.same_prob hs (mem_filter.mp hy).2]
  rw [sum_congr (s₂ := S) rfl e,sum_const,nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [mul_comm (B.prob w x)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (B.prob_nonneg ..)

#print axioms recover
#print axioms shortage
#print axioms cover
end BernoulliLayer
end GrowingBudget
