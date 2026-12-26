module
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Complex.BigOperators
public import JointLawPeak

@[expose] public section
noncomputable section
namespace SliceCore.Rect.Phase
open Finset Classical
open scoped ComplexOrder

variable {I F : Type} {V : I → Type} [Field F] [Fintype F] [Fintype I] [DecidableEq I]
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

abbrev Inputs (V : I → Type) (F : Type) := ∀ i, V i → F

def eval (T : (∀ i, V i) → F) (x : Inputs V F) : F :=
  ∑ y, T y * ∏ i, x i (y i)

def bias (χ : AddChar F ℂ) (T : (∀ i, V i) → F) : ℂ :=
  (∑ x, χ (eval T x)) / Fintype.card (Inputs V F)

/-- Zero extension keeps the ambient space of input vectors fixed. -/
def restrict (T : (∀ i, V i) → F) (S : ∀ i, Finset (V i)) (J : Finset I)
    (y : ∀ i, V i) : F := if ∀ i ∈ J, y i ∈ S i then T y else 0

variable (χ : AddChar F ℂ) (T : (∀ i, V i) → F) (S : ∀ i, Finset (V i))

omit [Fintype F] [∀ i, DecidableEq (V i)] in
private theorem split_slot (i : I) (x : Inputs V F) (u : V i → F) :
    eval T (Function.update x i u) =
      ∑ y, T y * ((∏ j ∈ univ.erase i, x j (y j)) * u (y i)) := by
  apply sum_congr rfl
  intro y _
  rw [← prod_erase_mul univ _ (mem_univ i), Function.update_self]
  congr 2
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

def slotChar (i : I) (x : Inputs V F) : AddChar (V i → F) ℂ where
  toFun u := χ (eval T (Function.update x i u))
  map_zero_eq_one' := by simp [split_slot]
  map_add_eq_mul' := by
    intro u w
    simp only [split_slot, Pi.add_apply, mul_add, sum_add_distrib, AddChar.map_add_eq_mul]

/-- Exchange the current slot with a fresh independent vector. -/
private def exchange (i : I) : Inputs V F × (V i → F) ≃ Inputs V F × (V i → F) :=
  Equiv.mk (fun p => (Function.update p.1 i p.2, p.1 i))
    (fun p => (Function.update p.1 i p.2, p.1 i))
    (by rintro ⟨x,u⟩; simp) (by rintro ⟨x,u⟩; simp)

/-- The normalized character sum is the probability that the conditional
character on a single slot is trivial. No nontriviality premise is needed. -/
theorem bias_probability (i : I) : bias χ T =
    (((∑ x : Inputs V F, if slotChar χ T i x = 0 then (1 : ℝ) else 0) /
      Fintype.card (Inputs V F) : ℝ) : ℂ) := by
  have swap := Fintype.sum_equiv (exchange (V:=V) (F:=F) i)
    (fun p => slotChar χ T i p.1 p.2) (fun p => χ (eval T p.1)) (fun _ => rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at swap
  simp only [AddChar.sum_eq_ite, sum_const, card_univ, nsmul_eq_mul] at swap
  have eq : (∑ x : Inputs V F, if slotChar χ T i x = 0 then (1 : ℂ) else 0) =
      ∑ x, χ (eval T x) := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R:=ℂ) |>.mpr (Fintype.card_ne_zero (α:=V i → F)))
    simpa only [mul_sum, mul_ite, mul_one, mul_zero] using swap
  simp only [bias, Complex.ofReal_div, Complex.ofReal_sum, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_natCast, eq]

omit [Fintype F] in
private theorem slot_mono (i : I) (J : Finset I) (x : Inputs V F)
    (h : slotChar χ (restrict T S J) i x = 0) :
    slotChar χ (restrict T S (insert i J)) i x = 0 := by
  ext u
  let v := fun a : V i => if a ∈ S i then u a else 0
  have eq : eval (restrict T S (insert i J)) (Function.update x i u) =
      eval (restrict T S J) (Function.update x i v) := by
    rw [split_slot, split_slot]
    apply sum_congr rfl
    intro y _
    by_cases hy : y i ∈ S i <;> simp [restrict, v, hy]
  change χ (eval _ _) = 1
  rw [eq]
  exact DFunLike.congr_fun h v

theorem bias_nonneg [Nonempty I] : 0 ≤ bias χ T := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [bias_probability χ T i, ← Complex.ofReal_zero, Complex.real_le_real]
  exact div_nonneg (sum_nonneg fun _ _ => by split <;> simp) (by positivity)

theorem bias_restrict (J : Finset I) : bias χ T ≤ bias χ (restrict T S J) := by
  induction J using Finset.induction_on with
  | empty => simp [show restrict T S ∅ = T from funext fun _ => by simp [restrict]]
  | @insert i J _ ih =>
    apply ih.trans
    rw [bias_probability χ _ i, bias_probability χ (restrict T S (insert i J)) i,
      Complex.real_le_real]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro x _
    by_cases h : slotChar χ (restrict T S J) i x = 0
    · simp [h, slot_mono χ T S i J x h]
    · rw [ite_eq_right h]; split <;> simp

variable {s : ℕ} (B : Fin s → (∀ i, V i) → F)

def joint (B : Fin s → (∀ i, V i) → F) (x : Inputs V F) (j : Fin s) :=
  eval (B j) x

def combination (B : Fin s → (∀ i, V i) → F) (a : Fin s → F) (y : ∀ i, V i) :=
  a ⬝ᵥ (fun j => B j y)

def masked (B : Fin s → (∀ i, V i) → F) (S : ∀ i, Finset (V i)) (j : Fin s) :=
  restrict (B j) S univ

theorem joint_bias (a : Fin s → F) :
    JointLaw.bias χ (joint B) a = bias χ (combination B a) := by
  unfold JointLaw.bias bias
  congr 1
  apply sum_congr rfl
  intro x _
  apply congrArg χ
  simp only [joint, combination, eval, dotProduct, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

theorem masked_bias (a : Fin s → F) :
    JointLaw.bias χ (joint (masked B S)) a = bias χ (restrict (combination B a) S univ) := by
  rw [joint_bias]
  congr 1
  funext y
  by_cases h : ∀ i ∈ (univ : Finset I), y i ∈ S i
  · simp only [combination, masked, restrict, ite_eq_left h]
  · simp only [combination, masked, restrict, ite_eq_right h, dotProduct, mul_zero, sum_const_zero]

/-- No rank or bias assumptions: for every family of coefficient arrays and
every coordinate box, the largest pointwise change occurs at the zero vector. -/
theorem joint_peak (hχ : χ ≠ 1) :
    univ.sup' univ_nonempty (fun y =>
      |JointLaw.law (joint (masked B S)) y - JointLaw.law (joint B) y|) =
    JointLaw.law (joint (masked B S)) 0 - JointLaw.law (joint B) 0 := by
  apply (JointLaw.peak χ hχ (joint B) (joint (masked B S)) ?_).1
  intro a _
  rw [joint_bias, masked_bias]
  exact bias_restrict χ _ S univ

theorem joint_bound [Nonempty I] (hχ : χ ≠ 1) (q : ℕ) (C : ℝ) (P : (Fin s → F) → ℕ)
    (h : ∀ a, a ≠ 0 → bias χ (restrict (combination B a) S univ) ≤
      Complex.ofReal ((Fintype.card F : ℝ) ^ (-↑(min q (P a)) / C))) :
    JointLaw.law (joint (masked B S)) 0 - JointLaw.law (joint B) 0 ≤
      ((Fintype.card F : ℝ) ^ s)⁻¹ *
        ∑ a ∈ univ.erase 0, (Fintype.card F : ℝ) ^ (-↑(min q (P a)) / C) := by
  apply (JointLaw.rankProfile χ hχ (joint B) (joint (masked B S)) q C P ?_).2
  intro a ha
  rw [joint_bias, masked_bias]
  exact ⟨bias_nonneg χ _, bias_restrict χ _ S univ, h a ha⟩

#check joint_bias
#print axioms joint_bias
#check masked_bias
#print axioms masked_bias
#check joint_peak
#print axioms joint_peak
#check joint_bound
#print axioms joint_bound
#check bias_probability
#print axioms bias_probability
#check bias_nonneg
#print axioms bias_nonneg
#check bias_restrict
#print axioms bias_restrict
end SliceCore.Rect.Phase
