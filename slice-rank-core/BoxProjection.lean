module
public import BoxPhase
public import SlackTheorem

@[expose] public section
noncomputable section
namespace SliceCore.Rect.Phase
open Finset Classical

variable {I F : Type} {V : I → Type} {s : ℕ}
  (B : Fin s → (∀ i, V i) → F) (S : ∀ i, Finset (V i))

/-- The coefficient arrays indexed by the box itself, without zero extension. -/
def onBox (j : Fin s) (y : ∀ i, S i) : F := B j (fun i => y i)

/-- All outputs use the same restricted tuple of input vectors. -/
def project (x : Inputs V F) : Inputs (fun i => S i) F := fun i a => x i a

variable [∀ i, DecidableEq (V i)]

/-- Exchange the selected entries with an independent tuple on the box. -/
private def exchangeBox : Inputs V F × Inputs (fun i => S i) F ≃
    Inputs V F × Inputs (fun i => S i) F :=
  let swap := fun p : Inputs V F × Inputs (fun i => S i) F =>
    ((fun (i : I) (a : V i) => if h : a ∈ S i then p.2 i ⟨a, h⟩ else p.1 i a),
      project S p.1)
  have inv : Function.Involutive swap := by
    rintro ⟨x, u⟩
    apply Prod.ext
    · funext i a
      by_cases ha : a ∈ S i <;> simp [swap, project, ha]
    · funext i a
      simp [swap, project, a.property]
  Equiv.mk swap swap inv inv

variable [Field F] [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)]

/-- Masked evaluation factors through projection, simultaneously in every output. -/
theorem joint_masked_project (x : Inputs V F) :
    joint (masked B S) x = joint (onBox B S) (project S x) := by
  funext j
  unfold joint eval
  symm
  refine Fintype.sum_of_injective (fun y : ∀ i, S i => fun i => (y i : V i)) ?_ _ _ ?_ ?_
  · intro y z h
    exact funext fun i => Subtype.ext (congrFun h i)
  · intro y hy
    have hout : ¬ ∀ i ∈ (univ : Finset I), y i ∈ S i := fun h =>
      hy ⟨fun i => ⟨y i, h i (mem_univ i)⟩, rfl⟩
    rw [masked, restrict, ite_eq_right hout, zero_mul]
  · intro y
    rw [masked, restrict, ite_eq_left (fun i _ => (y i).property)]
    rfl

variable [Fintype F]

/-- Uniform independent ambient vectors project to uniform independent box vectors,
including when some of the smaller vector spaces have dimension zero. -/
theorem law_project (T : Inputs (fun i => S i) F → Fin s → F) :
    JointLaw.law (fun x => T (project S x)) = JointLaw.law T := by
  funext y
  unfold JointLaw.law
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  let f := fun u => if T u = y then (1 : ℝ) else 0
  have h := Fintype.sum_equiv (exchangeBox (F := F) S)
    (fun p => f (project S p.1)) (fun p => f p.2) (fun _ => rfl)
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type] at h
  simp only [sum_const, card_univ, nsmul_eq_mul] at h
  exact (mul_comm _ _).trans (h.trans (mul_comm _ _))

/-- The entire joint law agrees, not just its single-output marginals. -/
theorem joint_masked_law :
    JointLaw.law (joint (masked B S)) = JointLaw.law (joint (onBox B S)) := by
  rw [show joint (masked B S) = fun x => joint (onBox B S) (project S x) from
    funext (joint_masked_project B S)]
  exact law_project S _

/-- The maximal pointwise change under genuine coordinate restriction occurs at zero.
No choice of character or hypotheses on the biases are required. -/
theorem joint_box_peak :
    univ.sup' univ_nonempty (fun y =>
      |JointLaw.law (joint (onBox B S)) y - JointLaw.law (joint B) y|) =
    JointLaw.law (joint (onBox B S)) 0 - JointLaw.law (joint B) 0 := by
  have : Nontrivial (AddChar F ℂ) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [AddChar.card_eq]; exact Fintype.one_lt_card)
  obtain ⟨χ, hχ⟩ := exists_ne (1 : AddChar F ℂ)
  rw [← joint_masked_law B S]
  exact joint_peak χ S B hχ

#check joint_masked_project
#print axioms joint_masked_project
#check law_project
#print axioms law_project
#check joint_masked_law
#print axioms joint_masked_law
#check joint_box_peak
#print axioms joint_box_peak
end SliceCore.Rect.Phase

namespace SliceCore.Block.Rectangular.Slack
open Finset (univ)
open Rect.Phase
open scoped Classical ComplexOrder

variable {I F E : Type} {V : I → Type} {s q e : ℕ} [Field F] [Field E]
  [Fintype I] [Nonempty I] [∀ i, Fintype (V i)] [Fintype E]

/-- Use the actual truncation guarantee of Theorem 24 over an extension field.
The scalar comparison is needed for the chosen rank family; it is not asserted
for general families of partitions. -/
theorem Preserves.joint_profile {T : Fin s → (∀ i, V i) → F} {A : Box F V}
    (h : Preserves T q e A) (g : F →+* E) (χ : AddChar E ℂ) (hχ : χ ≠ 1)
    {R : Set (Pattern I)} (hr : R.Nonempty) (C : ℝ) (hc : 0 < C)
    (scalar : ∀ U : (∀ i, V i) → E,
      bias χ U ≤ Complex.ofReal ((Fintype.card E : ℝ) ^ (-(rank hr U : ℝ) / C))) :
    let B := fun j y => g (T j y)
    JointLaw.law (joint (onBox B A.letters)) 0 - JointLaw.law (joint B) 0 ≤
      ((Fintype.card E : ℝ) ^ s)⁻¹ *
        ∑ a ∈ univ.erase (0 : Fin s → E),
          (Fintype.card E : ℝ) ^ (-↑(min q (rank hr (combination B a))) / C) := by
  intro B
  rw [← joint_masked_law]
  apply joint_bound χ A.letters B hχ q C (fun a => rank hr (combination B a))
  intro a _
  let U := combination B a
  have heq : restrict U A.letters univ = Rect.keep A.letters U := by
    funext y
    simp [restrict, Rect.keep]
  have same : min q (rank hr (Rect.keep A.letters U)) = min q (rank hr U) :=
    (h E g a R hr).1
  have le : min q (rank hr U) ≤ rank hr (restrict U A.letters univ) := by
    rw [heq, ← same]
    exact min_le_right _ _
  refine (scalar (restrict U A.letters univ)).trans ?_
  rw [Complex.real_le_real]
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast Fintype.card_pos (α := E)
  · exact div_le_div_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr le)) hc.le

#check Preserves.joint_profile
#print axioms Preserves.joint_profile
end SliceCore.Block.Rectangular.Slack
