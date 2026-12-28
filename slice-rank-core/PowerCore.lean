module

public import PowerAlignDeletion
public import QuadraticCore

/-! Intrinsic simultaneous energy of a family. The member index is not an
active axis; no product basis or weight is ever attached to that index. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Module Finset TwoFlags

variable {I R S F : Type*} [Fintype I] [Field F] {X Y : I → Type*}
  [∀ i, Fintype (X i)] {s : ℝ} {ρ : I → ℝ}
  {T : R → (∀ i, X i) → F} {a : ∀ i, Basis (X i) F (X i → F)} {w : ∀ i, X i → ℝ}

def energy (s : ℝ) (ρ : I → ℝ) (T : R → (∀ i, X i) → F) : ℝ :=
  sInf {E : ℝ | ∃ b u, Simultaneous b T u ∧ pathEnergy s ρ u = E}

theorem Optimum.energy_eq (opt : Optimum s ρ T a w) : energy s ρ T = pathEnergy s ρ w := by
  apply IsLeast.csInf_eq
  refine ⟨⟨a,w,opt.cover,rfl⟩,?_⟩
  rintro _ ⟨b,u,h,rfl⟩
  exact opt.minimal b u h

variable [Nonempty I]

theorem energy_nonneg (hs : 1 < s) (hr : ∀ i, 0 < ρ i) (T : R → (∀ i, X i) → F) :
    0 ≤ energy s ρ T := by
  obtain ⟨_,_,h,_⟩ := exists_optimum hs (fun i => (hr i).le) T
  rw [h.energy_eq]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (hr i).le (Real.rpow_nonneg (h.cover.1 i j) _)

theorem Simultaneous.energy_le (hc : Simultaneous a T w) (hs : 1 < s) (hr : ∀ i, 0 < ρ i) :
    energy s ρ T ≤ pathEnergy s ρ w := by
  obtain ⟨_,_,h,_⟩ := exists_optimum hs (fun i => (hr i).le) T
  exact h.energy_eq.trans_le (h.minimal _ _ hc)

theorem energy_zero (hs : 1 < s) (hr : ∀ i, 0 < ρ i) :
    energy s ρ (0 : R → (∀ i, X i) → F) = 0 := by
  have hc : Simultaneous (fun i => Pi.basisFun F (X i)) (0 : R → (∀ i, X i) → F) 0 :=
    ⟨le_rfl,fun _ _ he => (he (by simp [coeff])).elim⟩
  exact le_antisymm (by simpa [pathEnergy,Real.zero_rpow (show s ≠ 0 by linarith)] using hc.energy_le hs hr)
    (energy_nonneg hs hr _)

theorem energy_empty (hs : 1 < s) (hr : ∀ i, 0 < ρ i) (T : R → (∀ i, X i) → F)
    (empty : IsEmpty R ∨ ∃ i, IsEmpty (X i)) : energy s ρ T = 0 := by
  have zero : T = 0 := by
    funext r e
    rcases empty with h | ⟨i,h⟩
    · exact (h.false r).elim
    · exact (h.false (e i)).elim
  rw [zero,energy_zero hs hr]

variable [∀ i, Fintype (Y i)]

theorem energy_act_le (hs : 1 < s) (hr : ∀ i, 0 < ρ i)
    (L : ∀ i, (X i → F) →ₗ[F] (Y i → F)) (g : S → R) (T : R → (∀ i, X i) → F) :
    energy s ρ (fun r => act L (T (g r))) ≤ energy s ρ T := by
  obtain ⟨a,w,h,_⟩ := exists_optimum hs (fun i => (hr i).le) T
  choose b u v hu _ using fun i => exists_common_transport (Pi.basisFun F (Y i))
    (L i ∘ a i) (w i) (L i ∘ a i) (w i)
  have cov : Simultaneous b (fun r => act L (T (g r))) u :=
    ⟨fun i => (hu i).nonneg,fun r => ((h.cover.covers (g r)).transport hu).2⟩
  rw [h.energy_eq]
  refine (cov.energy_le hs hr).trans (sum_le_sum fun i _ => ?_)
  rw [← Finset.mul_sum,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hr i).le
  apply ((hu i).sum_le (h.cover.1 i) (fun z => z^s) (Real.zero_rpow (by linarith : s ≠ 0))
    (fun _ hx => Real.rpow_nonneg hx.le _)).trans
  exact sum_le_sum_of_subset_of_nonneg (fun j _ => mem_univ j)
    (fun j _ _ => Real.rpow_nonneg (h.cover.1 i j) _)

theorem energy_restrict_le (hs : 1 < s) (hr : ∀ i, 0 < ρ i)
    (f : ∀ i, Y i → X i) (g : S → R) (T : R → (∀ i, X i) → F) :
    energy s ρ (fun r (y : ∀ i, Y i) => T (g r) (fun i => f i (y i))) ≤ energy s ρ T := by
  simpa only [act_funLeft] using energy_act_le hs hr (fun i => LinearMap.funLeft F F (f i)) g T

theorem energy_relabel (hs : 1 < s) (hr : ∀ i, 0 < ρ i)
    (f : ∀ i, Y i ≃ X i) (g : S ≃ R) (T : R → (∀ i, X i) → F) :
    energy s ρ (fun r (y : ∀ i, Y i) => T (g r) (fun i => f i (y i))) = energy s ρ T := by
  refine le_antisymm (energy_restrict_le hs hr (fun i => f i) g T) ?_
  simpa only [Equiv.apply_symm_apply] using energy_restrict_le hs hr (fun i => (f i).symm) g.symm
    (fun r (y : ∀ i, Y i) => T (g r) (fun i => f i (y i)))

#check Optimum.energy_eq
#print axioms Optimum.energy_eq
#check energy_nonneg
#print axioms energy_nonneg
#check Simultaneous.energy_le
#print axioms Simultaneous.energy_le
#check energy_zero
#print axioms energy_zero
#check energy_empty
#print axioms energy_empty
#check energy_act_le
#print axioms energy_act_le
#check energy_restrict_le
#print axioms energy_restrict_le
#check energy_relabel
#print axioms energy_relabel
end SliceCore.TensorTransport.Power
