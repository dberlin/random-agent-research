module

public import JointUniform
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
namespace SliceCore.TriMean
open Classical Module Submodule Block.JointKernel

variable {F V Z I : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z] [Fintype I]

/-- A grid resolving every possible dimension difference has no breakpoint
inside a cell. At the right endpoint we choose the largest tied dimension. -/
private theorem left_best (K : I → Submodule F V) {N i : ℕ}
    (grid : ∀ d, 0 < d → d ≤ finrank F V → d ∣ N) (U : Submodule F V)
    (hu : Best K N (i+1) U) (tie : ∀ A, Best K N (i+1) A → finrank F A ≤ finrank F U) :
    Best K N i U := by
  intro A
  by_contra! bad
  have right := hu A
  simp only [Nat.succ_mul] at right
  let d := finrank F A - finrank F U
  have hd : 0 < d := by unfold d; omega
  have dvd := grid d hd ((Nat.sub_le _ _).trans A.finrank_le)
  have diff := Nat.dvd_sub (dvd_mul_of_dvd_left dvd (mass K A))
    (dvd_mul_of_dvd_left dvd (mass K U))
  have gap := Nat.dvd_sub diff (Nat.dvd_mul_left d i)
  have eq : i * d + i * finrank F U = i * finrank F A := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by unfold d at hd; omega)]
  have lower := Nat.le_of_dvd (by omega) gap
  unfold d at lower eq
  have ha : Best K N (i+1) A := by
    intro B
    have := hu B
    simp only [Nat.succ_mul] at this ⊢
    omega
  have := tie A ha
  omega

private theorem integral (K : I → Submodule F V) {N : ℕ}
    (grid : ∀ d, 0 < d → d ≤ finrank F V → d ∣ N) (U : ℕ → Submodule F V)
    (hu : ∀ i, Best K N i (U i))
    (tie : ∀ i A, Best K N i A → finrank F A ≤ finrank F (U i)) :
    (∑ j : Fin (N * Fintype.card I), finrank F (U (j.val+1))) = N * ∑ x, finrank F (K x) := by
  have step (k : ℕ) : (∑ j ∈ Finset.range k, finrank F (U (j+1))) + N * mass K (U k) =
      N * mass K (U 0) + k * finrank F (U k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have a := left_best K grid _ (hu (k+1)) (tie (k+1)) (U k)
      have b := hu k (U (k+1))
      rw [Finset.sum_range_succ, Nat.succ_mul]
      omega
  let k := N * Fintype.card I
  have finish := Nat.mul_le_mul_left N (mass_bound K (U k))
  rw [← Nat.mul_assoc] at finish
  have last := hu k ⊥
  simp only [finrank_bot, Nat.mul_zero, Nat.add_zero] at last
  have first := hu 0 ⊤
  simp only [Nat.zero_mul, Nat.add_zero] at first
  have bound : mass K (U 0) ≤ mass K ⊤ :=
    Finset.sum_le_sum fun _ _ => finrank_mono (inf_le_inf_left _ le_top)
  have := Nat.mul_le_mul_left N bound
  have full : mass K ⊤ = ∑ x, finrank F (K x) :=
    Finset.sum_congr rfl fun x _ => congrArg (fun A : Submodule F V => finrank F A)
      (show K x ⊓ ⊤ = K x by rw [inf_top_eq])
  rw [Fin.sum_univ_eq_sum_range (fun j => finrank F (U (j+1))), ← full]
  have := step k
  unfold k at *
  omega

def codim (U : Submodule F V) : ℕ := finrank F (V ⧸ U)

/-- The number of grid cells per parameter value, the same for every
restriction of the parameter space. -/
def mesh (F V Z : Type) [Field F] [AddCommGroup V] [Module F V] [AddCommGroup Z] [Module F Z] :=
  Nat.factorial (finrank F V + finrank F (Dual F Z))

/-- Uniform optimizer slopes: the two separate total costs are exactly the
same multiple of the total rank, even in the presence of a common kernel. -/
theorem uniform_costs {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
    (T : X →ₗ[F] V →ₗ[F] Dual F Z) :
    ∃ (U : Fin (mesh F V Z * Fintype.card X) → Submodule F V)
      (W : Fin (mesh F V Z * Fintype.card X) → Submodule F Z),
      (∀ j x v, v ∈ U j → ∀ z ∈ W j, T x v z = 0) ∧
      (∑ j, codim (U j)) = mesh F V Z * ∑ x, finrank F (LinearMap.range (T x)) ∧
      (∑ j, codim (W j)) = mesh F V Z * ∑ x, finrank F (LinearMap.range (T x)) := by
  let K := fun x => LinearMap.ker (T x)
  let L := fun x => LinearMap.range (T x)
  let N := mesh F V Z
  choose U hu tu using max_best K N
  choose B hb tb using max_best L N
  refine ⟨fun j => U (j.val+1), fun j => (B (j.val+1)).dualCoannihilator, ?_, ?_, ?_⟩
  · intro j x v hv z hz
    apply (mem_dualCoannihilator z).mp hz
    apply carry_best K L N (j.val+1) _ _ (hu _) (hb _) (tb _) (T x) (Equiv.addRight x)
      _ (show T x v ∈ (U (j.val+1)).map (T x) from ⟨v,hv,rfl⟩)
    rintro y _ ⟨w,hw,rfl⟩
    refine ⟨w, ?_⟩
    change T (y+x) w = T x w
    rw [map_add, LinearMap.add_apply, LinearMap.mem_ker.mp hw, zero_add]
  · have hint := integral K (N := N)
      (fun _ hp hd => Nat.dvd_factorial hp (hd.trans (Nat.le_add_right _ _))) U hu tu
    have cost : (∑ j : Fin (N * Fintype.card X),
        (codim (U (j.val+1)) + finrank F (U (j.val+1)))) = N * Fintype.card X * finrank F V := by
      simp only [codim, finrank_quotient_add_finrank, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    have total : (∑ x, (finrank F (LinearMap.range (T x)) + finrank F (K x))) =
        Fintype.card X * finrank F V := by
      simp only [K, LinearMap.finrank_range_add_finrank_ker, Finset.sum_const,
        Finset.card_univ, smul_eq_mul]
    rw [Finset.sum_add_distrib, hint, Nat.mul_assoc, ← total, Finset.sum_add_distrib,
      Nat.mul_add] at cost
    exact Nat.add_right_cancel cost
  · have dim (A : Submodule F (Dual F Z)) : codim A.dualCoannihilator = finrank F A := by
      have h := Subspace.finrank_add_finrank_dualCoannihilator_eq A
      have := A.dualCoannihilator.finrank_quotient_add_finrank
      unfold codim
      omega
    simp only [dim]
    exact integral L (N := N)
      (fun _ hp hd => Nat.dvd_factorial hp (hd.trans (Nat.le_add_left _ _))) B hb tb

#check uniform_costs
#print axioms uniform_costs
end SliceCore.TriMean
end
