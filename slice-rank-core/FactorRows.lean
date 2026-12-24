module

public import AllPatterns

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical

private theorem factor_dual {V F Z : Type} [Field F] [Fintype V] [Fintype Z]
    (f : Z → V → F) (li : LinearIndependent F f) :
    ∃ d : Z → V → F, ∀ z w, ∑ v, d w v * f z v = if z = w then 1 else 0 := by
  obtain ⟨L, hL⟩ := (Fintype.linearCombination F f).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr li.fintypeLinearCombination_injective)
  refine ⟨fun w v => L (Pi.single v 1) w, fun z w => ?_⟩
  have eval : L (f z) = Pi.single z 1 := by
    have hz : Fintype.linearCombination F f (Pi.single z 1) = f z := by
      simp [Fintype.linearCombination_apply, Pi.single_apply, ite_smul]
    rw [← hz, ← LinearMap.comp_apply, hL, LinearMap.id_apply]
  have expand : (∑ v, f z v • (Pi.single v 1 : V → F)) = f z := by
    funext u
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← expand] at eval
  simpa [Finset.sum_apply, Pi.single_apply, mul_comm, eq_comm] using congrFun eval w

variable {I J V F : Type} [Field F] [Fintype I] [Fintype J] [Fintype V] [Nonempty V]

/-- Independent row factors have bounded cardinality even when each is witnessed by
a different linear combination and a different quotient. -/
theorem factor_cap (T : J → Table I V F) (s : I) (t : ℕ) (Z : Type) [Fintype Z]
    (f : Z → V → F) (li : LinearIndependent F f)
    (witness : ∀ z, ∃ (c : J → F) (G : System (Finset.univ.erase s) V F t) (H : Table I V F),
      H ∉ G.space ∧ ∀ v, rows s (fun x => ∑ j, c j * T j x) v - f z v • H ∈ G.space) :
    Fintype.card Z ≤ Fintype.card J * cost (t+1) (Fintype.card I - 1) := by
  let A := Finset.univ.erase s
  have card : A.card = Fintype.card I - 1 := by simp [A, Finset.card_erase_of_mem]
  obtain ⟨d, dual⟩ := factor_dual f li
  choose c G H out residue using witness
  let contract (w : Z) : Table I V F →ₗ[F] Table I V F :=
    ∑ v, d w v • (LinearMap.proj v).comp (rows s)
  have act (w : Z) (U : Table I V F) : contract w U = ∑ v, d w v • rows s U v := by
    simp [contract, LinearMap.sum_apply]
  have diag (z w : Z) : (∑ j, c z j • contract w (T j)) ∈ (G z).space ↔ z ≠ w := by
    have comb : (fun x => ∑ j, c z j * T j x) = ∑ j, c z j • T j := by
      funext x
      simp [Finset.sum_apply]
    have mem := (G z).space.sum_mem (t := Finset.univ) fun v _ =>
      (G z).space.smul_mem (d w v) (residue z v)
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, dual] at mem
    rw [← act, comb, map_sum] at mem
    simp only [map_smul] at mem
    by_cases eq : z = w
    · rw [ite_eq_left eq, one_smul] at mem
      exact ⟨fun h => (out z (((G z).space.sub_mem_iff_right h).mp mem)).elim,
        fun ne => (ne eq).elim⟩
    · rw [ite_eq_right eq, zero_smul, sub_zero] at mem
      exact ⟨fun _ => eq, fun _ => mem⟩
  obtain ⟨K, _, _, e, _, _⟩ := amalgam (fun _ : Unit => F) (fun _ => RingHom.id F)
  let U (j : J) (w : Z) : Table I V K := fun x => e (contract w (T j) x)
  have dep (j : J) (w : Z) : On A (U j w) := by
    have all : On Finset.univ (T j) := fun x y he => congrArg (T j)
      (funext fun i => he i (Finset.mem_univ i))
    intro x y he
    apply congrArg e
    simp only [act, Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun v _ => congrArg (d w v • ·) (all.row s v x y he)
  choose B reflect using fun z => transfer_failure e (le_refl t) (G z)
  have lifted (z w : Z) : (∑ j, e (c z j) • U j w) ∈ (B z).space ↔ z ≠ w := by
    have eq : (∑ j, e (c z j) • U j w) = fun x => e ((∑ j, c z j • contract w (T j)) x) := by
      funext x
      simp [U, Finset.sum_apply]
    rw [eq, reflect, diag]
  have cap := row_capacity (simultaneous A t) U dep (fun z j => e (c z j)) B lifted
  rw [card, ← pow_mul] at cap
  exact cap

#check factor_cap
#print axioms factor_cap
end SliceCore.Block
