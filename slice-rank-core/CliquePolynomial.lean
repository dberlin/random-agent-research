module

public import CliqueGradient

@[expose] public section
namespace SliceCore.Block.JointKernel.Clique
open Module Submodule MvPolynomial
variable {k σ J : Type} [Field k] [Fintype J] {t : ℕ}

/-- The polynomial dimension bound of Theorem 28, with arbitrary additional
variables in the polynomial ring and no assumption on the characteristic. -/
theorem polynomial_bound (ht : 0 < t) (y : Fin t → J → σ)
    (inj : Function.Injective (Function.uncurry y))
    (D : Submodule k (MvPolynomial σ k)) [FiniteDimensional k D] :
    finrank k (relations y D) ≤ count t (finrank k D) := by
  induction t using Nat.strong_induction_on generalizing k with
  | ind t smaller =>
    obtain _ | t := t
    · omega
    generalize er : finrank k D = r
    induction r using Nat.strong_induction_on generalizing k with
    | ind r lower =>
      by_cases pos : 0 < finrank k D
      · obtain ⟨H,B,hf,bf,bp,size,le⟩ := split_row y inj D pos
        have ker := lower _ ((Nat.lt_add_of_pos_right bp).trans_le (size.trans er.le)) H rfl
        apply le.trans
        apply le_trans _ (count_mono ht (size.trans er.le))
        by_cases last : t = 0
        · subst t
          exact (Nat.add_le_add ker (min_le_left _ _)).trans (step_one _ bp)
        have tail : Function.Injective (Function.uncurry (fun i : Fin t => y i.succ)) := by
          rintro ⟨i,j⟩ ⟨a,b⟩ eq
          have h : (i.succ,j) = (a.succ,b) := inj eq
          exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst h)) (Prod.mk.inj h).2
        have lt : 0 < t := Nat.pos_of_ne_zero last
        have im := smaller t (Nat.lt_succ_self _) lt (fun i : Fin t => y i.succ) tail B
        exact (Nat.add_le_add ker (min_le_min le_rfl im)).trans (step lt _ _)
      have zero := D.eq_bot_iff.mp (Submodule.finrank_eq_zero.mp (by omega))
      have bot : relations y D = ⊥ := (relations y D).eq_bot_iff.mpr fun f hf =>
        funext fun j => zero _ (hf.1 j)
      rw [Submodule.finrank_eq_zero.mpr bot]
      exact Nat.zero_le _

#check polynomial_bound
#print axioms polynomial_bound
end SliceCore.Block.JointKernel.Clique
