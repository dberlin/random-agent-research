module

public import GapPhase

@[expose] public section
noncomputable section
namespace PureWords.Gap
open Classical Polynomial IsCyclotomicExtension
universe u

/-- No assumption of roots of unity in the ground field. -/
theorem phases {p : ℕ} [NeZero p] (F : Type u) [Field F] (hp : p.Prime)
    (le : p ≤ 3) (nz : (p : F) ≠ 0) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra F K) (ψ : AddChar (ZMod p) K),
      ψ.IsPrimitive ∧ (p : K) ≠ 0 ∧
      ∃ e : ℕ, 1 ≤ e ∧ e ≤ 2 ∧ Nonempty (Module.Basis (Fin e) F K) := by
  have : NeZero (p:F) := ⟨nz⟩
  let K := CyclotomicField p F
  have hn : (p:K) ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).mpr nz
  have : NeZero (p:K) := ⟨hn⟩
  have hz := zeta_spec p F K
  let B := hz.powerBasis F
  have bd : B.dim ≤ 2 := by
    have hx := natDegree_le_of_dvd (minpoly.dvd F _ (aeval_zeta p F K)) (cyclotomic.monic p F).ne_zero
    rw [natDegree_cyclotomic,Nat.totient_prime hp] at hx
    rw [show B.dim = _ from hz.powerBasis_dim F]
    exact hx.trans (by omega)
  have pos : 1 ≤ B.dim := by
    have : Module.Finite F K := Module.Finite.of_basis B.basis
    rw [← B.finrank]
    exact Module.finrank_pos
  exact ⟨K,inferInstance,inferInstance,_,AddChar.zmodChar_primitive_of_primitive_root p hz,
    hn,B.dim,pos,bd,⟨B.basis⟩⟩

end PureWords.Gap
end
