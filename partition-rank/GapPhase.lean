module

public import GapRect
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

@[expose] public section
noncomputable section
namespace PureWords.Gap
open Classical Matrix Finset Module

variable {K : Type*} [Field K] {p : ℕ} [NeZero p] {D I : Type} [Fintype D]
    (ψ : AddChar (ZMod p) K)

omit [NeZero p] in
theorem nonzero (r : ZMod p) : ψ r ≠ 0 := by
  have h := ψ.map_add_eq_mul r (-r)
  simp only [add_neg_cancel,AddChar.map_zero_eq_one] at h
  exact left_ne_zero_of_mul (h.symm.trans_ne one_ne_zero)

variable [DecidableEq D]

theorem ortho (hp : ψ.IsPrimitive) (x : D → ZMod p) :
    (∑ u : D → ZMod p, ψ (u ⬝ᵥ x)) = if x = 0 then (Fintype.card (D → ZMod p) : K) else 0 := by
  split_ifs with hx
  · simp [hx]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  let v : D → ZMod p := Pi.single j 1
  have hv : ψ (v ⬝ᵥ x) ≠ 1 := by
    rw [ne_eq,hp.zmod_char_eq_one_iff]
    simpa [v] using hj
  have h := Equiv.sum_comp (Equiv.addLeft v) (fun u => ψ (u ⬝ᵥ x))
  simp only [Equiv.coe_addLeft,add_dotProduct,AddChar.map_add_eq_mul,← mul_sum] at h
  exact eq_zero_of_mul_eq_self_left hv h

variable {m : ℕ}
abbrev Space (D : Type) (p m : ℕ) := (D → ZMod p) × Fin m

def shift (y : D → ZMod p) (u : Space D p m) : Space D p m := (u.1+y,u.2)

/-- A maximal independent selection of characters restricted to the joint phase
fibres. The frequency is unrestricted and the copy index is a spectator. -/
theorem joint (hp : ψ.IsPrimitive) (hn : (p:K) ≠ 0) (m : ℕ)
    (a b : I → D → ZMod p) (X : Set I) :
    ∃ (B : Basis (Fin (Fintype.card (Space D p m))) K (Space D p m → K))
      (α β : Fin (Fintype.card (Space D p m)) → I → K),
      (∀ l i, i ∈ X → ∀ u, ψ (a i ⬝ᵥ u.1) * B l u = α l i * B l u) ∧
      (∀ l j, (∀ i ∈ X, a i ⬝ᵥ b j = 0) → ∀ u, B l (shift (b j) u) = β l j * B l u) := by
  let C (u t : Space D p m) := u.2 = t.2 ∧ ∀ i ∈ X, a i ⬝ᵥ u.1 = a i ⬝ᵥ t.1
  let w (t : Space D p m) (r : D → ZMod p) (u : Space D p m) :=
    if C u t then ψ (r ⬝ᵥ (u.1 - t.1)) else 0
  let S := {z : Space D p m → K | ∃ t r, z = w t r}
  have full : Submodule.span K S = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun K (Space D p m)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    let n := (Fintype.card (D → ZMod p) : K)
    have nz : n ≠ 0 := by simpa [n,Fintype.card_fun,ZMod.card] using pow_ne_zero (Fintype.card D) hn
    have he : (Pi.basisFun K (Space D p m)) t = n⁻¹ • ∑ r, w t r := by
      funext u
      simp only [Pi.basisFun_apply,Pi.single_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
      by_cases hu : u = t
      · subst u; simpa [w,C,n] using (inv_mul_cancel₀ nz).symm
      by_cases hc : C u t
      · have ne : u.1 - t.1 ≠ 0 := sub_ne_zero.mpr fun e => hu (Prod.ext e hc.1)
        simp only [w,ite_eq_left hc,ortho ψ hp,ite_eq_right ne,ite_eq_right hu,mul_zero]
      · simp [w,hc,hu]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ =>
      Submodule.subset_span (show w t r ∈ S from ⟨t,r,rfl⟩))
  have sel := Submodule.exists_fun_fin_finrank_span_eq K S
  rw [full,finrank_top,finrank_pi] at sel
  obtain ⟨v,hv,sp,li⟩ := sel
  let B := Basis.mk li (show ⊤ ≤ Submodule.span K (Set.range v) from sp.ge)
  choose t r ht using hv
  refine ⟨B,fun l i => ψ (a i ⬝ᵥ (t l).1),fun l j => ψ (r l ⬝ᵥ b j),?_,?_⟩
  · intro l i hi u
    simp only [B,Basis.mk_apply,ht,w]
    split_ifs with h
    · rw [h.2 i hi]
    · simp
  · intro l j hj u
    have eq : C (shift (b j) u) (t l) ↔ C u (t l) := by
      unfold C shift
      simp only [dotProduct_add]
      exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => by rw [hj i hi,add_zero]
    simp only [B,Basis.mk_apply,ht,w,eq]
    split_ifs
    · simp only [shift,show u.1 + b j - (t l).1 = b j + (u.1 - (t l).1) by abel,
        dotProduct_add,AddChar.map_add_eq_mul]
    · simp

end PureWords.Gap
end
