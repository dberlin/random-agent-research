module

public import MultiAnchorExact

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Finset

theorem no_fixed_exponent (F : Type*) [Field F] (b : ℕ) (C : ℝ) (hc : 0 ≤ C) :
    ∃ (n : Fin (b+1) → ℕ) (W : Type) (_ : Fintype W) (_ : DecidableEq W) (T : Tensor n W F),
      Full T ∧ 0 < disjointRank T ∧
      C * disjointRank T * (1 + bits (disjointRank T))^b < borderRank T ∧
      borderRank T = essentialRank T := by
  let k := b+1
  obtain ⟨a,ha⟩ := exists_nat_gt (C * 2^b * (2*k:ℝ)^k)
  have pos : (0:ℝ) < a := lt_of_le_of_lt (by positivity) ha
  have one : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a from Nat.one_le_iff_ne_zero.mpr
    (by exact_mod_cast pos.ne'))
  have hk : 0 < k := Nat.succ_pos _
  obtain ⟨n,h⟩ := digit_block F hk a
  obtain ⟨W,f,d,T,_,_,full,e,l,u⟩ := h.exact
  refine ⟨n,W,f,d,T,full,e.symm ▸ (by positivity : 0 < 2^a),?_,l.trans u.symm⟩
  rw [e,l,log_pow_two,Nat.cast_pow,Nat.cast_ofNat]
  apply lt_of_lt_of_le _ (digit_lower hk a)
  rw [mul_comm C,mul_assoc]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 1+(a:ℝ) ≤ 2*a) b) hc)
  rw [leading,div_pow,lt_div_iff₀ (by positivity),mul_pow]
  rw [show (a:ℝ)^k = (a:ℝ)^b * a by rw [show k = b+1 by rfl,pow_succ]]
  linarith only [mul_lt_mul_of_pos_left ha (pow_pos pos b)]

end Anchor.Multi
end
