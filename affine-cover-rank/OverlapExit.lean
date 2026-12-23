import ResidualMaximum
import Overlap

namespace AffineCoverRank.Flats
open Real
variable {n : ℕ} {ι : Type*} [Fintype ι]

theorem overlap_exit (H : Space n) (W : ι → Space n) (p : ι → ℝ)
    {K q M γ c : ℝ} (hq : 0 < q) (small : q ≤ K) (hm : 1 ≤ M)
    (hg : 0 < γ) (hc : 0 ≤ c) (packets : K ≤ 2 ^ dim H * q)
    (bound : γ ≤ M / q + c * logb 2 q)
    (sharp : c = 0 ∨ ∃ L : Space n, H < L ∧ meanIntersection H W p L = c * quotientDim H L) :
    (c * logb 2 K ≤ γ / 2 → logb 2 K ≤ logb 2 M + dim H + 1 + logb 2 (1 / γ)) ∧
    (2 ^ (dim H + 1) * M / γ < K → ∃ L : Space n, H < L ∧
      γ * quotientDim H L < 2 * logb 2 K * meanIntersection H W p L) := by
  have hp := hq.trans_le small
  have mp : 0 < M := by linarith
  have close (allow : c * logb 2 K ≤ γ / 2) : K ≤ 2 ^ (dim H + 1) * M / γ := by
    rw [pow_succ,mul_comm _ 2]
    exact overlap_packet_bound (by positivity) hq hg packets bound
      ((mul_le_mul_of_nonneg_left (logb_le_logb_of_le (by norm_num) hq small) hc).trans allow)
  constructor
  · intro allow
    refine (logb_le_logb_of_le (by norm_num) hp (close allow)).trans_eq ?_
    rw [logb_div (by positivity) hg.ne',logb_mul (by positivity) mp.ne',logb_pow,
      logb_self_eq_one (by norm_num),one_div,logb_inv]
    push_cast; ring
  · intro large
    have gain : γ / 2 < c * logb 2 K := lt_of_not_ge (fun h => large.not_ge (close h))
    rcases sharp with eq|⟨L,hL,e⟩
    · rw [eq,zero_mul] at gain; linarith
    have pos : 0 < quotientDim H L :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Submodule.finrank_lt_finrank_of_lt hL))
    refine ⟨L,hL,?_⟩
    rw [e]
    linarith only [mul_lt_mul_of_pos_right gain pos]

end AffineCoverRank.Flats
