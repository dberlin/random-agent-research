module

public import Growing

@[expose] public section
namespace GeodesicConsensus.Growing
open Finset Real
open scoped Classical
noncomputable section

def tailConstant := (exp (-1) / 1062)^6

lemma tail_pos : 0 < tailConstant := by unfold tailConstant; positivity

private lemma admissible {ε R H : ℝ} (he : 0 < ε) (hr : 0 ≤ R) (hh : 1 ≤ H)
    (small : H ≤ tailConstant ^ ((1:ℝ)/5) * ε ^ ((6:ℝ)/5) * R ^ ((1:ℝ)/5)) :
    H ≤ tailConstant * ε^6 * R / H^4 := by
  have h : 0 < H := by linarith
  have b := pow_le_pow_left₀ h.le small 5
  rw [mul_pow,mul_pow,← rpow_mul_natCast tail_pos.le,← rpow_mul_natCast he.le,
    ← rpow_mul_natCast hr] at b
  norm_num at b
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [b]

private lemma tail_price {ε R H p : ℝ} (he : 0 < ε) (hr : 1 ≤ R) (hh : 1 ≤ H)
    (hp : H ≤ p) (scale : p = tailConstant * ε^6 * R / H^4) :
    531 * rate (R+1) H p ≤ exp (-1) * (ε*R) := by
  have r : 0 < R := by linarith
  have h : 0 < H := by linarith
  have q : 0 < p := by linarith
  have eq : H^4*p = tailConstant * ε^6 * R := by rw [scale,mul_div_cancel₀ _ (by positivity)]
  have sixth_bound : rate (R+1) H p ^ 6 ≤ (2*R)^5 * H^4 * (2*p) := by
    rw [sixth (by positivity) h.le q.le]
    gcongr <;> linarith
  by_contra! bad
  have lt := pow_lt_pow_left₀ bad (by positivity) (by decide : (6:ℕ) ≠ 0)
  rw [mul_pow 531] at lt
  apply lt.not_ge
  refine (mul_le_mul_of_nonneg_left sixth_bound (by norm_num : (0:ℝ) ≤ 531^6)).trans_eq ?_
  calc
    _ = 1062^6 * R^5 * (H^4*p) := by ring
    _ = _ := by rw [eq]; unfold tailConstant; ring

private lemma markov {X : Type} (S B : Finset X) (ne : S.Nonempty) (sub : B ⊆ S)
    (g : X → ℝ) (nn : ∀ x, 0 ≤ g x) {p a : ℝ} (pp : 0 < p) (ap : 0 < a)
    (bad : ∀ x ∈ B, a ≤ g x)
    (avg : ((∑ x ∈ S, g x ^ p) / (S.card:ℝ)) ^ (1/p) ≤ exp (-1)*a) :
    (B.card:ℝ) / S.card ≤ exp (-p) := by
  have sp : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  have n : 0 ≤ (∑ x ∈ S, g x ^ p) / (S.card:ℝ) :=
    div_nonneg (sum_nonneg fun x _ => rpow_nonneg (nn x) _) sp.le
  have h := rpow_le_rpow (rpow_nonneg n _) avg pp.le
  rw [← rpow_mul n,one_div_mul_cancel pp.ne',rpow_one,mul_rpow (exp_pos _).le ap.le,
    ← exp_mul,neg_one_mul] at h
  apply (mul_le_mul_iff_left₀ (rpow_pos_of_pos ap p)).mp
  rw [div_mul_eq_mul_div]
  refine le_trans (div_le_div_of_nonneg_right ?_ sp.le) h
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum fun x hx => rpow_le_rpow ap.le (bad x hx) pp.le).trans
    (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => rpow_nonneg (nn x) _))

/-- Theorem 4, exceptional sets. The threshold is inclusive, and the
probability is the fraction of the entire physical r-layer. -/
theorem exceptional {K : Type} [Fintype K] [DecidableEq K] {T H r : ℕ} {ε : ℝ}
    (F : Word K → Bool) (hf : Consensus F T) (dim : Fintype.card K = 2*T+H)
    (pos : 1 ≤ H) (half : 2*r ≤ Fintype.card K) (he : 0 < ε)
    (small : (H:ℝ) ≤ tailConstant ^ ((1:ℝ)/5) * ε ^ ((6:ℝ)/5) * (r:ℝ) ^ ((1:ℝ)/5)) :
    (((layer K r).filter fun x => (W F x : ℝ) ≤ (2-ε)*r).card:ℝ) / (layer K r).card ≤
      exp (-(tailConstant * ε^6 * r / (H:ℝ)^4)) := by
  let p := tailConstant * ε^6 * r / (H:ℝ)^4
  have hh : (1:ℝ) ≤ H := by exact_mod_cast pos
  have ph : (H:ℝ) ≤ p := admissible he (Nat.cast_nonneg _) hh small
  have hp := hh.trans ph
  have rp : 1 ≤ r := by
    by_contra! h
    have z : r = 0 := by omega
    norm_num [p,z] at hp
  have hr : (1:ℝ) ≤ r := by exact_mod_cast rp
  have pp : 0 < p := by linarith
  have cost := all_layers (w := r) F hf dim pos (by omega) hp
  dsimp only at cost
  rw [min_eq_left (show r ≤ Fintype.card K-r by omega)] at cost
  have price := tail_price he hr hh ph rfl
  refine markov _ _ (layer_nonempty (by omega)) (filter_subset _ _) (loss F r)
    (fun _ => by unfold loss; positivity) pp (mul_pos he (by linarith : (0:ℝ) < r)) ?_ (cost.trans price)
  intro x hx
  have hit := (mem_filter.mp hx).2
  have base : 2*(r:ℝ)+1 ≤ loss F r x + W F x := by
    unfold loss; exact_mod_cast (show 2*r+1 ≤ 2*r+1-W F x + W F x by omega)
  linarith only [base,hit]

end
end GeodesicConsensus.Growing
