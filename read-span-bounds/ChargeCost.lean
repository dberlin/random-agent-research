import SpanModel
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section
namespace Discovery
open GrowingBudget Finset Real Filter
variable {m n N T : ℕ} {K α δ : ℝ}

/-- Log size plus the loss from marking a subset of the cube, in bits. -/
def chargeCost (N : ℕ) (G : Finset (Input m)) :=
  logb 2 N + logb 2 ((2:ℝ)^m / G.card)

theorem charge_room (hK : 1 ≤ K) (ha : 0 < α) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ δ*m ∧ tower (1+K/α) < α*m ∧
      ∀ T : ℕ, (T:ℝ) ≤ K*m → (T:ℝ)+1 ≤ (2:ℝ)^((δ/2)*m) := by
  have hk : 0 < K := by linarith
  have lim (c : ℝ) (hc : 0 < c) : Tendsto (fun m : ℕ => c*(m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have hl := (lim (K+1) (by positivity)).eventually (Real.isLittleO_log_id_atTop.bound
    (show 0 < δ * log 2 / (2*(K+1)) by positivity))
  filter_upwards [eventually_ge_atTop 1,hl,(lim δ hd).eventually (eventually_ge_atTop 1),
    (lim α ha).eventually (eventually_gt_atTop (tower (1+K/α)))] with m hm hlo h1 h2
  refine ⟨h1,h2,?_⟩
  intro T ht
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  apply le_trans (show (T:ℝ)+1 ≤ (K+1)*m by linarith)
  change ‖log ((K+1)*m)‖ ≤ _ * ‖(K+1)*(m:ℝ)‖ at hlo
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (K+1)*(m:ℝ))] at hlo
  rw [← log_le_log_iff (by positivity) (by positivity),log_rpow (by norm_num : (0:ℝ) < 2)]
  apply (le_abs_self _).trans (hlo.trans _)
  exact le_of_eq (by field_simp)

/-- The full permitted charged time fits into equally sized segments in
coordinates numbered by the prescribed injection. -/
theorem charge_width (hK : 1 ≤ K) (ha : 0 < α) (hn : α*m ≤ n) (ht : (T:ℝ) ≤ K*m) :
    T ≤ segments (1+K/α) * width (1+K/α) n := by
  have hk : 0 < K := by linarith
  have hr : 0 < (segments (1+K/α):ℝ) := by unfold segments; positivity
  have hw := (div_le_iff₀ hr).mp (Nat.le_ceil ((1+K/α)*n / segments (1+K/α)))
  have h : (T:ℝ) ≤ (segments (1+K/α):ℝ) * width (1+K/α) n := by
    rw [mul_comm]
    apply ht.trans
    apply le_trans _ hw
    calc
      K*m = (K/α)*(α*m) := by field_simp
      _ ≤ (K/α)*n := mul_le_mul_of_nonneg_left hn (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact_mod_cast h

/-- A layer index costs at most half the available exponent. If the layered
program has more nodes, the unlayered size already pays the lower bound. -/
theorem charge_cost_lower (G : Finset (Input m)) (hg : G.Nonempty) (hp : 0 < N)
    (hd : 0 < δ) (ht : (T:ℝ)+1 ≤ (2:ℝ)^((δ/2)*m))
    (hsmall : ((N*(T+1):ℕ):ℝ) ≤ (2:ℝ)^(δ*m) → (G.card:ℝ) ≤ (2:ℝ)^((1-δ)*m)) :
    δ/2*m ≤ chargeCost N G := by
  have hg' : 0 < (G.card:ℝ) := by exact_mod_cast card_pos.mpr hg
  have h2 : 0 < log 2 := by positivity
  have hnc := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hp)
  have hc : (G.card:ℝ) ≤ (2:ℝ)^m := by
    exact_mod_cast (show G.card ≤ 2^m by simpa [Input] using card_le_univ G)
  have hmass := log_nonneg ((one_le_div hg').mpr hc)
  unfold chargeCost logb
  rw [← add_div,le_div_iff₀ h2]
  by_cases small : (N:ℝ) ≤ (2:ℝ)^(δ/2*m)
  · have hbound : ((N*(T+1):ℕ):ℝ) ≤ (2:ℝ)^(δ*m) := by
      push_cast
      apply (mul_le_mul small ht (by positivity) (by positivity)).trans
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),show δ/2*m+δ/2*m = δ*m by ring]
    have h := log_le_log hg' (hsmall hbound)
    rw [log_rpow (by norm_num : (0:ℝ) < 2)] at h
    rw [log_div (by positivity) hg'.ne',log_pow]
    linarith only [h,hnc,show 0 ≤ δ*m*log 2 by positivity]
  · have hn := log_le_log (by positivity) (le_of_not_ge small)
    rw [log_rpow (by norm_num : (0:ℝ) < 2)] at hn
    linarith

/-- The selection and certificate charges are never needed for a lower
bound that holds already for a single accepting path per marked input. -/
theorem charge_advice {b : ℕ} {η C : ℝ} (G : Finset (Input m)) (hη : 0 < η) (hη' : η ≤ 1)
    (hc : 0 ≤ C) (hd : 0 < δ) (h : δ*m ≤ chargeCost N G) :
    δ*m ≤ (1+C)*(logb 2 N + b + logb 2 (1/η) + logb 2 ((2:ℝ)^m/G.card)) := by
  have hl : 0 ≤ logb 2 (1/η) := div_nonneg (log_nonneg ((one_le_div hη).mpr hη')) (by positivity)
  unfold chargeCost at h
  have ht : δ*m ≤ logb 2 N + b + logb 2 (1/η) + logb 2 ((2:ℝ)^m/G.card) := by
    linarith [Nat.cast_nonneg (α := ℝ) b]
  exact ht.trans (le_mul_of_one_le_left ((by positivity : 0 ≤ δ*m).trans ht) (by linarith))

#print axioms charge_room
#print axioms charge_width
#print axioms charge_cost_lower
#print axioms charge_advice
end Discovery
