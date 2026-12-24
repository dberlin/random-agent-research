module

public import SettingPacket

@[expose] public section
namespace GeodesicConsensus.Reference.Switch
open Finset Real
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] {p : ℝ}

/-- Normalize each term by its own positive bound. Jensen is pointwise in
one start, so even perfectly correlated turns are allowed. -/
theorem layer_sum (T : Finset J) (r : ℕ) (g : J → Word I → ℝ) (b : J → ℝ)
    (hp : 1 ≤ p) (pos : ∀ j ∈ T, 0 < b j) (nn : ∀ j ∈ T, ∀ x, 0 ≤ g j x)
    (bound : ∀ j ∈ T, (layerMean r (fun x => g j x ^ p)) ^ (1/p) ≤ b j) :
    (layerMean r (fun x => (∑ j ∈ T, g j x) ^ p)) ^ (1/p) ≤ ∑ j ∈ T, b j := by
  have pp : 0 < p := by linarith
  rcases T.eq_empty_or_nonempty with h|h
  · simp [h,layerMean,zero_rpow pp.ne',zero_rpow (inv_ne_zero pp.ne')]
  let B := ∑ j ∈ T, b j
  have bp : 0 < B := sum_pos pos h
  let w := fun j => b j / B
  have wn (j : J) (hj : j ∈ T) : 0 ≤ w j := div_nonneg (pos j hj).le bp.le
  have unit : ∑ j ∈ T, w j = 1 := by unfold w; rw [← sum_div]; exact div_self bp.ne'
  let v := fun j x => (B / b j) * g j x
  have point (x : Word I) : (∑ j ∈ T, g j x) ^ p ≤ ∑ j ∈ T, w j * v j x ^ p := by
    have eq : (∑ j ∈ T, g j x) = ∑ j ∈ T, w j * v j x := by
      refine sum_congr rfl fun j hj => ?_
      unfold w v
      rw [← mul_assoc,div_mul_div_cancel₀ bp.ne',div_self (pos j hj).ne',one_mul]
    have hv : ∀ j ∈ T, v j x ∈ Set.Ici (0 : ℝ) := fun j hj =>
      mul_nonneg (div_nonneg bp.le (pos j hj).le) (nn j hj x)
    rw [eq]
    simpa only [smul_eq_mul] using (convexOn_rpow hp).map_sum_le wn unit hv
  have component (j : J) (hj : j ∈ T) : layerMean r (fun x => v j x ^ p) ≤ B ^ p := by
    have bj := pos j hj
    have mean : 0 ≤ layerMean r (fun x => g j x ^ p) :=
      div_nonneg (sum_nonneg fun x _ => rpow_nonneg (nn j hj x) p) (Nat.cast_nonneg _)
    have hpow := rpow_le_rpow (rpow_nonneg mean _) (bound j hj) pp.le
    rw [← rpow_mul mean,one_div_mul_cancel pp.ne',rpow_one] at hpow
    have scale : 0 ≤ B / b j := div_nonneg bp.le bj.le
    have eq : layerMean r (fun x => v j x ^ p) = (B / b j) ^ p * layerMean r (fun x => g j x ^ p) := by
      unfold layerMean v
      rw [← mul_div_assoc,mul_sum]
      congr 1
      exact sum_congr rfl fun x _ => mul_rpow scale (nn j hj x)
    rw [eq]
    refine (mul_le_mul_of_nonneg_left hpow (rpow_nonneg scale p)).trans_eq ?_
    rw [← mul_rpow scale bj.le,div_mul_cancel₀ _ bj.ne']
  have total : layerMean r (fun x => (∑ j ∈ T, g j x) ^ p) ≤ B ^ p := by
    calc
      _ ≤ layerMean r (fun x => ∑ j ∈ T, w j * v j x ^ p) :=
        div_le_div_of_nonneg_right (sum_le_sum fun x _ => point x) (Nat.cast_nonneg _)
      _ = ∑ j ∈ T, w j * layerMean r (fun x => v j x ^ p) := by
        unfold layerMean
        rw [sum_comm,sum_div]
        exact sum_congr rfl fun j _ => by rw [← mul_sum,mul_div_assoc]
      _ ≤ ∑ j ∈ T, w j * B ^ p := sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (component j hj) (wn j hj)
      _ = _ := by rw [← sum_mul,unit,one_mul]
  have nonneg : 0 ≤ layerMean r (fun x => (∑ j ∈ T, g j x) ^ p) :=
    div_nonneg (sum_nonneg fun x _ => rpow_nonneg (sum_nonneg fun j hj => nn j hj x) p) (Nat.cast_nonneg _)
  have out := rpow_le_rpow nonneg total (show 0 ≤ 1/p by positivity)
  rwa [← rpow_mul bp.le,mul_one_div_cancel pp.ne',rpow_one] at out

variable [DecidableEq I] {S : Word I}

/-- Different packets may have different alphabets, laws and thresholds. -/
theorem setting_sum {A : J → Type} [∀ j, Fintype (A j)] (T : Finset J)
    (t : J → Switch S) (D : ∀ j, Menu I (A j)) (hp : 1 ≤ p) :
    (layerMean (ones S) (fun s => (∑ j ∈ T, conditional S ((t j).settingPrice (D j)) s) ^ p)) ^
      (1/p) ≤ ∑ j ∈ T, (2*√(D j).H + 2*√p) / (t j).scale := by
  refine layer_sum T (ones S) (fun j => conditional S ((t j).settingPrice (D j)))
    (fun j => (2*√(D j).H + 2*√p) / (t j).scale) hp ?_ ?_ ?_
  · intro j _
    have pp : 0 < p := by linarith
    exact div_pos (by positivity) (t j).scale_pos
  · intro j _ s
    refine sum_nonneg fun σ _ => mul_nonneg ?_ ((t j).price_nonneg (D j) σ)
    unfold given; split <;> positivity
  · intro j _
    have b := (t j).setting_moment (D j) hp
    simp_rw [fun s => ((t j).setting_coupling (D j) s).2.2.2.2] at b
    exact b

end
end GeodesicConsensus.Reference.Switch
