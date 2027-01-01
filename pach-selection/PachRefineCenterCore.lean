module

public import PachRefineStableData

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset WithLp Metric MeasureTheory Module Real
open scoped Pointwise
variable {d : ℕ} {Ω : Type} (X : Ω → Fin d → ℝ) (r : ℝ)

def halo (S : Finset Ω) := capHull X S + closedBall 0 r

def size (S : Finset Ω) := volume.real (halo X r S)

lemma compact_halo (S : Finset Ω) : IsCompact (halo X r S) :=
  (capHull_compact X S).add (isCompact_closedBall _ _)

variable {r}
lemma radius_pos (hr : 2 ≤ r*d) : 0 < r :=
  pos_of_mul_pos_left ((by norm_num : (0:ℝ) < 2).trans_le hr) (Nat.cast_nonneg _)

lemma size_lower (hr : 0 < r) (S : Finset Ω) : ballKappa d * r^d ≤ size X r S := by
  have sub : closedBall 0 r ⊆ halo X r S := fun y h => ⟨0,capHull_zero X S,y,h,zero_add _⟩
  have h := measureReal_mono (μ := volume) sub (compact_halo X r S).measure_lt_top.ne
  rwa [volume_real_closedBall_eq_kappa _ hr.le,finrank_euclideanSpace_fin] at h

lemma size_pos (hd : 0 < d) (hr : 0 < r) (S : Finset Ω) : 0 < size X r S :=
  (mul_pos (ballKappa_pos hd) (pow_pos hr d)).trans_le (size_lower X hr S)

lemma size_upper (hu : ∀ j, ‖toLp 2 (X j)‖ = 1) (hr : r ≤ 1) (S : Finset Ω) :
    size X r S ≤ ballKappa d * 2^d := by
  have sub : halo X r S ⊆ closedBall 0 2 := by
    rintro _ ⟨y,hy,z,hz,rfl⟩
    rw [mem_closedBall,dist_zero_right] at hz ⊢
    refine (norm_add_le _ _).trans ?_
    have h := capHull_unit (y := X) (fun i => (hu i).le) hy
    linarith only [h,hz,hr]
  have h := measureReal_mono (μ := volume) sub measure_closedBall_lt_top.ne
  rwa [volume_real_closedBall_eq_kappa _ zero_le_two,finrank_euclideanSpace_fin] at h

lemma size_ratio (hd : 0 < d) (hu : ∀ j, ‖toLp 2 (X j)‖ = 1) (hr : 2 ≤ r*d) (hr' : r ≤ 1)
    (S T : Finset Ω) : log (size X r S) - log (size X r T) ≤ (d:ℝ)*log d := by
  have rp := radius_pos hr
  have ds : 0 < (d:ℝ) := by exact_mod_cast hd
  have h := size_pos X hd rp
  rw [← log_div (h S).ne' (h T).ne',← log_pow]
  refine log_le_log (div_pos (h S) (h T)) ((div_le_iff₀ (h T)).mpr ?_)
  calc
    _ ≤ ballKappa d * 2^d := size_upper X hu hr' S
    _ ≤ ballKappa d * (r*d)^d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two hr d) (ballKappa_pos hd).le
    _ = (d:ℝ)^d * (ballKappa d * r^d) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (size_lower X rp T) (pow_pos ds _).le

lemma log_budget {x : ℝ} (hx : 16 ≤ x) : 2*(x*log x)+1 ≤ x^2 := by
  have p : 0 < x := by linarith only [hx]
  have h := log_le_sub_one_of_pos (show 0 < x/8 by positivity)
  rw [Real.log_div p.ne' (by norm_num),show (8:ℝ) = 2^3 by norm_num,log_pow] at h
  have u : log x ≤ x/4 := by
    norm_num at h
    linarith only [h,hx,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith only [mul_le_mul_of_nonneg_left u p.le,hx,sq_nonneg (x-1)]

lemma factor_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : 2*(log a-log b) ≤ 1) : a ≤ 2*b := by
  have u := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at u
  rw [← Real.log_le_log_iff ha (by positivity),Real.log_mul (by norm_num) hb.ne']
  linarith only [h,u]

variable [Fintype Ω] (p : Ω → ℝ)

theorem stable_core (hd : 16 ≤ d) (hu : ∀ j, ‖toLp 2 (X j)‖ = 1) (hs : ∑ j, p j = 1)
    (hr : 2 ≤ r*d) (hr' : r ≤ 1) :
    ∃ S : Finset Ω, 1-1/(d:ℝ)^10 + 1/(d:ℝ)^12 ≤ ∑ j ∈ S, p j ∧
      ∀ T : Finset Ω, (∑ j ∈ S, p j) - 1/(d:ℝ)^12 ≤ ∑ j ∈ T, p j → size X r S ≤ 2*size X r T := by
  classical
  let score (S : Finset Ω) := (d:ℝ)^12*(∑ j ∈ S, p j) - 2*log (size X r S)
  obtain ⟨S,_,best⟩ := exists_max_image univ score univ_nonempty
  have high (T) := best T (mem_univ T)
  unfold score at high
  have pos : 0 < d := by omega
  have k : 0 < (d:ℝ) := by exact_mod_cast pos
  have inv : (d:ℝ)^12*(1/(d:ℝ)^12) = 1 := by field_simp
  refine ⟨S,?_,?_⟩
  · have ini := high univ
    rw [hs] at ini
    have err := size_ratio X pos hu hr hr' univ S
    have cap := log_budget (x := d) (by exact_mod_cast hd)
    have div : (d:ℝ)^12*(1/(d:ℝ)^10) = (d:ℝ)^2 := by field_simp
    apply le_of_mul_le_mul_left _ (pow_pos k 12)
    linarith only [ini,err,cap,div,inv]
  intro T h
  have v := size_pos X pos (radius_pos hr)
  refine factor_two (v S) (v T) ?_
  linarith only [high T,inv,mul_le_mul_of_nonneg_left h (pow_pos k 12).le]

end PachSelection.Refine
