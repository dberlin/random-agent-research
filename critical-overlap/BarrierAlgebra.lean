module
public import StripScale

@[expose] public section
namespace CriticalOverlap.Walk
noncomputable section
open Filter Real Finset
open scoped Topology Classical

lemma test_error {l K h L F U S r : ℝ} (hl : 1 ≤ l) (hk : 0 ≤ K)
    (hh : 0 ≤ h) (hhl : h ≤ l) (hL : 0 ≤ L) (hlf : L ≤ F) (hfu : F ≤ U)
    (hlo : h/(l^2+K)*L-r ≤ S) (hhi : S ≤ (h+K)/l^2*U+r) :
    |S - (h * F) / l^2| ≤ (1/l)*(U-L) + K/l^2*U + r := by
  have hl0 := zero_lt_one.trans_le hl
  have hh' : h ≤ l^2 := hhl.trans (by nlinarith)
  have he : h/l^2 ≤ 1/l := by field_simp; exact hhl
  apply abs_sub_le_iff.mpr
  constructor
  · have hb := mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hlf (a := U)) (by positivity : 0 ≤ h/l^2)
    have hc := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (hlf.trans hfu))
    rw [add_div, add_mul] at hhi
    rw [show h * F / l^2 = h/l^2*F by ring]
    linarith only [hhi,hb,hc]
  · have hbound : h/l^2*(F-L) ≤ (1/l)*(U-L) :=
      mul_le_mul he (sub_le_sub hfu le_rfl) (sub_nonneg.mpr hlf) (by positivity)
    have hd : h/l^2-h/(l^2+K) ≤ K/l^2 := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hh' hk,sq_nonneg K]
    have hx := mul_le_mul_of_nonneg_right hd hL
    have hy := mul_le_mul_of_nonneg_left (hlf.trans hfu) (by positivity : 0 ≤ K/l^2)
    rw [show h * F / l^2 = h/l^2*F by ring]
    linarith only [hlo,hx,hy,hbound]

variable {α : Type} [Fintype α] (p : Walk α)

lemma average_test_error (b : ℕ) (L F U H S : (Fin b → α) → ℝ) (l K r : ℝ)
    (h : ∀ y, |S y - (H y * F y) / l^2| ≤ (1/l)*(U y-L y) + K/l^2*U y + r) :
    |p.avg b S - p.avg b (fun y => H y * F y) / l^2| ≤
      (1/l)*(p.avg b U-p.avg b L) + K/l^2*p.avg b U + r := by
  have sub (f g : (Fin b → α) → ℝ) : p.avg b (fun y => f y - g y) = p.avg b f - p.avg b g := by
    simp only [avg,mul_sub,sum_sub_distrib]
  have div : p.avg b (fun y => H y * F y / l^2) = p.avg b (fun y => H y * F y) / l^2 := by
    simp only [avg,Finset.sum_div,mul_div_assoc]
  rw [← div, ← sub]
  apply le_trans (b := p.avg b (fun y => |S y - (H y * F y) / l^2|))
  · rw [avg,avg]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by
      rw [abs_mul,abs_of_nonneg (prod_nonneg fun _ _ => p.nonneg _)])
  · apply (p.avg_mono h).trans_eq
    rw [avg_add,avg_add,avg_mul,avg_mul,avg_const,sub]

lemma scaled_test_error {l K M W V e n : ℝ} (hl : 1 ≤ l) (hk : 0 ≤ K) (hn : 0 ≤ n)
    (hw : (W - V) * √n ≤ M*l) (hu : W * √n ≤ M*l^2)
    (he : |e| ≤ (1/l)*(W-V) + K/l^2*W + 2/(n+1)) :
    |√n/l * e| ≤ (M + K*M + 2) / l := by
  have hl0 := zero_lt_one.trans_le hl
  have hr : 2/(n+1)*√n ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left ((sqrt_le_left (by positivity)).mpr (by nlinarith)) (by norm_num)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ √n/l), div_mul_eq_mul_div, mul_comm (√n)]
  apply div_le_div_of_nonneg_right _ hl0.le
  apply (mul_le_mul_of_nonneg_right he (sqrt_nonneg _)).trans
  rw [add_mul, add_mul, mul_assoc, mul_assoc (K/l^2)]
  have h1 := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 1/l)
  have h2 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ K/l^2)
  rw [show 1/l*(M*l) = M by field_simp] at h1
  rw [show K/l^2*(M*l^2) = K*M by field_simp] at h2
  exact add_le_add (add_le_add h1 h2) hr

end
end CriticalOverlap.Walk
