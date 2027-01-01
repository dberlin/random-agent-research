module

public import FaceMatchingDet
public import FaceMatchingPositive

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Matching

lemma scalar_det_mono {m n k x y z : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hk : k^2 ≤ m*n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z^2 ≤ x*y) :
    m*n-k^2 ≤ (m+x)*(n+y)-(k-z)^2 := by
  have he : 2*|k*z| ≤ m*y+n*x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_abs]
    linarith only [sq_nonneg (m*y-n*x),mul_le_mul hk hz (sq_nonneg z) (mul_nonneg hm hn)]
  linarith only [he,hz,neg_le_abs (k*z)]

lemma minor_le (a b c : ℝ) (ha : 0 < 1-a^2) : minor a b c ≤ 1-a^2 := by
  unfold minor; linarith only [sq_nonneg (b+a*c),mul_nonneg ha.le (sq_nonneg c)]

lemma Box.delta_ceiling {s a A b B c C : ℝ} (p : Box s a A b B c C) :
    delta a A b B c C ≤ (1-a^2)*(1-A^2) := by
  let m := minor a b C
  let n := minor a c B
  let k := numerator a A b B c C
  let g := 1-a^2
  have hg : 0 < g := p.pair
  have hm : 0 < m := p.minor_pos
  have hn : 0 < n := by
    have he : Box s a A c C b B := ⟨p.lower,p.upper,by linarith only [p.sum],p.ea,p.eA,
      p.ec,p.eC,p.eb,p.eB,p.da,p.dc,p.db⟩
    exact he.minor_pos
  have hk : k^2 ≤ m*n := by
    unfold m n k
    rw [minor_product]; exact le_add_of_nonneg_left (mul_nonneg hg.le (delta_test _ _ _ _ _ _ _ p).le)
  have he : (g-m)*(g-n) - (k-g*A)^2 = g*(b*B-c*C)^2 := by
    unfold g m n k minor numerator; ring
  have hz := scalar_det_mono hm.le hn.le hk
    (sub_nonneg.mpr (minor_le a b C p.pair)) (sub_nonneg.mpr (minor_le a c B p.pair))
    (show (k-g*A)^2 ≤ (g-m)*(g-n) by rw [← sub_nonneg,he]; positivity)
  apply le_of_mul_le_mul_left _ hg
  change g*delta a A b B c C ≤ g*(g*(1-A^2))
  change m*n-k^2 ≤ (m+(g-m))*(n+(g-n))-(k-(k-g*A))^2 at hz
  have hm' : m*n = g*delta a A b B c C+k^2 := minor_product a A b B c C
  linarith only [hz,hm']

end PachSelection.Orthant.Matching
