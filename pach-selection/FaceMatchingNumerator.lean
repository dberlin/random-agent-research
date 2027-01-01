module

public import FaceMatchingRadius

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Matching

variable {l H o P h d p q r u : ℝ}

def K (p q r u : ℝ) := (p+r/2)*(p-r/2)+(q+u/2)*(q-u/2)

def L (h d p q r u : ℝ) := numerator (-h+d/2) (-h-d/2) (p+r/2) (p-r/2) (q+u/2) (q-u/2)

def M (h d p q r u : ℝ) := numerator (-h-d/2) (-h+d/2) (p+r/2) (p-r/2) (q-u/2) (q+u/2)

lemma L_eq (h d p q r u : ℝ) : L h d p q r u =
    (1-(-h+d/2)^2)*(-h-d/2)+2*p*q+r*u/2+(-h+d/2)*K p q r u := by
  unfold L numerator K; ring

lemma M_eq (h d p q r u : ℝ) : M h d p q r u =
    (1-(-h-d/2)^2)*(-h+d/2)+2*p*q-r*u/2+(-h-d/2)*K p q r u := by
  unfold M numerator K; ring

lemma Slice.width_pos (w : Slice l H o P h d p q r u) : 0 ≤ 1-(H+P)^2 := by
  have hn := (add_nonneg w.h₀ w.d₀).trans (w.radius.2.2.1.trans w.radius.2.2.2)
  nlinarith only [hn,add_le_add w.hcap w.dcap]

lemma Slice.x_pos (w : Slice l H o P h d p q r u) : 0 ≤ 1-xcap l H o P^2 := by
  have he : xcap l H o P ≤ 0.375 := max_le (by linarith only [w.hcap,w.d₀]) (by linarith only [w.dcap,w.h₀])
  nlinarith only [he,(abs_nonneg _).trans w.radius.2.1]

lemma Slice.M_low (w : Slice l H o P h d p q r u) : leftBound l H o P ≤ M h d p q r u := by
  have hw := w.width_pos.trans (sub_le_sub_left w.radii_sq.2.2.2 1)
  have he : min ((o-H)*(1-(l+o)^2)) ((o-H)*(1-(H+P)^2)) ≤ (1-(-h-d/2)^2)*(-h+d/2) := by
    rw [mul_comm (1-(-h-d/2)^2)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show o-H ≤ -h+d/2 by linarith only [w.od,w.hH]) hw)
    rcases le_total (o-H) 0 with h₁|h₁
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonpos_left (sub_le_sub_left w.radii_sq.2.2.1 1) h₁)
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (sub_le_sub_left w.radii_sq.2.2.2 1) h₁)
  have hx : (h+d/2)*K p q r u ≤ (H+P)*(2*0.2464^2) := by
    exact (mul_le_mul_of_nonneg_left w.K_bound.2 ((add_nonneg w.h₀ w.d₀).trans w.radius.2.2.1)).trans
      (mul_le_mul_of_nonneg_right w.radius.2.2.2 (by norm_num))
  rw [M_eq,leftBound,prodMin]
  linarith only [he,w.pq,(le_abs_self _).trans w.gap_product.1,hx]

lemma Slice.pq_top (w : Slice l H o P h d p q r u) : p*q ≤ 0.2464^2 := by
  apply (le_abs_self _).trans
  rw [abs_mul,sq]; exact mul_le_mul w.p_abs w.q_abs (abs_nonneg _) (by norm_num)

lemma Slice.M_abs (w : Slice l H o P h d p q r u) : |M h d p q r u| ≤ gBound l H o P := by
  rw [abs_le,gBound]
  refine ⟨neg_le.mp ((neg_le_neg w.M_low).trans (le_max_left _ _)),le_max_of_le_right ?_⟩
  have hw := w.width_pos.trans (sub_le_sub_left w.radii_sq.2.2.2 1)
  have he : (1-(-h-d/2)^2)*(-h+d/2) ≤ max 0 (P-l) := by
    have hx : -h+d/2 ≤ max 0 (P-l) := le_max_of_le_right (by linarith only [w.lh,w.dP])
    exact (mul_le_mul_of_nonneg_left hx hw).trans (mul_le_of_le_one_left (le_max_left _ _)
      (by linarith only [sq_nonneg (-h-d/2)]))
  have hx : (h+d/2)*(-K p q r u) ≤ (H+P)*(0.3728-l)^2 := by
    exact (mul_le_mul_of_nonneg_left (neg_le.mpr w.K_bound.1) ((add_nonneg w.h₀ w.d₀).trans w.radius.2.2.1)).trans
      (mul_le_mul_of_nonneg_right w.radius.2.2.2 (sq_nonneg _))
  rw [M_eq]
  linarith only [he,w.pq_top,(neg_le_abs _).trans w.gap_product.1,hx]

lemma Slice.L_abs (w : Slice l H o P h d p q r u) : |L h d p q r u| ≤ eBound l H o P := by
  have hn := (add_nonneg w.h₀ w.d₀).trans w.radius.2.2.1
  have hk : |K p q r u| ≤ kcap l := abs_le.mpr ⟨(neg_le_neg (le_max_right _ _)).trans w.K_bound.1,
    w.K_bound.2.trans (le_max_left _ _)⟩
  have hx : |(-h+d/2)*K p q r u| ≤ xcap l H o P*kcap l := by
    rw [abs_mul]; exact mul_le_mul w.radius.2.1 hk (abs_nonneg _) ((abs_nonneg _).trans w.radius.2.1)
  have h₁ := mul_le_mul (w.radius.2.2.1) (sub_le_sub_left w.radii_sq.2.1 1) w.x_pos hn
  have h₂ : (h+d/2)*(1-(-h+d/2)^2) ≤ H+P :=
    (mul_le_of_le_one_right hn (by linarith only [sq_nonneg (-h+d/2)])).trans w.radius.2.2.2
  rw [L_eq,abs_le,eBound,prodMin]
  constructor
  · apply neg_le.mpr
    exact le_max_of_le_left (by linarith only [h₂,w.pq,(neg_le_abs _).trans w.gap_product.1,(abs_le.mp hx).1])
  exact le_max_of_le_right (by linarith only [h₁,w.pq_top,(le_abs_self _).trans w.gap_product.1,(abs_le.mp hx).2])

end PachSelection.Orthant.Matching
