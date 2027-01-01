module

public import FaceMatchingStep

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Matching
open Disphenoid Finset
variable {s a A b B c C : ℝ}

lemma minor_lower {a b c : ℝ} (ha : |a| ≤ 0.63) (hb : |b| ≤ 0.38) (hc : |c| ≤ 0.38) :
    0 < minor a b c := by
  have he : a*b*c ≤ 0.63*0.38*0.38 := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) (by norm_num)) hc (abs_nonneg _) (by norm_num)
  unfold minor
  linarith only [he,sq_le_sq.mpr (ha.trans (le_abs_self _)),sq_le_sq.mpr (hb.trans (le_abs_self _)),
    sq_le_sq.mpr (hc.trans (le_abs_self _))]

lemma Box.minor_pos (h : Box s a A b B c C) : 0 < minor a b C := by
  have ha := h.limits
  have hb := h.rotate.limits
  have hc := h.rotate.rotate.swap.limits
  have hab : -0.7456 ≤ a+b := by linarith only [h.upper,h.sum,h.eA,h.eB,h.ec,h.eC]
  have hac : -0.7456 ≤ a+C := by linarith only [h.upper,h.sum,h.eA,h.eb,h.eB,h.ec]
  have hbc : -0.7456 ≤ b+C := by linarith only [h.upper,h.sum,h.ea,h.eA,h.eB,h.ec]
  rcases lt_or_ge a (-0.38) with h₁|h₁
  · apply minor_lower <;> rw [abs_le] <;> constructor <;> linarith
  rcases lt_or_ge b (-0.38) with h₂|h₂
  · rw [show minor a b C = minor b a C by unfold minor; ring]
    apply minor_lower <;> rw [abs_le] <;> constructor <;> linarith
  rw [show minor a b C = minor C a b by unfold minor; ring]
  apply minor_lower <;> rw [abs_le] <;> constructor <;> linarith

def form (a A b B c C x y z w : ℝ) :=
  x^2+y^2+z^2+w^2-2*(a*x*y+A*z*w+b*x*z+B*y*w+c*x*w+C*y*z)

lemma form_split (a A b B c C x y z w : ℝ) :
    (1-a^2)*form a A b B c C x y z w =
      (1-a^2)*(x-a*y-b*z-c*w)^2 + ((1-a^2)*y-(C+a*b)*z-(B+a*c)*w)^2 +
      (minor a b C*z^2 - 2*numerator a A b B c C*z*w + minor a c B*w^2) := by
  unfold form minor numerator; ring

lemma two_strict {m n k x y : ℝ} (hm : 0 < m) (he : k^2 < m*n) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < m*x^2-2*k*x*y+n*y^2 := by
  apply pos_of_mul_pos_right _ hm.le
  rcases eq_or_ne y 0 with hy|hy
  · have hx := h.resolve_right (not_not.mpr hy)
    rw [hy]; simpa using mul_pos hm (mul_pos hm (sq_pos_of_ne_zero hx))
  linarith only [sq_nonneg (m*x-k*y),mul_pos (sub_pos.mpr he) (sq_pos_of_ne_zero hy)]

lemma form_pos (p : Box s a A b B c C) (hd : 0 < delta a A b B c C) {x y z w : ℝ}
    (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) : 0 < form a A b B c C x y z w := by
  apply pos_of_mul_pos_right _ p.pair.le
  rw [form_split]
  by_cases hs : z ≠ 0 ∨ w ≠ 0
  · have he := two_strict p.minor_pos (n := minor a c B) (k := numerator a A b B c C)
      (by rw [minor_product]; exact lt_add_of_pos_left _ (mul_pos p.pair hd)) hs
    exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg p.pair.le (sq_nonneg _)) (sq_nonneg _)) he
  push Not at hs
  obtain ⟨rfl,rfl⟩ := hs
  rcases eq_or_ne y 0 with hy|hy
  · subst y
    have hx : x ≠ 0 := by simpa using h
    simpa using mul_pos p.pair (sq_pos_of_ne_zero hx)
  have hs' := add_pos_of_nonneg_of_pos (mul_nonneg p.pair.le (sq_nonneg (x-a*y)))
    (sq_pos_of_ne_zero (mul_ne_zero p.pair.ne' hy))
  simpa using hs'

variable {ι : Type} [DecidableEq ι] {I : Finset ι} {i j k l : ι} {M : ArrayOn ι}

lemma box_positive (hd : DeltaTest) (h : Quad I i j k l) (p : Box s a A b B c C)
    (e : Edges M i j k l a A b B c C) : Positive I M := by
  refine ⟨fun x _ y _ => e.symm x y,?_⟩
  intro v hv
  have he : (∑ r ∈ I, ∑ u ∈ I, v r*M r u*v u) = form a A b B c C (v i) (v j) (v k) (v l) := by
    simp only [h.sum,e.diag,e.symm j i,e.symm k i,e.symm k j,e.symm l i,e.symm l j,e.symm l k,
      e.ij,e.ik,e.il,e.jk,e.jl,e.kl,form]
    ring
  rw [he]
  apply form_pos p (hd _ _ _ _ _ _ _ p)
  obtain ⟨r,hr,hr'⟩ := hv
  simp only [h.eq,mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl <;> tauto

end PachSelection.Orthant.Matching
