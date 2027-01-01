module

public import FaceBrunnLayer

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.PlanarBM
open MeasureTheory Set Real
open scoped Pointwise

variable {A B C : Region} {a b : ℝ}

lemma Mix.positive (h : Mix A B C a b) (hC : IsCompact C) (pa : 0 < volume.real A)
    (pb : 0 < volume.real B) (ha : 0 < a) : 0 < volume.real C := by
  have he : B.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at pb; simp at pb
  obtain ⟨y,hy⟩ := he
  have hs : (b • y) +ᵥ (a • A) ⊆ C := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change b • y+a • x ∈ C
    rw [add_comm]
    exact h x hx y hy
  refine lt_of_lt_of_le ?_ (measureReal_mono hs hC.measure_lt_top.ne)
  rw [Measure.real,measure_vadd,Measure.addHaar_smul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  exact mul_pos (abs_pos.mpr (pow_ne_zero _ ha.ne')) pa

lemma Mix.average (h : Mix A B C a b) (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (pa : 0 < volume.real A) (pb : 0 < volume.real B) (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) :
    (a*peak A+b*peak B)*(a*(volume.real A/peak A)+b*(volume.real B/peak B)) ≤ volume.real C := by
  have p := peak_pos hA pa
  have q := peak_pos hB pb
  have r := add_pos (mul_pos ha p) (mul_pos hb q)
  have h₁ := (width_int hA pa p).const_mul a
  have h₂ := (width_int hB pb q).const_mul b
  have h₃ := width_int hC (h.positive hC pa pb ha) r
  have he := integral_mono_ae (h₁.add h₂) h₃ (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact h.width hA hB hC pa pb ha hb hab ht)
  simp only [Pi.add_apply] at he
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,width_integral hA p,
    width_integral hB q,width_integral hC r] at he
  rw [mul_comm]
  exact (le_div_iff₀ r).mp he

lemma weighted_square {x y m n : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 < m) (hn : 0 < n)
    (ha : 0 < a) (hb : 0 < b) :
    (a*√x+b*√y)^2 ≤ (a*m+b*n)*(a*(x/m)+b*(y/n)) := by
  have he : (a*m+b*n)*(a*(x/m)+b*(y/n)) - (a*√x+b*√y)^2 =
      a*b/(m*n)*(m*√y-n*√x)^2 := by
    conv_lhs => lhs; rhs; rw [← Real.sq_sqrt hx,← Real.sq_sqrt hy]
    field_simp; ring
  rw [← sub_nonneg,he]
  positivity

/-- Brunn–Minkowski on the product plane, with no connectedness or convexity
assumption on either summand or the containing compact set. -/
theorem compact_product (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (pa : 0 < volume.real A) (pb : 0 < volume.real B) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b = 1) (h : Mix A B C a b) :
    a*√(volume.real A)+b*√(volume.real B) ≤ √(volume.real C) := by
  apply Real.le_sqrt_of_sq_le
  exact (weighted_square pa.le pb.le (peak_pos hA pa) (peak_pos hB pb) ha hb).trans
    (h.average hA hB hC pa pb ha hb hab)

end PachSelection.Orthant.PlanarBM
