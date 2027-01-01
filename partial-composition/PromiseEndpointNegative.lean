module

public import PromiseEndpointForm

@[expose] public section
noncomputable section
namespace PartialComposition.Endpoint
open Finset Spectral
open scoped Classical
variable {I Ω : Type} [Fintype Ω] {B : Bits I Ω} {g : Promise Ω} {r : ℕ} {α β : V Ω}

/-- Completed squares control the entire enlarged subspace at once. Here
h is an old negative vector, z its positive taper, and y the matched copy.
The last term measures both endpoint errors through a single correlation. -/
lemma endpoint_square (s h z y a e b : ℝ) (dichotomy : s = -1 ∨ s = 1) (supp : s = 1 → h = 0) :
    s*((h+a*e)*(h+a*e)) + s*((y+a*(3/2*b))*(y+a*(3/2*b))) ≤
      s*(y*y) - s*(z*z) - (1/4)*(h*h) + (1/10)*(y*y) + z*z - 2*(h*z) +
      3*a*(3/2*(h*e) - y*b) +
      a^2*(51*(e*e) + 191/4*(b*b) - 50*(s*(e*e)-s*(b*b))) := by
  rcases dichotomy with neg|pos
  · rw [neg]
    nlinarith only [sq_nonneg (2*z-h),sq_nonneg (h+13*a*e),sq_nonneg (a*e),sq_nonneg y]
  rw [supp pos,pos]
  nlinarith only [sq_nonneg (y-30*a*b),sq_nonneg (a*b)]

lemma sum_square (g : Promise Ω) (h z y e b : V Ω) (a : ℝ) (supp : ∀ x, sign g x = 1 → h x = 0) :
    form g (h + a • e) + form g (y + a • ((3/2:ℝ) • b)) ≤
      form g y - form g z - 1/4 * dot h h + 1/10 * dot y y + dot z z - 2 * dot h z +
      3*a*(3/2 * dot h e - dot y b) +
      a^2*(51 * dot e e + 191/4 * dot b b - 50*(form g e-form g b)) := by
  simp only [form_eval,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_sub_distrib,
    ← sum_add_distrib]
  exact sum_le_sum fun x _ => endpoint_square _ _ _ _ _ _ _ (sign_cases g x) (supp x)

/-- Sufficient endpoint conditions for a path of graph maps. The scalar
bound is relative to the untapered first component, so it is strict on
all nonzero vectors in the enlarged subspace, not only the added vector. -/
structure Final (B : Bits I Ω) (α β : V Ω) (r : ℕ) (R : Op Ω) : Prop where
  anchor : R (amp α) = (3/2:ℝ) • amp β
  tapered : ∀ h, ∃ z, Matched B α β r z (R h) ∧ dot z z ≤ 3/2 * dot h z ∧
    dot (R h) (amp β) = 3/2 * dot h (amp α)

lemma negative_bound (law : Oriented B g r α β) {R : Op Ω} (endmap : Final B α β r R)
    (h : V Ω) (supp : ∀ x, sign g x = 1 → h x = 0) (a : ℝ) :
    graph g R (h + a • amp α) ≤ -(1/4)*dot h h - a^2 := by
  obtain ⟨z,matchZ,small,cross⟩ := endmap.tapered h
  have eq := matched_dot law matchZ matchZ (by omega)
  have orient := oriented_form law matchZ
  obtain ⟨ea,eb,corr⟩ := endpoints law
  have bound := sum_square g h z (R h) (amp α) (amp β) a supp
  rw [graph_eval,map_add R,map_smul R,endmap.anchor]
  apply bound.trans
  rw [ea,eb,cross,sub_self,mul_zero,← eq]
  linarith only [mul_le_mul_of_nonneg_left corr (sq_nonneg a),orient,small,pos z,sq_nonneg a]

lemma negative_strict (law : Oriented B g r α β) {R : Op Ω} (endmap : Final B α β r R)
    (h : V Ω) (supp : ∀ x, sign g x = 1 → h x = 0) (a : ℝ) (nz : h + a • amp α ≠ 0) :
    graph g R (h + a • amp α) < 0 := by
  apply (negative_bound law endmap h supp a).trans_lt
  by_cases e : h = 0
  · have ne : a ≠ 0 := fun z => nz (by simp [e,z])
    linarith only [sq_pos_of_ne_zero ne,pos h]
  have hp : 0 < dot h h := lt_of_le_of_ne (pos h) (Ne.symm (mt (dot_zero_iff h).mp e))
  linarith only [hp,sq_nonneg a]

end PartialComposition.Endpoint
