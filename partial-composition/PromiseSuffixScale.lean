module

public import PromiseSuffixNormalize
public import PromiseSuffixMajorant

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset
open scoped Classical
variable {ι : Type} {v : ι → ℝ} {U δ q : ℝ} {L : List ℝ}

lemma rescale {α : Type} [Fintype α] (t a : α → ℝ) (c : ℝ) (qp : 0 < q) (z : ℂ) :
    series t a ((q:ℂ)*z)/(c:ℂ) = ((1/c:ℝ):ℂ) +
      potential univ (fun j => t j/q) (fun j => a j/(c*q)) z := by
  have nz : (q:ℂ) ≠ 0 := by exact_mod_cast qp.ne'
  rw [series,add_div,Complex.ofReal_div,Complex.ofReal_one,sum_div,potential]
  congr 1
  apply sum_congr rfl
  intro j _
  push_cast
  rw [sub_div' nz,div_div,div_div]
  congr 1
  field_simp

lemma axis_value (ladder : Ladder U L) (dp : 0 ≤ δ) (ds : δ ≤ 1/4) (up : 0 < U) (v : ℝ) :
    ∃ c : ℝ, stack v δ L (((64*U:ℝ):ℂ)*Complex.I) = c ∧ 1/2 ≤ c := by
  obtain ⟨c,eq,_,_,le⟩ := axis ladder dp (by linarith) v
    (show 0 < 64*U by positivity) (by linarith)
  refine ⟨c,eq,?_⟩
  apply (mul_le_mul_iff_right₀ (show 0 < U^2 by positivity)).mp
  nlinarith only [le,sq_nonneg U]

lemma Envelope.prices (E : Envelope v δ U L) (i : ι) (vp : 0 < v i) {c : ℝ} (cp : 1/2 ≤ c)
    (qp : 0 < q) (j : E.index) :
    |E.residue i j / ((v i*c)*q)| ≤ 4*E.weight j/q := by
  have pos : 0 < v i*c := mul_pos vp (by linarith only [cp])
  rw [abs_div,abs_of_pos (mul_pos pos qp),← div_div]
  apply div_le_div_of_nonneg_right _ qp.le
  rw [div_le_iff₀ pos]
  apply (E.control i j).1.trans
  nlinarith only [mul_le_mul_of_nonneg_left cp (mul_nonneg vp.le (E.nn j))]

lemma Envelope.scaled_cost (E : Envelope v δ U L) (qp : 0 < q) (dp : 0 ≤ δ)
    (ds : δ ≤ 1/4) (small : L.length*δ ≤ 1/4) :
    ∑ j, 4 * E.weight j / q ≤ 24 / q := by
  rw [← sum_div,← mul_sum,E.budget]
  exact div_le_div_of_nonneg_right (by linarith only [bill_small dp ds small]) qp.le

variable [Fintype ι] {rule : Finset ι → ℕ → Prop} {p : (ι → ℝ) → ℝ} {F : (ι → ℂ) → ℂ}
  {B lam : ℝ} {k : ℝ → ℕ}

/-- A single price ladder. The map and the envelope are constructed here,
not input hypotheses. The empty and singleton ladders need no exceptions. -/
theorem ladder_budget (cert : AnalyticTest rule p B F) (unit : ∀ x, |p x| ≤ 1) (bp : 0 ≤ B)
    (high : 3/8 ≤ p (fun i => (v i)⁻¹)) (vp : ∀ i, 0 < v i)
    (ladder : Ladder U L) (up : 0 < U) (lp : 0 < lam) (ls : lam < 1/2)
    (small : L.length*lam^2 ≤ 1/4)
    (req : ∀ u ∈ L, rule (univ.filter fun i => u ≤ v i) (k u)) :
    lam*load k L ≤ 2*(64*U*Real.log (8/3) + 24*B) := by
  let q := 64*U
  have qp : 0 < q := by unfold q; positivity
  have dp := sq_nonneg lam
  have ds : lam^2 ≤ 1/4 := by nlinarith
  obtain ⟨E⟩ := envelope ladder dp vp
  obtain ⟨N⟩ := nodes ladder lp ls k
  choose c diag cp using fun i => axis_value ladder dp ds up (v i)
  let x := fun j => E.point j/q
  let M := fun j => 4*E.weight j/q
  let a := fun i j => E.residue i j / (v i*c i*q)
  let X := fun i z => ((1/(v i*c i):ℝ):ℂ) + potential univ x (a i) z
  let z := fun j => N.point j / (q:ℂ)
  have ne : (q:ℂ) ≠ 0 := by exact_mod_cast qp.ne'
  have ex (w : ℂ) (hw : 0 < w.im) (i) : X i w = stack (v i) (lam^2) L ((q:ℂ)*w)/((v i*c i:ℝ):ℂ) := by
    have h : 0 < ((q:ℂ)*w).im := by rw [Complex.im_ofReal_mul]; exact mul_pos qp hw
    rw [← E.repr i _ h]
    exact (rescale E.point (E.residue i) (v i*c i) qp w).symm
  have normed (i) : X i Complex.I = ((v i)⁻¹:ℝ) := by
    have vc : (v i:ℂ) ≠ 0 := by exact_mod_cast (vp i).ne'
    have cc : (c i:ℂ) ≠ 0 := by exact_mod_cast (show 0 < c i by linarith only [cp i]).ne'
    rw [ex _ (by simp),show stack (v i) (lam^2) L ((q:ℂ)*Complex.I) = c i from diag i]
    push_cast; field_simp
  have im (j) : (z j).im = (N.point j).im/q := Complex.div_ofReal_im _ _
  have pos (j) : 0 < (z j).im := by rw [im]; exact div_pos (N.up j) qp
  have norm (j) : ‖z j‖ ≤ 1 := by
    rw [show z j = N.point j/(q:ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos qp,div_le_iff₀ qp]
    unfold q; linarith only [N.cap j,up]
  have all := common_budget univ x M cert unit bp _ high
    (fun j _ => div_nonneg (mul_nonneg (by norm_num) (E.nn j)) qp.le) X
    (fun w hw i => analyticAt_const.add (pot_analytic univ x (a i) w hw)) normed
    (fun w hw i => by
      simp only [X,Complex.add_im,Complex.ofReal_im,zero_add]
      exact barrier_bound univ x M (a i) (fun j _ => E.prices i (vp i) (cp i) qp j) w hw)
    univ z (fun j => k (N.level j)) (fun j => univ.filter fun i => N.level j ≤ v i)
    (fun i _ j _ eq => N.distinct ((div_left_inj₀ ne).mp eq))
    (fun j _ => ⟨pos j,norm j⟩) (fun j _ => req _ (N.mem j)) (fun j _ i hi => by
      rw [ex _ (pos j),show (q:ℂ)*z j = N.point j by unfold z; field_simp,
        N.vanish j _ (mem_filter.mp hi).2,zero_div])
  simp only [im,← mul_div_assoc,← sum_div,N.mass] at all
  have cost : ∑ j, M j ≤ 24/q := E.scaled_cost qp dp ds small
  have upper := all.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left cost bp)) (by norm_num : (0:ℝ) ≤ 2))
  refine ((div_le_iff₀ qp).mp upper).trans_eq ?_
  change 2*(Real.log (8/3) + B*(24/q))*q = 2*(q*Real.log (8/3)+24*B)
  rw [mul_assoc,add_mul,mul_assoc B,div_mul_cancel₀ _ qp.ne']
  ring

end PartialComposition.Suffix
