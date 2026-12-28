module

public import PowerIterationRank
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Theorem 32 with the actual edge count, maximum degree and chromatic
number of a finite simple graph. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset

variable {I L F : Type} [Fintype I] [Nonempty I] [Field F] {X : I → Type}
  [∀ i, Fintype (X i)] {a : ℝ}

private theorem graph_factor (G : SimpleGraph I) (ha : 1 ≤ a)
    (label : ∀ i, X i → L) (inj : ∀ i, Function.Injective (label i)) (T : (∀ i, X i) → F) :
    (completionRank G.Adj label T : ℝ) ≤
      2*stepFactor a (Fintype.card I) G.chromaticNumber.toNat (#G.edgeFinset) G.maxDegree *
        testMaximum (1+1/a) G.Adj label T := by
  obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
  have degree (j : I) : #{i | G.Adj i j} = G.degree j := by
    rw [← G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter]
    exact congrArg Finset.card (filter_congr fun _ _ => ⟨fun h => h.symm,fun h => h.symm⟩)
  have edges : (∑ j, #{i | G.Adj i j}) = 2 * #G.edgeFinset := by
    simp_rw [degree]
    exact G.sum_degrees_eq_twice_card_edges
  obtain ⟨W,good,bound⟩ := recursive_completion (R:=G.Adj) (Δ:=G.maxDegree) ha
    (fun h => h.symm) (fun _ h => h.ne rfl) c (fun _ _ h => c.valid h) label inj edges
    (fun j => (degree j).trans_le (G.degree_le_maxDegree j)) T
  rw [Fintype.card_fin] at bound
  exact (Nat.cast_le.mpr ((completionRank_least G.Adj label T).2 ⟨W,good,rfl⟩)).trans bound

/-- The power estimate of Theorem 32. The label maps only have to be
injective within each axis; in particular the alphabets may overlap. -/
theorem theorem32 (G : SimpleGraph I) (ha : 1 ≤ a)
    (label : ∀ i, X i → L) (inj : ∀ i, Function.Injective (label i)) (T : (∀ i, X i) → F) :
    let s := 1+1/a
    let d := (Fintype.card I : ℝ)
    let m := (#G.edgeFinset : ℝ)
    let Δ := (G.maxDegree : ℝ)
    let χ := (G.chromaticNumber.toNat : ℝ)
    (completionRank G.Adj label T : ℝ) ≤
      (32*a^2*(2*d)^s*m + 2*(Δ+1)*(4*d)^s)*χ*testRank G.Adj label T := by
  have hs : 1 < 1+1/a := lt_add_of_pos_right _ (one_div_pos.mpr (by linarith))
  have hc : 0 < G.chromaticNumber.toNat := by
    obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
    exact Nat.zero_lt_of_lt (c (Classical.arbitrary I)).isLt
  refine (graph_factor G ha label inj T).trans ?_
  exact mul_le_mul (stepFactor_bound ha Fintype.card_pos hc _ _)
    (maximum_le_testRank hs _ _ _) (maximum_nonneg hs _ _ _) (by positivity)

/-- The separate quadratic charge does not multiply the pivot term by χ. -/
theorem theorem32_quadratic (G : SimpleGraph I)
    (label : ∀ i, X i → L) (inj : ∀ i, Function.Injective (label i)) (T : (∀ i, X i) → F) :
    let d := (Fintype.card I : ℝ)
    let m := (#G.edgeFinset : ℝ)
    let Δ := (G.maxDegree : ℝ)
    let χ := (G.chromaticNumber.toNat : ℝ)
    (completionRank G.Adj label T : ℝ) ≤
      (128*d^2*m*χ + 4*(Δ+1)*d^2)*testRank G.Adj label T := by
  have bound := graph_factor G (le_refl (1 : ℝ)) label inj T
  rw [stepFactor_quadratic] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left
    (maximum_le_testRank (by norm_num : (1 : ℝ) < 1+1/1) _ _ _) (by positivity))

private theorem scaled_power {d z : ℝ} (hd : 0 < d) (hz : 1 ≤ z)
    (ha : 1 ≤ a) (hl : Real.log d ≤ a) :
    (z*d)^(1+1/a) ≤ z*d*(z*Real.exp 1) := by
  have hz' : 0 < z := zero_lt_one.trans_le hz
  have ha' : 0 < a := zero_lt_one.trans_le ha
  rw [Real.rpow_add (mul_pos hz' hd),Real.rpow_one,Real.mul_rpow hz'.le hd.le]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) hz'.le) (by positivity)
  · exact (Real.rpow_le_rpow_of_exponent_le hz
      ((div_le_iff₀ ha').mpr (by simpa using ha))).trans_eq (Real.rpow_one _)
  · rw [Real.rpow_def_of_pos hd,mul_one_div]
    exact Real.exp_le_exp.mpr ((div_le_iff₀ ha').mpr (by simpa using hl))

private theorem optimized_factor {d m Δ χ : ℝ} (hd : 2 ≤ d) (hm : 2*m ≤ d^2)
    (hΔ : Δ+1 ≤ d) (hχ : χ ≤ d) (mn : 0 ≤ m) (cn : 0 ≤ χ) :
    let b := max 1 (Real.log d)
    (32*b^2*(2*d)^(1+1/b)*m + 2*(Δ+1)*(4*d)^(1+1/b))*χ ≤
      384*Real.exp 1*d^4*(Real.log d)^2 := by
  let b := max 1 (Real.log d)
  have hd' : 0 < d := by linarith
  have hb : 1 ≤ b := le_max_left _ _
  have hl : Real.log d ≤ b := le_max_right _ _
  have log : 1 ≤ 2*Real.log d := by
    have l := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hd]
  have up : b ≤ 2*Real.log d := max_le log (by linarith)
  have sq : b^2 ≤ (2*Real.log d)^2 := pow_le_pow_left₀ (by linarith) up _
  have low : 1 ≤ b^2*d := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) (by linarith)
  have first := scaled_power hd' (by norm_num : (1 : ℝ) ≤ 2) hb hl
  have second := scaled_power hd' (by norm_num : (1 : ℝ) ≤ 4) hb hl
  calc
    _ ≤ (32*b^2*(2*d*(2*Real.exp 1))*(d^2/2) + 2*d*(4*d*(4*Real.exp 1)))*d := by
      apply mul_le_mul _ hχ cn (by positivity)
      refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left first (by positivity))
        (by linarith) mn (by positivity)) ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left hΔ (by norm_num)) second
        (by positivity) (by positivity)
    _ ≤ 96*Real.exp 1*d^4*b^2 := by
      linarith only [mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ Real.exp 1*d^3)]
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left sq (by positivity : 0 ≤ Real.exp 1*d^4)]

/-- Explicit form of the logarithmic corollary, valid starting at two axes. -/
theorem theorem32_log (G : SimpleGraph I) (hd : 2 ≤ Fintype.card I)
    (label : ∀ i, X i → L) (inj : ∀ i, Function.Injective (label i)) (T : (∀ i, X i) → F) :
    let d := (Fintype.card I : ℝ)
    (completionRank G.Adj label T : ℝ) ≤ 384*Real.exp 1*d^4*(Real.log d)^2*testRank G.Adj label T := by
  have edges : 2 * #G.edgeFinset ≤ (Fintype.card I)^2 := by
    rw [← G.sum_degrees_eq_twice_card_edges,sq]
    exact (sum_le_sum (s:=univ) (fun i _ => (G.degree_lt_card_verts i).le)).trans_eq
      (by rw [sum_const,card_univ,smul_eq_mul])
  have degree : G.maxDegree + 1 ≤ Fintype.card I := G.maxDegree_lt_card_verts
  have colours := ENat.toNat_le_of_le_natCast G.chromaticNumber_le_card
  refine (theorem32 G (le_max_left 1 (Real.log (Fintype.card I))) label inj T).trans ?_
  refine mul_le_mul_of_nonneg_right (optimized_factor ?_ ?_ ?_ ?_ (by positivity)
    (by positivity)) (by positivity)
  · exact_mod_cast hd
  · exact_mod_cast edges
  · exact_mod_cast degree
  · exact_mod_cast colours

#check theorem32_log
#print axioms theorem32_log
#check theorem32
#print axioms theorem32
#check theorem32_quadratic
#print axioms theorem32_quadratic
end SliceCore.TensorTransport.Power
