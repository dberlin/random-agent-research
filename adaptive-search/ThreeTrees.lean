module

public import BatchProfile
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace AdaptiveSearch.ThreeTrees

open Finset Filter Topology

abbrev Cube := Fin 3 → Bool

/-- Start at `j`, stop on a zero, then stop on a one, otherwise read the last bit. -/
def tree (j : Fin 3) : BatchAlg (Fin 3) Bool Unit 3 where
  query r x := match r with
    | 0 => {j}
    | 1 => if x j then {j + 1} else ∅
    | 2 => if x j then (if x (j + 1) then ∅ else {j + 2}) else ∅
    | _ => ∅
  out _ := ()
  query_consistent := by
    intro r x y h
    match r with
    | 0 => rfl
    | 1 => simp only [h 0 (by decide) j (by simp)]
    | 2 =>
      have h0 := h 0 (by decide) j (by simp)
      cases hx : x j
      · simp [h0, hx]
      · have h1 := h 1 (by decide) (j + 1) (by simp [hx])
        simp [h0, h1, hx]
    | _ + 3 => rfl
  out_consistent := fun _ _ _ => rfl

noncomputable def algorithm : RandAlg (Fin 3) (Fin 3) Bool Unit 3 where
  q _ := 1 / 3
  q_nonneg _ := by norm_num
  q_sum := by norm_num [Fin.sum_univ_three]
  tree := tree

noncomputable def fair (_ : Fin 3) (_ : Bool) : ℝ := 1 / 2

theorem fair_law (j : Fin 3) : IsLaw (fair j) :=
  ⟨fun _ => by norm_num [fair], by norm_num [Fintype.sum_bool, fair]⟩

theorem fair_stochastic (j : Fin 3) : Stochastic fair j := fun _ => by norm_num [fair]

private theorem fair_eq (x : Cube) : prodLaw fair x = 1 / 8 := by
  norm_num [prodLaw, fair, Fin.prod_univ_three]

/-- The queried set is exactly the stopping prefix. -/
private theorem asked (j : Fin 3) (x : Cube) : (tree j).asked x =
    if x j then (if x (j + 1) then {j, j + 1} else {j, j + 1, j + 2}) else {j} := by
  ext i
  cases h : x j <;> cases h' : x (j + 1) <;>
    simp [BatchAlg.asked, BatchAlg.askedBefore, show range 3 = {0, 1, 2} by decide,
      tree, h, h']
  tauto

private theorem prob (j : Fin 3) (x : Cube) : algorithm.load j x =
    (((univ.filter fun i => j ∈ (tree i).asked x).card : ℝ) / 3) := by
  unfold RandAlg.load
  change (∑ i : Fin 3, if j ∈ (tree i).asked x then (1 : ℝ) / 3 else 0) = _
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

/-- The load upper bound holds on the entire cube, not only on a restricted support. -/
theorem load_max : (∀ j x, algorithm.load j x ≤ 2 / 3) ∧
    algorithm.load 0 (fun _ => true) = 2 / 3 := by
  constructor
  · intro j x
    rw [prob]
    have hc : (univ.filter fun i => j ∈ (tree i).asked x).card ≤ 2 := by
      let i := if x (j + 2) then j + 1 else j + 2
      have hne : j ∉ (tree i).asked x := by
        have h1 : j + 1 + 1 = j + 2 := by fin_cases j <;> decide
        have h2 : j ≠ j + 1 := by fin_cases j <;> decide
        have h3 : j ≠ j + 2 := by fin_cases j <;> decide
        cases hx : x (j + 2)
        · simp [i, hx, asked, h3]
        · cases hy : x (j + 1) <;> simp [i, hx, hy, asked, h1, h2, h3]
      have hs : (univ.filter fun i => j ∈ (tree i).asked x) ⊂ univ :=
        ⟨filter_subset _ _, fun h => hne (mem_filter.mp (h (mem_univ i))).2⟩
      have hlt := card_lt_card hs
      rw [card_univ, Fintype.card_fin] at hlt
      omega
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by norm_num)
  · rw [prob]
    have he : (univ.filter fun i => (0 : Fin 3) ∈ (tree i).asked (fun _ => true)).card = 2 := by
      decide
    rw [he]; norm_num

/-- Eight times the centered perturbation: the four values of `g` are `1,1,-1,-2`. -/
noncomputable def g (k : ℕ) : ℝ := if k ≤ 1 then 1 else if k = 2 then -1 else -2

noncomputable def law (ε : ℝ) (x : Cube) : ℝ :=
  prodLaw fair x * (1 + (g (wt x) + 1 / 8) * ε)

private abbrev Triple := Bool × Bool × Bool

private theorem cyclic (j : Fin 3) : j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 2 ≠ j + 1 := by
  fin_cases j <;> decide

private def order (j : Fin 3) : Triple ≃ Cube where
  toFun t i := if i = j then t.1 else if i = j + 1 then t.2.1 else t.2.2
  invFun x := (x j, x (j + 1), x (j + 2))
  left_inv t := by simp [(cyclic j).1, (cyclic j).2.1, (cyclic j).2.2]
  right_inv x := by
    funext i
    have hi : i = j ∨ i = j + 1 ∨ i = j + 2 := by fin_cases i <;> fin_cases j <;> decide
    rcases hi with h | h | h <;> subst i <;> simp [(cyclic j).1, (cyclic j).2.1, (cyclic j).2.2]

private theorem cube_sum (j : Fin 3) (f : Cube → ℝ) :
    ∑ x, f x = ∑ a, ∑ b, ∑ c, f (order j (a,b,c)) := by
  rw [← Equiv.sum_comp (order j) f, Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => Fintype.sum_prod_type _

private theorem read0 (j : Fin 3) (t : Triple) : order j t j = t.1 := by simp [order]
private theorem read1 (j : Fin 3) (t : Triple) : order j t (j + 1) = t.2.1 := by
  simp [order, (cyclic j).1]
private theorem read2 (j : Fin 3) (t : Triple) : order j t (j + 2) = t.2.2 := by
  simp [order, (cyclic j).2.1, (cyclic j).2.2]

private theorem weight (j : Fin 3) (a b c : Bool) :
    wt (order j (a,b,c)) = a.toNat + b.toNat + c.toNat := by
  have h : ∀ j : Fin 3, ∀ a b c : Bool,
      wt (order j (a,b,c)) = a.toNat + b.toNat + c.toNat := by decide
  exact h j a b c

private theorem law_sum (ε : ℝ) : ∑ x, law ε x = 1 := by
  rw [cube_sum 0]
  norm_num [Fintype.sum_bool, law, fair_eq, weight, g, Bool.toNat]
  ring

theorem full_support {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 2) :
    IsLaw (law ε) ∧ (∀ x, 0 < law ε x) ∧ AbsCont (law ε) (prodLaw fair) := by
  have hp : ∀ x, 0 < law ε x := by
    intro x
    rw [law, fair_eq]
    unfold g
    split_ifs <;> linarith
  exact ⟨⟨fun x => (hp x).le, law_sum ε⟩, hp, fun x _ => by rw [fair_eq]; norm_num⟩

private noncomputable def leafTilt (a b c : Bool) : ℝ :=
  if a then (if b then -11 / 8 else if c then -7 / 8 else 9 / 8) else 5 / 8

/-- Likelihood ratio at a stopping leaf; each cylinder sums over all of its completions. -/
private theorem leaf_ratio (j : Fin 3) (a b c : Bool) (ε : ℝ) :
    let x := order j (a,b,c)
    cyl (law ε) ((tree j).asked x) x / cyl (prodLaw fair) ((tree j).asked x) x =
      1 + leafTilt a b c * ε := by
  intro x
  rw [asked, cyl, cyl, cube_sum j]
  conv_lhs => arg 2; rw [cube_sum j]
  cases a <;> cases b <;> cases c <;>
    norm_num [x, Fintype.sum_bool, read0, read1, read2, law, fair_eq, weight,
      Bool.toNat, g, leafTilt] <;> ring

private noncomputable def rem (a ε : ℝ) := (1 + a * ε) * Real.log (1 + a * ε) - a * ε

private theorem input_formula (ε : ℝ) : klDiv (law ε) (prodLaw fair) =
    (4 * rem (9/8) ε + 3 * rem (-7/8) ε + rem (-15/8) ε) / 8 := by
  rw [klDiv, cube_sum 0]
  norm_num [Fintype.sum_bool, law, fair_eq, weight, Bool.toNat, g, rem]
  ring_nf

private theorem transcript_formula (ε : ℝ) : algorithm.transcriptDiv (law ε) (prodLaw fair) =
    (4 * rem (5/8) ε + 2 * rem (-11/8) ε + rem (9/8) ε + rem (-7/8) ε) / 8 := by
  rw [RandAlg.transcriptDiv_eq]
  have h : ∀ j : Fin 3, (algorithm.tree j).toReveal.div (law ε) (prodLaw fair) =
      (4 * rem (5/8) ε + 2 * rem (-11/8) ε + rem (9/8) ε + rem (-7/8) ε) / 8 := by
    intro j
    change (∑ x, law ε x * Real.log (cyl (law ε) ((tree j).asked x) x /
      cyl (prodLaw fair) ((tree j).asked x) x)) = _
    rw [cube_sum j]
    simp only [leaf_ratio, Fintype.sum_bool]
    norm_num [law, fair_eq, weight, Bool.toNat, g, rem, leafTilt]
    ring_nf
  simp only [h, ← Finset.sum_mul, algorithm.q_sum, one_mul]

private theorem rem_limit (a : ℝ) :
    Tendsto (fun ε => rem a ε / ε ^ 2) (𝓝[>] 0) (𝓝 (a ^ 2 / 2)) := by
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun ε : ℝ => 1 + a * ε) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hid.const_mul a).const_add 1
  have hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 + a * ε ≠ 0 :=
    (ht.eventually (lt_mem_nhds zero_lt_one)).mono fun _ hx => hx.ne'
  have hl := ht.log one_ne_zero
  rw [Real.log_one] at hl
  have hd : ∀ x : ℝ, HasDerivAt (fun ε => 1 + a * ε) a x := fun x => by
    simpa using ((hasDerivAt_id' x).const_mul a).const_add 1
  have hlog : Tendsto (fun ε => a * Real.log (1 + a * ε) / (2 * ε))
      (𝓝[>] 0) (𝓝 (a ^ 2 / 2)) := by
    refine HasDerivAt.lhopital_zero_nhdsGT (f' := fun ε => a * (a / (1 + a * ε)))
      (g' := fun _ => 2) ?_ ?_ (Eventually.of_forall fun _ => by norm_num) ?_ ?_ ?_
    · exact hp.mono fun x hx => ((hd x).log hx).const_mul a
    · exact Eventually.of_forall fun x => by simpa using (hasDerivAt_id' x).const_mul 2
    · simpa using hl.const_mul a
    · simpa using hid.const_mul 2
    · simpa [sq] using (((tendsto_const_nhds (x := a)).div ht one_ne_zero).const_mul a).div_const 2
  refine HasDerivAt.lhopital_zero_nhdsGT (f' := fun ε => a * Real.log (1 + a * ε))
    (g' := fun ε => 2 * ε) ?_ ?_ ?_ ?_ ?_ hlog
  · refine hp.mono fun x hx => ?_
    have h := ((hd x).mul ((hd x).log hx)).sub ((hasDerivAt_id' x).const_mul a)
    simp only [mul_one, mul_div_cancel₀ _ hx, add_sub_cancel_right] at h
    exact h
  · exact Eventually.of_forall fun x => by simpa using! (hasDerivAt_id' x).pow 2
  · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with x hx
    exact (mul_pos (by norm_num : (0 : ℝ) < 2) (show 0 < x from hx)).ne'
  · simpa using! (ht.mul hl).sub (hid.const_mul a)
  · simpa using hid.pow 2

/-- For the actual three-tree transcript, the small-perturbation ratio tends to `59/87`. -/
theorem ratio_limit : Tendsto (fun ε => algorithm.transcriptDiv (law ε) (prodLaw fair) /
    klDiv (law ε) (prodLaw fair)) (𝓝[>] 0) (𝓝 (59 / 87)) := by
  have hi : Tendsto (fun ε => klDiv (law ε) (prodLaw fair) / ε ^ 2)
      (𝓝[>] 0) (𝓝 (87 / 128)) := by
    have h := ((((rem_limit (9/8)).const_mul 4).add ((rem_limit (-7/8)).const_mul 3)).add
      (rem_limit (-15/8))).div_const 8
    norm_num at h
    exact h.congr fun ε => by rw [input_formula]; ring_nf
  have ho : Tendsto (fun ε => algorithm.transcriptDiv (law ε) (prodLaw fair) / ε ^ 2)
      (𝓝[>] 0) (𝓝 (59 / 128)) := by
    have h := (((((rem_limit (5/8)).const_mul 4).add ((rem_limit (-11/8)).const_mul 2)).add
      (rem_limit (9/8))).add (rem_limit (-7/8))).div_const 8
    norm_num at h
    exact h.congr fun ε => by rw [transcript_formula]; ring_nf
  have h := ho.div hi (by norm_num)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ε hε
  have hpos : 0 < ε := hε
  exact div_div_div_cancel_right₀ (by positivity : ε ^ 2 ≠ 0) _ _

/-- Full-support counterexamples for all sufficiently small positive perturbations. -/
theorem counterexample : (∀ j, IsLaw (fair j) ∧ Stochastic fair j) ∧
    (∀ j x, algorithm.load j x ≤ 2 / 3) ∧ algorithm.load 0 (fun _ => true) = 2 / 3 ∧
    ∀ᶠ ε in 𝓝[>] 0, IsLaw (law ε) ∧ (∀ x, 0 < law ε x) ∧ AbsCont (law ε) (prodLaw fair) ∧
      2 / 3 * klDiv (law ε) (prodLaw fair) < algorithm.transcriptDiv (law ε) (prodLaw fair) := by
  refine ⟨fun j => ⟨fair_law j, fair_stochastic j⟩, load_max.1, load_max.2, ?_⟩
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
    ratio_limit.eventually (lt_mem_nhds (by norm_num : (2 : ℝ)/3 < 59/87))] with ε hε he h
  obtain ⟨hμ, hp, hac⟩ := full_support hε he
  refine ⟨hμ, hp, hac, ?_⟩
  rcases (klDiv_nonneg hμ (isLaw_prodLaw fair_law) hac).eq_or_lt with h0 | h0
  · rw [← h0, div_zero] at h
    norm_num at h
  · exact (lt_div_iff₀ h0).mp h

end AdaptiveSearch.ThreeTrees
