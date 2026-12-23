import Peeling
import Spectrum

/-! Charge each frequency to its first appearance in a peeled piece. This gives the
entropy estimate directly by Gibbs, without rearranging an infinite comparison law. -/
namespace AffineCoverRank.Peeling
open Finset Real
noncomputable section

private lemma geometric_entropy {α : Type*} (I : Finset α) (p : α → ℝ) (j : α → ℕ)
    (pos : ∀ u ∈ I, 0 < p u) (mass : ∑ u ∈ I, p u = 1)
    {γ : ℝ} (hg : 0 < γ) (h1 : γ ≤ 1) {M b : ℕ} (hm : 0 < M) (hb : 1 ≤ b)
    (sizes : ∀ t, (I.filter fun u => j u = t).card ≤ M * b ^ t)
    (tails : ∀ t, ∑ u ∈ I with t ≤ j u, p u ≤ (1-γ)^t) :
    ∑ u ∈ I, p u * logb 2 (1 / p u) ≤ logb 2 M +
      (-(γ * logb 2 γ) - (1-γ) * logb 2 (1-γ) + (1-γ) * logb 2 b) / γ := by
  classical
  let q := 1 - γ
  have hq : 0 ≤ q := sub_nonneg.mpr h1
  let n := I.sup j + 1
  have lt (u) (hu : u ∈ I) : j u < n := Nat.lt_succ_of_le (le_sup hu)
  have gp (k : ℕ) : (∑ i ∈ range k, γ * q ^ i) = 1 - q^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih, pow_succ]; unfold q; ring
  have moment : (∑ u ∈ I, p u * (j u : ℝ)) ≤ q / γ := by
    calc
      _ = ∑ i ∈ range n, ∑ u ∈ I with i+1 ≤ j u, p u := by
        simp only [sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun u hu => ?_
        rw [← sum_filter, show (range n).filter (fun i => i+1 ≤ j u) = range (j u) by
          ext i; simp only [mem_filter, mem_range]; have := lt u hu; omega]
        simp [mul_comm]
      _ ≤ ∑ i ∈ range n, q ^ (i+1) := sum_le_sum fun i _ => tails (i+1)
      _ = (1-q^n) * q / γ := by
        rw [← gp, eq_div_iff hg.ne', sum_mul, sum_mul]
        exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_of_le_one_left hq (by simp [pow_nonneg hq])) hg.le
  let z (u : α) := γ * q ^ j u / ((M : ℝ) * (b : ℝ) ^ j u)
  have powpos (u) (hu : u ∈ I) : 0 < q ^ j u :=
    (pos u hu).trans_le ((single_le_sum (s := I.filter fun v => j u ≤ j v) (f := p)
      (fun v hv => (pos v (mem_filter.mp hv).1).le)
      (mem_filter.mpr ⟨hu, le_rfl⟩)).trans (tails (j u)))
  have zp (u) (hu : u ∈ I) : 0 < z u := by
    have := powpos u hu
    unfold z; positivity
  have zm : ∑ u ∈ I, z u ≤ 1 := by
    rw [← sum_fiberwise_of_maps_to (fun u hu => mem_range.mpr (lt u hu)) z]
    apply le_trans _ ((gp n).le.trans (sub_le_self _ (pow_nonneg hq n)))
    refine sum_le_sum fun i _ => ?_
    calc
      _ = ∑ _u ∈ I with j _u = i, γ * q ^ i / ((M : ℝ) * (b : ℝ) ^ i) :=
        sum_congr rfl fun u hu => by simp only [z, (mem_filter.mp hu).2]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        rw [mul_comm _ (γ * q^i)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast sizes i) (by positivity)
  have cost (u) (hu : u ∈ I) : logb 2 (1 / z u) =
      (logb 2 M - logb 2 γ) + (j u : ℝ) * (logb 2 b - logb 2 q) := by
    have h := powpos u hu
    unfold z
    rw [one_div, logb_inv, logb_div (by positivity) (by positivity),
      logb_mul hg.ne' h.ne', logb_mul (by positivity) (by positivity), logb_pow, logb_pow]
    ring
  have price : 0 ≤ logb 2 b - logb 2 q := sub_nonneg.mpr
    ((logb_nonpos one_lt_two hq (by unfold q; linarith)).trans
      (logb_nonneg one_lt_two (by exact_mod_cast hb)))
  apply (gibbs I p z (fun u hu => (pos u hu).le) zp mass zm).trans
  calc
    _ = (∑ u ∈ I, p u) * (logb 2 M - logb 2 γ) +
        (∑ u ∈ I, p u * (j u : ℝ)) * (logb 2 b - logb 2 q) := by
      rw [sum_mul, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun u hu => by rw [cost u hu]; ring
    _ ≤ _ := by
      rw [mass, one_mul]
      apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right moment price)).trans
      unfold q
      exact le_of_eq (by field_simp; ring)

variable {d M b w : ℕ} {ι : Type*} [Fintype ι]

/-- Greedy entropy with an arbitrary complementary support budget, including γ = 1. -/
theorem mask_entropy (h : Cube d → ℝ) (hne : h ≠ 0) (V : ι → Cube d → ℝ)
    (μ : ι → ℝ) (hp : ∀ i, 0 ≤ μ i) (mass : ∑ i, μ i = 1)
    (hv : ∀ i x, V i x = 0 ∨ V i x = 1) {γ : ℝ} (hg : 0 < γ)
    (cover : ∀ x, γ ≤ ∑ i, μ i * V i x) (hm : 0 < M) (hb : 1 ≤ b)
    (sparse : ∀ i, 0 < μ i → sp (h * V i) ≤ M)
    (comp : ∀ i, 0 < μ i → sp (1 - V i) ≤ b) :
    spectralEntropy h ≤ logb 2 M +
      (-(γ * logb 2 γ) - (1-γ) * logb 2 (1-γ) + (1-γ) * logb 2 b) / γ := by
  classical
  have h1 : γ ≤ 1 := (cover 0).trans ((sum_le_sum fun i _ =>
    mul_le_of_le_one_right (hp i) (by rcases hv i 0 with e | e <;> simp [e])).trans_eq mass)
  choose pick live _best step using weighted_choice μ hp mass V hv cover
  let r : ℕ → Cube d → ℝ := Nat.rec h (fun _ f => f * (1 - V (pick f)))
  let s (i : ℕ) := pick (r i)
  have eq (t : ℕ) : residual h V s t = r t := by
    induction t with
    | zero => simp [residual, r]
    | succ t ih => rw [residual_succ, ih]
  have decay := residual_energy h V s h1 hv (fun t => by rw [eq]; exact step (r t))
  let piece (t : ℕ) := residual h V s t * V (s t)
  have cap (t : ℕ) : sp (piece t) ≤ M * b^t := by
    have general (g : Cube d → ℝ) (k : ℕ) : sp (residual g V s k) ≤ sp g * b^k := by
      induction k with
      | zero => simp [residual]
      | succ k ih =>
        rw [residual_succ, pow_succ, ← mul_assoc]
        exact (sp_mul_le _ _).trans (Nat.mul_le_mul ih (comp _ (live _)))
    rw [show piece t = residual (h * V (s t)) V s t by unfold piece residual; ring]
    exact (general _ t).trans (Nat.mul_le_mul_right _ (sparse _ (live _)))
  let I := wsupp h
  let E := ∑ u, walsh h u ^ 2
  have ep : 0 < E := by
    unfold E; rw [parseval_walsh]
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
    exact mul_pos (by positivity) (sum_pos' (fun _ _ => sq_nonneg _) ⟨x, mem_univ _, sq_pos_of_ne_zero hx⟩)
  let p := spectralLaw h
  have pos (u) (hu : u ∈ I) : 0 < p u := div_pos (sq_pos_of_ne_zero (mem_filter.mp hu).2) ep
  have outside (u) (hu : u ∉ I) : p u = 0 := by
    have zero : walsh h u = 0 := by simpa [I, wsupp] using hu
    simp [p, spectralLaw, zero]
  have pm : ∑ u ∈ I, p u = 1 := by
    rw [sum_subset (subset_univ I) (fun u _ hu => outside u hu)]
    unfold p spectralLaw
    rw [← sum_div]; exact div_self ep.ne'
  have missing (t : ℕ) (S : Finset (Cube d))
      (miss : ∀ u ∈ S, ∀ i < t, u ∉ wsupp (piece i)) : ∑ u ∈ S, p u ≤ (1-γ)^t := by
    have agree (u) (hu : u ∈ S) : walsh h u = walsh (residual h V s t) u := by
      have zero : ∑ i ∈ range t, walsh (piece i) u = 0 := sum_eq_zero fun i hi =>
        by simpa [wsupp] using miss u hu i (mem_range.mp hi)
      have e : walsh (h - residual h V s t) u = 0 := by
        rw [← removed_sum, walsh]
        simp only [Finset.sum_apply, sum_mul]
        rw [sum_comm]; exact zero
      simp only [walsh, Pi.sub_apply, sub_mul, sum_sub_distrib] at e
      exact sub_eq_zero.mp e
    unfold p spectralLaw
    rw [← sum_div, div_le_iff₀ ep]
    calc
      _ = ∑ u ∈ S, walsh (residual h V s t) u ^ 2 := sum_congr rfl fun u hu => by rw [agree u hu]
      _ ≤ ∑ u, walsh (residual h V s t) u ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := by
        unfold E
        rw [parseval_walsh, parseval_walsh, mul_left_comm ((1-γ)^t)]
        exact mul_le_mul_of_nonneg_left (decay t) (by positivity)
  have seen (u) (hu : u ∈ I) : ∃ t, u ∈ wsupp (piece t) := by
    obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (pos u hu) (show 1-γ < 1 by linarith)
    by_contra! bad
    have hle := missing t {u} (fun v hv i _ => by rw [mem_singleton.mp hv]; exact bad i)
    rw [sum_singleton] at hle
    exact ht.not_ge hle
  let j (u : Cube d) := if hu : u ∈ I then Nat.find (seen u hu) else 0
  have size (t : ℕ) : (I.filter fun u => j u = t).card ≤ M * b^t := by
    refine (card_le_card ?_).trans (cap t)
    intro u hu
    obtain ⟨hi,he⟩ := mem_filter.mp hu
    rw [← he, show j u = Nat.find (seen u hi) by simp [j, hi]]
    exact Nat.find_spec (seen u hi)
  have tail (t : ℕ) : ∑ u ∈ I with t ≤ j u, p u ≤ (1-γ)^t := by
    apply missing
    intro u hu i hi
    obtain ⟨hu,hj⟩ := mem_filter.mp hu
    simp only [j, hu, ↓reduceDIte] at hj
    exact Nat.find_min (seen u hu) (hi.trans_le hj)
  unfold spectralEntropy
  rw [← sum_subset (subset_univ I) (fun u _ hu => by
    change p u * _ = 0; rw [outside u hu, zero_mul])]
  exact geometric_entropy I p j pos pm hg h1 hm hb size tail

theorem width_entropy (h : Cube d → ℝ) (hne : h ≠ 0) (V : ι → Cube d → ℝ)
    (μ : ι → ℝ) (hp : ∀ i, 0 ≤ μ i) (mass : ∑ i, μ i = 1)
    (hv : ∀ i, HasWidth w (V i)) {γ : ℝ} (hg : 0 < γ)
    (cover : ∀ x, γ ≤ ∑ i, μ i * V i x) (hm : 0 < M)
    (sparse : ∀ i, 0 < μ i → sp (h * V i) ≤ M) :
    spectralEntropy h ≤ logb 2 M +
      (-(γ * logb 2 γ) - (1-γ) * logb 2 (1-γ) + (1-γ) * w) / γ := by
  have result := mask_entropy h hne V μ hp mass (fun i => (hv i).boolean) hg cover hm
    (show 1 ≤ 2^w from Nat.one_le_pow w 2 (by decide)) sparse (fun i _ => (hv i).sp_compl)
  simpa [logb_pow] using result

end
end AffineCoverRank.Peeling
