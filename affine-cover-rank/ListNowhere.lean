import ListResample

/-!
# Theorem 5 (list bound), nowhere-zero clause

`list_bound_nowhere`: if `h` is nowhere zero, the list bound of Theorem 5 holds with
`P = 10 + log(M/γ)` (without the `+ w` of the general clause `Flats.list_bound`).

The proof is the list argument of Section 8 of the paper: the initial law is the disjunction of
`t = ⌈64P/γ⌉` independent draws from `μ` (Lemma 18), resampling (Lemma 21, which uses the
intersection Lemma 20 in its nowhere-zero form) is iterated while `d > a`, and the terminal step
shows that some auxiliary test accepts everywhere, which bounds `sp`.

As in the paper, `μ` is a probability distribution on the tests; we allow `∑ μ ≤ 1`.
(`Flats.list_bound` puts no constraint on `μ`; there the gap is only used through the covering
property, which suffices for the general `P` via the mere-cover theorem.)
-/

namespace AffineCoverRank.Flats

open Finset Module Classical Real

noncomputable section

variable {m : ℕ}

/-- **Terminal step.** A good law with `d ≤ a` forces `log sp g ≤ 2a`. -/
theorem terminal {ν : Law m} {g : Cube m → ℝ} {a d : ℝ} (h : ν.Good g a d) (hda : d ≤ a)
    (ha : 0 < a) : logb 2 (sp g) ≤ 2 * a := by
  obtain ⟨ω, hω⟩ := Law.exists_accepting h hda ha
  have hs := sp_le_of_accepts g (ν.T ω) (h.valid ω) hω
  rcases Nat.eq_zero_or_pos (sp g) with h0 | h0
  · rw [h0]; simp; linarith
  have hdim : (2 : ℝ) ^ dim (ν.T ω).U ≤ (2 : ℝ) ^ d := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (h.dim_le ω)
  have hle : (sp g : ℝ) ≤ (2 : ℝ) ^ (2 * a) := by
    calc (sp g : ℝ) ≤ ((ν.T ω).S.card : ℝ) * 2 ^ dim (ν.T ω).U := by exact_mod_cast hs
      _ ≤ (2 : ℝ) ^ a * (2 : ℝ) ^ d := mul_le_mul (h.card_le ω) hdim (by positivity)
          (by positivity)
      _ = (2 : ℝ) ^ (a + d) := (rpow_add (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ (2 * a) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc logb 2 (sp g) ≤ logb 2 ((2 : ℝ) ^ (2 * a)) :=
        logb_le_logb_of_le (by norm_num) (by exact_mod_cast h0) hle
    _ = 2 * a := logb_rpow (by norm_num) (by norm_num)

/-- **The iteration of Theorem 5.** The invariants (i)–(iii) of the paper cannot hold together. -/
theorem iterate {M : ℝ} (hM1 : 1 ≤ M) : ∀ (N m : ℕ) (g : Cube m → ℝ) (a d : ℝ) (ν : Law m),
    10 ≤ a → M ≤ (2 : ℝ) ^ a → (∀ x, g x ≠ 0) → Covered g M → ν.Good g a d →
    1024 * d ≤ logb 2 (sp g) → 2 * a < logb 2 (sp g) → d ≤ a * 32 ^ N → False := by
  intro N
  induction N with
  | zero =>
    intro m g a d ν ha _ _ _ hν _ h3 hN
    have := terminal hν (by simpa using hN) (by linarith)
    linarith
  | succ N ih =>
    intro m g a d ν ha hM nz cover hν h2 h3 hN
    have ha0 : 0 < a := by linarith
    by_cases hda : d ≤ a
    · have := terminal hν hda ha0
      linarith
    push Not at hda
    have hl : 0 < logb 2 (sp g) := by linarith
    obtain ⟨n, L, b, ν', hl', hgood⟩ :=
      resample g ha (by linarith) hM nz cover hl (ha0.trans hda) ν hν
    obtain ⟨_, s2, s3, s4⟩ := list_step ha0 h2 hda hl'
    refine ih n _ (4 * a) _ ν' (by linarith) ?_ (fun y => nz _) (cover.pull L b) hgood s2 s3 ?_
    · exact hM.trans (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    · rw [div_le_iff₀ (by positivity)] at s4
      have : d / a ≤ 32 ^ (N + 1) := by rw [div_le_iff₀ ha0]; linarith
      calc 128 * d ^ 2 / logb 2 (sp g) ≤ d / a / 32 * (4 * a) := s4
        _ ≤ 32 ^ (N + 1) / 32 * (4 * a) := by gcongr
        _ = 4 * a * 32 ^ N := by rw [pow_succ]; ring

/-- Sums over the tests of positive weight. -/
lemma sum_pos_weights {ι : Type*} [Fintype ι] (μ : ι → ℝ) (hμ0 : ∀ i, 0 ≤ μ i) (F : ι → ℝ) :
    ∑ i : {i // 0 < μ i}, μ i * F i = ∑ i, μ i * F i := by
  rw [← sum_subtype (p := fun i => 0 < μ i) (univ.filter fun i => 0 < μ i) (fun i => by simp)
    (fun i => μ i * F i), sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split
  · rfl
  · next h =>
    rw [show μ i = 0 from le_antisymm (not_lt.mp h) (hμ0 i), zero_mul]

/-- **Theorem 5 (list bound), nowhere-zero clause.** Under the hypotheses of `Flats.list_bound`,
with `μ` a (sub)probability distribution as in the paper, if `f` is nowhere zero then the bound
holds with `P = 10 + log₂(M/γ)`. -/
theorem list_bound_nowhere {n w : ℕ} {ι : Type*} [Fintype ι] (f : Cube n → ℝ) (_hf : f ≠ 0)
    (V : ι → Cube n → ℝ) (μ : ι → ℝ) {M γ : ℝ}
    (hw : 1 ≤ w) (hm : 1 ≤ M) (hg : 0 < γ) (hg1 : γ ≤ 1)
    (width : ∀ i, Peeling.HasWidth w (V i))
    (gap : ∀ x, γ ≤ ∑ i, μ i * V i x)
    (bit : ∀ i x, V i x = 0 ∨ V i x = 1)
    (sparse : ∀ i, 0 < μ i → (sp (f * V i) : ℝ) ≤ M)
    (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i ≤ 1)
    (nz : ∀ x, f x ≠ 0) :
    let P := 10 + logb 2 (M/γ)
    logb 2 (sp f) < 1024 * w * (⌈64*P/γ⌉₊:ℝ) ∧
      1024 * w * (⌈64*P/γ⌉₊:ℝ) ≤ 2^17 * (w/γ) * P := by
  intro P
  have hM0 : 0 < M := by linarith
  have hMγ : 1 ≤ M / γ := by rw [le_div_iff₀ hg]; linarith
  have hlogMγ : 0 ≤ logb 2 (M / γ) := logb_nonneg (by norm_num) hMγ
  have hP10 : 10 ≤ P := by simp only [P]; linarith
  have hP0 : 0 < P := by linarith
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  constructor
  swap
  · have up := Nat.ceil_lt_add_one (show 0 ≤ 64 * P / γ by positivity)
    have h1 : 1 ≤ P / γ := (le_div_iff₀ hg).mpr (by linarith)
    have he : (⌈64*P/γ⌉₊ : ℝ) ≤ 65 * (P/γ) := by
      linarith [show 64*P/γ = 64*(P/γ) by ring]
    calc
      _ ≤ 1024 * w * (65 * (P/γ)) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = 66560 * (w/γ) * P := by ring
      _ ≤ _ := by gcongr; norm_num
  by_contra hcon
  push Not at hcon
  set t := ⌈64 * P / γ⌉₊ with ht
  set a := 2 * P with ha
  have ha10 : 10 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  -- `M ≤ 2^a`
  have hMa : M ≤ (2 : ℝ) ^ a := by
    have h := initial_a (P := P) (w := 0) (by simp [P]) hm hg hg1 le_rfl
    have : logb 2 M ≤ a := by linarith [logb_nonneg (b := 2) (by norm_num) hm]
    calc M = (2 : ℝ) ^ logb 2 M := (rpow_logb (by norm_num) (by norm_num) hM0).symm
      _ ≤ (2 : ℝ) ^ a := rpow_le_rpow_of_exponent_le (by norm_num) this
  -- covering
  have cover : Covered f M := by
    intro x
    obtain ⟨i, hi, hVi⟩ : ∃ i, 0 < μ i ∧ V i x = 1 := by
      by_contra! bad
      have h : (∑ i, μ i * V i x) ≤ 0 := by
        apply sum_nonpos
        intro i _
        rcases bit i x with e | e
        · simp [e]
        rw [e, mul_one]
        exact le_of_not_gt fun h => (bad i h) e
      exact (not_le_of_gt hg) ((gap x).trans h)
    exact ⟨V i, hVi, bit i, sparse i hi⟩
  -- the initial law
  choose A B Φ hV using width
  set ι' := {i // 0 < μ i}
  set Z := ∑ i : ι', μ i with hZ
  have hZ1 : Z ≤ 1 := by
    have := sum_pos_weights μ hμ0 (fun _ => 1)
    simp only [mul_one] at this
    rw [hZ, this]; exact hμ1
  have hZγ : γ ≤ Z := by
    have h := gap 0
    have e := sum_pos_weights μ hμ0 (fun i => V i 0)
    rw [← e] at h
    refine h.trans (sum_le_sum fun i _ => ?_)
    rcases bit i.1 0 with e | e <;> rw [e] <;> linarith [hμ0 i.1]
  have hZ0 : 0 < Z := lt_of_lt_of_le hg hZγ
  set e := Fintype.equivFin ι'
  let ν0 : Law n :=
    { Ω := Fin (Fintype.card ι')
      p := fun j => μ (e.symm j) / Z
      nonneg := fun j => div_nonneg (hμ0 _) hZ0.le
      total := by
        rw [← sum_div, div_eq_one_iff_eq hZ0.ne', hZ]
        exact Equiv.sum_comp e.symm (fun i : ι' => μ i)
      T := fun j => Aux.ofTest f (V (e.symm j)) (A (e.symm j)) }
  have hν0valid : ∀ j, (ν0.T j).Valid f := fun j =>
    Aux.ofTest_valid f _ _ (B (e.symm j)) (Φ (e.symm j)) (hV (e.symm j))
  have hν0dim : ∀ j, (dim (ν0.T j).U : ℝ) ≤ w := fun j => by
    exact_mod_cast Aux.ofTest_dim f (V (e.symm j)) (A (e.symm j))
  have hν0card : ∀ j, ((ν0.T j).S.card : ℝ) ≤ M := fun j => sparse _ (e.symm j).2
  have hν0fail : ∀ x, ν0.failP x ≤ 1 - γ := by
    intro x
    have hf : ∀ i, fails (Aux.ofTest f (V i) (A i)) x = 1 - V i x := by
      intro i
      rcases bit i x with h | h
      · rw [fails_of_not_acc (show ¬ (V i x = 1) by rw [h]; norm_num), h]; norm_num
      · rw [fails_of_acc (show V i x = 1 from h), h]; norm_num
    have e1 : ν0.failP x = (∑ i : ι', μ i * (1 - V i x)) / Z := by
      show ∑ j, μ (e.symm j) / Z * fails (Aux.ofTest f (V (e.symm j)) (A (e.symm j))) x = _
      rw [sum_div]
      exact (Equiv.sum_comp e.symm (fun i : ι' => μ i / Z *
        fails (Aux.ofTest f (V i) (A i)) x)).trans (sum_congr rfl fun i _ => by rw [hf]; ring)
    have e2 : ∑ i : ι', μ i * (1 - V i x) = Z - ∑ i, μ i * V i x := by
      rw [← sum_pos_weights μ hμ0 (fun i => V i x), hZ, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e1, e2, sub_div, div_self hZ0.ne']
    have : γ ≤ (∑ i, μ i * V i x) / Z := by
      rw [le_div_iff₀ hZ0]; nlinarith [gap x]
    linarith
  set ν := ν0.disjPow t
  have htpos : 32 * a / γ ≤ (t : ℝ) := by
    rw [ht, ha, show 32 * (2 * P) / γ = 64 * P / γ by ring]; exact Nat.le_ceil _
  have hcard : ∀ ω, ((ν.T ω).S.card : ℝ) ≤ (2 : ℝ) ^ a := by
    intro ω
    refine (Law.disjPow_card ν0 t hν0card ω).trans ?_
    refine initial_list (P := P) (w := 0) (by simp [P]) hP10 hm hg hg1 le_rfl ?_
    have := Nat.ceil_lt_add_one (show 0 ≤ 64 * P / γ by positivity)
    rw [ht]; linarith
  have hfail : ∀ x, ν.failP x ≤ (2 : ℝ) ^ (-(32 * a)) := by
    intro x
    rw [Law.disjPow_failP]
    refine le_trans (pow_le_pow_left₀ (ν0.failP_nonneg x) (hν0fail x) t) ?_
    exact initial_miss hg hg1 ha0.le htpos
  have hgood : ν.Good f a (t * w) :=
    ⟨Law.disjPow_valid ν0 t hν0valid, Law.disjPow_dim ν0 t hν0dim, hcard, hfail⟩
  -- the invariants
  have h2 : 1024 * ((t : ℝ) * w) ≤ logb 2 (sp f) := by linarith
  have ht32 : 32 * a ≤ (t : ℝ) := by
    have : 32 * a ≤ 32 * a / γ := by rw [le_div_iff₀ hg]; nlinarith
    linarith
  have h3 : 2 * a < logb 2 (sp f) := by
    have : (t : ℝ) ≤ t * w := by nlinarith
    nlinarith
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((t : ℝ) * w / a) (by norm_num : (1 : ℝ) < 32)
  exact iterate hm N n f a (t * w) ν ha10 hMa nz cover hgood h2 h3
    (by rw [div_lt_iff₀ ha0] at hN; linarith)

end

end AffineCoverRank.Flats

#print axioms AffineCoverRank.Flats.list_bound_nowhere
#print axioms AffineCoverRank.Flats.intersection
#print axioms AffineCoverRank.Flats.resample
