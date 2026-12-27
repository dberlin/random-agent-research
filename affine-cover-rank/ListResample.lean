import ListLaw

/-!
# Lemma 21 (resampling), nowhere-zero case

* `Covered g M`: every point is fired by a `0/1` function `V` with `sp(g V) ≤ M`; `Covered.pull`.
* `slice_of`: for every scope `D` some slice of `D` (an affine pullback along the inclusion of
  `D^⊥`) keeps `sp g ≤ 4^dim D · sp(g|_Z)` (Section 8.1, from `restrict_flat`).
* `score`, `capture`: the slice choice maximizing `E dim(U ∩ D) - λ dim D` and the capture
  inequality `E dim(πU ∩ T) ≤ λ dim T` on the slice.
* `resample`: Lemma 21.
-/

namespace AffineCoverRank.Flats

open Finset Module Classical Real

noncomputable section

variable {m n : ℕ}

/-- The covering hypothesis used in Lemmas 20 and 21 (nowhere-zero case). -/
def Covered (g : Cube m → ℝ) (M : ℝ) : Prop :=
  ∀ x, ∃ V : Cube m → ℝ, V x = 1 ∧ (∀ y, V y = 0 ∨ V y = 1) ∧ (sp (g * V) : ℝ) ≤ M

lemma Covered.pull {g : Cube m → ℝ} {M : ℝ} (h : Covered g M) (L : Cube n →ₗ[ZMod 2] Cube m)
    (b : Cube m) : Covered (fun y => g (L y + b)) M := by
  intro y
  obtain ⟨V, hV1, hV01, hVsp⟩ := h (L y + b)
  refine ⟨fun y' => V (L y' + b), hV1, fun y' => hV01 _, ?_⟩
  have e : (fun y => g (L y + b)) * (fun y' => V (L y' + b)) = fun y => (g * V) (L y + b) := by
    funext y; simp only [Pi.mul_apply]
  have h2 : sp ((fun y => g (L y + b)) * (fun y' => V (L y' + b))) ≤ sp (g * V) := by
    rw [e]; exact sp_affine (g * V) L b
  exact (Nat.cast_le.mpr h2).trans hVsp

/-- Some slice of every scope keeps most of the sparsity. -/
lemma slice_of (g : Cube m → ℝ) (D : Space m) :
    ∃ b : Cube m, sp g ≤ 4 ^ dim D * sp (fun y => g (inc (perp D) y + b)) := by
  obtain ⟨A, a, hA, -, -, hsp⟩ := restrict_flat g D
  obtain ⟨Linv, hLinv⟩ := (inc (perp D)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (inc_inj _))
  have hAB : ∀ x, inc (perp D) ((Linv.comp A) x) = A x := by
    intro x
    have hx : A x ∈ LinearMap.range (inc (perp D)) := by
      rw [inc_range, ← hA]; exact ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hx
    rw [LinearMap.comp_apply, ← hy, ← LinearMap.comp_apply Linv, hLinv, LinearMap.id_apply]
  refine ⟨a, hsp.trans (Nat.mul_le_mul_left _ ?_)⟩
  have h := sp_affine (fun y => g (inc (perp D) y + a)) (Linv.comp A) 0
  have e : (fun x => g (A x + a)) =
      fun x => (fun y => g (inc (perp D) y + a)) ((Linv.comp A) x + 0) := by
    funext x
    show g (A x + a) = g (inc (perp D) ((Linv.comp A) x + 0) + a)
    rw [add_zero, hAB]
  exact (le_of_eq (congrArg sp e)).trans h

/-- The objective of the slice choice. -/
def score (ν : Law m) (lam : ℝ) (D : Space m) : ℝ :=
  ∑ ω, ν.p ω * (dim ((ν.T ω).U ⊓ D) : ℝ) - lam * dim D

/-- **Capture.** If `D` maximizes the score, then on the slice the restricted scopes satisfy
`E dim(πU ∩ T) ≤ λ dim T` for every subspace `T`. -/
lemma capture (ν : Law m) (lam : ℝ) (D : Space m) (hmax : ∀ D', score ν lam D' ≤ score ν lam D)
    (T' : Space (dim (perp D))) :
    ∑ ω, ν.p ω * (dim ((ν.T ω).U.map (tr (inc (perp D))) ⊓ T') : ℝ) ≤ lam * dim T' := by
  set L := inc (perp D)
  have hk : LinearMap.ker (tr L) = D := perp_perp D
  have hs : Function.Surjective (tr L) := tr_surj L (inc_inj _)
  set D' := T'.comap (tr L)
  have hdim : (dim T' : ℝ) = dim D' - dim D := by
    have e := rank_transfer (tr L) ⊤ T'
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr hs, top_inf_eq, top_inf_eq, top_inf_eq,
      hk] at e
    exact e
  have hω : ∀ ω, (dim ((ν.T ω).U.map (tr L) ⊓ T') : ℝ) =
      dim ((ν.T ω).U ⊓ D') - dim ((ν.T ω).U ⊓ D) := by
    intro ω
    have e := rank_transfer (tr L) (ν.T ω).U T'
    rw [hk] at e
    exact e
  have h := hmax D'
  unfold score at h
  simp_rw [hω, mul_sub, sum_sub_distrib]
  rw [hdim]
  linarith

lemma markov_ite {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    {θ : ℝ} (hθ : 0 < θ) : ∑ ω, (if θ ≤ q ω then p ω else 0) ≤ (∑ ω, p ω * q ω) / θ := by
  rw [← sum_filter]
  exact markov_finset univ p q (fun ω _ => hp ω) (fun ω _ => hq ω) hθ

lemma logb_four_pow_mul {k s : ℕ} (hs : 0 < s) :
    logb 2 ((4 ^ k * s : ℕ) : ℝ) = 2 * k + logb 2 s := by
  push_cast
  rw [logb_mul (by positivity) (by exact_mod_cast hs.ne'), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
    ← pow_mul, logb_pow, logb_self_eq_one (by norm_num)]
  push_cast; ring

/-- **Lemma 21 (resampling), nowhere-zero case.** -/
theorem resample (g : Cube m → ℝ) {a M d : ℝ} (ha : 10 ≤ a) (hM0 : 0 ≤ M)
    (hM : M ≤ (2 : ℝ) ^ a) (nz : ∀ x, g x ≠ 0) (cover : Covered g M)
    (hl : 0 < logb 2 (sp g)) (hd : 0 < d) (ν : Law m) (hν : ν.Good g a d) :
    ∃ (n : ℕ) (L : Cube n →ₗ[ZMod 2] Cube m) (b : Cube m) (ν' : Law n),
      3 * logb 2 (sp g) / 4 ≤ logb 2 (sp (fun y => g (L y + b))) ∧
      ν'.Good (fun y => g (L y + b)) (4 * a) (128 * d ^ 2 / logb 2 (sp g)) := by
  set ℓ := logb 2 (sp g) with hℓ
  set lam := 8 * d / ℓ with hlam
  have hlam0 : 0 < lam := by positivity
  -- slice choice
  obtain ⟨D, -, hD⟩ := exists_max_image (univ : Finset (Space m)) (score ν lam) ⟨⊥, mem_univ _⟩
  have hmax : ∀ D', score ν lam D' ≤ score ν lam D := fun D' => hD D' (mem_univ _)
  have hdimD : (dim D : ℝ) ≤ ℓ / 8 := by
    have h0 : score ν lam ⊥ = 0 := by simp [score]
    have h1 := hmax ⊥
    rw [h0] at h1
    unfold score at h1
    have h2 : ∑ ω, ν.p ω * (dim ((ν.T ω).U ⊓ D) : ℝ) ≤ d := by
      calc ∑ ω, ν.p ω * (dim ((ν.T ω).U ⊓ D) : ℝ) ≤ ∑ ω, ν.p ω * d := by
            refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (ν.nonneg ω)
            have : dim ((ν.T ω).U ⊓ D) ≤ dim (ν.T ω).U := Submodule.finrank_mono inf_le_left
            exact (by exact_mod_cast this : (dim ((ν.T ω).U ⊓ D) : ℝ) ≤ dim (ν.T ω).U).trans
              (hν.dim_le ω)
        _ = d := by rw [← sum_mul, ν.total, one_mul]
    have h3 : lam * dim D ≤ d := by linarith
    rw [hlam, div_mul_eq_mul_div, div_le_iff₀ hl] at h3
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  -- the slice
  set L := inc (perp D)
  obtain ⟨b, hsp⟩ := slice_of g D
  set g' : Cube (dim (perp D)) → ℝ := fun y => g (L y + b) with hg'
  have hspg : 0 < sp g := by
    rcases Nat.eq_zero_or_pos (sp g) with h | h
    · rw [hℓ, h] at hl; simp at hl
    · exact h
  have hspg' : 0 < sp g' := by
    rcases Nat.eq_zero_or_pos (sp g') with h | h
    · rw [show sp (fun y => g (inc (perp D) y + b)) = sp g' from rfl, h, mul_zero] at hsp; omega
    · exact h
  have hl' : 3 * ℓ / 4 ≤ logb 2 (sp g') := by
    have h1 : ℓ ≤ logb 2 ((4 ^ dim D * sp g' : ℕ) : ℝ) :=
      logb_le_logb_of_le (by norm_num) (by exact_mod_cast hspg) (by exact_mod_cast hsp)
    rw [logb_four_pow_mul hspg'] at h1
    linarith
  -- the restricted law and the capture inequality
  set ν1 := ν.pull L b
  have h1 : ν1.Good g' a d := hν.pull L b
  have cap : ∀ T' : Space (dim (perp D)),
      ∑ ω, ν1.p ω * (dim ((ν1.T ω).U ⊓ T') : ℝ) ≤ lam * dim T' := capture ν lam D hmax
  have nz' : ∀ y, g' y ≠ 0 := fun y => nz _
  have cover' : Covered g' M := cover.pull L b
  -- pairs
  set θ : ℝ := (2 : ℝ) ^ (-(4 * a)) with hθ
  have hint : ∀ ω : ν1.Ω × ν1.Ω, ∃ S : Finset (Cube (dim (perp D))),
      (S.card : ℝ) ≤ (2 : ℝ) ^ (2 * a) ∧ (Aux.meet (ν1.T ω.1) (ν1.T ω.2) θ S).Valid g' :=
    fun ω => intersection g' ha hM0 hM nz' cover' _ _ (h1.valid _) (h1.valid _)
      (h1.card_le _) (h1.card_le _)
  choose Sel hSelc hSelv using hint
  set Tp : ν1.Ω × ν1.Ω → Aux (dim (perp D)) := fun ω => Aux.meet (ν1.T ω.1) (ν1.T ω.2) θ (Sel ω)
  set θJ : ℝ := 16 * d ^ 2 / ℓ with hθJ
  have hθJ0 : 0 < θJ := by positivity
  set J : ν1.Ω × ν1.Ω → Prop := fun ω => (dim ((ν1.T ω.1).U ⊓ (ν1.T ω.2).U) : ℝ) ≤ θJ with hJ
  set pp : ν1.Ω × ν1.Ω → ℝ := fun ω => ν1.p ω.1 * ν1.p ω.2 with hpp
  have pp0 : ∀ ω, 0 ≤ pp ω := fun ω => mul_nonneg (ν1.nonneg _) (ν1.nonneg _)
  have ppsum : ∑ ω, pp ω = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [hpp, ← mul_sum, ν1.total, mul_one]
  set PJ := ∑ ω ∈ univ.filter J, pp ω with hPJ
  -- `Pr[J] ≥ 1/2` by Markov's inequality and the capture inequality
  have hPJ2 : 1 / 2 ≤ PJ := by
    have hnot : ∑ ω, (if J ω then 0 else pp ω) ≤ 1 / 2 := by
      have hle : ∀ ω, (if J ω then 0 else pp ω) ≤
          if θJ ≤ (dim ((ν1.T ω.1).U ⊓ (ν1.T ω.2).U) : ℝ) then pp ω else 0 := by
        intro ω
        by_cases hj : J ω
        · simp only [hj, ↓reduceIte]; split <;> simp [pp0]
        · have hj' : θJ ≤ (dim ((ν1.T ω.1).U ⊓ (ν1.T ω.2).U) : ℝ) := le_of_lt (not_le.mp hj)
          simp only [hj, hj', ↓reduceIte]
          exact le_rfl
      refine (sum_le_sum fun ω _ => hle ω).trans ?_
      rw [Fintype.sum_prod_type, sum_comm]
      calc ∑ y, ∑ x, (if θJ ≤ (dim ((ν1.T x).U ⊓ (ν1.T y).U) : ℝ) then ν1.p x * ν1.p y else 0)
          = ∑ y, ν1.p y * ∑ x,
              (if θJ ≤ (dim ((ν1.T x).U ⊓ (ν1.T y).U) : ℝ) then ν1.p x else 0) := by
            refine sum_congr rfl fun y _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun x _ => ?_
            split <;> ring
        _ ≤ ∑ y, ν1.p y * (1 / 2) := by
            refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (ν1.nonneg y)
            refine (markov_ite _ _ ν1.nonneg (fun x => by positivity) hθJ0).trans ?_
            rw [div_le_iff₀ hθJ0]
            have hc := cap (ν1.T y).U
            have hdy := h1.dim_le y
            calc ∑ x, ν1.p x * (dim ((ν1.T x).U ⊓ (ν1.T y).U) : ℝ) ≤ lam * dim (ν1.T y).U := hc
              _ ≤ lam * d := mul_le_mul_of_nonneg_left hdy hlam0.le
              _ = 1 / 2 * θJ := by rw [hlam, hθJ]; field_simp; ring
        _ = 1 / 2 := by rw [← sum_mul, ν1.total, one_mul]
    have hsplit : ∑ ω, pp ω = PJ + ∑ ω, (if J ω then 0 else pp ω) := by
      rw [hPJ, sum_filter, ← sum_add_distrib]
      exact sum_congr rfl fun ω _ => by split <;> ring
    linarith
  have hPJ0 : 0 < PJ := by linarith
  -- failure of a pair
  have hfrac : ∀ z, ∀ ω : ν1.Ω × ν1.Ω, fails (Tp ω) z ≤
      (if θ ≤ frac (fun x => ¬ (ν1.T ω.1).acc x) z (perp (ν1.T ω.2).U) then 1 else 0) +
      (if θ ≤ frac (fun x => ¬ (ν1.T ω.2).acc x) z (perp (ν1.T ω.1).U) then 1 else 0) := by
    intro z ω
    have eA := frac_meet_left (ν1.T ω.1).U (ν1.T ω.2).U (fun x => ¬ (ν1.T ω.1).acc x)
      (fun x y h => not_congr ((h1.valid ω.1).1 x y h)) z
    have eB := frac_meet_left (ν1.T ω.2).U (ν1.T ω.1).U (fun x => ¬ (ν1.T ω.2).acc x)
      (fun x y h => not_congr ((h1.valid ω.2).1 x y h)) z
    rw [inf_comm] at eB
    by_cases hacc : (Tp ω).acc z
    · rw [fails_of_acc hacc]
      positivity
    · rw [fails_of_not_acc hacc]
      have : ¬ (frac (fun x => ¬ (ν1.T ω.1).acc x) z (perp ((ν1.T ω.1).U ⊓ (ν1.T ω.2).U)) < θ ∧
          frac (fun x => ¬ (ν1.T ω.2).acc x) z (perp ((ν1.T ω.1).U ⊓ (ν1.T ω.2).U)) < θ) :=
        hacc
      rw [eA, eB, not_and_or, not_lt, not_lt] at this
      rcases this with h | h
      · simp only [h, ↓reduceIte]; split <;> norm_num
      · simp only [h, ↓reduceIte]; split <;> norm_num
  have hε : (2 : ℝ) ^ (-(32 * a)) / θ = (2 : ℝ) ^ (-(28 * a)) := by
    rw [hθ, ← rpow_sub (by norm_num)]; ring_nf
  have hθ0 : 0 < θ := by positivity
  have hpairA : ∀ z, ∑ ω, pp ω *
      (if θ ≤ frac (fun x => ¬ (ν1.T ω.1).acc x) z (perp (ν1.T ω.2).U) then 1 else 0) ≤
      (2 : ℝ) ^ (-(28 * a)) := by
    intro z
    rw [Fintype.sum_prod_type, sum_comm]
    calc ∑ y, ∑ x, pp (x, y) *
          (if θ ≤ frac (fun x' => ¬ (ν1.T x).acc x') z (perp (ν1.T y).U) then 1 else 0)
        = ∑ y, ν1.p y * ∑ x,
          (if θ ≤ frac (fun x' => ¬ (ν1.T x).acc x') z (perp (ν1.T y).U) then ν1.p x else 0) := by
          refine sum_congr rfl fun y _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun x _ => ?_
          simp only [hpp]; split <;> ring
      _ ≤ ∑ y, ν1.p y * (2 : ℝ) ^ (-(28 * a)) := by
          refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (ν1.nonneg y)
          refine (markov_ite _ _ ν1.nonneg (fun x => frac_nonneg _ _ _) hθ0).trans ?_
          rw [← hε]
          exact div_le_div_of_nonneg_right (ν1.avg_frac h1.fail_le z _) hθ0.le
      _ = _ := by rw [← sum_mul, ν1.total, one_mul]
  have hpairB : ∀ z, ∑ ω, pp ω *
      (if θ ≤ frac (fun x => ¬ (ν1.T ω.2).acc x) z (perp (ν1.T ω.1).U) then 1 else 0) ≤
      (2 : ℝ) ^ (-(28 * a)) := by
    intro z
    rw [Fintype.sum_prod_type]
    calc ∑ x, ∑ y, pp (x, y) *
          (if θ ≤ frac (fun x' => ¬ (ν1.T y).acc x') z (perp (ν1.T x).U) then 1 else 0)
        = ∑ x, ν1.p x * ∑ y,
          (if θ ≤ frac (fun x' => ¬ (ν1.T y).acc x') z (perp (ν1.T x).U) then ν1.p y else 0) := by
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          simp only [hpp]; split <;> ring
      _ ≤ ∑ x, ν1.p x * (2 : ℝ) ^ (-(28 * a)) := by
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (ν1.nonneg x)
          refine (markov_ite _ _ ν1.nonneg (fun y => frac_nonneg _ _ _) hθ0).trans ?_
          rw [← hε]
          exact div_le_div_of_nonneg_right (ν1.avg_frac h1.fail_le z _) hθ0.le
      _ = _ := by rw [← sum_mul, ν1.total, one_mul]
  -- the conditioned pair law
  let νJ : Law (dim (perp D)) :=
    { Ω := {ω : ν1.Ω × ν1.Ω // J ω}
      p := fun ω => pp ω.1 / PJ
      nonneg := fun ω => div_nonneg (pp0 _) hPJ0.le
      total := by
        rw [← sum_div, div_eq_one_iff_eq hPJ0.ne']
        exact (sum_subtype (p := J) (univ.filter J) (fun ω => by simp) pp).symm
      T := fun ω => Tp ω.1 }
  have hνJfail : ∀ z, νJ.failP z ≤ (2 : ℝ) ^ (2 - 28 * a) := by
    intro z
    have e : νJ.failP z = (∑ ω ∈ univ.filter J, pp ω * fails (Tp ω) z) / PJ := by
      show ∑ ω : {ω // J ω}, pp ω.1 / PJ * fails (Tp ω.1) z = _
      rw [← sum_subtype (p := J) (univ.filter J) (fun ω => by simp)
        (fun ω => pp ω / PJ * fails (Tp ω) z), sum_div]
      exact sum_congr rfl fun ω _ => by ring
    rw [e]
    refine le_trans ?_ (pair_failure (hpairA z) (hpairB z) hPJ2)
    refine div_le_div_of_nonneg_right ?_ hPJ0.le
    calc ∑ ω ∈ univ.filter J, pp ω * fails (Tp ω) z ≤ ∑ ω, pp ω * fails (Tp ω) z :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun ω _ _ => mul_nonneg (pp0 ω) (fails_nonneg _ _)
      _ ≤ ∑ ω, (pp ω * (if θ ≤ frac (fun x => ¬ (ν1.T ω.1).acc x) z (perp (ν1.T ω.2).U)
            then 1 else 0) + pp ω * (if θ ≤ frac (fun x => ¬ (ν1.T ω.2).acc x) z
            (perp (ν1.T ω.1).U) then 1 else 0)) := by
          refine sum_le_sum fun ω _ => ?_
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (hfrac z ω) (pp0 ω)
      _ = _ := sum_add_distrib
  -- amplification
  refine ⟨dim (perp D), L, b, νJ.disjPow 8, hl', ?_, ?_, ?_, ?_⟩
  · exact νJ.disjPow_valid 8 fun ω => hSelv ω.1
  · intro ω
    refine (νJ.disjPow_dim 8 (d := θJ) (fun ω => ω.2) ω).trans (le_of_eq ?_)
    rw [hθJ]; push_cast; ring
  · intro ω
    refine (νJ.disjPow_card 8 (c := (2 : ℝ) ^ (2 * a)) (fun ω => hSelc ω.1) ω).trans ?_
    have := (intersection_arith (w := a) ha hM0 hM le_rfl).2.2.2.2
    push_cast; exact this
  · intro z
    rw [Law.disjPow_failP]
    refine le_trans (pow_le_pow_left₀ (νJ.failP_nonneg z) (hνJfail z) 8) ?_
    exact failure_amplify (by linarith)

end

end AffineCoverRank.Flats
