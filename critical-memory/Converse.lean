module
public import Source

@[expose] public section

namespace CriticalMemory
noncomputable section

open Real

variable {S : Type} (p : Source) (T : Machine S)

/-! Work on the observed alphabet (erasure or revealed bit). Under the reference law
an unerased bit is fair. The likelihood of each candidate state is a density on
this common space, even though states reached on the true path need not be observable. -/

private abbrev Trace := List (Option Bool)

private def observe : ℕ → S → Word → Trace
  | 0, _, _ => []
  | _+1, _, [] => []
  | n+1, s, x :: xs =>
    (if x.2 then some (x.1 ^^ (T n).1 s) else none) :: observe n ((T n).2 s x.1) xs

private def refMean : ℕ → (Trace → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => (1 - p.r) * refMean n (fun ys => f (none :: ys)) +
      (p.r / 2) * (refMean n (fun ys => f (some false :: ys)) +
        refMean n (fun ys => f (some true :: ys)))

private lemma ref_add (n : ℕ) (f g : Trace → ℝ) :
    refMean p n (fun ys => f ys + g ys) = refMean p n f + refMean p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [refMean, ih]; ring

private lemma ref_mul (n : ℕ) (a : ℝ) (f : Trace → ℝ) :
    refMean p n (fun ys => a * f ys) = a * refMean p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [refMean, ih]; ring

private lemma ref_drop (n : ℕ) (f : Trace → ℝ) :
    refMean p (n+1) (fun ys => f ys.tail) = refMean p n f := by
  simp only [refMean, List.tail_cons]; ring

private lemma ref_sum (n : ℕ) (A : Finset S) (f : S → Trace → ℝ) :
    refMean p n (fun ys => ∑ t ∈ A, f t ys) = ∑ t ∈ A, refMean p n (f t) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using ref_mul p n 0 (fun _ => 0)
  | @insert t A ht ih => simp only [Finset.sum_insert ht, ref_add, ih]

private def boost (b : Bool) : Option Bool → ℝ
  | none => 1
  | some y => if b = y then 2 else 0

private def density : ℕ → S → Trace → ℝ
  | 0, _, _ => 1
  | _+1, _, [] => 1
  | n+1, t, y :: ys => ∑ b : Bool, wt p b * boost (b ^^ (T n).1 t) y *
      density n ((T n).2 t b) ys

private lemma density_like (n : ℕ) (s t : S) (xs : Word) :
    density p T n t (observe T n s xs) = like p T n s t xs := by
  induction n generalizing s t xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs => cases x with
      | mk b r => cases r <;> simp [observe, density, like, boost, ih]

private lemma density_pos (n : ℕ) (t : S) (ys : Trace) : 0 < density p T n t ys := by
  induction n generalizing t ys with
  | zero => simp [density]
  | succ n ih =>
    cases ys with
    | nil => simp [density]
    | cons y ys =>
      have h₀ := wt_pos p false
      have h₁ := wt_pos p true
      have h₂ := ih ((T n).2 t false) ys
      have h₃ := ih ((T n).2 t true) ys
      rcases y with _ | (_ | _) <;> cases e : (T n).1 t <;>
        simp [density, boost, e] <;> positivity

private lemma change_law (n : ℕ) (s : S) (f : Trace → ℝ) :
    expect p n (fun xs => f (observe T n s xs)) =
      refMean p n (fun ys => density p T n s ys * f ys) := by
  induction n generalizing s f with
  | zero => simp [expect, observe, density, refMean]
  | succ n ih =>
    have ih' (t : S) (y : Option Bool) := ih t (fun ys => f (y :: ys))
    simp only [expect, observe, ih', refMean, density, Fintype.sum_bool, add_mul, mul_assoc,
      ref_add, ref_mul]
    cases (T n).1 s <;> simp [mean, Fintype.sum_prod_type, mass, boost] <;> ring

private lemma ref_density (n : ℕ) (s : S) : refMean p n (density p T n s) = 1 := by
  simpa using (change_law p T n s (fun _ => 1)).symm

variable [Fintype S]

/-! Discounted mixture of later suffix densities. Starting at the next position
costs exp(-h) for each candidate state. Continuing to wait costs a discount
exp(-δ). The terminal component is δ rather than the sum over states. -/

private def mixture (h δ : ℝ) : ℕ → Trace → ℝ
  | 0, _ => δ
  | n+1, ys => exp (-δ) * (mixture h δ n ys.tail +
      exp (-h) * ∑ t : S, density p T n t ys.tail)

private lemma mixture_pos (h δ : ℝ) (hd : 0 < δ) (n : ℕ) (ys : Trace) :
    0 < mixture p T h δ n ys := by
  induction n generalizing ys with
  | zero => exact hd
  | succ n ih =>
    rw [mixture]
    exact mul_pos (exp_pos _) (add_pos_of_pos_of_nonneg (ih _) (mul_nonneg (exp_pos _).le
      (Finset.sum_nonneg fun t _ => (density_pos p T n t _).le)))

private lemma ref_mixture (h δ : ℝ) (hd : 0 < δ)
    (hw : exp (-h) * Fintype.card S = δ * δ) (n : ℕ) :
    refMean p n (mixture p T h δ n) ≤ δ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    let f := fun zs : Trace => exp (-δ) * (mixture p T h δ n zs +
        exp (-h) * ∑ t : S, density p T n t zs)
    change refMean p (n+1) (fun ys => f ys.tail) ≤ δ
    rw [ref_drop p n f]
    unfold f
    rw [ref_mul, ref_add, ref_mul, ref_sum]
    simp only [ref_density, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hw]
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp δ) hd.le]

private lemma ratio_mean (h δ : ℝ) (hd : 0 < δ)
    (hw : exp (-h) * Fintype.card S = δ * δ) (n : ℕ) (s : S) :
    expect p n (fun xs => mixture p T h δ n (observe T n s xs) / like p T n s s xs) ≤ δ := by
  simp_rw [← density_like]
  rw [change_law p T n s (fun ys => mixture p T h δ n ys / density p T n s ys)]
  simp_rw [mul_div_cancel₀ _ (density_pos p T n s _).ne']
  exact ref_mixture p T h δ hd hw n

/-! The dynamic potential is the larger of the current log-likelihood less
the buffer, and the log-mixture capped at the current log-likelihood. The
cost of this cap is bounded by the ratio of the two densities. -/

private def value (c L R : ℝ) := max (L - c) (min L R)

private lemma value_step {h δ c a L L' R R' : ℝ}
    (hh : 0 ≤ h) (hd : 0 ≤ δ) (ha : a + L' ≤ L)
    (hr : R' ≤ R + δ) (hl : L' - h ≤ R + δ) :
    max 0 (a - c) + value (clip h (c - a)) L' R' ≤ value c L R + δ + exp (R - L) := by
  have hc : L - c ≤ value c L R := le_max_left _ _
  have he := (exp_pos (R - L)).le
  have hb : R - exp (R - L) ≤ value c L R := by
    apply le_max_of_le_right
    exact le_min (by linarith [add_one_le_exp (R - L)]) (by linarith)
  rcases le_total c a with hca | hca
  · have hv : value (clip h (c - a)) L' R' ≤ L' := by
      have hclip : 0 ≤ clip h (c - a) := le_min hh (le_max_left _ _)
      exact max_le (by linarith) (min_le_left _ _)
    rw [max_eq_right (sub_nonneg.mpr hca)]
    linarith
  · rw [max_eq_left (sub_nonpos.mpr hca), zero_add, value, clip,
        max_eq_right (sub_nonneg.mpr hca)]
    apply max_le
    · rcases le_total h (c - a) with hm | hm
      · rw [min_eq_left hm]; linarith
      · rw [min_eq_right hm]; linarith
    · linarith [min_le_right L' R']

omit [Fintype S] in
private lemma like_pos (n : ℕ) (s t : S) (xs : Word) : 0 < like p T n s t xs := by
  rw [← density_like]
  exact density_pos p T n t _

omit [Fintype S] in
private lemma true_step (n : ℕ) (s : S) (x : Letter) (xs : Word) :
    z p x + log (like p T n ((T n).2 s x.1) ((T n).2 s x.1) xs) ≤
      log (like p T (n+1) s s (x :: xs)) := by
  rw [z, ← log_mul (fac_pos p x).ne' (like_pos p T n _ _ xs).ne', like]
  apply log_le_log (mul_pos (fac_pos p x) (like_pos p T n _ _ xs))
  let f (b : Bool) := wt p b *
    (if x.2 then (if (b ^^ (T n).1 s) = (x.1 ^^ (T n).1 s) then 2 else 0) else 1) *
    like p T n ((T n).2 s x.1) ((T n).2 s b) xs
  have hf (b : Bool) (_ : b ∈ Finset.univ) : 0 ≤ f b := by
    apply mul_nonneg _ (like_pos p T n _ _ xs).le
    apply mul_nonneg (wt_pos p b).le
    split_ifs <;> norm_num
  simpa only [f, fac, ite_true] using Finset.single_le_sum hf (Finset.mem_univ x.1)

private lemma mixture_step (h δ : ℝ) (hd : 0 < δ) (n : ℕ) (s : S) (ys : Trace)
    (y : Option Bool) :
    max (log (mixture p T h δ n ys)) (log (density p T n s ys) - h) ≤
      log (mixture p T h δ (n+1) (y :: ys)) + δ := by
  have hs := Finset.single_le_sum
    (f := fun t => density p T n t ys)
    (fun t _ => (density_pos p T n t ys).le) (Finset.mem_univ s)
  have hm := mixture_pos p T h δ hd n ys
  have hdens := density_pos p T n s ys
  have hsum := mul_le_mul_of_nonneg_left hs (exp_pos (-h)).le
  have hp := mul_pos (exp_pos (-h)) hdens
  rw [mixture, List.tail_cons, log_mul (exp_pos _).ne' (add_pos hm (hp.trans_le hsum)).ne',
    log_exp, add_comm (-δ), add_assoc, neg_add_cancel, add_zero]
  apply max_le
  · exact log_le_log hm (le_add_of_nonneg_right (hp.trans_le hsum).le)
  · have hex := log_le_log hp (hsum.trans (le_add_of_nonneg_left hm.le))
    rw [log_mul (exp_pos _).ne' hdens.ne', log_exp] at hex
    linarith

private def potential (h δ : ℝ) (n : ℕ) (s : S) (c : ℝ) (xs : Word) :=
  value c (log (like p T n s s xs)) (log (mixture p T h δ n (observe T n s xs)))

private lemma potential_step (h δ : ℝ) (hh : 0 ≤ h) (hd : 0 < δ)
    (n : ℕ) (s : S) (c : ℝ) (x : Letter) (xs : Word) :
    max 0 (z p x - c) + potential p T h δ n ((T n).2 s x.1) (clip h (c - z p x)) xs ≤
      potential p T h δ (n+1) s c (x :: xs) + δ +
        mixture p T h δ (n+1) (observe T (n+1) s (x :: xs)) /
          like p T (n+1) s s (x :: xs) := by
  have hm := mixture_step p T h δ hd n ((T n).2 s x.1)
    (observe T n ((T n).2 s x.1) xs) (if x.2 then some (x.1 ^^ (T n).1 s) else none)
  rw [density_like, max_le_iff] at hm
  have hv := value_step (c := c) hh hd.le (true_step p T n s x xs) hm.1 hm.2
  rw [exp_sub, exp_log (mixture_pos p T h δ hd _ _), exp_log (like_pos p T _ _ _ _)] at hv
  exact hv

private lemma gain_bound (h u : ℝ) (hh : 0 ≤ h) (hu : 0 ≤ u)
    (hw : exp (-h) * Fintype.card S = exp (-u) * exp (-u)) (n : ℕ) (s : S) (c : ℝ) :
    expect p n (gain p h c) ≤ expect p n (potential p T h (exp (-u)) n s c) +
      (u + 2 * n * exp (-u)) := by
  induction n generalizing s c with
  | zero =>
    simp only [expect, gain, potential, value, like, mixture, log_one, log_exp,
      Nat.cast_zero, mul_zero, zero_mul, add_zero, min_eq_right (neg_nonpos.mpr hu)]
    linarith [le_max_right (0 - c) (-u)]
  | succ n ih =>
    let δ := exp (-u)
    let R := fun xs => mixture p T h δ (n+1) (observe T (n+1) s xs) / like p T (n+1) s s xs
    let P := potential p T h δ (n+1) s c
    let E := u + 2 * n * δ
    calc
      _ ≤ expect p (n+1) (fun xs => P xs + δ + R xs + E) := by
        rw [expect, expect]
        apply mean_mono
        intro x
        let t := (T n).2 s x.1
        let c' := clip h (c - z p x)
        let g := max 0 (z p x - c)
        calc
          _ ≤ expect p n (fun xs => g + potential p T h δ n t c' xs + E) := by
            simp only [gain, expect_add, expect_const]
            exact (add_le_add_right (ih t c') g).trans_eq (add_assoc _ _ _).symm
          _ ≤ _ := expect_mono p n fun xs =>
            add_le_add_left (potential_step p T h δ hh (exp_pos _) n s c x xs) E
      _ ≤ _ := by
        simp only [expect_add, expect_const, Nat.cast_succ]
        change expect p (n+1) P + δ + expect p (n+1) R + E ≤
          expect p (n+1) P + (u + 2 * (n + (1 : ℝ)) * δ)
        have hr : expect p (n+1) R ≤ δ := ratio_mean p T h δ (exp_pos _) hw (n+1) s
        unfold E
        linarith

/-- Finite-block converse for every finite-state encoder. No stationarity,
criticality or assumptions on the transitions are needed. -/
theorem converse (n : ℕ) (s : S) (u : ℝ) (hu : 0 ≤ u) :
    expect p n (gain p (log (Fintype.card S) + 2 * u) 0) -
      (u + 2 * n * exp (-u)) ≤ divergence p T n s := by
  have hc : 1 ≤ (Fintype.card S : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨s⟩)
  let h := log (Fintype.card S) + 2 * u
  have hh : 0 ≤ h := add_nonneg (log_nonneg hc) (by positivity)
  have hw : exp (-h) * Fintype.card S = exp (-u) * exp (-u) := by
    rw [← exp_log (show 0 < (Fintype.card S : ℝ) by linarith), ← exp_add, ← exp_add]
    unfold h
    congr 1
    ring
  have hb := gain_bound p T h u hh hu hw n s 0
  have hv : potential p T h (exp (-u)) n s 0 = fun xs => log (like p T n s s xs) := by
    funext xs
    simp only [potential, value, sub_zero, max_eq_left (min_le_left _ _)]
  rw [hv] at hb
  exact sub_le_iff_le_add.mpr hb

end
end CriticalMemory
