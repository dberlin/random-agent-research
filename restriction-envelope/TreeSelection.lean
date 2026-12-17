import TreeAverage

noncomputable section
namespace RestrictionEnvelope.Tree
open Finset
open scoped Classical

variable {Ω ι κ α : Type} [Fintype Ω] [Fintype ι] [Nonempty ι] [DecidableEq ι]
  (w : Ω → ℝ) (X : Ω → ι → Bool)

/-- The secant estimate and nonnegative correlation propagate a lower
bound on the residual fraction to any later admissible doubling. -/
private theorem dyadic_mono (Z : Ω → α) (hw : ∀ x, 0 ≤ w x) {u : ℝ} (hu : 0 < u)
    {i B : ℕ} (hi : i ≤ B) (room : 2^B*u ≤ 1) :
    fraction (residualEntropy w X Z) (2^i*u) ≤ fraction (residualEntropy w X Z) (2^B*u) := by
  induction B, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [pow_succ', mul_assoc] at room ⊢
    have hp : 0 < 2^j*u := by positivity
    have step := correlation_bounds (residualEntropy_empty w X Z)
      (residualEntropy_supermodular w X Z hw) hp room
    exact (ih (by linarith)).trans (by linarith only [step.1, step.2])

variable [Fintype κ] [DecidableEq κ] (L : κ → Ω → α)
  {U u δ a : ℝ} {B N D h : ℕ}

/-- Apply the envelope to every eligible mask, including the empty one. -/
private theorem from_start (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (hu : 0 < u) (hd : 0 < δ) (ha : 0 < a) (room : 2^(B+N)*u ≤ 1)
    (long : 1 < a*(1+δ/2)^N) (A : Finset κ) (hA : (univ \ A).card ≤ D)
    (start : a ≤ fraction (residualEntropy w X (labelTuple L A)) (2^B*u)) :
    ∃ i, B ≤ i ∧ i < B+N ∧ ∃ W : Finset κ, (univ \ W).card ≤ D ∧
      let p := 2^i*u
      (∀ V : Finset κ, (univ \ V).card ≤ D → fraction (residualEntropy w X (labelTuple L V)) p ≤
        fraction (residualEntropy w X (labelTuple L W)) p) ∧
      a ≤ fraction (residualEntropy w X (labelTuple L W)) p ∧
      liveCorrelation w X (labelTuple L W) p ≤ δ * fraction (residualEntropy w X (labelTuple L W)) p := by
  -- Tag the tuple with its fixed mask so all observations have a common codomain.
  let Eligible := {W : Finset κ // (univ \ W).card ≤ D}
  let _ : Nonempty Eligible := ⟨⟨A, hA⟩⟩
  let Z (V : Eligible) (x : Ω) : Σ W : Finset κ, ↥W → α := ⟨V.val, labelTuple L V.val x⟩
  have eq (V : Eligible) : residualEntropy w X (Z V) = residualEntropy w X (labelTuple L V.val) := by
    funext F
    exact conditionalEntropy_equiv w X X _ _ (by simp) (by simp [observation, Z])
  have base : ∃ V, a ≤ fraction (residualEntropy w X (Z V)) (2^B*u) :=
    ⟨⟨A, hA⟩, by rw [eq]; exact start⟩
  have shift (j : ℕ) : 2^j*(2^B*u) = 2^(B+j)*u := by rw [← mul_assoc, ← pow_add, Nat.add_comm]
  obtain ⟨j, hj, W, win, lo, tc⟩ := entropy_envelope_exact w X Z hw hs
    (by positivity) ha hd base (N := N) (by rw [shift]; exact room) long
  refine ⟨B+j, Nat.le_add_right _ _, Nat.add_lt_add_left hj _, W.val, W.property, ?_⟩
  simp only [shift, eq] at win lo
  unfold liveCorrelation at tc ⊢
  simp only [liveMarginals_eq, shift, eq] at tc ⊢
  exact ⟨fun V hV => win ⟨V,hV⟩, lo, tc⟩

/-- The level budget supplies a starting mask during the first `B` scales.
Thereafter the maximizing admissible mask may change at each doubling. -/
theorem selection (T : Levels κ h)
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) (hU : 1 ≤ U)
    (hu : 0 < u) (hd : 0 < δ) (ha : 0 < a) (room : 2^(B+N)*u ≤ 1)
    (long : 1 < a*(1+δ/2)^N) (burn : 3*((h:ℝ)+1)*U < B*a)
    (budget : ((Fintype.card κ : ℝ) * ((Fintype.card ι : ℝ) - entropy w X) +
      sample u univ.toList (fun F => ∑ k, conditionalEntropy w (L k) (frozen X F))) /
        (u * Fintype.card ι) ≤ U)
    (scale : ∀ i < B, let p := 2^i*u; ∃ W : Finset κ, (univ \ W).card ≤ D ∧
      2*a ≤ fraction (residualEntropy w X (labelTuple L W)) p +
        ∑ d, ∑ I ∈ T.atDepth d, liveCorrelation w X (labelTuple L I) p) :
    ∃ i, B ≤ i ∧ i < B+N ∧ ∃ W : Finset κ, (univ \ W).card ≤ D ∧
      let p := 2^i*u
      (∀ V : Finset κ, (univ \ V).card ≤ D → fraction (residualEntropy w X (labelTuple L V)) p ≤
        fraction (residualEntropy w X (labelTuple L W)) p) ∧
      a ≤ fraction (residualEntropy w X (labelTuple L W)) p ∧
      liveCorrelation w X (labelTuple L W) p ≤ δ * fraction (residualEntropy w X (labelTuple L W)) p := by
  have roomB : 2^B*u ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right B N)) hu.le).trans room
  let cost (i : ℕ) := ∑ d, ∑ I ∈ T.atDepth d, liveCorrelation w X (labelTuple L I) (2^i*u)
  have total : ∑ i ∈ range B, cost i ≤ 2*((h:ℝ)+1)*U :=
    tree_charge w X L hw hs hu roomB T.atDepth (fun _ => id) T.disjoint T.filled budget
  have cheap : ∃ i < B, cost i < a := by
    by_contra! he
    have lower : (B:ℝ)*a ≤ ∑ i ∈ range B, cost i := by
      simpa using sum_le_sum (s := range B) (fun i hi => he i (mem_range.mp hi))
    have pos : 0 ≤ ((h:ℝ)+1)*U := mul_nonneg (by positivity) (by linarith)
    linarith only [lower, total, pos, burn]
  obtain ⟨i, hi, hc⟩ := cheap
  obtain ⟨A, hA, hstart⟩ := scale i hi
  change 2*a ≤ fraction (residualEntropy w X (labelTuple L A)) (2^i*u) + cost i at hstart
  apply from_start w X L hw hs hu hd ha room long A hA
  exact le_trans (by linarith only [hstart, hc]) (dyadic_mono w X (labelTuple L A) hw hu hi.le roomB)

/-- When all labels may be omitted, the initial word deficit alone suffices.
At the end of the first interval it costs at most half the expected live count. -/
theorem selection_empty [Nonempty κ]
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) (hU : 1 ≤ U)
    (hu : 0 < u) (hd : 0 < δ) (ha : 0 < a) (room : 2^(B+N)*u ≤ 1)
    (long : 1 < a*(1+δ/2)^N) (burn : 3*((h:ℝ)+1)*U < B*a)
    (budget : ((Fintype.card κ : ℝ) * ((Fintype.card ι : ℝ) - entropy w X) +
      sample u univ.toList (fun F => ∑ k, conditionalEntropy w (L k) (frozen X F))) /
        (u * Fintype.card ι) ≤ U)
    (omitAll : Fintype.card κ ≤ D) (half : a ≤ 1/2) :
    ∃ i, B ≤ i ∧ i < B+N ∧ ∃ W : Finset κ, (univ \ W).card ≤ D ∧
      let p := 2^i*u
      (∀ V : Finset κ, (univ \ V).card ≤ D → fraction (residualEntropy w X (labelTuple L V)) p ≤
        fraction (residualEntropy w X (labelTuple L W)) p) ∧
      a ≤ fraction (residualEntropy w X (labelTuple L W)) p ∧
      liveCorrelation w X (labelTuple L W) p ≤ δ * fraction (residualEntropy w X (labelTuple L W)) p := by
  apply from_start w X L hw hs hu hd ha room long ∅ (by simpa using omitAll)
  have roomB : 2^B*u ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right B N)) hu.le).trans room
  have hu' : u ≤ 1 :=
    (le_mul_of_one_le_left hu.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans roomB
  have pos : 0 < u * Fintype.card ι := mul_pos hu (by exact_mod_cast Fintype.card_pos)
  have cost : 0 ≤ sample u univ.toList (fun F => ∑ k, conditionalEntropy w (L k) (frozen X F)) := by
    rw [← sample_const (univ : Finset ι).toList u 0]
    apply sample_mono hu.le hu'
    exact fun F => sum_nonneg fun k _ => conditionalEntropy_nonneg w _ _ hw
  let d := (Fintype.card ι : ℝ) - entropy w X
  have d0 : 0 ≤ d := by
    have base := entropy_frozen_le w X hw hs ∅
    rw [show frozen X ∅ = X by funext ω j; simp [frozen]] at base
    exact sub_nonneg.mpr (by simpa using base)
  have deficit : d ≤ U * (u * Fintype.card ι) := by
    have one : (1:ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos (α := κ)
    exact (le_mul_of_one_le_left d0 one).trans
      ((le_add_of_nonneg_right cost).trans ((div_le_iff₀ pos).mp budget))
  have small : U ≤ (2:ℝ)^B / 2 := by
    have power : (B:ℝ) < 2^B := by exact_mod_cast Nat.lt_two_pow_self (n := B)
    have hu0 : 0 ≤ U := by linarith
    linarith only [burn, power, mul_nonneg (Nat.cast_nonneg (α := ℝ) h) hu0, hu0,
      mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α := ℝ) B)]
  have point (F : Finset ι) : (F.card:ℝ) - d ≤ residualEntropy w X (labelTuple L ∅) F := by
    have label := conditionalEntropy_tuple_le_sum w L (frozen X F) hw ∅
    rw [sum_empty] at label
    have bound := residualEntropy_deficit w X (labelTuple L ∅) hw hs F
    unfold d
    linarith only [bound, label]
  have avg := sample_mono (by positivity) roomB univ.toList point
  rw [sample_sub, sample_card, sample_const] at avg
  apply half.trans
  unfold fraction
  apply (le_div_iff₀ (mul_pos (by positivity) (by exact_mod_cast Fintype.card_pos))).mpr
  exact le_trans (by linarith only [deficit.trans (mul_le_mul_of_nonneg_right small pos.le)]) avg

#print axioms selection
#print axioms selection_empty
end RestrictionEnvelope.Tree
