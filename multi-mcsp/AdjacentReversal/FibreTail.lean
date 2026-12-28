module

public import AdjacentReversal.HistogramTransfer

/-! Theorem 11: the exceptional set may depend on the entire encoding.
Only the multiplicities inside the yes family enter the count. -/

@[expose] public section
namespace Multi.AdjacentReversal
noncomputable section
open Finset Classical
attribute [local instance] tableEq

variable {D : Type} [Fintype D] {r d : ℕ} {η : Bool}

private theorem fibre_sum {X : Type} (Y : Finset X) (f : X → Table D) (s n : ℕ)
    (hn : 4 ≤ n) (hs : s ≤ 2 * n) (hu : Fintype.card D + 1 + s ≤ 4 * n)
    (b : ℝ) (hf : ∀ t, (#{x ∈ Y | f x = t} : ℝ) ≤ (2 : ℝ) ^ b) :
    (#{x ∈ Y | Fits {f x} s} : ℝ) ≤
      (2 : ℝ) ^ ((s : ℝ) * Real.logb 2 n + 30 * (n : ℝ) + b) := by
  let B := Y.filter fun x => Fits {f x} s
  let A := B.image f
  rcases eq_or_ne B.card 0 with h | h
  · change (B.card : ℝ) ≤ _
    rw [h, Nat.cast_zero]; positivity
  have hA : 0 < A.card := card_pos.mpr ((card_pos.mp (Nat.pos_of_ne_zero h)).image f)
  have hlog := counting_single_log_le A s n hn hs hu (by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hx).2) hA
  have hcount : (A.card : ℝ) ≤ (2 : ℝ) ^ ((s : ℝ) * Real.logb 2 n + 30 * (n : ℝ)) := by
    calc
      _ = (2 : ℝ) ^ (Real.logb 2 (A.card : ℝ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr hA)).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
  have hcard : B.card = ∑ t ∈ A, #{x ∈ B | f x = t} :=
    card_eq_sum_card_fiberwise (show Set.MapsTo f B A from fun x hx => mem_image_of_mem f hx)
  change (B.card : ℝ) ≤ _
  rw [hcard, Nat.cast_sum, Real.rpow_add (by norm_num)]
  calc
    _ ≤ ∑ _t ∈ A, (2 : ℝ) ^ b := by
      apply sum_le_sum
      intro t _
      refine le_trans ?_ (hf t)
      exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _)))
    _ = (A.card : ℝ) * (2 : ℝ) ^ b := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)

def fibreCut (n d : ℕ) (ρ : ℝ) : ℝ :=
  B_bound n d - ρ * n - 80081 * n / Real.logb 2 n

/-- For any encoding, not necessarily injective, the exceptional fraction is at most
`2⁻ⁿ`. The input dimension condition is finite and allows any fixed logarithmic factor. -/
theorem bounded_fibre_tail {n : ℕ} (hn : 4 * r + (if η then 6 else 0) = n)
    (hr : 4 ≤ r) (hd : d < n / 6) (hu : Fintype.card D + 1 ≤ 2 * n)
    (f : Finset (Finset (Vertex r η)) → Table D) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : ∀ t, (#{G ∈ familyY r η d | f G = t} : ℝ) ≤ (2 : ℝ) ^ (ρ * n * Real.logb 2 n))
    (s : ℕ) (hs : (s : ℝ) ≤ fibreCut n d ρ) :
    (#{G ∈ familyY r η d | Fits {f G} s} : ℝ) ≤
      ((familyY r η d).card : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
  have hn16 : 16 ≤ n := by omega
  have hl : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
  unfold fibreCut at hs
  have hs' : s ≤ 2 * n := by
    have hB : B_bound n d ≤ 3 * (n : ℝ) / 2 := by
      unfold B_bound
      linarith [le_max_left (0 : ℝ) ((d : ℝ) - (n : ℝ) / 25)]
    have he : (s : ℝ) ≤ 2 * (n : ℝ) := by
      linarith [show 0 ≤ ρ * n by positivity, show (0 : ℝ) ≤ 80081 * n / Real.logb 2 n by positivity]
    exact_mod_cast he
  have hc := fibre_sum (familyY r η d) f s n (by omega) hs' (by omega) _ hf
  have hlow : B_bound n d * Real.logb 2 n - 80050 * (n : ℝ) ≤
      Real.logb 2 ((familyY r η d).card : ℝ) := by
    subst n
    exact familyY_card_lower hr hd
  have hy : 0 < (familyY r η d).card := by
    have hd' : d ≤ (4 * r + if η then 6 else 0) / 6 := by omega
    have hg := exactGraph_props hr hd'
    exact card_pos.mpr ⟨exactGraph hr hd', mem_filter.mpr ⟨mem_univ _, hg.1, hg.2.1,
      hg.2.2.1, hg.2.2.2, exactGraph_cover hr hd'⟩⟩
  apply hc.trans
  have hmul := mul_le_mul_of_nonneg_right hs hl.le
  rw [sub_mul, div_mul_cancel₀ _ hl.ne'] at hmul
  calc
    _ ≤ (2 : ℝ) ^ (Real.logb 2 ((familyY r η d).card : ℝ) - (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr hy),
        Real.rpow_neg (by norm_num), zpow_neg, zpow_natCast, Real.rpow_natCast]

/-- Even graph-dependent thresholds must span at least the fibre-adjusted cut
minus the cost of a single rejected graph. -/
theorem threshold_spread {n : ℕ} (hn : 4 * r + (if η then 6 else 0) = n)
    (hr : 4 ≤ r) (hd : d < n / 6) (hu : Fintype.card D + 1 ≤ 2 * n)
    (f : Finset (Finset (Vertex r η)) → Table D) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : ∀ t, (#{G ∈ familyY r η d | f G = t} : ℝ) ≤ (2 : ℝ) ^ (ρ * n * Real.logb 2 n))
    (T : Finset (Finset (Vertex r η)) → ℕ) (yes : ∀ G ∈ familyY r η d, Fits {f G} (T G))
    (H : Finset (Finset (Vertex r η))) (no : ¬ Fits {f H} (T H))
    {c : ℕ} (cheap : Fits {f H} c) :
    ∃ G ∈ familyY r η d, fibreCut n d ρ - c < (T G : ℝ) - T H := by
  have hd' : d ≤ (4 * r + if η then 6 else 0) / 6 := by omega
  have hg := exactGraph_props hr hd'
  have hY : (familyY r η d).Nonempty :=
    ⟨exactGraph hr hd', mem_filter.mpr ⟨mem_univ _, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2,
      exactGraph_cover hr hd'⟩⟩
  obtain ⟨G,hG,hmax⟩ := exists_max_image (familyY r η d) T hY
  have ht : T H < c := by
    by_contra! le
    obtain ⟨l,hp,hl,hw⟩ := cheap
    exact no ⟨l,hp,hl.trans le,hw⟩
  refine ⟨G,hG,?_⟩
  by_contra! le
  have hs : (T G : ℝ) ≤ fibreCut n d ρ := by linarith [show (T H : ℝ) < c by exact_mod_cast ht]
  have bad := bounded_fibre_tail hn hr hd hu f hρ hf (T G) hs
  have hall : ∀ X ∈ familyY r η d, Fits {f X} (T G) := by
    intro X hX
    obtain ⟨l,hp,hl,hw⟩ := yes X hX
    exact ⟨l,hp,hl.trans (hmax X hX),hw⟩
  rw [filter_true_of_mem hall] at bad
  have hlt : (2 : ℝ) ^ (-(n : ℤ)) < 1 := by
    rw [zpow_neg, zpow_natCast, inv_lt_one_iff₀]
    exact Or.inr (one_lt_pow₀ (by norm_num) (by omega))
  exact (not_lt_of_ge bad) (mul_lt_of_lt_one_right (Nat.cast_pos.mpr (card_pos.mpr hY)) hlt)

#check bounded_fibre_tail
#print axioms bounded_fibre_tail
#check threshold_spread
#print axioms threshold_spread
end
end Multi.AdjacentReversal
