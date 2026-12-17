import LocalTransfer

namespace LocalAcceptance
open Finset
open scoped symmDiff Classical
noncomputable section

private theorem cauchy {α : Type} (S : Finset α) (f : α → ℝ) :
    (∑ i ∈ S, f i)^2 ≤ (S.card : ℝ) * ∑ i ∈ S, (f i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f

/-- Trace of the square of the column Gram matrix. -/
def fourth {α β : Type} (X : Finset α) (Y : Finset β) (T : α → β → ℝ) :=
  ∑ p ∈ Y ×ˢ Y, (∑ i ∈ X, T i p.1 * T i p.2)^2

theorem fourth_nonneg {α β : Type} (X : Finset α) (Y : Finset β) (T : α → β → ℝ) :
    0 ≤ fourth X Y T := sum_nonneg fun _ _ => sq_nonneg _

/-- No spectral theorem is needed: contract against a common row set,
then apply Cauchy to the Gram matrix over pairs of exceptional columns. -/
theorem fourth_contraction {α β : Type} {X U : Finset α} {Y V : Finset β}
    (T : α → β → ℝ) (hu : U ⊆ X) (hv : V ⊆ Y)
    (h : ∀ v ∈ V, (U.card : ℝ) ≤ ∑ u ∈ U, T u v) :
    ((V.card : ℝ) * U.card)^2 ≤ fourth X Y T := by
  by_cases hz : U.card = 0 ∨ V.card = 0
  · rcases hz with hz|hz <;> simpa [hz] using fourth_nonneg X Y T
  push Not at hz
  have pu : (0:ℝ) < U.card := by exact_mod_cast Nat.pos_of_ne_zero hz.1
  have pv : (0:ℝ) < V.card := by exact_mod_cast Nat.pos_of_ne_zero hz.2
  let f (i : α) := ∑ v ∈ V, T i v
  let k (p : β × β) := ∑ i ∈ X, T i p.1 * T i p.2
  have hb : (V.card : ℝ) * U.card ≤ ∑ i ∈ U, f i := by
    unfold f
    rw [sum_comm]
    simpa using sum_le_sum h
  have hgram : (V.card : ℝ)^2 * U.card ≤ ∑ p ∈ V ×ˢ V, k p := by
    apply le_of_mul_le_mul_left _ pu
    calc
      _ = ((V.card : ℝ) * U.card)^2 := by ring
      _ ≤ (∑ i ∈ U, f i)^2 := pow_le_pow_left₀ (by positivity) hb 2
      _ ≤ (U.card : ℝ) * ∑ i ∈ U, (f i)^2 := cauchy U f
      _ ≤ (U.card : ℝ) * ∑ i ∈ X, (f i)^2 := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _)) pu.le
      _ = _ := by
        unfold f k
        rw [sum_comm (s := V ×ˢ V)]
        simp only [sq, sum_mul_sum, sum_product]
  apply le_of_mul_le_mul_left _ (show 0 < (V.card : ℝ)^2 by positivity)
  calc
    _ = ((V.card : ℝ)^2 * U.card)^2 := by ring
    _ ≤ (∑ p ∈ V ×ˢ V, k p)^2 := pow_le_pow_left₀ (by positivity) hgram 2
    _ ≤ ((V ×ˢ V).card : ℝ) * ∑ p ∈ V ×ˢ V, (k p)^2 := cauchy _ _
    _ ≤ _ := by
      rw [card_product, Nat.cast_mul, ← sq]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (product_subset_product hv hv) (fun _ _ _ => sq_nonneg _)) (sq_nonneg _)

variable {m d t C : ℕ}

def tuples (t : ℕ) (U : Finset (Cube m)) := Fintype.piFinset (fun _ : Fin t => U)

@[simp] theorem card_tuples (t : ℕ) (U : Finset (Cube m)) : (tuples t U).card = U.card^t := by
  simp [tuples, Fintype.card_piFinset]

/-- Twice the negative of the centered prime-divisor weight R. -/
def centered (d : ℕ) (x : Cube m) : ℝ :=
  2 - 2 * (load d x : ℝ) / (bin (2^(d-1))).card

def tensor (d : ℕ) (x : Cube m) (u : Fin t → Cube m) (v : Cube m) :=
  ∏ i, centered d ((x ∆ v) ∆ u i)

def traceMoment (d t : ℕ) (A B x : Cube m) :=
  fourth (tuples t A.powerset) B.powerset (tensor d x)

theorem centered_sum {x : Cube m} {U : Finset (Cube m)} (h : ¬ balanced d x U) :
    (U.card : ℝ) ≤ ∑ u ∈ U, centered d (x ∆ u) := by
  unfold balanced at h
  push Not at h
  have hp : (0:ℝ) < (bin (2^(d-1))).card := by
    exact_mod_cast Nat.pos_of_ne_zero (fun hh => by rw [hh,mul_zero] at h; omega)
  have he : 2 * (∑ u ∈ U, (load d (x ∆ u) : ℝ)) / (bin (2^(d-1))).card < (U.card : ℝ) := by
    rw [div_lt_iff₀ hp]; exact_mod_cast h
  simp only [centered, div_eq_mul_inv, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ← mul_sum]
  rw [div_eq_mul_inv] at he
  linarith

theorem tensor_sum {x : Cube m} {U : Finset (Cube m)} (v : Cube m)
    (h : ¬balanced d (x ∆ v) U) :
    ((tuples t U).card : ℝ) ≤ ∑ u ∈ tuples t U, tensor d x u v := by
  rw [card_tuples, Nat.cast_pow]
  unfold tuples tensor
  rw [sum_prod_piFinset U (fun _ : Fin t => fun z => centered d ((x ∆ v) ∆ z))]
  simpa using pow_le_pow_left₀ (by positivity) (centered_sum h) t

/-- This is a scalar sum of products over unrestricted columns and rows.
In particular it has no adversarial set U, program, or acceptance events. -/
def FourthEstimate (m d C : ℕ) :=
  ∀ s : Scale, window m d C s → ∀ A B : Cube m, A.card = s.a → B.card = s.b →
    Disjoint A B → let t := (s.b+s.a-1)/s.a
    ((2:ℝ)^(s.b/64))^2 * (∑ x, traceMoment d t A B x) ≤
      (2:ℝ)^m * (2^s.b * (s.r:ℝ)^t)^2

private theorem translate_count (B : Cube m) (P : Cube m → Prop) :
    (∑ x : Cube m, ((B.powerset.filter fun v => P (x ∆ v)).card : ℝ)) =
      ((univ.filter P).card : ℝ) * 2^B.card := by
  have h (v : Cube m) : (univ.filter (fun x => P (x ∆ v))).card = (univ.filter P).card := by
    apply card_bij' (fun x _ => x ∆ v) (fun x _ => x ∆ v)
    · intro x hx; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    · intro x hx; exact mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hx).2⟩
    · intro x _; exact symmDiff_symmDiff_cancel_right _ _
    · intro x _; exact symmDiff_symmDiff_cancel_right _ _
  calc
    _ = ∑ v ∈ B.powerset, ((univ.filter fun x => P (x ∆ v)).card : ℝ) := by
      simp only [card_indicator, Nat.cast_sum]; rw [sum_comm]
    _ = _ := by simp [h, card_powerset, mul_comm]

theorem fourth_to_columns (hm : FourthEstimate m d C) : ColumnEstimate m d C := by
  intro s hs A B ha hb hab U hu hind
  let t := (s.b+s.a-1)/s.a
  let P (x : Cube m) := s.r ≤ (U x).card ∧ ¬balanced d x (U x)
  let V (x : Cube m) := B.powerset.filter fun v => P (x ∆ v)
  have hpoint (x : Cube m) : ((V x).card * (s.r:ℝ)^t)^2 ≤ traceMoment d t A B x := by
    have he (v) (hv : v ∈ V x) : s.r ≤ (U x).card ∧ ¬balanced d (x ∆ v) (U x) := by
      obtain ⟨hv',hp⟩ := mem_filter.mp hv
      have hx : U (x ∆ v) = U x := by
        apply hind
        intro a hn
        have hnv : a ∉ v := fun h => hn (mem_powerset.mp hv' h)
        simp [mem_symmDiff, hnv]
      unfold P at hp
      rwa [hx] at hp
    by_cases hzero : (V x).card = 0
    · simpa [hzero, traceMoment] using fourth_nonneg (tuples t A.powerset) B.powerset (tensor d x)
    obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hzero)
    have hsub : tuples t (U x) ⊆ tuples t A.powerset := fun _ h => Fintype.mem_piFinset.mpr
      (fun i => hu x (Fintype.mem_piFinset.mp h i))
    refine le_trans ?_ (fourth_contraction (tensor d x) hsub (filter_subset _ _ : V x ⊆ B.powerset)
      (fun w hw => tensor_sum w (he w hw).2))
    rw [card_tuples, Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (he v hv).1) t) (by positivity)) 2
  have hr : 0 < s.r := by
    by_contra! he
    have hh := hs.2.2.2.2.2.2
    rw [Nat.eq_zero_of_le_zero he, zero_pow (by decide : 256 ≠ 0)] at hh
    exact (Nat.two_pow_pos _).not_ge hh
  have ht : (∑ x, ((V x).card : ℝ)) = ((univ.filter P).card : ℝ) * 2^s.b := by
    rw [← hb]
    unfold V
    convert translate_count B P using 1 <;> congr!
  have hu' : (univ : Finset (Cube m)).card = 2^m := by simp [Cube, Fintype.card_finset]
  have hc := cauchy (univ : Finset (Cube m)) (fun x => ((V x).card : ℝ) * (s.r:ℝ)^t)
  rw [← sum_mul, ht, hu', Nat.cast_pow, Nat.cast_ofNat] at hc
  let D := (2:ℝ)^s.b * (s.r:ℝ)^t
  have hD : 0 < D := by unfold D; positivity
  have hfinal : ((((univ.filter P).card : ℝ) * 2^(s.b/64)) * D)^2 ≤ (2^m * D)^2 := by
    calc
      _ = ((2:ℝ)^(s.b/64))^2 * (((univ.filter P).card : ℝ) * 2^s.b * (s.r:ℝ)^t)^2 := by
        unfold D; ring
      _ ≤ ((2:ℝ)^(s.b/64))^2 * (2^m * ∑ x, traceMoment d t A B x) :=
        mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left
          (sum_le_sum fun x _ => hpoint x) (by positivity))) (by positivity)
      _ = (2:ℝ)^m * ((2^(s.b/64))^2 * ∑ x, traceMoment d t A B x) := by ring
      _ ≤ (2:ℝ)^m * (2^m * D^2) := mul_le_mul_of_nonneg_left (hm s hs A B ha hb hab) (by positivity)
      _ = _ := by ring
  have hn := le_of_mul_le_mul_right ((sq_le_sq₀ (by positivity) (by positivity)).mp hfinal) hD
  exact_mod_cast hn

#print axioms fourth_contraction
#print axioms fourth_to_columns
end
end LocalAcceptance
