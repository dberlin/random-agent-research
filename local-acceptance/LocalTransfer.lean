import LocalRows

namespace LocalAcceptance
open Finset
open scoped symmDiff Classical
noncomputable section
variable {m d H L C : ℕ} {s : Scale} {G : Program m} {plans : Finset (List (Segment G))}

/-- Admissible parameters for the fixed-position arithmetic estimate.
C is a constant, not an input-dependent loss. -/
def window (m d C : ℕ) (s : Scale) :=
  0 < s.a ∧ s.a ≤ s.b ∧ s.b ≤ C*s.a ∧ C^2*Nat.clog 2 m ≤ s.b ∧ C*s.b ≤ d ∧
  16*((s.b+s.a-1)/s.a)*d ≤ m ∧ 2^(255*s.a) ≤ s.r^256

/-- A purely arithmetic fixed-position input, independent of any program.
The displacement family may depend on all the bits except the column. -/
def ColumnEstimate (m d C : ℕ) :=
  ∀ s : Scale, window m d C s → ∀ A B : Cube m, A.card = s.a → B.card = s.b →
    Disjoint A B → ∀ U : Cube m → Finset (Cube m), (∀ x, U x ⊆ A.powerset) →
    (∀ x y, (∀ a ∉ B, a ∈ x ↔ a ∈ y) → U x = U y) →
    (univ.filter (fun x => s.r ≤ (U x).card ∧ ¬balanced d x (U x))).card * 2^(s.b/64) ≤ 2^m

def numeric (s : Scale) (m L H : ℕ) (planCount : ℕ) :=
  s.M ≤ 2*H*L ∧ 0 < s.z ∧
  s.M.choose s.b * s.r + s.z * s.v < s.v * (s.M-s.u).choose s.b ∧
  12*m*m*(2^L*3^s.a) < s.r * 2^s.a ∧
  s.M.choose s.b * (planCount * (s.M.choose s.a * 2^m)) ≤ (s.z*s.e) * 2^(s.b/64)

theorem numeric_feasible (hd : 33 ≤ d) (hdm : d ≤ m) {n : ℕ} (h : numeric s m L H n) :
    feasible s m d L H := by
  obtain ⟨hm, hz, hb, hg, _⟩ := h
  refine ⟨hm, hz, hb, ?_⟩
  let J := (bin (2^(d-1))).card
  have hj : 2^d ≤ 6*m*J := by
    have he := bin_density (d-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at he
    calc
      _ = 2 * 2^(d-1) := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      _ ≤ 2 * (3*m*J) := Nat.mul_le_mul_left _ (he.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdm)))
      _ = _ := by ring
  have hjp : 0 < J := by by_contra! he; rw [Nat.eq_zero_of_le_zero he, mul_zero] at hj; exact (Nat.two_pow_pos _).not_ge hj
  calc
    _ ≤ 2*(m*(6*m*J))*(2^L*3^s.a) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hj))
    _ = 12*m*m*(2^L*3^s.a)*J := by ring
    _ < (s.r*2^s.a)*J := Nat.mul_lt_mul_of_pos_right hg hjp
    _ = _ := by unfold J; ring

/-- Restriction input, expressed using only sparse paths and variations.
The marked class may lose density when its cut vertices are fixed. -/
def RestrictionEstimate (G : Program m) (L H d C : ℕ) :=
  ∀ X ⊆ accepted G (primes m), 2^m ≤ X.card*2^L →
    ∃ (s : Scale) (plans : Finset (List (Segment G))) (Y : Finset (Cube m)),
      Y ⊆ X ∧ Y.Nonempty ∧ window m d C s ∧ numeric s m L H plans.card ∧
      (Y.card + s.e * 2^(H*L)) * m.choose s.M ≤
        (∑ x ∈ Y, ((live m s.M).filter (rich s G plans x)).card) * 2^(H*L)

theorem spoiled_bound (hc : ColumnEstimate m d C) (hs : window m d C s)
    (G : Program m) (plans : Finset (List (Segment G))) {F B : Cube m}
    (hf : F.card = s.M) (hb : B.card = s.b) :
    (univ.filter (fun x => spoiled s G plans d x F B)).card * 2^(s.b/64) ≤
      plans.card * (s.M.choose s.a * 2^m) := by
  let bad (p : List (Segment G)) (A : Cube m) := univ.filter fun x =>
    Disjoint A B ∧ s.r ≤ (rows G p x A B).card ∧ ¬balanced d x (rows G p x A B)
  let W := powersetCard s.a F
  have single (p) (A) (ha : A ∈ W) : (bad p A).card * 2^(s.b/64) ≤ 2^m := by
    by_cases hab : Disjoint A B
    · have hi := hc s hs A B (mem_powersetCard.mp ha).2 hb hab (fun x => rows G p x A B)
        (fun _ => filter_subset _ _) (fun _ _ h => rows_column_independent h)
      simpa [bad, hab] using hi
    · simp [bad, hab]
  have one (p) : (W.biUnion (bad p)).card * 2^(s.b/64) ≤ s.M.choose s.a * 2^m := by
    calc
      _ ≤ (∑ A ∈ W, (bad p A).card) * 2^(s.b/64) := Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ ∑ _ ∈ W, 2^m := by rw [sum_mul]; exact sum_le_sum (single p)
      _ = _ := by simp [W, card_powersetCard, hf]
  have sub : univ.filter (fun x => spoiled s G plans d x F B) ⊆
      plans.biUnion (fun p => W.biUnion (bad p)) := by
    intro x hx
    obtain ⟨hu,p,hp,A,ha,hh,h⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr ⟨A,mem_powersetCard.mpr ⟨ha,hh⟩,
      mem_filter.mpr ⟨hu,h⟩⟩⟩
  calc
    _ ≤ (∑ p ∈ plans, (W.biUnion (bad p)).card) * 2^(s.b/64) :=
      Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
    _ ≤ ∑ _ ∈ plans, s.M.choose s.a * 2^m := by rw [sum_mul]; exact sum_le_sum fun p _ => one p
    _ = _ := by simp

theorem too_many_bad (hc : ColumnEstimate m d C) (hs : window m d C s)
    (hn : numeric s m L H plans.card) {F : Cube m} (hf : F.card = s.M) :
    (univ.filter fun x => s.z < (badColumns s G plans d x F).card).card ≤ s.e := by
  let W := powersetCard s.b F
  let X := univ.filter fun x => s.z < (badColumns s G plans d x F).card
  refine Nat.le_of_mul_le_mul_left (a := X.card) (c := s.z) ?_ hn.2.1
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (s.b/64))
  calc
    _ = (∑ _ ∈ X, s.z) * 2^(s.b/64) := by simp [mul_comm s.z]
    _ ≤ (∑ x ∈ X, (badColumns s G plans d x F).card) * 2^(s.b/64) :=
      Nat.mul_le_mul_right _ (sum_le_sum fun _ hx => (mem_filter.mp hx).2.le)
    _ ≤ (∑ x, (badColumns s G plans d x F).card) * 2^(s.b/64) :=
      Nat.mul_le_mul_right _ (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))
    _ = (∑ B ∈ W, (univ.filter fun x => spoiled s G plans d x F B).card) * 2^(s.b/64) := by
      simp only [badColumns, W, card_indicator]; rw [sum_comm]
    _ ≤ ∑ _ ∈ W, plans.card * (s.M.choose s.a * 2^m) := by
      rw [sum_mul]
      exact sum_le_sum fun B hb => spoiled_bound hc hs _ _ hf (mem_powersetCard.mp hb).2
    _ ≤ _ := by simpa [W, card_powersetCard, hf] using hn.2.2.2.2

def exceptions (G : Program m) (d L H : ℕ) :=
  (accepted G (primes m)).filter fun x => hit L H x (accepted G (negatives m d)) < threshold L H

/-- The local hitting inequality. Neither input postulates a hit, an error,
or acceptance on any negative input. -/
theorem local_hitting (hd : 33 ≤ d) (hdm : d ≤ m) (hh : 0 < H) (hl : 0 < L)
    (hm : 2*H*L ≤ m) (hr : RestrictionEstimate G L H d C) (hc : ColumnEstimate m d C) :
    (exceptions G d L H).card * 2^L < 2^m := by
  by_contra! h
  obtain ⟨s,plans,Y,hY,hne,hs,hn,hmass⟩ := hr _ (filter_subset _ _) h
  let E := accepted G (negatives m d)
  let W := live m s.M
  let bad (x F : Cube m) := s.z < (badColumns s G plans d x F).card
  have badCount : (∑ x ∈ Y, (W.filter (bad x)).card) ≤ s.e * m.choose s.M := by
    calc
      _ = ∑ F ∈ W, (Y.filter (fun x => bad x F)).card := by
        simp only [card_indicator]; rw [sum_comm]
      _ ≤ ∑ _ ∈ W, s.e := sum_le_sum fun F hf => (card_le_card
        (filter_subset_filter _ (subset_univ Y))).trans (too_many_bad hc hs hn (mem_live.mp hf))
      _ = _ := by simp [W, mul_comm]
  have cmp (x) : (W.filter (rich s G plans x)).card ≤
      (successful L H s.M x E).card + (W.filter (bad x)).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro F hF
    obtain ⟨hf,hx⟩ := mem_filter.mp hF
    by_cases he : bad x F
    · exact mem_union_right _ (mem_filter.mpr ⟨hf,he⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hf,rich_encounter (by omega : 2 ≤ d) (mem_live.mp hf)
      (numeric_feasible hd hdm hn) hx (le_of_not_gt he)⟩)
  have hitCount : (∑ x ∈ Y, (successful L H s.M x E).card) * 2^(H*L) < Y.card * m.choose s.M := by
    rw [sum_mul, ← smul_eq_mul Y.card (m.choose s.M), ← sum_const]
    exact sum_lt_sum_of_nonempty hne fun x hx => exceptional_exposure hh hl (hn.1.trans hm) hn.1
      x E (mem_filter.mp (hY hx)).2
  apply hmass.not_gt
  calc
    _ ≤ (∑ x ∈ Y, ((successful L H s.M x E).card + (W.filter (bad x)).card)) * 2^(H*L) :=
      Nat.mul_le_mul_right _ (sum_le_sum fun x _ => cmp x)
    _ < Y.card * m.choose s.M + (s.e * m.choose s.M) * 2^(H*L) := by
      rw [sum_add_distrib, add_mul]
      exact Nat.add_lt_add_of_lt_of_le hitCount (Nat.mul_le_mul_right _ badCount)
    _ = _ := by ring

#print axioms local_hitting
end
end LocalAcceptance
