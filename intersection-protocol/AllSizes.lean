import Window

/-!
# Signed masks and the all-size reduction

Deterministic steps given a threshold formula and good public schedules. The depth
construction and the simultaneous concentration estimates are not assumed to
follow from the arithmetic here.
-/

namespace IntersectionProtocol.AllSizes

open Finset Layer Window
noncomputable section

variable {α ι β : Type*} [DecidableEq α]

section Unary

/-- A public binary monotone formula, with padding constants allowed. -/
inductive Formula (ι : Type*) where
  | leaf (i : ι)
  | const (b : Bool)
  | join (l r : Formula ι)
  | meet (l r : Formula ι)

def Formula.eval (x : ι → Bool) : Formula ι → Bool
  | .leaf i => x i
  | .const b => b
  | .join l r => l.eval x || r.eval x
  | .meet l r => l.eval x && r.eval x

/-- The branch bit at a join is Alice's; at a meet it is Bob's. -/
def Formula.descend (x y : ι → Bool) : Formula ι → Option ι
  | .leaf i => some i
  | .const _ => none
  | .join l r => if l.eval x then l.descend x y else r.descend x y
  | .meet l r => if l.eval y then r.descend x y else l.descend x y

theorem Formula.ordered (f : Formula ι) (x y : ι → Bool)
    (yes : f.eval x = true) (no : f.eval y = false) :
    ∃ i, f.descend x y = some i ∧ x i = true ∧ y i = false := by
  induction f with
  | leaf i => exact ⟨i, rfl, yes, no⟩
  | const b => cases b <;> simp [eval] at yes no
  | join l r il ir =>
    simp [eval] at yes no
    by_cases h : l.eval x = true
    · simpa [descend, h] using il h no.1
    · simpa [descend, h] using ir (yes.resolve_left h) no.2
  | meet l r il ir =>
    simp [eval] at yes no
    cases h : l.eval y with
    | true => simpa [descend, h] using ir yes.2 (by simpa [h] using no)
    | false => simpa [descend, h] using il yes.1 h

/-- Bob's total plus one separates the two shifted unary weights. -/
theorem unary_advantage (S : Finset β) (A B : β → Finset α) (K : ℝ)
    (hs : S.Nonempty) (neg : ∑ i ∈ S, ((B i \ A i).card : ℝ) ≤ S.card * K) :
    (∑ i ∈ S, (B i).card) + 1 ≤ ∑ i ∈ S, ((A i).card + ⌈K⌉₊ + 1) := by
  have cap : ∑ i ∈ S, (B i \ A i).card ≤ S.card * ⌈K⌉₊ := by
    exact_mod_cast neg.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil K) (by positivity))
  have point (i : β) (_ : i ∈ S) : (B i).card ≤ (A i).card + (B i \ A i).card := by
    have := card_sdiff_add_card_inter (B i) (A i)
    have := card_le_card (inter_subset_right (s₁ := B i) (s₂ := A i))
    omega
  have total := sum_le_sum point
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at total ⊢
  have := card_pos.mpr hs
  omega

/-- Every ordered unary leaf, including one in the extra width, gives exact
recovery in the original alphabet. Offsets are one-based on both sides. -/
theorem aligned_report [Fintype α] (A B : β → Finset α) (P K : ℝ)
    (f : Formula (β × ℕ)) (pos : ∀ i, ((A i \ B i).card : ℝ) ≤ P)
    (yes : f.eval (fun p => decide (p.2 ≤ (A p.1).card + ⌈K⌉₊ + 1)) = true)
    (no : f.eval (fun p => decide (p.2 ≤ (B p.1).card)) = false) :
    let t := ⌈(⌈K⌉₊ : ℝ) + 2 * P⌉₊
    ∃ i h, f.descend (fun p => decide (p.2 ≤ (A p.1).card + ⌈K⌉₊ + 1))
        (fun p => decide (p.2 ≤ (B p.1).card)) = some (i, h) ∧
      Threshold.distance (A i) (B i) ≤ t ∧ Threshold.report t (A i) (B i) = A i \ B i := by
  intro t
  obtain ⟨⟨i, h⟩, leaf, hi, lo⟩ := f.ordered _ _ yes no
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hi lo
  have a := card_sdiff_add_card_inter (A i) (B i)
  have b := card_sdiff_add_card_inter (B i) (A i)
  rw [inter_comm] at b
  have bound : Threshold.distance (A i) (B i) ≤ ⌈K⌉₊ + 2 * (A i \ B i).card := by
    rw [Threshold.distance_eq]; omega
  have hd : Threshold.distance (A i) (B i) ≤ t := by
    refine bound.trans (Nat.cast_le (α := ℝ) |>.mp ?_)
    refine le_trans ?_ (Nat.le_ceil _)
    push_cast
    linarith [pos i]
  exact ⟨i, h, leaf, hd, Threshold.report_eq hd⟩

end Unary

/-- Index *matches*, not arbitrary pairs. `D j` is the union of the two
petals of match `j`; hence either ordered flag can pay for it, only once.
`W j` lists its reported witness positions. -/
theorem matching_charge [Fintype α] [DecidableEq ι] (F : Finset β) (R : Finset ι)
    (D : β → Finset α) (W : β → Finset ι) (v : ι → α → ℝ) (δ J L : ℝ)
    (hd : 0 < δ) (hl : 0 < L) (cap : (R.card : ℝ) ≤ 8 * J * L)
    (dis : Set.PairwiseDisjoint (↑F : Set β) D)
    (prob : ∀ i ∈ R, (∀ x, 0 ≤ v i x) ∧ mass (v i) univ = 1)
    (witness : ∀ j ∈ F, W j ⊆ R ∧ L / 2 ≤ (W j).card ∧ ∀ i ∈ W j, δ ≤ mass (v i) (D j)) :
    (F.card : ℝ) ≤ 16 * J / δ := by
  have lower (j) (hj : j ∈ F) : L / 2 * δ ≤ ∑ i ∈ R, mass (v i) (D j) := by
    obtain ⟨sub, many, pay⟩ := witness j hj
    calc
      _ ≤ (W j).card * δ := mul_le_mul_of_nonneg_right many hd.le
      _ = ∑ _i ∈ W j, δ := by simp
      _ ≤ ∑ i ∈ W j, mass (v i) (D j) := sum_le_sum pay
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun i hi _ =>
        sum_nonneg fun x _ => (prob i hi).1 x
  have upper (i) (hi : i ∈ R) : ∑ j ∈ F, mass (v i) (D j) ≤ 1 := by
    unfold mass
    rw [← sum_biUnion dis, ← (prob i hi).2]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => (prob i hi).1 x
  have count := sum_le_sum lower
  rw [sum_comm] at count
  have total := count.trans (sum_le_sum upper)
  simp only [sum_const, nsmul_eq_mul, mul_one] at total
  apply (le_div_iff₀ hd).mpr
  apply le_of_mul_le_mul_right _ hl
  linarith

/-- The ordered difference flag does not refine the physical incidence pattern. -/
theorem physical_flag [Fintype α] (Q : Finset (Finset α)) (r : Finset (Finset α))
    (hr : r ∈ types Q) (S T : Finset α) (hs : S ∈ Q) (ht : T ∈ Q) :
    mass (uniform (fiber Q r)) (S \ T) = if S ∈ r ∧ T ∉ r then 1 else 0 := by
  obtain ⟨ne, _, _⟩ := physical_roles Q r hr
  have eq (x) (hx : x ∈ fiber Q r) : x ∈ S \ T ↔ S ∈ r ∧ T ∉ r := by
    rw [← (mem_filter.mp hx).2]
    simp [pattern, hs, ht]
  rw [uniform_mass, Threshold.share]
  split
  · next h =>
      rw [inter_eq_left.mpr (show fiber Q r ⊆ S \ T from fun x hx => (eq x hx).mpr h)]
      exact div_self (by exact_mod_cast (card_pos.mpr ne).ne')
  · next h =>
      have dis : Disjoint (fiber Q r) (S \ T) := disjoint_left.mpr fun x hx hm => h ((eq x hx).mp hm)
      simp [disjoint_iff_inter_eq_empty.mp dis]

/-- Index `lo` is an artificial shortcut and `last + 1` the upper sentinel.
No shortcut monotonicity is needed, nor are later shortcuts ruled out. -/
theorem restore_suffix (bit : ℕ → Bool) (r lo last : ℕ) (L B N : ℕ → ℝ) (M G : ℝ)
    (lt : lo < last) (gap : last + 1 - lo ≤ 2 ^ r)
    (left : bit lo = true) (right : bit (last + 1) = false)
    (sorted : MonotoneOn L (Set.Ioc lo last)) (top : M ≤ L last)
    (test : ∀ i, lo < i → i ≤ last → B i ≤ G ∧ (bit i = true → L i < M) ∧
      (bit i = false → N i ≤ B i + 3)) :
    let t := (narrow bit r lo (last + 1)).2
    lo < t ∧ t ≤ last ∧ N t ≤ G + 3 ∧ ∀ i, lo < i → i < t → L i < M := by
  obtain ⟨lower, upper, adj, yes, no⟩ := narrow_adjacent bit r lo (last + 1) (by omega) gap left right
  let p := narrow bit r lo (last + 1)
  change lo ≤ p.1 at lower
  change p.2 ≤ last + 1 at upper
  change p.2 = p.1 + 1 at adj
  have real : p.2 ≤ last := by
    by_contra! h
    have he : p.1 = last := by omega
    exact (test last lt le_rfl).2.1 (he ▸ (show bit p.1 = true from yes)) |>.not_ge top
  obtain ⟨cap, _, load⟩ := test p.2 (by omega) real
  refine ⟨show lo < p.2 by omega, real, (load no).trans (by linarith), ?_⟩
  intro i hi hit
  change i < p.2 at hit
  exact lt_of_le_of_lt (sorted (show i ∈ Set.Ioc lo last from ⟨hi, by omega⟩)
    (show p.1 ∈ Set.Ioc lo last from ⟨by omega, by omega⟩) (by omega))
    ((test p.1 (by omega) (by omega)).2.1 yes)

/-- Keep exactly the suffix after the last strict trigger. A tie is retained
unless a later threshold triggers. -/
def suffix (S : Finset ℝ) (est : ℝ → ℝ) (G : ℝ) :=
  S.filter fun L => ∀ D ∈ S, L ≤ D → est D ≤ 3 * G / 8

theorem halve (S : Finset ℝ) (B est : ℝ → ℝ) (M G : ℝ) (large : 4 ≤ G)
    (top : ∃ L ∈ S, M ≤ L)
    (bounds : ∀ L ∈ S, 0 < L ∧ B L * L ≤ M ∧ |est L - B L| ≤ G / 8) :
    (suffix S est G).Nonempty ∧ (∀ L ∈ S, L ∉ suffix S est G → L < M) ∧
      ∀ L ∈ suffix S est G, B L ≤ G / 2 := by
  have skipped (L) (h : L ∈ S) (out : L ∉ suffix S est G) : L < M := by
    simp only [suffix, mem_filter, h, true_and] at out
    push Not at out
    obtain ⟨D, hd, le, trigger⟩ := out
    obtain ⟨pos, cap, err⟩ := bounds D hd
    have high : 1 < B D := by linarith [(abs_le.mp err).2]
    exact le.trans_lt ((lt_mul_of_one_lt_left pos high).trans_le cap)
  obtain ⟨L, hl, hm⟩ := top
  refine ⟨⟨L, by_contra fun h => (skipped L hl h).not_ge hm⟩, skipped, ?_⟩
  intro D hd
  obtain ⟨mem, low⟩ := mem_filter.mp hd
  linarith [low D mem le_rfl, (abs_le.mp (bounds D mem).2.2).1]

/-- The public terminal answer is zero, slack, or half the largest qualifying
threshold. Its definition has no access to the true size. -/
def endpoint (S : Finset ℝ) (est : ℝ → ℝ) (g : ℝ) : ℝ :=
  let Q := S.filter fun L => 3 / 4 ≤ est L
  if h : Q.Nonempty then Q.max' h / 2 else g

theorem terminal_bracket (S : Finset ℝ) (B est : ℝ → ℝ) (M g : ℝ)
    (hg : 0 ≤ g) (hm : 0 ≤ M)
    (eligible : 0 < M → g ≤ M → M ∈ S ∧ 1 ≤ B M)
    (bounds : ∀ L ∈ S, 0 < L ∧ g ≤ L ∧ B L * L ≤ M ∧ |est L - B L| ≤ 1 / 4) :
    let a := endpoint S est g
    (a = 0 ∧ g + M = 0) ∨ (0 < a ∧ a ≤ g + M ∧ g + M ≤ 4 * a) := by
  let Q := S.filter fun L => 3 / 4 ≤ est L
  have qualifies (pos : 0 < M) (le : g ≤ M) : M ∈ Q := by
    obtain ⟨mem, high⟩ := eligible pos le
    exact mem_filter.mpr ⟨mem, by linarith [(abs_le.mp (bounds M mem).2.2.2).1]⟩
  unfold endpoint
  dsimp only
  split
  · next h =>
      let L := Q.max' h
      obtain ⟨mem, high⟩ := mem_filter.mp (show L ∈ Q from max'_mem Q h)
      obtain ⟨pos, le, cap, err⟩ := bounds L mem
      have upper : M ≤ L := by
        by_contra! lt
        exact lt.not_ge (le_max' Q M (qualifies (pos.trans lt) (le.trans lt.le)))
      have half : 1 / 2 ≤ B L := by linarith [(abs_le.mp err).2]
      right
      change 0 < L / 2 ∧ L / 2 ≤ g + M ∧ g + M ≤ 4 * (L / 2)
      constructor <;> [skip; constructor] <;> linarith [mul_le_mul_of_nonneg_right half pos.le]
  · next h =>
      have miss : 0 < M → M < g := fun pos => lt_of_not_ge fun le => h ⟨M, qualifies pos le⟩
      rcases hg.eq_or_lt with he | pos
      · left; constructor <;> linarith [show M ≤ 0 from le_of_not_gt fun p => by linarith [miss p]]
      · right; exact ⟨pos, by linarith, by by_cases p : 0 < M <;> [linarith [miss p]; linarith]⟩

/-- Intersecting each old pattern with the retained labels may merge or erase
patterns, never split one. -/
theorem types_restrict [Fintype α] (Q R : Finset (Finset α)) (sub : R ⊆ Q) :
    (types R).card ≤ (types Q).card := by
  suffices types R ⊆ (types Q).image (fun r => r ∩ R) from (card_le_card this).trans card_image_le
  intro r hr
  obtain ⟨ne, mem⟩ := mem_erase.mp hr
  obtain ⟨x, hx, rfl⟩ := mem_image.mp mem
  have eq : pattern Q x ∩ R = pattern R x := by
    ext S
    simp only [mem_inter, pattern, mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨sub h.1, h.2⟩, h.1⟩⟩
  have nz : pattern Q x ≠ ∅ := fun h => ne (by rw [← eq, h, empty_inter])
  exact mem_image.mpr ⟨_, mem_erase.mpr ⟨nz, mem_image.mpr ⟨x, hx, rfl⟩⟩, eq⟩

/-- The bracket is public. Filtering by it preserves the truth and cannot
increase either the label count or the number of physical types. -/
theorem retain_window [Fintype α] (Q : Finset (Finset α)) (Z : Finset α)
    (g a : ℝ) (truth : Z ∈ Q) (lo : a ≤ g + Z.card) (hi : g + Z.card ≤ 4 * a) :
    let R := Q.filter fun S => a ≤ g + S.card ∧ g + S.card ≤ 4 * a
    Z ∈ R ∧ R.card ≤ Q.card ∧ (types R).card ≤ (types Q).card := by
  intro R
  have sub : R ⊆ Q := filter_subset _ _
  exact ⟨mem_filter.mpr ⟨truth, lo, hi⟩, card_le_card sub, types_restrict Q R sub⟩

/-- Compare only the original packing parameter. Costs are normalized by a
common multiplicative constant; the window is paid for just once. -/
theorem all_size_cost (q' q H b e C : ℝ) (sub : q' ≤ q) (full : q ≤ C * H)
    (hb : 1 ≤ b) (he : 0 ≤ e) :
    (b ^ 3 + e * b) + (4 * q' * b ^ 2 + e) ≤ (4 * C * H + b) * b ^ 2 + 2 * e * b := by
  linarith [mul_le_mul_of_nonneg_right (sub.trans full) (sq_nonneg b),
    mul_le_mul_of_nonneg_left hb he]

theorem target_cost (H b e C D : ℝ) (hb : 1 ≤ b) (large : b ≤ H) (small : e ≤ D * H * b) :
    (4 * C * H + b) * b ^ 2 + 2 * e * b ≤ (4 * C + 1 + 2 * D) * H * b ^ 2 := by
  linarith [mul_le_mul_of_nonneg_right large (sq_nonneg b),
    mul_le_mul_of_nonneg_right small (show 0 ≤ b by linarith)]

end
end IntersectionProtocol.AllSizes
