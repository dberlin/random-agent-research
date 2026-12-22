import Threshold
import Promise

/-!
# Weighted brackets and separation on equal layers

The analytic cover is indexed by original names, not by the sets remaining after a
round. Empty residuals may be kept in that cover: they contribute zero to every
integral. The estimates and the simultaneous separating lists are inputs to these
reductions; neither their construction nor the protocol trees are formalized here.
-/

namespace IntersectionProtocol.Window

open Finset Layer
noncomputable section

variable {α ι : Type*} [DecidableEq α]

omit [DecidableEq α] in
private theorem mono_mass {v : α → ℝ} (hv : ∀ x, 0 ≤ v x) {S T : Finset α} (h : S ⊆ T) :
    mass v S ≤ mass v T := sum_le_sum_of_subset_of_nonneg h fun x _ _ => hv x

/-- Double counting by names, allowing coincident residual blocks. -/
theorem incidence_sum (I : Finset ι) (C : ι → Finset α) (c : ι → ℝ) (v : α → ℝ)
    (Z : Finset α) :
    ∑ i ∈ I, c i * mass v (Z ∩ C i) = ∑ x ∈ Z, (∑ i ∈ I with x ∈ C i, c i) * v x := by
  simp only [mass, ← filter_mem_eq_inter, sum_filter, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by split <;> simp

/-- Only the names of the fixed cover need be included in `I`. -/
structure Cover (I : Finset ι) (C : ι → Finset α) (c : ι → ℝ) (Z : Finset α) (w : ℝ) : Prop where
  nn : ∀ i ∈ I, 0 ≤ c i
  budget : ∑ i ∈ I, c i ≤ w
  sub : ∀ i ∈ I, C i ⊆ Z
  covers : ∀ x ∈ Z, 1 ≤ ∑ i ∈ I with x ∈ C i, c i

section Cover

variable {I : Finset ι} {C : ι → Finset α} {c : ι → ℝ} {Z : Finset α} {w : ℝ}

theorem Cover.residual (h : Cover I C c Z w) (T : Finset α) :
    Cover I (fun i => C i \ T) c (Z \ T) w := by
  refine ⟨h.nn, h.budget, fun i hi => sdiff_subset_sdiff (h.sub i hi) (Subset.refl _), ?_⟩
  intro x hx
  obtain ⟨hz, ht⟩ := mem_sdiff.mp hx
  simpa [ht] using h.covers x hz

theorem Cover.integrate (h : Cover I C c Z w) (v : α → ℝ) (hv : ∀ x, 0 ≤ v x) :
    mass v Z ≤ ∑ i ∈ I, c i * mass v (C i) := by
  have eq := incidence_sum I C c v Z
  have sub (i) (hi : i ∈ I) : Z ∩ C i = C i := inter_eq_right.mpr (h.sub i hi)
  refine le_trans (b := ∑ i ∈ I, c i * mass v (Z ∩ C i)) ?_
    (sum_congr rfl fun i hi => by rw [sub i hi]).le
  rw [eq]
  exact sum_le_sum fun x hx => le_mul_of_one_le_left (hv x) (h.covers x hx)

/-- Residual size bound (4), including an empty residual dictionary. -/
theorem Cover.card_bound (h : Cover I C c Z w) (M : ℝ) (hm : 0 ≤ M)
    (size : ∀ i ∈ I, ((C i).card : ℝ) ≤ M) : (Z.card : ℝ) ≤ w * M := by
  have b := h.integrate (fun _ => 1) (fun _ => zero_le_one)
  simp only [mass, sum_const, nsmul_eq_mul, mul_one] at b
  refine b.trans (le_trans (b := ∑ i ∈ I, c i * M) ?_ ?_)
  · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (size i hi) (h.nn i hi)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right h.budget hm

variable [DecidableEq ι]

/-- The tail outside any verified union, measured either by cardinality or by the
frozen public weights. No disjointness within the union is required. -/
theorem Cover.tail (h : Cover I C c Z w) (V : Finset ι) (v : α → ℝ) (hv : ∀ x, 0 ≤ v x)
    (L : ℝ) (hl : 0 ≤ L) (small : ∀ i ∈ I, i ∉ V → mass v (C i) ≤ L) :
    mass v (Z \ V.biUnion C) ≤ w * L := by
  refine ((h.residual (V.biUnion C)).integrate v hv).trans ?_
  refine le_trans (b := ∑ i ∈ I, c i * L) (sum_le_sum fun i hi => ?_) ?_
  · apply mul_le_mul_of_nonneg_left _ (h.nn i hi)
    by_cases hm : i ∈ V
    · have hs : C i ⊆ V.biUnion C := fun x hx => mem_biUnion.mpr ⟨i, hm, hx⟩
      simpa [sdiff_eq_empty_iff_subset.mpr hs, mass] using hl
    exact (mono_mass hv sdiff_subset).trans (small i hi hm)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right h.budget hl

/-- A light verified *union* halves the bound. A heavy one consumes at least half a
unit of the same original cover, on the verified names belonging to that cover. -/
theorem Cover.verified_step (h : Cover I C c Z w) (V : Finset ι) (sub : ∀ i ∈ V, C i ⊆ Z)
    (v : α → ℝ) (hv : ∀ x, 0 ≤ v x) (G : ℝ) (hg : 0 < G) (hw : 0 < w)
    (small : ∀ i ∈ I, i ∉ V → mass v (C i) ≤ G / (8 * w)) :
    (mass v (V.biUnion C) < G / 4 → mass v Z < G / 2) ∧
    (G / 4 ≤ mass v (V.biUnion C) → 1 / 2 ≤ ∑ i ∈ I ∩ V, c i) := by
  have hs : V.biUnion C ⊆ Z := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    exact sub i hi hxi
  have eq : w * (G / (8 * w)) = G / 8 := by field_simp
  constructor
  · intro light
    have ht := h.tail V v hv _ (by positivity) small
    have add := sum_sdiff hs (f := v)
    unfold mass at *
    linarith
  intro heavy
  have pos : 0 < mass v Z := (by positivity : 0 < G / 4).trans_le (heavy.trans (mono_mass hv hs))
  have bound : mass v Z ≤ (∑ i ∈ I ∩ V, c i) * mass v Z + w * (G / (8 * w)) := by
    refine (h.integrate v hv).trans ?_
    have heq : I \ (I ∩ V) = I \ V := by ext i; simp
    rw [← sum_sdiff (show I ∩ V ⊆ I from inter_subset_left), heq, add_comm, sum_mul]
    apply add_le_add
    · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (mono_mass hv (h.sub i (mem_inter.mp hi).1)) (h.nn i (mem_inter.mp hi).1)
    refine le_trans (b := ∑ i ∈ I \ V, c i * (G / (8 * w))) (sum_le_sum fun i hi => ?_) ?_
    · obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
      exact mul_le_mul_of_nonneg_left (small i hi hn) (h.nn i hi)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right
      ((sum_le_sum_of_subset_of_nonneg sdiff_subset fun i hi _ => h.nn i hi).trans h.budget)
      (by positivity)
  apply le_of_mul_le_mul_right _ pos
  linarith [heavy.trans (mono_mass hv hs)]

/-- The fine pass needs only a fractional cover. The core inequality is valid even
if the measured residual is empty or there are no tested names. -/
theorem Cover.fine_pass (h : Cover I C c Z w) (V : Finset ι) (sub : ∀ i ∈ V, C i ⊆ Z)
    (q a : ℕ) (hq : 0 < q) (hw : 0 < w)
    (full : ∀ i ∈ I, (a : ℝ) ≤ 2 * q * w * (C i).card → i ∈ V) :
    V.biUnion C ⊆ Z ∧ 2 * q * (Z \ V.biUnion C).card ≤ a := by
  constructor
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    exact sub i hi hxi
  have ht := h.tail V (fun _ => 1) (fun _ => zero_le_one) (a / (2 * q * w)) (by positivity)
    (fun i hi hn => by
      simp only [mass, sum_const, nsmul_eq_mul, mul_one]
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact le_of_not_ge fun he => hn (full i hi he))
  simp only [mass, sum_const, nsmul_eq_mul, mul_one] at ht
  have eq : w * (a / (2 * (q : ℝ) * w)) = a / (2 * (q : ℝ)) := by field_simp
  rw [eq, le_div_iff₀ (by positivity), mul_comm] at ht
  exact_mod_cast ht

end Cover

section Bracket

/-- Bisect indices between the sentinels, retaining the endpoint bits. -/
def narrow (bit : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, hi => (lo, hi)
  | r + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if bit mid then narrow bit r mid hi else narrow bit r lo mid

/-- No monotonicity hypothesis. A gap of one stays put even when there are more
rounds than needed. -/
theorem narrow_adjacent (bit : ℕ → Bool) (r lo hi : ℕ) (lt : lo < hi)
    (gap : hi - lo ≤ 2 ^ r) (left : bit lo = true) (right : bit hi = false) :
    let p := narrow bit r lo hi
    lo ≤ p.1 ∧ p.2 ≤ hi ∧ p.2 = p.1 + 1 ∧ bit p.1 = true ∧ bit p.2 = false := by
  induction r generalizing lo hi with
  | zero =>
    rw [pow_zero] at gap
    exact ⟨le_rfl, le_rfl, by dsimp [narrow]; omega, left, right⟩
  | succ r ih =>
    rw [pow_succ] at gap
    let mid := (lo + hi) / 2
    have hm : lo ≤ mid ∧ mid < hi := by unfold mid; omega
    cases he : bit mid with
    | true =>
      have h := ih mid hi hm.2 (by unfold mid; omega) he right
      simp only [narrow, ← show mid = (lo + hi) / 2 from rfl, he, ↓reduceIte]
      exact ⟨hm.1.trans h.1, h.2⟩
    | false =>
      have hne : lo ≠ mid := fun h => by rw [← h, left] at he; contradiction
      have h := ih lo mid (lt_of_le_of_ne hm.1 hne) (by unfold mid; omega) left he
      simp only [narrow, ← show mid = (lo + hi) / 2 from rfl, he, Bool.false_eq_true, ↓reduceIte]
      exact ⟨h.1, h.2.1.trans hm.2.le, h.2.2⟩

variable [Fintype α]

/-- The integer from Alice is rounded *up*. A shortcut rules out equality with the
cut, while the opposite bit only bounds the missing mass. -/
theorem shortcut (v : α → ℝ) (X Y : Finset α) (a w L M : ℝ)
    (hv : ∀ x, 0 ≤ v x) (hw : 0 ≤ w) (hl : 0 < L) (cut : a ≤ w * L)
    (cap : ∀ x, v x ≤ 1 / L) (size : ((X ∩ Y).card : ℝ) ≤ w * M)
    (slack : ((X ∪ Y)ᶜ.card : ℝ) = a + (X ∩ Y).card) :
    let e := mass v univ - (⌈mass v X⌉ : ℤ) - mass v Y
    (2 * w < e → L < M) ∧ (e ≤ 2 * w → mass v (X ∪ Y)ᶜ ≤ mass v (X ∩ Y) + 2 * w + 1) := by
  have hu := sum_union_inter (s₁ := X) (s₂ := Y) (f := v)
  have hc := sum_add_sum_compl (X ∪ Y) v
  have lo := Int.le_ceil (mass v X)
  have hi := Int.ceil_lt_add_one (mass v X)
  have nn : 0 ≤ mass v (X ∩ Y) := sum_nonneg fun x _ => hv x
  dsimp only
  constructor
  · intro he
    by_contra! hm
    have bound : mass v (X ∪ Y)ᶜ ≤ 2 * w := by
      refine le_trans (b := ∑ _x ∈ (X ∪ Y)ᶜ, 1 / L) (sum_le_sum fun x _ => cap x) ?_
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_iff₀ hl]
      linarith [mul_le_mul_of_nonneg_left hm hw]
    unfold mass at *
    linarith
  intro he
  unfold mass at *
  linarith

omit [Fintype α] in
/-- The sentinels may be represented by `lo = 0` and any `hi` above all sizes.
Only the lower shortcut and the final exact *upper* test are used, not monotonicity. -/
theorem bracket_exit (Z : Finset α) (a w M lo hi : ℝ) (hw : 0 < w)
    (size : (Z.card : ℝ) ≤ w * M) (lower : lo = 0 ∨ lo < M) (miss : M < hi)
    (adjacent : 0 < M → a ≤ w * M → ¬ (lo < M ∧ M < hi)) :
    Z = ∅ ∨ (Z.card : ℝ) < a := by
  by_cases h : Z = ∅
  · exact Or.inl h
  have hp : (0 : ℝ) < Z.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  have hm := pos_of_mul_pos_right (hp.trans_le size) hw.le
  refine Or.inr (lt_of_not_ge fun ha => adjacent hm (ha.trans size) ⟨?_, miss⟩)
  exact lower.elim (fun e => e.symm ▸ hm) id

omit [Fintype α] [DecidableEq α] in
/-- Maximum-block restarts pay from the invariant physical budget. -/
theorem maximum_charge (Z : Finset α) (a w M : ℝ) (cut : a ≤ w * M)
    (size : (Z.card : ℝ) ≤ w * M) : a + (Z.card : ℝ) ≤ 2 * w * M := by linarith

omit [Fintype α] in
/-- One accounting argument for either kind of restart: use fixed coefficients and
unit cost `1/2`, or counting measure and cost `u/(2w)`. -/
theorem restart_bound {β : Type*} (R : Finset β) (D : β → Finset α) (A : Finset α)
    (v : α → ℝ) (hv : ∀ x, 0 ≤ v x) (w cost : ℝ) (hc : 0 < cost)
    (cap : mass v A ≤ 2 * w * cost) (sub : ∀ r ∈ R, D r ⊆ A)
    (dis : (↑R : Set β).PairwiseDisjoint D) (pay : ∀ r ∈ R, cost ≤ mass v (D r)) :
    (R.card : ℝ) ≤ 2 * w := by
  have hs : R.biUnion D ⊆ A := by
    intro x hx
    obtain ⟨r, hr, hxr⟩ := mem_biUnion.mp hx
    exact sub r hr hxr
  apply le_of_mul_le_mul_right _ hc
  have paid := sum_le_sum pay
  unfold mass at paid
  rw [sum_const, nsmul_eq_mul, ← sum_biUnion dis] at paid
  exact paid.trans ((mono_mass hv hs).trans cap)

end Bracket

section Scores

/-- The public measure is the upper envelope of the uniform measures of tested
blocks. Including zero handles an empty test list and points outside its union. -/
def envelope (I : Finset ι) (C : ι → Finset α) (x : α) : ℝ :=
  (insert 0 ((I.filter (fun i => x ∈ C i)).image
    (fun i => 1 / ((C i).card : ℝ)))).max' (insert_nonempty _ _)

theorem envelope_bounds [Fintype α] (I : Finset ι) (C : ι → Finset α) (L : ℝ)
    (hl : 0 < L) (size : ∀ i ∈ I, L ≤ ((C i).card : ℝ)) :
    (∀ x, 0 ≤ envelope I C x ∧ envelope I C x ≤ 1 / L) ∧
    (∀ i ∈ I, 1 ≤ mass (envelope I C) (C i)) ∧ mass (envelope I C) univ ≤ I.card := by
  have nn (x) : 0 ≤ envelope I C x := le_max' _ _ (mem_insert_self _ _)
  have alt (x) : envelope I C x = 0 ∨ ∃ i ∈ I, x ∈ C i ∧
      1 / ((C i).card : ℝ) = envelope I C x := by
    rcases mem_insert.mp (max'_mem _ (insert_nonempty (0 : ℝ)
      ((I.filter (fun i => x ∈ C i)).image (fun i => 1 / ((C i).card : ℝ))))) with h | h
    · exact Or.inl h
    obtain ⟨i, hi, he⟩ := mem_image.mp h
    exact Or.inr ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2, he⟩
  refine ⟨fun x => ⟨nn x, ?_⟩, ?_, ?_⟩
  · rcases alt x with he | ⟨i, hi, _, he⟩
    · rw [he]; positivity
    rw [← he]
    exact one_div_le_one_div_of_le hl (size i hi)
  · intro i hi
    have hpos := hl.trans_le (size i hi)
    refine le_trans (b := ∑ _x ∈ C i, 1 / ((C i).card : ℝ)) ?_ (sum_le_sum fun x hx => ?_)
    · rw [sum_const, nsmul_eq_mul]; field_simp; exact le_rfl
    unfold envelope
    apply le_max'
    exact mem_insert_of_mem (mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hx⟩, rfl⟩)
  have total := incidence_sum I C (fun i => 1 / ((C i).card : ℝ)) (fun _ => 1) univ
  simp only [mass, univ_inter, sum_const, nsmul_eq_mul, mul_one] at total
  refine le_trans (b := ∑ x : α, ∑ i ∈ I with x ∈ C i, 1 / ((C i).card : ℝ)) ?_ ?_
  · refine sum_le_sum fun x _ => ?_
    rcases alt x with he | ⟨i, hi, hx, he⟩
    · rw [he]; exact sum_nonneg fun _ _ => by positivity
    rw [← he]
    exact single_le_sum (f := fun i => 1 / ((C i).card : ℝ)) (fun _ _ => by positivity)
      (mem_filter.mpr ⟨hi, hx⟩)
  rw [← total]
  refine le_trans (b := ∑ _i ∈ I, (1 : ℝ)) (sum_le_sum fun i hi => ?_) (by simp)
  have hpos := hl.trans_le (size i hi)
  field_simp
  exact le_rfl

/-- The positive and absolute budgets of (6), over *all names* at the frozen
upper endpoint, including those which did not contribute to the envelope. -/
theorem score_budget (I : Finset ι) (C : ι → Finset α) (v : α → ℝ) (Z U : Finset α)
    (h w : ℝ) (hv : ∀ x, 0 ≤ v x) (hh : 0 ≤ h)
    (freq : ∀ x, ((I.filter (fun i => x ∈ C i)).card : ℝ) ≤ h)
    (upper : mass v U ≤ mass v Z + 2 * w + 1) :
    let z := fun i => mass v (Z ∩ C i) - mass v (U ∩ C i)
    (∑ i ∈ I, max (z i) 0) ≤ h * mass v Z ∧
    (∑ i ∈ I, |z i|) ≤ h * (2 * mass v Z + 2 * w + 1) := by
  have count (S : Finset α) : ∑ i ∈ I, mass v (S ∩ C i) ≤ h * mass v S := by
    have eq := incidence_sum I C (fun _ => 1) v S
    simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at eq
    rw [eq, mass, mul_sum]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (freq x) (hv x)
  have nn (S : Finset α) : 0 ≤ mass v S := sum_nonneg fun x _ => hv x
  dsimp only
  constructor
  · exact le_trans (sum_le_sum fun i _ =>
      max_le (sub_le_self _ (nn (U ∩ C i))) (nn (Z ∩ C i))) (count Z)
  refine le_trans (b := ∑ i ∈ I, (mass v (Z ∩ C i) + mass v (U ∩ C i))) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    exact abs_le.mpr ⟨by linarith [nn (Z ∩ C i)], by linarith [nn (U ∩ C i)]⟩
  rw [sum_add_distrib]
  linarith [count Z, count U, mul_le_mul_of_nonneg_left upper hh]

/-- One reporting rule covers both scales. At error `e`, every score at least
`4e` is reported, and even false positives cost more than `2e` each. -/
theorem report_cap (I : Finset ι) (z est : ι → ℝ) (e B : ℝ)
    (budget : ∑ i ∈ I, max (z i) 0 ≤ B) (err : ∀ i ∈ I, |est i - z i| < e) :
    let R := I.filter fun i => 3 * e ≤ est i
    (∀ i ∈ I, 4 * e ≤ z i → i ∈ R) ∧ R.card * (2 * e) ≤ B := by
  let R := I.filter fun i => 3 * e ≤ est i
  refine ⟨fun i hi hz => mem_filter.mpr ⟨hi, by linarith [(abs_lt.mp (err i hi)).1]⟩, ?_⟩
  have h : ∑ _i ∈ R, 2 * e ≤ ∑ i ∈ R, max (z i) 0 := by
    refine sum_le_sum fun i hi => le_trans ?_ (le_max_left _ _)
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    linarith [(abs_lt.mp (err i hi)).2]
  rw [sum_const, nsmul_eq_mul] at h
  exact h.trans ((sum_le_sum_of_subset_of_nonneg (show R ⊆ I from filter_subset _ _)
    (fun i _ _ => le_max_right _ _)).trans budget)

/-- The small-scale threshold has slack: even an error of strictly less than
`1/4` suffices. Whole-block verification recovers exactly the tested truth. -/
theorem exact_upper [DecidableEq ι] (I : Finset ι) (C : ι → Finset α) (Z : Finset α)
    (z est : ι → ℝ) (h w : ℝ) (budget : ∑ i ∈ I, max (z i) 0 ≤ 4 * h * w)
    (full : ∀ i ∈ I, C i ⊆ Z → 1 ≤ z i) (err : ∀ i ∈ I, |est i - z i| < 1 / 8) :
    let R := I.filter fun i => 3 / 4 ≤ est i
    (R.card : ℝ) ≤ 8 * h * w ∧ Threshold.contained R C Z = Threshold.contained I C Z := by
  intro R
  obtain ⟨hits, cap⟩ := report_cap I z est (1 / 4) _ budget (fun i hi => by linarith [err i hi])
  rw [show (3 : ℝ) * (1 / 4) = 3 / 4 by norm_num] at hits cap
  refine ⟨by unfold R; linarith, ?_⟩
  ext i
  simp only [Threshold.contained, mem_filter]
  exact ⟨fun h => ⟨(mem_filter.mp h.1).1, h.2⟩,
    fun hi => ⟨hits i hi.1 (by linarith [full i hi.1 hi.2]), hi.2⟩⟩

/-- Large-scale estimates imply both the report cap and the two alternative
potential steps, without charging false positives or summing overlapping masses. -/
theorem large_step [DecidableEq ι] (I J : Finset ι) (C : ι → Finset α) (c : ι → ℝ)
    (Z : Finset α) (v : α → ℝ) (hv : ∀ x, 0 ≤ v x) (z est : ι → ℝ)
    (G h w : ℝ) (hg : 0 < G) (hw : 0 < w) (cover : Cover I C c Z w)
    (live : ∀ i ∈ I, (C i).Nonempty → i ∈ J)
    (budget : ∑ i ∈ J, max (z i) 0 ≤ h * G)
    (truth : ∀ i ∈ I, i ∈ J → z i = mass v (C i))
    (err : ∀ i ∈ J, |est i - z i| < G / (32 * w)) :
    let R := J.filter fun i => 3 * G / (32 * w) ≤ est i
    let V := Threshold.contained R C Z
    (R.card : ℝ) ≤ 16 * h * w ∧
    (mass v (V.biUnion C) < G / 4 → mass v Z < G / 2) ∧
    (G / 4 ≤ mass v (V.biUnion C) → 1 / 2 ≤ ∑ i ∈ I ∩ V, c i) := by
  intro R V
  obtain ⟨hit, cap⟩ := report_cap J z est _ _ budget err
  rw [← mul_div_assoc (3 : ℝ) G (32 * w)] at hit cap
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < 2 * (G / (32 * w)) by positivity)
    have he : 16 * h * w * (2 * (G / (32 * w))) = h * G := by field_simp; ring
    rw [he]
    exact cap
  apply cover.verified_step V (fun i hi => (mem_filter.mp hi).2) v hv G hg hw
  intro i hi hn
  by_cases ne : (C i).Nonempty
  · have hj := live i hi ne
    by_contra! big
    have eq : 4 * (G / (32 * w)) = G / (8 * w) := by field_simp; ring
    exact hn (mem_filter.mpr ⟨hit i hj (by rw [truth i hi hj, eq]; exact big.le), cover.sub i hi⟩)
  rw [not_nonempty_iff_eq_empty.mp ne, mass, sum_empty]
  positivity

end Scores

/-- Conditioning is on a single public event with probability at least half.
The cost statistic can be chosen afterwards, so this applies to every missing set. -/
theorem conditional_load {β : Type*} (Ω good : Finset β) (p f : β → ℝ) (M : ℝ)
    (sub : good ⊆ Ω) (hp : ∀ i ∈ Ω, 0 ≤ p i) (hf : ∀ i ∈ Ω, 0 ≤ f i)
    (event : 1 / 2 ≤ ∑ i ∈ good, p i) (bound : ∑ i ∈ Ω, p i * f i ≤ M) :
    (∑ i ∈ good, p i * f i) / (∑ i ∈ good, p i) ≤ 2 * M := by
  have h := (sum_le_sum_of_subset_of_nonneg sub
    (fun i hi _ => mul_nonneg (hp i hi) (hf i hi))).trans bound
  have nn : 0 ≤ M := (sum_nonneg fun i hi => mul_nonneg (hp i hi) (hf i hi)).trans bound
  rw [div_le_iff₀ (by linarith : 0 < ∑ i ∈ good, p i)]
  linarith [mul_le_mul_of_nonneg_left event nn]

section Separation

/-- `10` is mandatory for strong labels and impossible for zero labels.
No classification of intermediate roles is required. -/
theorem role_test [Fintype α] (v : α → ℝ) (X Y : Finset α) (t : ℝ)
    (hv : ∀ x, 0 ≤ v x) (total : mass v univ = 1) (lo : 1 / 3 ≤ t) (hi : t ≤ 2 / 3) :
    (3 / 4 ≤ mass v (X ∩ Y) → t ≤ mass v X ∧ ¬ t ≤ 1 - mass v Y) ∧
    (t ≤ mass v X ∧ ¬ t ≤ 1 - mass v Y → mass v (X ∩ Y) ≠ 0) := by
  constructor
  · intro h
    have hx := h.trans (mono_mass hv inter_subset_left)
    have hy := h.trans (mono_mass hv inter_subset_right)
    exact ⟨by linarith, by linarith⟩
  rintro ⟨hx, hy⟩ hz
  have he := score_eq v X Y total
  have nn : 0 ≤ mass v (X ∪ Y)ᶜ := sum_nonneg fun x _ => hv x
  unfold score at he
  linarith

/-- Spacing in the middle-third grid bounds the number of negative outcomes.
Equalities at the upper endpoint count; those at the lower endpoint do not. -/
theorem negative_grid (m : ℕ) (hm : 0 < m) (x y u : ℝ) (hu : 0 ≤ u) (gap : y - x ≤ u) :
    let t := fun j : ℕ => (1 + (j : ℝ) / m) / 3
    (((Threshold.grid m).filter fun j => x < t j ∧ t j ≤ y).card : ℝ) ≤ 3 * m * u + 1 := by
  intro t
  let D := (Threshold.grid m).filter fun j => x < t j ∧ t j ≤ y
  by_cases hn : D.Nonempty
  · let a := D.min' hn
    let b := D.max' hn
    have ha : a ∈ D := min'_mem D hn
    have hb : b ∈ D := max'_mem D hn
    have sub : D ⊆ Icc a b := fun j hj =>
      mem_Icc.mpr ⟨min'_le D _ hj, le_max' D _ hj⟩
    have hab := (mem_Icc.mp (sub ha)).2
    have count := card_le_card sub
    rw [Nat.card_Icc] at count
    have hc : (D.card : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := by exact_mod_cast count
    rw [Nat.cast_sub (by omega : a ≤ b + 1), Nat.cast_add, Nat.cast_one] at hc
    have le : t b - t a ≤ u := by
      linarith [(mem_filter.mp ha).2.1, (mem_filter.mp hb).2.2]
    have res : (b : ℝ) - a ≤ 3 * m * u := by
      have eq : (b : ℝ) - a = 3 * m * (t b - t a) := by unfold t; field_simp; ring
      rw [eq]
      exact mul_le_mul_of_nonneg_left le (by positivity)
    change (D.card : ℝ) ≤ _
    linarith
  change (D.card : ℝ) ≤ _
  rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
  positivity

def Far (g q : ℕ) (col : Finset α → Bool) (S T : Finset α) : Prop :=
  col S ≠ col T ∧ g + (S ∩ T).card < 2 * q * max (S \ T).card (T \ S).card

/-- The positions in a single good list can include repetitions of a measure. -/
def Separated (I : Finset ι) (v : ι → α → ℝ) (S T : Finset α) : Prop :=
  ∃ i ∈ I, (3 / 4 ≤ mass (v i) S ∧ mass (v i) T = 0) ∨
    (3 / 4 ≤ mass (v i) T ∧ mass (v i) S = 0)

variable [DecidableEq ι]

def Keep (I R : Finset ι) (v : ι → α → ℝ) (S : Finset α) : Prop :=
  ∀ i ∈ I, (3 / 4 ≤ mass (v i) S → i ∈ R) ∧ (i ∈ R → mass (v i) S ≠ 0)

/-- Apply the H58 signed selection and decoder, then eliminate every far pair by
the actual report. The cap is on all touched positions, not just strong ones. -/
theorem select_separators [Fintype α] [Fintype ι] {β : Type*} [DecidableEq β]
    (J : Finset β) (I : Finset ι) (v : β → ι → α → ℝ) (t : β → ℝ)
    (X Y : Finset α) (Q : Finset (Finset α)) (col : Finset α → Bool) (g q : ℕ)
    (P K : ℝ) (hj : J.Nonempty) (hv : ∀ j ∈ J, ∀ i ∈ I, ∀ x, 0 ≤ v j i x)
    (tot : ∀ j ∈ J, ∀ i ∈ I, mass (v j i) univ = 1)
    (grid : ∀ j ∈ J, 1 / 3 ≤ t j ∧ t j ≤ 2 / 3)
    (sep : ∀ j ∈ J, ∀ S ∈ Q, ∀ T ∈ Q, Far g q col S T → Separated I (v j) S T)
    (touch : ∀ j ∈ J, ((I.filter fun i => mass (v j i) (X ∩ Y) ≠ 0).card : ℝ) ≤ P)
    (neg : ∑ j ∈ J, (((I.filter fun i => t j ≤ 1 - mass (v j i) Y) \
      (I.filter fun i => t j ≤ mass (v j i) X)).card : ℝ) ≤ J.card * K) :
    let A := fun j => I.filter fun i => t j ≤ mass (v j i) X
    let B := fun j => I.filter fun i => t j ≤ 1 - mass (v j i) Y
    let R := Threshold.selected J A B P K
    ∃ j ∈ J, Threshold.bisect (Threshold.height J.card) A B (Threshold.height J.card) J = {j} ∧
      (R.card : ℝ) ≤ P ∧ Keep I R (v j) (X ∩ Y) ∧
      ∀ S ∈ Q, ∀ T ∈ Q, Keep I R (v j) S → Keep I R (v j) T → ¬ Far g q col S T := by
  intro A B R
  have valid (j) (hj : j ∈ J) : Keep I (A j \ B j) (v j) (X ∩ Y) := by
    intro i hi
    have test := role_test (v j i) X Y (t j) (hv j hj i hi) (tot j hj i hi)
      (grid j hj).1 (grid j hj).2
    simpa [A, B, hi] using test
  have pos (j) (hj : j ∈ J) : ((A j \ B j).card : ℝ) ≤ P := by
    refine le_trans ?_ (touch j hj)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    have hm := (mem_filter.mp (mem_sdiff.mp hi).1).1
    exact mem_filter.mpr ⟨hm, (valid j hj i hm).2 hi⟩
  obtain ⟨j, hm, leaf, report, cap⟩ := Threshold.recover J A B P K hj pos neg
  have eq : R = A j \ B j := by
    unfold R
    rw [Threshold.selected, leaf, singleton_biUnion, report]
  rw [eq]
  refine ⟨j, hm, leaf, cap, valid j hm, ?_⟩
  intro S hs T ht ks kt hf
  obtain ⟨i, hi, h⟩ := sep j hm S hs T ht hf
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact (kt i hi).2 ((ks i hi).1 h₁) h₂
  exact (ks i hi).2 ((kt i hi).1 h₁) h₂

end Separation

section Private

private theorem disjoint_petals (A S T : Finset α) (ne : S ≠ T) (l : List (Finset α))
    (dis : l.Pairwise (fun U V => Disjoint (U \ A) (V \ A))) (hs : S ∈ l) (ht : T ∈ l) :
    Disjoint (S \ A) (T \ A) := by
  induction l with
  | nil => simp at hs
  | cons U l ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp dis
    rcases List.mem_cons.mp hs with rfl | ms
    · exact head T ((List.mem_cons.mp ht).resolve_left ne.symm)
    rcases List.mem_cons.mp ht with rfl | mt
    · exact (head S ms).symm
    exact ih tail ms mt

private theorem fit_petals (A X : Finset α) (l : List (Finset α))
    (dis : l.Pairwise (fun U V => Disjoint (U \ A) (V \ A)))
    (sub : ∀ S ∈ l, S \ A ⊆ X) :
    (l.map fun S => (S \ A).card).sum ≤ X.card := by
  induction l generalizing X with
  | nil => simp
  | cons S l ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp dis
    have bound := ih (X \ (S \ A)) tail (fun T ht x hx => mem_sdiff.mpr
      ⟨sub T (List.mem_cons_of_mem _ ht) hx, fun hs => disjoint_left.mp (head T ht) hs hx⟩)
    rw [List.map_cons, List.sum_cons]
    have := card_sdiff_add_card_eq_card (sub S List.mem_cons_self)
    omega

/-- Every balanced packing inside Alice's input, after far-pair removal, would
meet *both* original budgets. List positions count, even for repeated empty petals. -/
theorem private_budgets (Q : Finset (Finset α)) (col : Finset α → Bool)
    (A X : Finset α) (g q : ℕ) (l : List (Finset α)) (hq : 0 < q)
    (near : ∀ S ∈ Q, ∀ T ∈ Q, ¬ Far g q col S T)
    (pack : IsWitness Q col A q l) (sub : ∀ S ∈ l, S ⊆ X) :
    (l.map fun S => (S \ A).card).sum ≤ min (X.card - A.card) (g + A.card) := by
  obtain ⟨mem, colors, dis⟩ := pack
  have both (b : Bool) : ∃ S ∈ l, col S = b := by
    apply List.mem_map.mp
    rw [colors]
    cases b <;> simp [hq.ne']
  apply le_min
  · obtain ⟨S, hs, _⟩ := both false
    rw [← card_sdiff_of_subset ((mem S hs).2.trans (sub S hs))]
    exact fit_petals A _ l dis fun T ht => sdiff_subset_sdiff (sub T ht) (Subset.refl _)
  have small (S) (hs : S ∈ l) : 2 * q * (S \ A).card ≤ g + A.card := by
    obtain ⟨T, ht, hc⟩ := both (!(col S))
    have hn : col S ≠ col T := by rw [hc]; cases col S <;> decide
    have hd := disjoint_petals A S T (fun h => hn (congrArg col h)) l dis hs ht
    have common : S ∩ T = A := by
      refine Subset.antisymm ?_ (subset_inter (mem S hs).2 (mem T ht).2)
      intro x hx
      by_contra ha
      exact disjoint_left.mp hd (mem_sdiff.mpr ⟨(mem_inter.mp hx).1, ha⟩)
        (mem_sdiff.mpr ⟨(mem_inter.mp hx).2, ha⟩)
    have petal : S \ A = S \ T := by rw [← common]; ext x; simp
    have h := le_of_not_gt fun h => near S (mem S hs).1 T (mem T ht).1 ⟨hn, h⟩
    rw [common] at h
    rw [petal]
    exact (Nat.mul_le_mul_left _ (le_max_left _ _)).trans h
  have bound (r : List (Finset α)) (hr : ∀ S ∈ r, S ∈ l) :
      2 * q * (r.map fun S => (S \ A).card).sum ≤ r.length * (g + A.card) := by
    induction r with
    | nil => simp
    | cons S r ih =>
      rw [List.map_cons, List.sum_cons, Nat.mul_add, List.length_cons, Nat.succ_mul r.length,
        Nat.add_comm]
      exact Nat.add_le_add (ih fun T ht => hr T (List.mem_cons_of_mem _ ht))
        (small S (hr S List.mem_cons_self))
  have len : l.length = 2 * q := by
    rw [← List.length_map (f := col), colors, List.length_append, List.length_replicate,
      List.length_replicate, two_mul]
  have b := bound l fun _ h => h
  rw [len] at b
  exact le_of_mul_le_mul_left b (by positivity)

end Private

section Physical

/-- Public physical types are the fibers of the incidence map, excluding the
all-zero pattern. -/
def pattern (Q : Finset (Finset α)) (x : α) := Q.filter (fun S => x ∈ S)

variable [Fintype α]

def types (Q : Finset (Finset α)) := (univ.image (pattern Q)).erase ∅

def fiber (Q : Finset (Finset α)) (r : Finset (Finset α)) :=
  univ.filter (fun x => pattern Q x = r)

def uniform (D : Finset α) (x : α) : ℝ := if x ∈ D then 1 / (D.card : ℝ) else 0

omit [Fintype α] in
theorem uniform_mass (D S : Finset α) : mass (uniform D) S = Threshold.share D S := by
  unfold mass uniform Threshold.share
  rw [← sum_filter, filter_mem_eq_inter, inter_comm, sum_const, nsmul_eq_mul,
    ← mul_div_assoc, mul_one]

/-- Nonempty patterns give distinct pure role vectors, with unit mass on precisely
the labels in the pattern. -/
theorem physical_roles (Q : Finset (Finset α)) (r : Finset (Finset α)) (hr : r ∈ types Q) :
    (fiber Q r).Nonempty ∧ mass (uniform (fiber Q r)) univ = 1 ∧
    ∀ S ∈ Q, mass (uniform (fiber Q r)) S = if S ∈ r then 1 else 0 := by
  obtain ⟨x, hx, he⟩ := mem_image.mp (mem_erase.mp hr).2
  have ne : (fiber Q r).Nonempty := ⟨x, mem_filter.mpr ⟨hx, he⟩⟩
  have hp : ((fiber Q r).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ne).ne'
  refine ⟨ne, by simp [uniform_mass, Threshold.share, div_self hp], ?_⟩
  intro S hs
  have eq (y) (hy : y ∈ fiber Q r) : S ∈ r ↔ y ∈ S := by
    rw [← (mem_filter.mp hy).2]
    simp [pattern, hs]
  rw [uniform_mass, Threshold.share]
  split
  · next h =>
      rw [inter_eq_left.mpr (show fiber Q r ⊆ S from fun y hy => (eq y hy).mp h), div_self hp]
  · next h =>
      have hd : Disjoint (fiber Q r) S := disjoint_left.mpr fun y hy hs => h ((eq y hy).mpr hs)
      simp [disjoint_iff_inter_eq_empty.mp hd]

/-- Arbitrary missing sets may cut through a type. Charge their actual mass,
not all the classes they touch. -/
theorem physical_load (Q : Finset (Finset α)) (U : Finset α) (b : ℝ) (hb : 0 ≤ b) :
    ∑ r ∈ types Q, (b * (fiber Q r).card) * mass (uniform (fiber Q r)) U ≤ b * U.card := by
  have dis : (↑(types Q) : Set (Finset (Finset α))).PairwiseDisjoint
      (fun r => fiber Q r ∩ U) := by
    intro r _ t _ hn
    exact disjoint_left.mpr fun x hx hy => hn
      (((mem_filter.mp (mem_inter.mp hx).1).2).symm.trans (mem_filter.mp (mem_inter.mp hy).1).2)
  have count : ∑ r ∈ types Q, (fiber Q r ∩ U).card ≤ U.card := by
    rw [← card_biUnion dis]
    apply card_le_card
    intro x hx
    obtain ⟨r, _, hr⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hr).2
  refine le_trans (b := b * (∑ r ∈ types Q, ((fiber Q r ∩ U).card : ℝ))) ?_
    (mul_le_mul_of_nonneg_left (by exact_mod_cast count) hb)
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hp : 0 < ((fiber Q r).card : ℝ) :=
    by exact_mod_cast card_pos.mpr (physical_roles Q r hr).1
  rw [uniform_mass, Threshold.share]
  field_simp
  exact le_rfl

/-- The touched load of a label equals its integral since every touched role is
strong. The total mass is bounded using the union of all labels. -/
theorem physical_caps (Q : Finset (Finset α)) (b J : ℝ) (hb : 0 ≤ b)
    (size : ∀ S ∈ Q, b * S.card ≤ J) :
    (∑ r ∈ types Q, b * (fiber Q r).card) ≤ Q.card * J ∧
    ∀ S ∈ Q, (∑ r ∈ types Q with mass (uniform (fiber Q r)) S ≠ 0,
      b * (fiber Q r).card) ≤ J := by
  constructor
  · let U := Q.biUnion id
    have sub (r) (hr : r ∈ types Q) : fiber Q r ⊆ U := by
      intro x hx
      have eq := (mem_filter.mp hx).2
      obtain ⟨S, hs⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp hr).1
      rw [← eq] at hs
      exact mem_biUnion.mpr ⟨S, (mem_filter.mp hs).1, (mem_filter.mp hs).2⟩
    have h := physical_load Q U b hb
    have eq (r) (hr : r ∈ types Q) : mass (uniform (fiber Q r)) U = 1 := by
      have hp : ((fiber Q r).card : ℝ) ≠ 0 := by
        exact_mod_cast (card_pos.mpr (physical_roles Q r hr).1).ne'
      rw [uniform_mass, Threshold.share, inter_eq_left.mpr (sub r hr), div_self hp]
    have count : U.card ≤ ∑ S ∈ Q, S.card := card_biUnion_le
    refine le_trans (sum_congr rfl fun r hr => by rw [eq r hr, mul_one] :
      (∑ r ∈ types Q, b * (fiber Q r).card) = ∑ r ∈ types Q,
        (b * (fiber Q r).card) * mass (uniform (fiber Q r)) U).le (h.trans ?_)
    refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr count) hb) ?_
    rw [Nat.cast_sum, mul_sum]
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum size
  intro S hs
  rw [sum_filter]
  refine le_trans ?_ ((physical_load Q S b hb).trans (size S hs))
  refine sum_le_sum fun r hr => ?_
  rw [(physical_roles Q r hr).2.2 S hs]
  by_cases h : S ∈ r <;> simp [h]

/-- The three upper budgets for the physical probes when the window ratio does
not exceed the label count. A zero-scale truth contributes no missing mass. -/
theorem window_loads (Q : Finset (Finset α)) (X Y : Finset α) (g k q s : ℕ) (ρ : ℝ)
    (truth : X ∩ Y ∈ Q) (hx : X.card = k) (hy : Y.card = k)
    (hg : Fintype.card α = 2 * k + g) (hp : 0 < s) (hq : q ≤ Q.card + 1)
    (hr : 1 ≤ ρ) (small : ρ ≤ Q.card)
    (window : ∀ S ∈ Q, ((g + S.card : ℕ) : ℝ) ≤ ρ * s) :
    let b := (2 * (q : ℝ) + 1) / s
    let J := (2 * (q : ℝ) + 1) * ρ
    (∑ r ∈ types Q, b * (fiber Q r).card) ≤ (2 * (Q.card : ℝ)) ^ 3 ∧
    (∀ S ∈ Q, (∑ r ∈ types Q with mass (uniform (fiber Q r)) S ≠ 0,
      b * (fiber Q r).card) ≤ J) ∧
    (∑ r ∈ types Q, (b * (fiber Q r).card) * mass (uniform (fiber Q r)) (X ∪ Y)ᶜ) ≤ J := by
  intro b J
  have hb : 0 ≤ b := by unfold b; positivity
  have charge (m : ℕ) (hm : (m : ℝ) ≤ ρ * s) : b * m ≤ J := by
    refine (mul_le_mul_of_nonneg_left hm hb).trans_eq ?_
    unfold b J
    field_simp
  obtain ⟨total, touch⟩ := physical_caps Q b J hb fun S hs =>
    charge _ ((Nat.cast_le.mpr (Nat.le_add_left S.card g)).trans (window S hs))
  refine ⟨total.trans ?_, touch, (physical_load Q _ b hb).trans (charge _ ?_)⟩
  · have coef : 2 * (q : ℝ) + 1 ≤ 8 * Q.card := by
      have : (q : ℝ) ≤ Q.card + (1 : ℝ) := by exact_mod_cast hq
      linarith
    unfold J
    calc
      _ ≤ (Q.card : ℝ) * (8 * Q.card * Q.card) :=
        mul_le_mul_of_nonneg_left (mul_le_mul coef small (by linarith) (by positivity))
          (by positivity)
      _ = _ := by ring
  rw [missing_card X Y k g hx hy hg]
  exact window _ truth

/-- On the positive window, the larger petal of a far pair pays more than one
unit of strong/zero mass. The lower scale bound is applied to a *label*, not
the possibly unlisted core. -/
theorem window_separation (Q : Finset (Finset α)) (S T : Finset α) (hs : S ∈ Q) (ht : T ∈ Q)
    (g q s : ℕ) (col : Finset α → Bool) (hp : 0 < s)
    (scale : ∀ D ∈ Q, 0 < g + D.card → s ≤ g + D.card)
    (far : Far g q col S T) :
    let v := fun r => uniform (fiber Q r)
    let sep := (types Q).filter fun r =>
      (3 / 4 ≤ mass (v r) S ∧ mass (v r) T = 0) ∨ (3 / 4 ≤ mass (v r) T ∧ mass (v r) S = 0)
    1 < ∑ r ∈ sep, ((2 * (q : ℝ) + 1) / s) * (fiber Q r).card := by
  intro v sep
  have side (A B : Finset α) (ha : A ∈ Q) (hb : B ∈ Q)
      (orient : (A = S ∧ B = T) ∨ (A = T ∧ B = S))
      (gap : g + (A ∩ B).card < 2 * q * (A \ B).card) :
      s < (2 * q + 1) * ∑ r ∈ sep, (fiber Q r).card := by
    have pos := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt gap)
    have eq := card_sdiff_add_card_inter A B
    have hmin := scale A ha (by omega)
    have cover : A \ B ⊆ sep.biUnion (fiber Q) := by
      intro x hx
      obtain ⟨hxa, hxb⟩ := mem_sdiff.mp hx
      have ma : A ∈ pattern Q x := mem_filter.mpr ⟨ha, hxa⟩
      have mb : B ∉ pattern Q x := fun h => hxb (mem_filter.mp h).2
      have mr : pattern Q x ∈ types Q := mem_erase.mpr
        ⟨nonempty_iff_ne_empty.mp ⟨A, ma⟩, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩
      have role := (physical_roles Q _ mr).2.2
      have one : 3 / 4 ≤ mass (v (pattern Q x)) A := by
        unfold v; rw [role A ha, ite_eq_left ma]; norm_num
      have zero : mass (v (pattern Q x)) B = 0 := by
        unfold v; rw [role B hb, ite_eq_right mb]
      refine mem_biUnion.mpr ⟨pattern Q x, mem_filter.mpr ⟨mr, ?_⟩,
        mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      rcases orient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨one, zero⟩
      exact Or.inr ⟨one, zero⟩
    have bound := (card_le_card cover).trans card_biUnion_le
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left (2 * q + 1) bound)
    rw [Nat.add_mul, one_mul]
    omega
  have bound : s < (2 * q + 1) * ∑ r ∈ sep, (fiber Q r).card := by
    have gap := far.2
    rcases le_total (S \ T).card (T \ S).card with h | h
    · rw [max_eq_right h, inter_comm] at gap
      exact side T S ht hs (Or.inr ⟨rfl, rfl⟩) gap
    rw [max_eq_left h] at gap
    exact side S T hs ht (Or.inl ⟨rfl, rfl⟩) gap
  rw [← mul_sum, div_mul_eq_mul_div, lt_div_iff₀ (by positivity), one_mul]
  exact_mod_cast bound

end Physical

end
end IntersectionProtocol.Window
