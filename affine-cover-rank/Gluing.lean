import Interp

/-!
# Gluing sparse spectra on independent blocks

After translating the common intersection to zero, restriction in frequency coordinates
is summation along a deleted block. We work with arbitrary finite abelian frequency groups.
`sum_loss` proves the needed deletion estimate by splitting finite sets, without
introducing random variables. `triple_cancel` identifies a single ambient term from
two anchors; `frequent_term` shows that one such term cancels on more than three
quarters of the blocks. Thus `minimizer_glues` needs only a one-term perturbation.
`direct_sum_cover` returns to Walsh sparsity using the additional covering masks;
`affine_gluing` allows a common offset and sparse representatives on selected flats.
-/

namespace AffineCoverRank.Gluing

open Finset Real

noncomputable section

variable {I Ω : Type*} [Fintype I] [AddCommGroup Ω] [Fintype Ω] [DecidableEq Ω]

/-- `p i` deletes block `i`; all other deletions preserve its kernel pointwise. -/
structure Blocks (I Ω : Type*) [AddCommGroup Ω] where
  p : I → Ω →+ Ω
  idem : ∀ i x, p i (p i x) = p i x
  independent : ∀ i j, i ≠ j → ∀ x, p i x = 0 → p j x = x

/-- Push a coefficient table along a frequency projection. -/
def push (p : Ω → Ω) (a : Ω → ℝ) (z : Ω) : ℝ :=
  ∑ x, if p x = z then a x else 0

/-- Nonzero frequencies of a coefficient table. -/
def supp (a : Ω → ℝ) : Finset Ω := univ.filter fun x => a x ≠ 0

variable (B : Blocks I Ω)
omit [Fintype I] [Fintype Ω] [DecidableEq Ω] in
lemma Blocks.keep {i j : I} (h : i ≠ j) (x : Ω) :
    B.p j x - B.p i (B.p j x) = x - B.p i x := by
  have f := B.independent j i h.symm (x - B.p j x) (by rw [map_sub, B.idem, sub_self])
  rw [map_sub] at f
  rw [sub_eq_iff_eq_add.mp f]
  abel

omit [Fintype I] [Fintype Ω] [DecidableEq Ω] in
lemma Blocks.comm (i j : I) (x : Ω) : B.p i (B.p j x) = B.p j (B.p i x) := by
  by_cases h : i = j
  · rw [h]
  have e := B.independent i j h (x - B.p i x) (by rw [map_sub, B.idem, sub_self])
  rw [map_sub] at e
  exact sub_right_injective ((B.keep h x).trans e.symm)

/-- Number of points lost after projecting a finite set, without coefficient cancellation. -/
def loss (S : Finset Ω) (p : Ω → Ω) : ℝ := S.card - ((S.image p).card : ℝ)

private lemma xlog_split {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * logb 2 a + b * logb 2 b + 2 * min a b ≤ (a + b) * logb 2 (a + b) := by
  wlog h : a ≤ b generalizing a b
  · simpa only [add_comm (b * _ : ℝ), min_comm b, add_comm b a] using
      this hb ha (le_of_not_ge h)
  rw [min_eq_left h]
  have hmain : a * log a + b * log b + 2*a * log 2 ≤ (a+b) * log (a+b) := by
    have haux := mul_le_mul_of_nonneg_left
      (log_le_log (by positivity : 0 < 2*a) (show 2*a ≤ a+b by linarith)) ha.le
    have aux : (a+b) * log (a+b) - b * log b ≥ 2*a * log (2*a) - a * log a := by
      have hshift : a * log 2 ≤ b * log ((a+b) / b) := by
        have hl := strictConcaveOn_log_Ioi.concaveOn.2 (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
          (show (2:ℝ) ∈ Set.Ioi 0 by norm_num) (show 0 ≤ 1 - a/b by
            exact sub_nonneg.mpr ((div_le_one hb).mpr h)) (by positivity : 0 ≤ a/b)
          (by ring)
        simp only [smul_eq_mul, log_one, mul_zero, zero_add] at hl
        rw [show (1-a/b)*1+a/b*2 = (a+b)/b by field_simp; ring] at hl
        have hmul := mul_le_mul_of_nonneg_left hl hb.le
        rw [← mul_assoc, mul_div_cancel₀ _ hb.ne'] at hmul
        exact hmul
      rw [log_div (by positivity) hb.ne'] at hshift
      rw [log_mul (by norm_num) ha.ne'] at haux ⊢
      linarith only [haux, hshift]
    rw [log_mul (by norm_num) ha.ne'] at aux
    linarith only [aux]
  unfold logb
  field_simp [show 0 < log 2 from log_pos (by norm_num)]
  linarith only [hmain]

omit [AddCommGroup Ω] [Fintype Ω] in
private lemma split_loss (A C : Finset Ω) (hd : Disjoint A C) (p : Ω → Ω) :
    loss (A ∪ C) p = loss A p + loss C p + ((A.image p ∩ C.image p).card : ℝ) := by
  unfold loss
  rw [card_union_of_disjoint hd, image_union, Nat.cast_add]
  have e := congrArg (Nat.cast : ℕ → ℝ) (card_union_add_card_inter (A.image p) (C.image p))
  push_cast at e
  linarith

omit [Fintype Ω] in
/-- Counting version of the entropy bound: deleting each independent block once
costs at most half a bit per input point per bit of log cardinality. -/
theorem sum_loss (S : Finset Ω) :
    2 * ∑ i, loss S (B.p i) ≤ S.card * logb 2 S.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hinj : ∀ i, Set.InjOn (B.p i) S
    · have hz : ∀ i, loss S (B.p i) = 0 := by
        intro i
        simp [loss, card_image_of_injOn (hinj i)]
      rw [sum_eq_zero fun i _ => hz i, mul_zero]
      rcases S.eq_empty_or_nonempty with h | h
      · simp [h]
      exact mul_nonneg (by positivity)
        (logb_nonneg (by norm_num) (by exact_mod_cast card_pos.mpr h))
    push Not at hinj
    obtain ⟨i, hi⟩ := hinj
    unfold Set.InjOn at hi
    push Not at hi
    obtain ⟨x, hx, y, hy, he, hne⟩ := hi
    let P := fun z => z - B.p i z = x - B.p i x
    let A := S.filter P
    let C := S.filter fun z => ¬ P z
    have hxA : x ∈ A := mem_filter.mpr ⟨hx, rfl⟩
    have hyC : y ∈ C := mem_filter.mpr ⟨hy, by
      unfold P
      rw [he]
      exact fun h => hne (sub_left_injective h).symm⟩
    have hd : Disjoint A C := disjoint_filter_filter_not _ _ _
    have hu : A ∪ C = S := filter_union_filter_not_eq _ _
    have hA := ih A ⟨filter_subset _ _, fun h => disjoint_left.mp hd (h hy) hyC⟩
    have hC := ih C ⟨filter_subset _ _, fun h => disjoint_left.mp hd hxA (h hx)⟩
    have bound : ∑ j, (((A.image (B.p j)) ∩ (C.image (B.p j))).card : ℝ) ≤
        min (A.card : ℝ) C.card := by
      rw [sum_eq_single i]
      · exact_mod_cast le_min
          ((card_le_card inter_subset_left).trans card_image_le)
          ((card_le_card inter_subset_right).trans card_image_le)
      · intro j _ hji
        have hj : Disjoint (A.image (B.p j)) (C.image (B.p j)) := by
          rw [disjoint_left]
          intro z hz hz'
          obtain ⟨u, hu', rfl⟩ := mem_image.mp hz
          obtain ⟨v, hv, he'⟩ := mem_image.mp hz'
          apply (mem_filter.mp hv).2
          unfold P
          rw [← B.keep hji.symm v, he', B.keep hji.symm u]
          exact (mem_filter.mp hu').2
        simp [disjoint_iff_inter_eq_empty.mp hj]
      · simp
    have hs := xlog_split (show 0 < (A.card : ℝ) by exact_mod_cast card_pos.mpr ⟨x, hxA⟩)
      (show 0 < (C.card : ℝ) by exact_mod_cast card_pos.mpr ⟨y, hyC⟩)
    rw [← hu, card_union_of_disjoint hd, Nat.cast_add]
    simp_rw [split_loss A C hd, sum_add_distrib]
    linarith only [hA, hC, hs, bound]

omit [Fintype Ω] in
/-- Two successive deletions, summed over all ordered pairs, including repeats. -/
theorem sum_double_loss (S : Finset Ω) {R : ℝ} (hR : S.card ≤ R) :
    ∑ j, ∑ k, loss S (B.p k ∘ B.p j) ≤ Fintype.card I * (S.card * logb 2 R) := by
  have est (T : Finset Ω) (hT : T.card ≤ S.card) :
      2 * ∑ i, loss T (B.p i) ≤ S.card * logb 2 R := by
    refine (sum_loss B T).trans ?_
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h] at hT ⊢
      simp [hT]
    have hr : 1 ≤ R := le_trans (by exact_mod_cast card_pos.mpr h) hR
    rcases T.eq_empty_or_nonempty with ht | ht
    · simp only [ht, card_empty, Nat.cast_zero, zero_mul]
      exact mul_nonneg (by positivity) (logb_nonneg (by norm_num) hr)
    exact mul_le_mul (by exact_mod_cast hT)
      (logb_le_logb_of_le (by norm_num) (by exact_mod_cast card_pos.mpr ht)
        ((show (T.card : ℝ) ≤ S.card by exact_mod_cast hT).trans hR))
      (logb_nonneg (by norm_num) (by exact_mod_cast card_pos.mpr ht)) (by positivity)
  have split (j k : I) :
      loss S (B.p k ∘ B.p j) = loss S (B.p j) + loss (S.image (B.p j)) (B.p k) := by
    unfold loss
    rw [image_image]
    ring
  simp_rw [split, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum]
  have h1 := mul_le_mul_of_nonneg_left (est S le_rfl) (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  have h2 := sum_le_sum (s := univ) fun j _ => est (S.image (B.p j)) card_image_le
  rw [← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h2
  linarith only [h1, h2]

section Fibers

omit [Fintype I] [AddCommGroup Ω]

/-- An occupied fiber, with no uniqueness assumed. -/
def fiber (S : Finset Ω) (p : Ω → Ω) (z : Ω) := S.filter fun x => p x = z

omit [Fintype Ω] in
private lemma count_fibers (S : Finset Ω) (p : Ω → Ω) :
    ∑ z ∈ S.image p, (fiber S p z).card = S.card := by
  simpa only [fiber, card_eq_sum_ones] using
    sum_fiberwise_of_maps_to (s := S) (t := S.image p) (g := p)
      (fun x hx => mem_image_of_mem _ hx) (fun _ => 1 : Ω → ℕ)

omit [Fintype Ω] in
private lemma card_bad (S : Finset Ω) (p : Ω → Ω) :
    (((S.image p).filter fun z => (fiber S p z).card ≠ 1).card : ℝ) ≤ loss S p := by
  rw [loss, le_sub_iff_add_le]
  norm_cast
  rw [← count_fibers S p, card_eq_sum_ones, sum_filter, card_eq_sum_ones (S.image p),
    ← sum_add_distrib]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  have hpos : 0 < (fiber S p (p x)).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  split <;> omega

private lemma push_comp (p q : Ω → Ω) (a : Ω → ℝ) :
    push q (push p a) = push (q ∘ p) a := by
  funext z
  unfold push
  rw [← sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp [mem_filter]

private lemma push_eq (a : Ω → ℝ) (p : Ω → Ω) (z : Ω) :
    push p a z = ∑ x ∈ fiber (supp a) p z, a x := by
  unfold fiber
  rw [sum_filter]
  refine (sum_subset (subset_univ _) fun x _ hx => ?_).symm
  simp [supp] at hx
  simp [hx]

private lemma push_mem {a : Ω → ℝ} {p : Ω → Ω} {z : Ω} (h : push p a z ≠ 0) :
    z ∈ (supp a).image p := by
  rw [push_eq] at h
  obtain ⟨x, hx⟩ := nonempty_of_ne_empty (show fiber (supp a) p z ≠ ∅ by
    intro e; simp [e] at h)
  exact mem_image.mpr ⟨x, mem_filter.mp hx⟩

private lemma single_coeff (a : Ω → ℝ) (p : Ω → Ω) {z : Ω}
    (h : (fiber (supp a) p z).card = 1) :
    ∃ x ∈ supp a, p x = z ∧ a x = push p a z ∧
      ∀ y ∈ supp a, p y = z → y = x := by
  obtain ⟨x, he⟩ := card_eq_one.mp h
  have hm := mem_filter.mp (show x ∈ fiber (supp a) p z by simp [he])
  refine ⟨x, hm.1, hm.2, by rw [push_eq, he, sum_singleton], fun y hy ey => ?_⟩
  have h' : y ∈ fiber (supp a) p z := mem_filter.mpr ⟨hy, ey⟩
  simpa only [he, mem_singleton] using h'

private lemma single_mem (a : Ω → ℝ) (p : Ω → Ω) {z : Ω}
    (h : (fiber (supp a) p z).card = 1) : push p a z ≠ 0 := by
  obtain ⟨x, hx, _, he, _⟩ := single_coeff a p h
  rw [← he]
  exact (mem_filter.mp hx).2

/-- Compare the first support with the number of classes singleton in all three
tables. A nonsingleton image costs one unit of loss, regardless of multiplicity. -/
private lemma triple_bound (a b c : Ω → ℝ) (p q r : Ω → Ω)
    (hb : push p a = push q b) (hc : push p a = push r c) (G : Finset Ω)
    (good : ∀ z, (fiber (supp a) p z).card = 1 → (fiber (supp b) q z).card = 1 →
      (fiber (supp c) r z).card = 1 → z ∈ G.image p) :
    ((supp a).card : ℝ) ≤ G.card + 2 * loss (supp a) p + loss (supp b) q + loss (supp c) r := by
  let bad (S : Finset Ω) (f : Ω → Ω) := (S.image f).filter fun z => (fiber S f z).card ≠ 1
  have sub : (supp a).image p ⊆ G.image p ∪ bad (supp a) p ∪ bad (supp b) q ∪ bad (supp c) r := by
    intro z hz
    simp only [mem_union]
    by_cases ha : (fiber (supp a) p z).card = 1
    · have hn := single_mem a p ha
      by_cases hq : (fiber (supp b) q z).card = 1
      · by_cases hr : (fiber (supp c) r z).card = 1
        · exact .inl (.inl (.inl (good z ha hq hr)))
        · rw [hc] at hn
          exact .inr (mem_filter.mpr ⟨push_mem hn, hr⟩)
      · rw [hb] at hn
        exact .inl (.inr (mem_filter.mpr ⟨push_mem hn, hq⟩))
    exact .inl (.inl (.inr (mem_filter.mpr ⟨hz, ha⟩)))
  have count : (((supp a).image p).card : ℝ) ≤ G.card + (bad (supp a) p).card +
      (bad (supp b) q).card + (bad (supp c) r).card := by
    norm_cast
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
        (Nat.add_le_add_right card_image_le _)) _)) _))
  have identity : ((supp a).card : ℝ) = ((supp a).image p).card + loss (supp a) p := by
    unfold loss; ring
  unfold bad at count
  linarith only [identity, count, card_bad (supp a) p, card_bad (supp b) q, card_bad (supp c) r]

end Fibers

section Matching

omit [Fintype I]

/-- The canonical partner when the matching fiber is a singleton. -/
private def partner (a : Ω → ℝ) (i j : I) (x : Ω) : Ω := by
  classical
  exact if h : ∃ y ∈ supp (push (B.p j) a), B.p i y = B.p j x then h.choose else 0

/-- Match an `i`-frequency to the `j`-table and restore its missing block. -/
def liftFreq (a : Ω → ℝ) (i j : I) (x : Ω) : Ω :=
  let y := partner B a i j x
  x + (y - B.p i y)

private lemma agreement (a : Ω → ℝ) (i j : I) :
    push (B.p j) (push (B.p i) a) = push (B.p i) (push (B.p j) a) := by
  rw [push_comp, push_comp]
  exact congrArg (fun p => push p a) (funext fun x => B.comm j i x)

private lemma triple_agree (a : Ω → ℝ) (i j k : I) :
    push (B.p k ∘ B.p j) (push (B.p i) a) = push (B.p k ∘ B.p i) (push (B.p j) a) := by
  rw [← push_comp, ← push_comp, agreement B a i j]

private lemma triple_cross (a : Ω → ℝ) (i j k : I) :
    push (B.p k ∘ B.p j) (push (B.p i) a) = push (B.p j ∘ B.p i) (push (B.p k) a) := by
  rw [← push_comp, ← push_comp, agreement B (push (B.p i) a) j k, agreement B a i k]

private lemma partner_exists (a : Ω → ℝ) (i j k : I) (x : Ω)
    (hx : x ∈ supp (push (B.p i) a))
    (hu : ∀ y ∈ supp (push (B.p i) a), B.p k (B.p j y) = B.p k (B.p j x) → y = x) :
    ∃ y ∈ supp (push (B.p j) a), B.p i y = B.p j x := by
  have h : fiber (supp (push (B.p i) a)) (B.p j) (B.p j x) = {x} := by
    ext y
    rw [fiber, mem_filter, mem_singleton]
    exact ⟨fun h => hu y h.1 (congrArg (B.p k) h.2), by rintro rfl; exact ⟨hx, rfl⟩⟩
  have he := single_mem (push (B.p i) a) (B.p j) (show (fiber _ _ _).card = 1 by rw [h]; simp)
  rw [agreement B a i j] at he
  exact mem_image.mp (push_mem he)

private lemma single_match (a : Ω → ℝ) (i j k : I) {x y z : Ω}
    (hx : x ∈ supp (push (B.p i) a)) (ex : B.p k (B.p j x) = z)
    (ux : ∀ u ∈ supp (push (B.p i) a), B.p k (B.p j u) = z → u = x)
    (uy : ∀ u ∈ supp (push (B.p j) a), B.p k (B.p i u) = z → u = y) :
    partner B a i j x = y ∧ B.p i y = B.p j x := by
  have h := partner_exists B a i j k x hx (fun u hu e => ux u hu (e.trans ex))
  have he := h.choose_spec
  have eq := uy _ he.1 ((congrArg (B.p k) he.2).trans ex)
  exact ⟨by unfold partner; rw [dite_eq_left h, eq], eq ▸ he.2⟩

/-- A term selected using only `i,j` cancels on `k` in every common singleton
class. The argument also works for `k = i` or `k = j`. -/
theorem triple_cancel (a : Ω → ℝ) (i j k : I) (hij : i ≠ j) (z : Ω)
    (hi : (fiber (supp (push (B.p i) a)) (B.p k ∘ B.p j) z).card = 1)
    (hj : (fiber (supp (push (B.p j) a)) (B.p k ∘ B.p i) z).card = 1)
    (hk : (fiber (supp (push (B.p k) a)) (B.p j ∘ B.p i) z).card = 1) :
    ∃ x ∈ supp (push (B.p i) a), B.p k (B.p j x) = z ∧
      push (B.p k) a (B.p k (liftFreq B a i j x)) = push (B.p i) a x := by
  obtain ⟨x, hx, ex, cx, ux⟩ := single_coeff _ _ hi
  obtain ⟨y, hy, ey, _, uy⟩ := single_coeff _ _ hj
  obtain ⟨w, _, ew, cw, uw⟩ := single_coeff _ _ hk
  simp only [Function.comp_apply] at ex ey ew ux uy uw
  have he := (single_match B a i j k hx ex ux uy).1
  have hwi := (single_match B a i k j hx ((B.comm j k x).trans ex)
    (fun u hu e => ux u hu ((B.comm k j u).trans e)) uw).2
  have hwj := (single_match B a j k i hy ((B.comm i k y).trans ey)
    (fun u hu e => uy u hu ((B.comm k i u).trans e))
    (fun u hu e => uw u hu ((B.comm j i u).trans e))).2
  refine ⟨x, hx, ex, ?_⟩
  by_cases hik : i = k
  · subst k
    have fix : B.p i x = x := by
      obtain ⟨u, _, rfl⟩ := mem_image.mp (push_mem (mem_filter.mp hx).2)
      exact B.idem i u
    simp [liftFreq, map_sub, B.idem, fix]
  have lift : B.p k (liftFreq B a i j x) = w := by
    unfold liftFreq
    rw [he, map_add, B.independent i k hik (y - B.p i y) (by rw [map_sub, B.idem, sub_self]),
      ← hwi, ← B.keep hik y, ← hwj, B.keep hij w]
    abel
  rw [lift, cw, cx, triple_cross B a i j k]

end Matching

/-- Blocks where a single ambient term cancels a coefficient exactly. -/
def hits (a : Ω → ℝ) (u : Ω) (c : ℝ) : Finset I :=
  univ.filter fun k => push (B.p k) a (B.p k u) = c

private def gap (a : Ω → ℝ) (i j k : I) : ℝ :=
  loss (supp (push (B.p i) a)) (B.p k ∘ B.p j)

private lemma pair_estimate [DecidableEq I] (a : Ω → ℝ)
    (hno : ∀ u c, c ≠ 0 → 4 * ((hits B a u c).card : ℝ) ≤ 3 * Fintype.card I) (i j : I) :
    (Fintype.card I : ℝ) * (supp (push (B.p i) a)).card ≤
      (if i = j then (Fintype.card I : ℝ) * (supp (push (B.p i) a)).card else 0) +
      4 * ∑ k, (2 * gap B a i j k + gap B a j i k + gap B a k i j) := by
  by_cases hij : i = j
  · rw [ite_eq_left hij]
    have hn (u v w : I) : 0 ≤ gap B a u v w :=
      sub_nonneg.mpr (by exact_mod_cast card_image_le)
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sum_nonneg fun k _ =>
      add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hn i j k)) (hn j i k)) (hn k i j)))
  rw [ite_eq_right hij, zero_add]
  let S := supp (push (B.p i) a)
  let H := fun x => hits B a (liftFreq B a i j x) (push (B.p i) a x)
  let G := fun k => S.filter fun x => k ∈ H x
  have count (k : I) : (S.card : ℝ) ≤
      (G k).card + 2 * gap B a i j k + gap B a j i k + gap B a k i j := by
    refine triple_bound _ _ _ _ _ _ (triple_agree B a i j k) (triple_cross B a i j k)
      (G k) fun z hi hj hk => ?_
    obtain ⟨x, hx, ex, hc⟩ := triple_cancel B a i j k hij z hi hj hk
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ _, hc⟩⟩, ex⟩
  have upper : 4 * (∑ k, ((G k).card : ℝ)) ≤ S.card * (3 * Fintype.card I : ℝ) := by
    have e : (∑ k, ((G k).card : ℝ)) = ∑ x ∈ S, ((H x).card : ℝ) := by
      unfold G
      simp_rw [← sum_boole]
      rw [sum_comm]
      simp
    rw [e, mul_sum]
    simpa only [sum_const, nsmul_eq_mul] using
      sum_le_sum (s := S) fun x hx => hno (liftFreq B a i j x) (push (B.p i) a x)
        (mem_filter.mp hx).2
  have lower := sum_le_sum (s := univ) fun k _ => count k
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at lower ⊢
  change (Fintype.card I : ℝ) * S.card ≤ _
  linarith only [upper, lower]

/-- Even a *single* frequency suffices to improve the objective when a nonzero
residual remains. We count ordered triples and charge only the diagonal `i=j`. -/
theorem frequent_term (a : Ω → ℝ) {R : ℝ} (hR : 1 ≤ R)
    (hs : ∀ i, ((supp (push (B.p i) a)).card : ℝ) ≤ R)
    (ht : 16 * logb 2 R + 1 < Fintype.card I)
    (hne : ∃ i, push (B.p i) a ≠ 0) :
    ∃ u c, c ≠ 0 ∧ 3 * (Fintype.card I : ℝ) < 4 * (hits B a u c).card := by
  classical
  by_contra! hno
  let N : ℝ := ∑ i, ((supp (push (B.p i) a)).card : ℝ)
  have hn : 0 < N := by
    obtain ⟨i, hi⟩ := hne
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hi
    exact sum_pos' (fun _ _ => Nat.cast_nonneg _) ⟨i, mem_univ _,
      Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩)⟩
  let t : ℝ := Fintype.card I
  have ht' : 0 < t := lt_trans (by have := logb_nonneg (by norm_num : (1:ℝ) < 2) hR; linarith) ht
  let D := gap B a
  have hD : (∑ i, ∑ j, ∑ k, D i j k) ≤ t * (N * logb 2 R) := by
    unfold N
    rw [sum_mul, mul_sum]
    exact sum_le_sum fun i _ => sum_double_loss B _ (hs i)
  have swap : (∑ i, ∑ j, ∑ k, D j i k) = ∑ i, ∑ j, ∑ k, D i j k := sum_comm
  have cycle : (∑ i, ∑ j, ∑ k, D k i j) = ∑ i, ∑ j, ∑ k, D i j k := by
    simp_rw [show ∀ i, (∑ j, ∑ k, D k i j) = ∑ k, ∑ j, D k i j from fun _ => sum_comm]
    rw [sum_comm]
  have e := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => pair_estimate B a hno i j
  simp only [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, sum_ite_eq, mem_univ,
    ite_true, ← mul_sum] at e
  unfold D at swap cycle hD
  unfold t N at hD
  have hlt := mul_lt_mul_of_pos_left ht (mul_pos ht' hn)
  unfold t N at hlt
  linarith only [e, swap, cycle, hD, hlt]

section Perturbation

omit [Fintype I] [AddCommGroup Ω]

private lemma supp_sub_le (a b : Ω → ℝ) :
    (supp (a - b)).card ≤ (supp a).card + (supp b).card := by
  refine le_trans (card_le_card ?_) (card_union_le (supp a) (supp b))
  intro x hx
  simp only [supp, mem_filter, mem_univ, true_and, mem_union, Pi.sub_apply] at hx ⊢
  by_contra! h
  exact hx (by rw [h.1, h.2, sub_zero])

private lemma push_sub (p : Ω → Ω) (a b : Ω → ℝ) :
    push p (a - b) = push p a - push p b := by
  funext z
  simp only [push, Pi.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by split <;> simp

private lemma supp_push_le (p : Ω → Ω) (a : Ω → ℝ) :
    (supp (push p a)).card ≤ (supp a).card :=
  (card_le_card (show supp (push p a) ⊆ (supp a).image p from
    fun _ h => push_mem (mem_filter.mp h).2)).trans card_image_le

private def term (u : Ω) (c : ℝ) (x : Ω) := if x = u then c else 0

private lemma push_term (p : Ω → Ω) (u : Ω) (c : ℝ) :
    push p (term u c) = term (p u) c := by
  funext z
  unfold push term
  rw [sum_eq_single u]
  · simp [eq_comm]
  · intro x _ hx; simp [hx]
  · simp

private lemma add_term (a : Ω → ℝ) (u : Ω) (c : ℝ) :
    (supp (a + term u c)).card ≤ (supp a).card + 1 := by
  refine le_trans (card_le_card ?_) (card_insert_le u (supp a))
  intro x hx
  by_cases h : x = u
  · exact mem_insert.mpr (.inl h)
  exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _, by
    simpa [term, h] using (mem_filter.mp hx).2⟩))

private lemma sub_term (a : Ω → ℝ) (u : Ω) (c : ℝ) (hc : c ≠ 0) :
    (supp (a - term u c)).card + (if a u = c then 2 else 0) ≤ (supp a).card + 1 := by
  split
  · next h =>
      have hu : u ∈ supp a := mem_filter.mpr ⟨mem_univ _, h ▸ hc⟩
      have sub : supp (a - term u c) ⊆ (supp a).erase u := by
        intro x hx
        by_cases e : x = u
        · exact False.elim ((mem_filter.mp hx).2 (by simp [term, e, h]))
        exact mem_erase.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, by
          simpa [term, e] using (mem_filter.mp hx).2⟩⟩
      have hle := card_le_card sub
      rw [card_erase_of_mem hu] at hle
      have hn := card_pos.mpr ⟨u, hu⟩
      omega
  · have he : a - term u c = a + term u (-c) := by
      funext x; by_cases he : x = u <;> simp [term, sub_eq_add_neg, he]
    rw [he, add_zero]
    exact add_term _ _ _

end Perturbation

/-- Twice the objective, multiplied by the number of blocks, so it is integer valued. -/
def cost (a g : Ω → ℝ) : ℕ :=
  Fintype.card I * (supp g).card + 2 * ∑ i, (supp (push (B.p i) (a - g))).card

private lemma improves (a g : Ω → ℝ) (u : Ω) (c : ℝ) (hc : c ≠ 0)
    (hf : 3 * (Fintype.card I : ℝ) < 4 * (hits B (a - g) u c).card) :
    cost B a (g + term u c) < cost B a g := by
  have h : 3 * Fintype.card I < 4 * (hits B (a - g) u c).card := by exact_mod_cast hf
  have gain (i : I) :
      (supp (push (B.p i) (a - (g + term u c)))).card +
      (if push (B.p i) (a - g) (B.p i u) = c then 2 else 0) ≤
      (supp (push (B.p i) (a - g))).card + 1 := by
    rw [← sub_sub, push_sub _ (a - g), push_term]
    exact sub_term _ _ _ hc
  have total := sum_le_sum (s := univ) fun i _ => gain i
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ,
    smul_eq_mul, smul_eq_mul] at total
  unfold hits at h
  have hterm := Nat.mul_le_mul_left (Fintype.card I) (add_term g u c)
  rw [Nat.mul_add, mul_one] at hterm
  unfold cost
  omega

/-- Every minimizer agrees on all selected flats, with support at most twice
the original mean sparsity. -/
theorem minimizer_glues (a g : Ω → ℝ) {M : ℕ}
    (hs : ∀ i, (supp (push (B.p i) a)).card ≤ M)
    (ht : 16 * logb 2 (3 * (M : ℝ)) + 1 < Fintype.card I)
    (hmin : ∀ b, cost B a g ≤ cost B a b) :
    (supp g).card ≤ 2 * M ∧ ∀ i, push (B.p i) g = push (B.p i) a := by
  have hlog : 0 ≤ logb 2 (3 * (M : ℝ)) := by
    by_cases hm : M = 0
    · simp [hm]
    exact logb_nonneg (by norm_num) (by have h : (1:ℝ) ≤ M := by exact_mod_cast Nat.pos_of_ne_zero hm
                                        linarith)
  have ht' : 0 < Fintype.card I := by
    exact_mod_cast (show (0:ℝ) < Fintype.card I by linarith)
  have bound : (supp g).card ≤ 2 * M := by
    apply Nat.le_of_mul_le_mul_left _ ht'
    calc
      _ ≤ cost B a g := Nat.le_add_right _ _
      _ ≤ cost B a 0 := hmin _
      _ = 2 * ∑ i, (supp (push (B.p i) a)).card := by simp [cost, supp]
      _ ≤ 2 * ∑ _ : I, M := Nat.mul_le_mul_left _ (sum_le_sum fun i _ => hs i)
      _ = _ := by simp [mul_left_comm]
  refine ⟨bound, ?_⟩
  have hr (i : I) : ((supp (push (B.p i) (a - g))).card : ℝ) ≤ 3 * M := by
    rw [push_sub]
    norm_cast
    have h := (supp_push_le (B.p i) g).trans bound
    have h' := supp_sub_le (push (B.p i) a) (push (B.p i) g)
    have := hs i
    omega
  intro i
  by_contra hi
  have hne : push (B.p i) (a - g) ≠ 0 := by rw [push_sub]; exact sub_ne_zero.mpr (Ne.symm hi)
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  have hp : 1 ≤ ((supp (push (B.p i) (a - g))).card : ℝ) := by
    exact_mod_cast card_pos.mpr (show (supp (push (B.p i) (a - g))).Nonempty
      from ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩)
  obtain ⟨u, c, hc, hf⟩ := frequent_term B (a - g) (hp.trans (hr i)) hr ht ⟨i, hne⟩
  exact (hmin _).not_gt (improves B a g u c hc hf)

/-- The direct-sum step, including existence of a sparse simultaneous extension. -/
theorem sparse_gluing (B : Blocks I Ω) (a : Ω → ℝ) {M : ℕ}
    (hs : ∀ i, (supp (push (B.p i) a)).card ≤ M)
    (ht : 16 * logb 2 (3 * (M : ℝ)) + 1 < Fintype.card I) :
    ∃ g : Ω → ℝ, (supp g).card ≤ 2 * M ∧ ∀ i, push (B.p i) g = push (B.p i) a := by
  classical
  have ex : ∃ n : ℕ, ∃ g, cost B a g = n := ⟨_, 0, rfl⟩
  obtain ⟨g, hg⟩ := Nat.find_spec ex
  exact ⟨g, minimizer_glues B a g hs ht fun b => hg.le.trans (Nat.find_min' ex ⟨b, rfl⟩)⟩

/-- A nonzero table whose pushforwards all vanish has at least `2^t` terms. -/
theorem vanishing_lower (a : Ω → ℝ) (ha : a ≠ 0) (hz : ∀ i, push (B.p i) a = 0) :
    (Fintype.card I : ℝ) ≤ logb 2 (supp a).card := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp ha
  have hp : 0 < ((supp a).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩)
  have step (i : I) : ((supp a).card : ℝ) ≤ 2 * loss (supp a) (B.p i) := by
    have hb := card_bad (supp a) (B.p i)
    have he : ∀ z ∈ (supp a).image (B.p i), (fiber (supp a) (B.p i) z).card ≠ 1 :=
      fun z _ h => single_mem a (B.p i) h (by rw [hz]; rfl)
    rw [filter_eq_self.mpr he] at hb
    unfold loss at hb ⊢
    linarith
  have h := sum_le_sum (s := univ) fun i _ => step i
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h
  exact le_of_mul_le_mul_right ((h.trans (sum_loss B (supp a))).trans_eq (mul_comm _ _)) hp

/-! ## Application to Walsh spectra -/

variable {d : ℕ}

/-- The primal flat annihilating the kernel of a block deletion. -/
def onFlat (p : Cube d →+ Cube d) (x : Cube d) : Prop :=
  ∀ v, p v = 0 → chi v x = 1

/-- A projected table is zero exactly when the function vanishes on the flat. -/
theorem push_walsh_zero (p : Cube d →+ Cube d) (f : Cube d → ℝ) :
    push p (walsh f) = 0 ↔ ∀ x, onFlat p x → f x = 0 := by
  constructor
  · intro h x hx
    have eq (u v : Cube d) (e : p u = p v) : chi u x = chi v x := by
      have hχ := hx (u + v) (by rw [map_add, e, add_self_cube])
      rw [chi_add_left, ← chi_mul_self v x] at hχ
      exact mul_right_cancel₀ (show chi v x ≠ 0 from
        left_ne_zero_of_mul (by rw [chi_mul_self]; norm_num : chi v x * chi v x ≠ 0)) hχ
    have hsum : (∑ u, walsh f u * chi u x) = 0 := by
      rw [← sum_fiberwise univ (fun u => p u)]
      refine sum_eq_zero fun z _ => ?_
      by_cases hz : ∃ v, p v = z
      · obtain ⟨v, rfl⟩ := hz
        calc
          _ = ∑ u with p u = p v, walsh f u * chi v x :=
            sum_congr rfl fun u hu => by rw [eq u v (mem_filter.mp hu).2]
          _ = push p (walsh f) (p v) * chi v x := by rw [← sum_mul, push, ← sum_filter]
          _ = 0 := by rw [h]; simp
      exact sum_eq_zero fun u hu => False.elim (hz ⟨u, (mem_filter.mp hu).2⟩)
    rw [walsh_inversion] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (by positivity)
  · intro h
    funext z
    change push p (walsh f) z = 0
    rw [push, ← sum_filter]
    unfold walsh
    rw [sum_comm]
    refine sum_eq_zero fun x _ => ?_
    rw [← mul_sum]
    by_cases hx : onFlat p x
    · rw [h x hx, zero_mul]
    unfold onFlat at hx
    push Not at hx
    obtain ⟨v, hv, hχ⟩ := hx
    let s := univ.filter fun u => p u = z
    have e : (∑ u ∈ s, chi u x) * chi v x = ∑ u ∈ s, chi u x := by
      rw [sum_mul]
      refine sum_nbij' (fun u => u + v) (fun u => u + v) ?_ ?_ ?_ ?_ ?_
      · simp [s, map_add, hv]
      · simp [s, map_add, hv]
      · intro u _; rw [add_assoc, add_self_cube, add_zero]
      · intro u _; rw [add_assoc, add_self_cube, add_zero]
      · intro u _; rw [chi_add_left]
    have hz : (∑ u ∈ s, chi u x) = 0 := by
      by_contra hn
      apply hχ
      exact mul_left_cancel₀ hn (e.trans (mul_one _).symm)
    exact mul_eq_zero_of_right _ hz

private lemma walsh_sub (f g : Cube d → ℝ) : walsh (f - g) = walsh f - walsh g := by
  funext u; simp [walsh, sub_mul, sum_sub_distrib]

private lemma synthesis (a : Cube d → ℝ) : ∃ g : Cube d → ℝ, walsh g = a := by
  refine ⟨fun x => walsh a x / 2 ^ d, funext fun u => ?_⟩
  calc
    _ = (∑ x, walsh a x * chi x u) / 2 ^ d := by
      rw [sum_div]
      exact sum_congr rfl fun x _ => by rw [chi_comm u x, div_mul_eq_mul_div]
    _ = _ := by rw [walsh_inversion]; field_simp

/-- Direct-sum branch. The selected flats have been translated to contain zero.
`hs` counts the actual, possibly cancelling, restricted spectra. The additional
cover may use arbitrary masks `V` with the stated product and support bounds. -/
theorem direct_sum_cover (P : Blocks I (Cube d)) (h : Cube d → ℝ) {M w : ℕ}
    (hs : ∀ i, (supp (push (P.p i) (walsh h))).card ≤ M)
    (ht : 16 * logb 2 (3 * (M : ℝ)) + 1 < Fintype.card I)
    (hv : logb 2 (3 * (M : ℝ) * 2 ^ w) < Fintype.card I)
    (cover : ∀ x, ∃ V : Cube d → ℝ, V x ≠ 0 ∧ sp V ≤ 2 ^ w ∧ sp (h * V) ≤ M * 2 ^ w) :
    sp h ≤ 2 * M := by
  obtain ⟨a, ha, he⟩ := sparse_gluing P (walsh h) hs ht
  obtain ⟨g, hg⟩ := synthesis a
  have hsg : sp g ≤ 2 * M := by change (supp (walsh g)).card ≤ _; rw [hg]; exact ha
  have agree (i : I) (x : Cube d) (hx : onFlat (P.p i) x) : (h - g) x = 0 := by
    apply (push_walsh_zero _ _).mp _ x hx
    rw [walsh_sub, push_sub, hg, he, sub_self]
  suffices h = g by rwa [this]
  funext x
  obtain ⟨V, hV, hsV, hhV⟩ := cover x
  let b := (h - g) * V
  have hb : sp b ≤ 3 * M * 2 ^ w := by
    have hbg := (sp_mul_le g V).trans (Nat.mul_le_mul hsg hsV)
    change (supp (walsh ((h - g) * V))).card ≤ _
    rw [sub_mul, walsh_sub]
    refine (supp_sub_le _ _).trans ?_
    change sp (h * V) + sp (g * V) ≤ _
    exact (Nat.add_le_add hhV hbg).trans_eq (by ring)
  have hz (i : I) : push (P.p i) (walsh b) = 0 :=
    (push_walsh_zero _ _).mpr fun y hy => by
      change (h - g) y * V y = 0
      rw [agree i y hy, zero_mul]
  have zero : walsh b = 0 := by
    by_contra hn
    have hp : 0 < ((supp (walsh b)).card : ℝ) := by
      obtain ⟨u, hu⟩ := Function.ne_iff.mp hn
      exact Nat.cast_pos.mpr (card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩⟩)
    exact hv.not_ge ((vanishing_lower P _ hn hz).trans
      (logb_le_logb_of_le (by norm_num) hp (by exact_mod_cast hb)))
  have hinv := walsh_inversion b x
  rw [zero] at hinv
  have hz' : (2 : ℝ)^d * ((h x - g x) * V x) = 0 := by simpa [b] using hinv.symm
  exact sub_eq_zero.mp (mul_right_cancel₀ hV
    (((mul_eq_zero.mp hz').resolve_left (by positivity)).trans (zero_mul _).symm))

private lemma sp_shift (f : Cube d → ℝ) (b : Cube d) : sp (fun x => f (x + b)) = sp f := by
  have he (u : Cube d) : walsh (fun x => f (x + b)) u = chi u b * walsh f u := by
    simpa only [walsh, mul_comm] using row_transform f u b
  unfold sp wsupp
  congr 1
  ext u
  have hn : chi u b ≠ 0 := left_ne_zero_of_mul
    (show chi u b * chi u b ≠ 0 by rw [chi_mul_self]; norm_num)
  simp [he, hn]

/-- Selected affine flats through `b` with independent normal blocks. Each
restricted function may be specified by *any* ambient representative of sparsity
at most `M`. The rest of the cover only needs a sparse mask nonzero at each point
and a sparse representative agreeing wherever that mask is nonzero. -/
theorem affine_gluing (P : Blocks I (Cube d)) (h : Cube d → ℝ) (b : Cube d) {M w : ℕ}
    (selected : ∀ i, ∃ g : Cube d → ℝ, sp g ≤ M ∧
      ∀ x, onFlat (P.p i) x → h (x + b) = g (x + b))
    (cover : ∀ x, ∃ V g : Cube d → ℝ, V x ≠ 0 ∧ sp V ≤ 2 ^ w ∧ sp g ≤ M ∧ h * V = g * V)
    (ht : 16 * logb 2 (3 * (M : ℝ)) + w + 1 < Fintype.card I) : sp h ≤ 2 * M := by
  rw [← sp_shift h b]
  apply direct_sum_cover P _ (M := M) (w := w)
  · intro i
    obtain ⟨g, hg, e⟩ := selected i
    let f := fun x => h (x + b)
    let q := fun x => g (x + b)
    have hz := (push_walsh_zero (P.p i) (f - q)).mpr
      (fun x hx => sub_eq_zero.mpr (e x hx))
    rw [walsh_sub, push_sub, sub_eq_zero] at hz
    change (supp (push (P.p i) (walsh f))).card ≤ _
    rw [hz]
    exact (supp_push_le _ _).trans ((sp_shift g b).le.trans hg)
  · linarith [Nat.cast_nonneg (α := ℝ) w]
  · by_cases hm : M = 0
    · simp [hm] at ht ⊢
      exact_mod_cast (show (0 : ℝ) < Fintype.card I by linarith [Nat.cast_nonneg (α := ℝ) w])
    have hM : (1 : ℝ) ≤ M := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hp : 0 ≤ logb 2 (3 * (M : ℝ)) := logb_nonneg (by norm_num) (by linarith)
    rw [logb_mul (by positivity) (by positivity), logb_pow, logb_self_eq_one (by norm_num)]
    linarith
  · intro x
    obtain ⟨V, g, hx, hV, hg, he⟩ := cover (x + b)
    refine ⟨fun y => V (y + b), hx, (sp_shift V b).le.trans hV, ?_⟩
    change sp (fun y => (h * V) (y + b)) ≤ _
    rw [sp_shift, he]
    exact (sp_mul_le _ _).trans (Nat.mul_le_mul hg hV)

end

end AffineCoverRank.Gluing
