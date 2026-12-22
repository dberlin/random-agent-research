import Mathlib

/-!
# Counting steps for average degree six (Section 12.6, Lemmas 35.28 to 35.33)

The bounds `60` and `61` of Theorem 35.19 are not formalized. This file checks the following
steps of their proofs.

* Lemma 35.30(a). `Opp G e f`: the edges `e = u w` and `f = g h` satisfy `u ~ g` and `w ~ h`.
  `opp_degree`: in a graph with all degrees at most `6`, an edge `e` is opposite to at most five
  edges of a matching that does not cover its ends. `opp_codegree`: in a graph without closed
  walks of length five in which two vertices have at most two common neighbours, two edges of a
  matching are opposite to at most two common edges of another matching. `codegree_count` is the
  convexity count, `table_equal` and `table_next` the numbers `Θ₀`, `Θ₁`, and `opp_table_equal`,
  `opp_table_next` the resulting bounds for two matchings.
* The consequences of (16.32): `private_edges_59`, `private_edges_60`, with `private_edges_mixed`
  for the case of 15 and 14 edges, and `rate_59`, `rate_mixed`, `rate_60` for (16.33), (16.34) and
  the inequality `21 θ ≤ 49 a + 13 r`.
* `closing_59`, `closing_60`, `closing_one_pair`, `closing_two_pairs`: the final sums.
* `deficits_sum_eight`, `residual_threes`: the deficits in Lemma 35.33.
* `sixteen_dvd_card` and `card_ne_28`; `eight_dvd_card` and `card_ne_60`: the counts of the values
  of `f` in Steps 4 and 5 of Lemma 35.33.
* `cube_deletion`: the last step of Lemma 35.28. Any three vertices of even weight in the 5-cube
  leave at least two vertices of odd weight with at most three neighbours.
-/

namespace InducedMatchingCovers

open Finset

set_option linter.unusedSectionVars false

/-! ## Opposite edges -/

section Opposite

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- The edges `e` and `f` are joined by two disjoint edges of `G`: together with these they form a
four-cycle if `e` and `f` are disjoint edges of `G`. -/
def Opp (e f : Sym2 V) : Prop :=
  ∃ u w g h, e = s(u, w) ∧ f = s(g, h) ∧ G.Adj u g ∧ G.Adj w h

variable {G}

/-- For a given order of the ends of `e`, the ends of `f` can be named accordingly. -/
lemma Opp.named {u w : V} {f : Sym2 V} (h : Opp G s(u, w) f) :
    ∃ g h, f = s(g, h) ∧ G.Adj u g ∧ G.Adj w h := by
  obtain ⟨u', w', g, h, he, hf, hug, hwh⟩ := h
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨g, h, hf, hug, hwh⟩
  · exact ⟨h, g, by rw [hf, Sym2.eq_swap], hwh, hug⟩

/-- An edge is opposite to at most five edges of a matching that does not cover its ends, if the
degrees are at most six. -/
theorem opp_degree [Fintype V] [DecidableRel G.Adj] {u w : V} (huw : G.Adj u w)
    (hdeg : G.degree u ≤ 6) (B : Finset (Sym2 V))
    (hB : ∀ e ∈ B, ∀ f ∈ B, ∀ x, x ∈ e → x ∈ f → e = f) (hw : ∀ f ∈ B, w ∉ f)
    (hopp : ∀ f ∈ B, Opp G s(u, w) f) : B.card ≤ 5 := by
  classical
  have : Nonempty V := ⟨u⟩
  have key : ∀ f ∈ B, ∃ g, g ∈ f ∧ G.Adj u g := by
    intro f hf
    obtain ⟨g, h, rfl, hug, -⟩ := (hopp f hf).named
    exact ⟨g, Sym2.mem_mk_left _ _, hug⟩
  choose! φ h1 h2 using key
  have hcard : B.card ≤ ((G.neighborFinset u).erase w).card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro f hf
      have hf' : f ∈ B := hf
      refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_, ?_⟩)
      · intro hh
        exact hw f hf' (hh ▸ h1 f hf')
      · exact (G.mem_neighborFinset u _).mpr (h2 f hf')
    · intro f hf f' hf' hff
      exact hB f hf f' hf' (φ f) (h1 f hf) (hff ▸ h1 f' hf')
  have h3 : ((G.neighborFinset u).erase w).card + 1 = G.degree u :=
    Finset.card_erase_add_one ((G.mem_neighborFinset u w).mpr huw)
  omega

/-- Two different edges of a matching are opposite to at most two common edges of a matching. -/
theorem opp_codegree
    (hfive : ∀ a b c d e, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → ¬ G.Adj e a)
    (hcodeg : ∀ x y, x ≠ y → ∀ S : Finset V, (∀ z ∈ S, G.Adj x z ∧ G.Adj y z) → S.card ≤ 2)
    {e e' : Sym2 V} (he' : e' ∈ G.edgeSet) (hdis : ∀ x, x ∈ e → x ∉ e')
    (B : Finset (Sym2 V)) (hB : ∀ f ∈ B, ∀ f' ∈ B, ∀ x, x ∈ f → x ∈ f' → f = f')
    (hopp : ∀ f ∈ B, Opp G e f ∧ Opp G e' f) : B.card ≤ 2 := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp
  induction e using Sym2.ind with
  | _ u w =>
  have : Nonempty V := ⟨u⟩
  -- name the ends of `e'` so that `f₀` pairs `u` with `u'`
  obtain ⟨u', w', rfl, h0, h0', h0'', -⟩ : ∃ u' w', e' = s(u', w') ∧
      ∃ g₀, G.Adj u g₀ ∧ G.Adj u' g₀ ∧ True := by
    obtain ⟨g, h, rfl, hug, -⟩ := (hopp f₀ hf₀).1.named
    obtain ⟨a, b, g', h', hab, hgh, ha, hb⟩ := (hopp _ hf₀).2
    rcases Sym2.eq_iff.mp hgh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨a, b, hab, g, hug, ha, trivial⟩
    · exact ⟨b, a, by rw [hab, Sym2.eq_swap], g, hug, hb, trivial⟩
  have hadj : G.Adj u' w' := G.mem_edgeSet.mp he'
  have huu : u ≠ u' := fun h =>
    hdis u (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_left _ _)
  have key : ∀ f ∈ B, ∃ g, g ∈ f ∧ G.Adj u g ∧ G.Adj u' g := by
    intro f hf
    obtain ⟨g, h, rfl, hug, -⟩ := (hopp f hf).1.named
    obtain ⟨g', h', hgh, ha, hb⟩ := (hopp _ hf).2.named
    rcases Sym2.eq_iff.mp hgh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨g, Sym2.mem_mk_left _ _, hug, ha⟩
    · exact absurd h0'.symm (hfive u g w' u' h0 hug hb.symm hadj.symm h0'')
  choose! φ h1 h2 using key
  have hinj : Set.InjOn φ B := fun f hf f' hf' hff =>
    hB f hf f' hf' (φ f) (h1 f hf) (hff ▸ h1 f' hf')
  rw [← Finset.card_image_of_injOn hinj]
  refine hcodeg u u' huu _ (fun z hz => ?_)
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hz
  exact h2 f hf

end Opposite

/-! ## The convexity count -/

section Convexity

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- If each two of the `b` elements of `B` have at most two common neighbours in `A`, then the sum
of `d (d - 1)` over the degrees `d` of the elements of `A` is at most `2 b (b - 1)`. -/
theorem codegree_count (A : Finset α) (B : Finset β) (R : α → β → Prop) [∀ x y, Decidable (R x y)]
    (h : ∀ y ∈ B, ∀ y' ∈ B, y ≠ y' → (A.filter (fun x => R x y ∧ R x y')).card ≤ 2) :
    ∑ x ∈ A, (B.filter (R x)).card * ((B.filter (R x)).card - 1) ≤
      2 * (B.card * (B.card - 1)) := by
  have h1 : ∀ x, (B.filter (R x)).card * ((B.filter (R x)).card - 1) =
      ∑ q ∈ B.offDiag, if R x q.1 ∧ R x q.2 then 1 else 0 := by
    intro x
    rw [← Finset.card_filter, Nat.mul_sub_one, ← Finset.offDiag_card]
    congr 1
    ext q
    simp only [Finset.mem_offDiag, Finset.mem_filter]
    tauto
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
  calc ∑ q ∈ B.offDiag, ∑ x ∈ A, (if R x q.1 ∧ R x q.2 then 1 else 0)
      ≤ ∑ _q ∈ B.offDiag, 2 := by
        refine Finset.sum_le_sum (fun q hq => ?_)
        obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hq
        rw [← Finset.card_filter]
        exact h _ ha _ hb hab
    _ = 2 * (B.card * (B.card - 1)) := by
        rw [Finset.sum_const, Finset.offDiag_card, Nat.mul_sub_one, smul_eq_mul, mul_comm]

/-- The tangent form of the convexity bound: `2 q θ ≤ 2 b (b - 1) + a q (q + 1)` for every `q`,
where `θ` is the number of related pairs. -/
theorem codegree_tangent (A : Finset α) (B : Finset β) (R : α → β → Prop)
    [∀ x y, Decidable (R x y)]
    (h : ∀ y ∈ B, ∀ y' ∈ B, y ≠ y' → (A.filter (fun x => R x y ∧ R x y')).card ≤ 2) (q : ℕ) :
    2 * q * ∑ x ∈ A, (B.filter (R x)).card ≤
      2 * (B.card * (B.card - 1)) + A.card * (q * (q + 1)) := by
  have h1 := codegree_count A B R h
  have h2 : ∀ d : ℕ, 2 * q * d ≤ d * (d - 1) + q * (q + 1) := by
    intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hd
    simp only [Nat.add_sub_cancel]
    rcases le_total q c with hq | hq
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hq
      nlinarith [Nat.zero_le (t * t)]
    · rcases Nat.eq_or_lt_of_le hq with rfl | hq
      · nlinarith
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hq
        nlinarith [Nat.zero_le (t * t)]
  calc 2 * q * ∑ x ∈ A, (B.filter (R x)).card
      = ∑ x ∈ A, 2 * q * (B.filter (R x)).card := Finset.mul_sum _ _ _
    _ ≤ ∑ x ∈ A, ((B.filter (R x)).card * ((B.filter (R x)).card - 1) + q * (q + 1)) :=
        Finset.sum_le_sum (fun x _ => h2 _)
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        omega

lemma related_le_mul (A : Finset α) (B : Finset β) (R : α → β → Prop) [∀ x y, Decidable (R x y)] :
    ∑ x ∈ A, (B.filter (R x)).card ≤ A.card * B.card := by
  rw [← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum (fun x _ => Finset.card_filter_le _ _)

/-- The numbers `Θ₀(n)`, `n ≤ 5`, of Lemma 35.30(a). -/
def Theta0 : ℕ → ℕ := fun n => [0, 1, 4, 7, 12, 16].getD n 0

/-- The numbers `Θ₁(n)`, `n ≤ 7`, of Lemma 35.30(a). -/
def Theta1 : ℕ → ℕ := fun n => [0, 2, 5, 9, 13, 18, 24, 30].getD n 0

theorem table_equal {n : ℕ} (hn : n ≤ 5) (A : Finset α) (B : Finset β) (hA : A.card = n)
    (hB : B.card = n) (R : α → β → Prop) [∀ x y, Decidable (R x y)]
    (h : ∀ y ∈ B, ∀ y' ∈ B, y ≠ y' → (A.filter (fun x => R x y ∧ R x y')).card ≤ 2) :
    ∑ x ∈ A, (B.filter (R x)).card ≤ Theta0 n := by
  have h0 := related_le_mul A B R
  have h2 := codegree_tangent A B R h 2
  have h3 := codegree_tangent A B R h 3
  rw [hA, hB] at h0 h2 h3
  interval_cases n <;> simp [Theta0] at * <;> omega

theorem table_next {n : ℕ} (hn : n ≤ 7) (A : Finset α) (B : Finset β) (hA : A.card = n + 1)
    (hB : B.card = n) (R : α → β → Prop) [∀ x y, Decidable (R x y)]
    (h : ∀ y ∈ B, ∀ y' ∈ B, y ≠ y' → (A.filter (fun x => R x y ∧ R x y')).card ≤ 2) :
    ∑ x ∈ A, (B.filter (R x)).card ≤ Theta1 n := by
  have h0 := related_le_mul A B R
  have h1 := codegree_tangent A B R h 1
  have h2 := codegree_tangent A B R h 2
  have h3 := codegree_tangent A B R h 3
  rw [hA, hB] at h0 h1 h2 h3
  interval_cases n <;> simp [Theta1] at * <;> omega

end Convexity

/-! ## The tables for two matchings of a graph -/

section Matchings

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

lemma opp_symm {e f : Sym2 V} (h : Opp G e f) : Opp G f e := by
  obtain ⟨u, w, g, h, he, hf, h1, h2⟩ := h
  exact ⟨g, h, u, w, hf, he, h1.symm, h2.symm⟩

lemma opp_common
    (hfive : ∀ a b c d e, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → ¬ G.Adj e a)
    (hcodeg : ∀ x y, x ≠ y → ∀ S : Finset V, (∀ z ∈ S, G.Adj x z ∧ G.Adj y z) → S.card ≤ 2)
    (A B : Finset (Sym2 V)) (hBE : ∀ f ∈ B, f ∈ G.edgeSet)
    (hA : ∀ e ∈ A, ∀ f ∈ A, ∀ x, x ∈ e → x ∈ f → e = f)
    (hB : ∀ e ∈ B, ∀ f ∈ B, ∀ x, x ∈ e → x ∈ f → e = f) [∀ e f, Decidable (Opp G e f)]
    (y : Sym2 V) (hy : y ∈ B) (y' : Sym2 V) (hy' : y' ∈ B) (hne : y ≠ y') :
    (A.filter (fun x => Opp G x y ∧ Opp G x y')).card ≤ 2 := by
  refine opp_codegree hfive hcodeg (e := y) (e' := y') (hBE y' hy')
    (fun x hx hx' => hne (hB y hy y' hy' x hx hx')) _ ?_ ?_
  · intro f hf f' hf' x hx hx'
    exact hA f (Finset.mem_filter.mp hf).1 f' (Finset.mem_filter.mp hf').1 x hx hx'
  · intro f hf
    exact ⟨opp_symm (Finset.mem_filter.mp hf).2.1, opp_symm (Finset.mem_filter.mp hf).2.2⟩

/-- **Lemma 35.30(a), equal numbers of private edges.** `A` and `B` are the sets of private edges;
only that they are matchings, and that `B` consists of edges, is used. -/
theorem opp_table_equal
    (hfive : ∀ a b c d e, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → ¬ G.Adj e a)
    (hcodeg : ∀ x y, x ≠ y → ∀ S : Finset V, (∀ z ∈ S, G.Adj x z ∧ G.Adj y z) → S.card ≤ 2)
    (A B : Finset (Sym2 V)) (hBE : ∀ f ∈ B, f ∈ G.edgeSet)
    (hA : ∀ e ∈ A, ∀ f ∈ A, ∀ x, x ∈ e → x ∈ f → e = f)
    (hB : ∀ e ∈ B, ∀ f ∈ B, ∀ x, x ∈ e → x ∈ f → e = f) [∀ e f, Decidable (Opp G e f)]
    {n : ℕ} (hn : n ≤ 5) (hAn : A.card = n) (hBn : B.card = n) :
    ∑ e ∈ A, (B.filter (Opp G e)).card ≤ Theta0 n :=
  table_equal hn A B hAn hBn (Opp G) (opp_common hfive hcodeg A B hBE hA hB)

/-- **Lemma 35.30(a), `n + 1` and `n` private edges.** -/
theorem opp_table_next
    (hfive : ∀ a b c d e, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → ¬ G.Adj e a)
    (hcodeg : ∀ x y, x ≠ y → ∀ S : Finset V, (∀ z ∈ S, G.Adj x z ∧ G.Adj y z) → S.card ≤ 2)
    (A B : Finset (Sym2 V)) (hBE : ∀ f ∈ B, f ∈ G.edgeSet)
    (hA : ∀ e ∈ A, ∀ f ∈ A, ∀ x, x ∈ e → x ∈ f → e = f)
    (hB : ∀ e ∈ B, ∀ f ∈ B, ∀ x, x ∈ e → x ∈ f → e = f) [∀ e f, Decidable (Opp G e f)]
    {n : ℕ} (hn : n ≤ 7) (hAn : A.card = n + 1) (hBn : B.card = n) :
    ∑ e ∈ A, (B.filter (Opp G e)).card ≤ Theta1 n :=
  table_next hn A B hAn hBn (Opp G) (opp_common hfive hcodeg A B hBE hA hB)

end Matchings

/-! ## Consequences of inequality (16.32) -/

/-- Order `59`, two matchings with `15` edges: `a ≤ 3`, and `a = 3` only with `r = 6`, `z = 0`. -/
theorem private_edges_59 {a r z : ℤ} (ha : 0 ≤ a) (hz : 0 ≤ z) (hr : 2 * a ≤ r)
    (h : 4 * (11 * a - 12 + z) ≤ a * (38 - 2 * r + a - z)) :
    a ≤ 3 ∧ (a = 3 → r = 6 ∧ z = 0) := by
  have h1 : a ≤ 3 := by
    by_contra hc
    have hc' : 4 ≤ a := by omega
    nlinarith [mul_nonneg ha hz, mul_nonneg ha (sub_nonneg.mpr hr)]
  refine ⟨h1, ?_⟩
  rintro rfl
  omega

/-- Order `60`: `a ≤ 5`. -/
theorem private_edges_60 {a r z : ℤ} (ha : 0 ≤ a) (hz : 0 ≤ z) (hr : 2 * a - 3 ≤ r)
    (h : 4 * (11 * a - 15 + z) ≤ a * (41 - 2 * r + a - z)) : a ≤ 5 := by
  by_contra hc
  have hc' : 6 ≤ a := by omega
  nlinarith [mul_nonneg ha hz, mul_nonneg ha (sub_nonneg.mpr hr)]

/-- Order `59`, matchings with `15` and `14` edges and a common edge: `a' ≤ 6`. -/
theorem private_edges_mixed {a' p r : ℤ} (hp : p = 14 + r - a') (h1 : 24 ≤ 2 * p - r)
    (h2 : 2 * r ≤ p) : a' ≤ 6 := by
  omega

/-- The step to (16.33), doubled. -/
theorem rate_59 {a r θ : ℕ} (ha : a ≤ 2) (hr : a = 2 → 4 ≤ r) (h : θ ≤ Theta0 a) :
    2 * θ ≤ 2 * a + r := by
  interval_cases a <;> simp [Theta0] at * <;> omega

/-- Inequality (16.34), multiplied by `7`. -/
theorem rate_mixed {n θ : ℕ} (hn : n ≤ 7) (h : θ ≤ Theta1 n) : 14 * θ ≤ 7 * (n + 1) + 52 * n := by
  interval_cases n <;> simp [Theta1] at * <;> omega

/-- The inequality `21 θ ≤ 49 a + 13 r` of Lemma 35.32. -/
theorem rate_60 {a r θ : ℕ} (ha : a ≤ 5) (hr : 4 ≤ a → 2 * a ≤ r + 3) (h : θ ≤ Theta0 a) :
    21 * θ ≤ 49 * a + 13 * r := by
  interval_cases a <;> simp [Theta0] at * <;> omega

/-! ## The final sums -/

/-- The last inequality of Lemma 35.31. -/
theorem closing_59 {x y : ℚ} (hy : y ≤ 42) :
    (135 - x) + 135 / 2 + (x + 52 / 7 * y) + 5 * (42 - y) < 9 * 59 := by
  linarith

/-- The last inequality of Lemma 35.32. -/
theorem closing_60 : ((49 + 13) / 21 * 180 : ℚ) < 9 * 60 := by norm_num

/-- Step 5 of Lemma 35.33: at most one pair of complementary matchings. -/
theorem closing_one_pair {n : ℕ} (hn : n ≤ 1) : 2 * n * 75 + (12 - 2 * n) * 35 < 9 * 60 := by
  omega

/-- Step 6 of Lemma 35.33: exactly two pairs, `q` being the number of missing four-cycles at the
paired edges. The value `q = 0` would not be enough. -/
theorem closing_two_pairs {q : ℕ} (hq : 48 ≤ 2 * q) (hq' : q ≤ 300) :
    (300 - q) + 8 * (4 * 7 + 3 * 1) < 9 * 60 := by
  omega

/-! ## Deficits -/

/-- Two deficits with the sum `8` are `1` and `7`. -/
theorem deficits_sum_eight {j k : ℕ} (hj : j ∈ ({0, 1, 2, 3, 7, 15} : Finset ℕ))
    (hk : k ∈ ({0, 1, 2, 3, 7, 15} : Finset ℕ)) (h : j + k = 8) :
    (j = 1 ∧ k = 7) ∨ (j = 7 ∧ k = 1) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj hk
  omega

/-- Seven deficits `1` or `3` with the sum `15`: four of them are `3`. -/
theorem residual_threes {t : ℕ} (ht : t ≤ 7) (h : 3 * t + (7 - t) = 15) : t = 4 := by omega

/-! ## Values taken equally often -/

section Fibres

/-- A function on `(ℤ/2)^4` that is invariant under the four moves `x ↦ x + (1 + e_b)` is
constant. -/
theorem four_moves_const {γ : Type*} (n : (Fin 4 → ZMod 2) → γ)
    (h : ∀ b x, n (x + (1 + Pi.single b 1)) = n x) (x : Fin 4 → ZMod 2) : n x = n 0 := by
  have hs : ∀ b x, n (x + Pi.single b 1) = n x := by
    intro b x
    have h4 : x + Pi.single b 1 = x + (1 + Pi.single 0 1) + (1 + Pi.single 1 1) +
        (1 + Pi.single 2 1) + (1 + Pi.single 3 1) + (1 + Pi.single b 1) := by
      have : ∀ b : Fin 4, (Pi.single b 1 : Fin 4 → ZMod 2) = (1 + Pi.single 0 1) +
        (1 + Pi.single 1 1) + (1 + Pi.single 2 1) + (1 + Pi.single 3 1) + (1 + Pi.single b 1) := by
        decide
      exact (congrArg (x + ·) (this b)).trans (by simp only [add_assoc])
    rw [h4, h, h, h, h, h]
  have hz : ∀ (b : Fin 4) (t : ZMod 2) (x : Fin 4 → ZMod 2), n (x + Pi.single b t) = n x := by
    intro b t x
    have : t = 0 ∨ t = 1 := by revert t; decide
    rcases this with rfl | rfl
    · simp
    · exact hs b x
  have hx : x = 0 + (Pi.single 0 (x 0) : Fin 4 → ZMod 2) + (Pi.single 1 (x 1) : Fin 4 → ZMod 2) +
      (Pi.single 2 (x 2) : Fin 4 → ZMod 2) + (Pi.single 3 (x 3) : Fin 4 → ZMod 2) := by
    funext i
    fin_cases i <;> simp
  rw [hx, hz, hz, hz, hz]

lemma card_parity : ∀ t : ZMod 2,
    (univ.filter (fun x : Fin 3 → ZMod 2 => x 0 + x 1 + x 2 = t)).card = 4 := by decide

variable {U : Type*} [Fintype U]

/-- Step 4 of Lemma 35.33: if for each `b` a permutation of `U` adds `1 + e_b` to the value of
`f`, then `16` divides the number of elements of `U`. -/
theorem sixteen_dvd_card (f : U → Fin 4 → ZMod 2) (τ : Fin 4 → Equiv.Perm U)
    (h : ∀ b y, f (τ b y) = f y + (1 + Pi.single b 1)) : 16 ∣ Fintype.card U := by
  classical
  have h1 : ∀ x, (univ.filter (fun y => f y = x)).card = (univ.filter (fun y => f y = 0)).card := by
    refine four_moves_const (fun x => (univ.filter (fun y => f y = x)).card) (fun b x => ?_)
    refine (Finset.card_equiv (τ b) (fun y => ?_)).symm
    simp [h b y]
  have h2 := Finset.card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_const, Finset.card_univ,
    Finset.card_univ] at h2
  have h3 : Fintype.card (Fin 4 → ZMod 2) = 16 := by decide
  rw [h2, h3, smul_eq_mul]
  exact Dvd.intro _ rfl

theorem card_ne_28 (f : U → Fin 4 → ZMod 2) (τ : Fin 4 → Equiv.Perm U)
    (h : ∀ b y, f (τ b y) = f y + (1 + Pi.single b 1)) : Fintype.card U ≠ 28 := by
  intro hU
  have := sixteen_dvd_card f τ h
  rw [hU] at this
  omega

/-- A function on `(ℤ/2)^3` that is invariant under the moves `x ↦ x + (1 + e_b)` depends only on
the sum of the entries. -/
theorem three_moves_parity {γ : Type*} (n : (Fin 3 → ZMod 2) → γ)
    (h : ∀ b x, n (x + (1 + Pi.single b 1)) = n x) (x : Fin 3 → ZMod 2) :
    n x = n (Pi.single 0 (x 0 + x 1 + x 2)) := by
  have key : ∀ x : Fin 3 → ZMod 2, x = Pi.single 0 (x 0 + x 1 + x 2) ∨
      ∃ b, x = Pi.single 0 (x 0 + x 1 + x 2) + (1 + Pi.single b 1) := by decide
  rcases key x with hx | ⟨b, hx⟩
  · exact congrArg n hx
  · exact (congrArg n hx).trans (h b _)

/-- Step 5 of Lemma 35.33: if for each `b` a permutation of `U` adds `1 + e_b` to the value of `f`,
and the values with even and with odd sum are taken equally often, then `8` divides the number of
elements of `U`. -/
theorem eight_dvd_card (f : U → Fin 3 → ZMod 2) (τ : Fin 3 → Equiv.Perm U)
    (h : ∀ b y, f (τ b y) = f y + (1 + Pi.single b 1))
    (hpar : (univ.filter (fun y => f y 0 + f y 1 + f y 2 = 0)).card =
      (univ.filter (fun y => f y 0 + f y 1 + f y 2 = 1)).card) : 8 ∣ Fintype.card U := by
  classical
  set n : (Fin 3 → ZMod 2) → ℕ := fun x => (univ.filter (fun y => f y = x)).card with hn
  have h1 : ∀ x, n x = n (Pi.single 0 (x 0 + x 1 + x 2)) := by
    refine three_moves_parity n (fun b x => ?_)
    refine (Finset.card_equiv (τ b) (fun y => ?_)).symm
    simp [h b y]
  have h2 : ∀ t : ZMod 2, (univ.filter (fun y => f y 0 + f y 1 + f y 2 = t)).card =
      4 * n (Pi.single 0 t) := by
    intro t
    have h3 := Finset.card_eq_sum_card_fiberwise (f := f)
      (s := univ.filter (fun y => f y 0 + f y 1 + f y 2 = t))
      (t := univ.filter (fun x : Fin 3 → ZMod 2 => x 0 + x 1 + x 2 = t))
      (fun y hy => by simpa using hy)
    rw [h3]
    have h4 : ∀ x ∈ univ.filter (fun x : Fin 3 → ZMod 2 => x 0 + x 1 + x 2 = t),
        ((univ.filter (fun y => f y 0 + f y 1 + f y 2 = t)).filter (fun y => f y = x)).card =
          n (Pi.single 0 t) := by
      intro x hx
      have hx' : x 0 + x 1 + x 2 = t := (Finset.mem_filter.mp hx).2
      rw [← hx', ← h1 x, hn]
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun hy => hy.2
      · rintro rfl
        exact ⟨rfl, rfl⟩
    rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, card_parity]
  have h5 : Fintype.card U = (univ.filter (fun y => f y 0 + f y 1 + f y 2 = 0)).card +
      (univ.filter (fun y => f y 0 + f y 1 + f y 2 = 1)).card := by
    rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not
      (s := (univ : Finset U)) (fun y => f y 0 + f y 1 + f y 2 = 0)]
    congr 2
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize f y 0 + f y 1 + f y 2 = t
    revert t
    decide
  rw [h5, ← hpar, h2 0]
  omega

theorem card_ne_60 (f : U → Fin 3 → ZMod 2) (τ : Fin 3 → Equiv.Perm U)
    (h : ∀ b y, f (τ b y) = f y + (1 + Pi.single b 1))
    (hpar : (univ.filter (fun y => f y 0 + f y 1 + f y 2 = 0)).card =
      (univ.filter (fun y => f y 0 + f y 1 + f y 2 = 1)).card) : Fintype.card U ≠ 60 := by
  intro hU
  have := eight_dvd_card f τ h hpar
  rw [hU] at this
  omega

end Fibres

/-! ## Deleting vertices of the 5-cube -/

/-- The parity of the number of ones of `x < 32`. -/
def oddWeight (x : ℕ) : Bool :=
  (x.testBit 0 ^^ x.testBit 1) ^^ (x.testBit 2 ^^ x.testBit 3) ^^ x.testBit 4

/-- `x` and `y` differ in exactly one of five binary digits. -/
def cubeAdj (x y : ℕ) : Bool :=
  let z := x ^^^ y
  z == 1 || z == 2 || z == 4 || z == 8 || z == 16

/-- The vertices of odd weight adjacent to at least two of `a`, `b`, `c`. -/
def spoiled (a b c : ℕ) : List ℕ :=
  (List.range 32).filter fun o => oddWeight o &&
    ((cubeAdj o a && cubeAdj o b) || (cubeAdj o a && cubeAdj o c) || (cubeAdj o b && cubeAdj o c))

/-- The last step of Lemma 35.28: if three vertices of even weight are deleted from the 5-cube, at
least two vertices of odd weight lose two of their five neighbours. So deleting one vertex of odd
weight as well does not leave all others with four neighbours. -/
theorem cube_deletion : ∀ a ∈ List.range 32, ∀ b ∈ List.range a, ∀ c ∈ List.range b,
    (oddWeight a = false ∧ oddWeight b = false ∧ oddWeight c = false) →
      2 ≤ (spoiled a b c).length := by
  decide +kernel

end InducedMatchingCovers

#print axioms InducedMatchingCovers.opp_degree
#print axioms InducedMatchingCovers.opp_codegree
#print axioms InducedMatchingCovers.codegree_count
#print axioms InducedMatchingCovers.opp_table_equal
#print axioms InducedMatchingCovers.opp_table_next
#print axioms InducedMatchingCovers.private_edges_59
#print axioms InducedMatchingCovers.private_edges_60
#print axioms InducedMatchingCovers.private_edges_mixed
#print axioms InducedMatchingCovers.rate_59
#print axioms InducedMatchingCovers.rate_mixed
#print axioms InducedMatchingCovers.rate_60
#print axioms InducedMatchingCovers.closing_59
#print axioms InducedMatchingCovers.closing_60
#print axioms InducedMatchingCovers.closing_one_pair
#print axioms InducedMatchingCovers.closing_two_pairs
#print axioms InducedMatchingCovers.deficits_sum_eight
#print axioms InducedMatchingCovers.residual_threes
#print axioms InducedMatchingCovers.sixteen_dvd_card
#print axioms InducedMatchingCovers.card_ne_28
#print axioms InducedMatchingCovers.eight_dvd_card
#print axioms InducedMatchingCovers.card_ne_60
#print axioms InducedMatchingCovers.cube_deletion
