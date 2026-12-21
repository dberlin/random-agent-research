import Mathlib
import Basic
import Numeric

/-!
# The split lemma

Let `S` be a set of vertices and `F` a set of edges of the graph with both endpoints in `S`
(`Inside S F`), and let `P` assign a real potential to every edge. Write `N = |S|`, `a` for the
number of left vertices in `S`, `KL` for the sum of `K` over the left vertices of `S` and `KS`
for the sum of `K` over `S`. If `F` is nonempty and

    N · KL - a · KS ≤ N · ∑_{e ∈ F} (1 - (2 - xe e) · P e),

then some coordinate `c` takes both values on `S` and the potential of the edges of `F` whose
endpoints differ at `c` is at most `Hn A B / (4 log 2)`, where `A`, `B` are the numbers of
vertices of `S` with bit `1`, `0` at `c` (`exists_good_coord`).

`N · KL - a · KS` is `N²` times the covariance of the side indicator and `K` on `S`; it is at
most `a (N - a) D` if `K` exceeds no value of `K` on the right by more than `D`
(`cov_le`).
-/

namespace InducedMatchingCovers

open Finset Real

set_option linter.unusedSectionVars false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {E : Finset (α × β)} {t : ℕ} {M : Fin t → Finset (α × β)}

/-- All edges of `F` have both endpoints in `S`. -/
def Inside (S : Finset (α ⊕ β)) (F : Finset (α × β)) : Prop :=
  ∀ e ∈ F, Sum.inl e.1 ∈ S ∧ Sum.inr e.2 ∈ S

/-- Vertices of `S` whose bit at `c` is `b`. -/
noncomputable def cntBit (M : Fin t → Finset (α × β)) (S : Finset (α ⊕ β)) (c : Fin t)
    (b : Bool) : ℕ :=
  (S.filter (fun y => bit M y c = b)).card

/-- Vertices of `S` on side `s` (`true` = left) whose bit at `c` is `b`. -/
noncomputable def cnt (M : Fin t → Finset (α × β)) (S : Finset (α ⊕ β)) (c : Fin t)
    (s b : Bool) : ℕ :=
  (S.filter (fun y => y.isLeft = s ∧ bit M y c = b)).card

/-- Left vertices of `S`. -/
def nLeft (S : Finset (α ⊕ β)) : ℕ := (S.filter (fun y => y.isLeft = true)).card

/-- Sum of `K` over the left vertices of `S`. -/
noncomputable def KL (M : Fin t → Finset (α × β)) (S : Finset (α ⊕ β)) : ℝ :=
  ∑ y ∈ S.filter (fun y => y.isLeft = true), (K M y : ℝ)

/-- Sum of `K` over `S`. -/
noncomputable def KS (M : Fin t → Finset (α × β)) (S : Finset (α ⊕ β)) : ℝ :=
  ∑ y ∈ S, (K M y : ℝ)

/-- Edges of `F` whose codes read `(1, 0)` at `c`. -/
noncomputable def mc (M : Fin t → Finset (α × β)) (F : Finset (α × β)) (c : Fin t) : ℕ :=
  (F.filter (fun e => bit M (.inl e.1) c = true ∧ bit M (.inr e.2) c = false)).card

lemma cnt_add_true (S : Finset (α ⊕ β)) (c : Fin t) :
    cnt M S c true true + cnt M S c false true = cntBit M S c true := by
  unfold cnt cntBit
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  cases y.isLeft <;> cases bit M y c <;> simp

lemma cnt_add_false (S : Finset (α ⊕ β)) (c : Fin t) :
    cnt M S c true false + cnt M S c false false = cntBit M S c false := by
  unfold cnt cntBit
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  cases y.isLeft <;> cases bit M y c <;> simp

lemma cnt_add_left (S : Finset (α ⊕ β)) (c : Fin t) :
    cnt M S c true true + cnt M S c true false = nLeft S := by
  unfold cnt nLeft
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  cases y.isLeft <;> cases bit M y c <;> simp

lemma cntBit_add (S : Finset (α ⊕ β)) (c : Fin t) :
    cntBit M S c true + cntBit M S c false = S.card := by
  unfold cntBit
  rw [Finset.card_eq_sum_ones S]
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  cases bit M y c <;> simp

/-- The `(1, 0)` edges at `c` form a matching from left vertices with bit `1`. -/
lemma mc_le_left (hP : IsInducedPartition E M) {S : Finset (α ⊕ β)} {F : Finset (α × β)}
    (hFE : F ⊆ E) (hin : Inside S F) (c : Fin t) : mc M F c ≤ cnt M S c true true := by
  unfold mc cnt
  refine Finset.card_le_card_of_injOn (fun e => Sum.inl e.1) ?_ ?_
  · intro e he
    rw [Finset.mem_coe, Finset.mem_filter] at he ⊢
    exact ⟨(hin e he.1).1, rfl, he.2.1⟩
  · intro e he f hf hef
    rw [Finset.mem_coe, Finset.mem_filter] at he hf
    have he' := (ten_iff hP (hFE he.1) c).mp he.2
    have hf' := (ten_iff hP (hFE hf.1) c).mp hf.2
    exact hP.matching c e he' f hf' (Or.inl (Sum.inl_injective hef))

/-- ... and into right vertices with bit `0`. -/
lemma mc_le_right (hP : IsInducedPartition E M) {S : Finset (α ⊕ β)} {F : Finset (α × β)}
    (hFE : F ⊆ E) (hin : Inside S F) (c : Fin t) : mc M F c ≤ cnt M S c false false := by
  unfold mc cnt
  refine Finset.card_le_card_of_injOn (fun e => Sum.inr e.2) ?_ ?_
  · intro e he
    rw [Finset.mem_coe, Finset.mem_filter] at he ⊢
    exact ⟨(hin e he.1).2, rfl, he.2.2⟩
  · intro e he f hf hef
    rw [Finset.mem_coe, Finset.mem_filter] at he hf
    have he' := (ten_iff hP (hFE he.1) c).mp he.2
    have hf' := (ten_iff hP (hFE hf.1) c).mp hf.2
    exact hP.matching c e he' f hf' (Or.inr (Sum.inr_injective hef))

lemma sum_mc (hP : IsInducedPartition E M) {F : Finset (α × β)} (hFE : F ⊆ E) :
    ∑ c, mc M F c = F.card := by
  unfold mc
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  rw [Finset.card_eq_sum_ones F]
  refine Finset.sum_congr rfl (fun e he => ?_)
  rw [← Finset.card_filter]
  exact card_ten hP (hFE he)

lemma sum_cnt_left (S : Finset (α ⊕ β)) :
    ∑ c, (cnt M S c true true : ℝ) = KL M S := by
  unfold cnt KL K
  simp only [Finset.card_filter]
  push_cast
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  cases y.isLeft <;> simp

lemma sum_cntBit (S : Finset (α ⊕ β)) :
    ∑ c, (cntBit M S c true : ℝ) = KS M S := by
  unfold cntBit KS K
  simp only [Finset.card_filter]
  push_cast
  rw [Finset.sum_comm]

lemma sum_split (hP : IsInducedPartition E M) {F : Finset (α × β)} (hFE : F ⊆ E)
    (P : α × β → ℝ) :
    ∑ c, ∑ e ∈ F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c), P e
      = ∑ e ∈ F, P e * (2 - (xe M e : ℝ)) := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e he => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h := nsplit_eq hP (hFE he)
  unfold nsplit at h
  have : ((univ.filter (fun c => bit M (.inl e.1) c ≠ bit M (.inr e.2) c)).card : ℝ)
      = 2 - (xe M e : ℝ) := by exact_mod_cast h
  rw [this]; ring

/-- The covariance bound. -/
theorem cov_le (S : Finset (α ⊕ β)) (D : ℝ)
    (hD : ∀ y ∈ S, ∀ z ∈ S, y.isLeft = true → z.isLeft = false → (K M y : ℝ) ≤ K M z + D) :
    (S.card : ℝ) * KL M S - nLeft S * KS M S ≤ nLeft S * (S.card - nLeft S) * D := by
  set SL := S.filter (fun y => y.isLeft = true)
  set SR := S.filter (fun y => ¬ y.isLeft = true)
  have hcard : (S.card : ℝ) = SL.card + SR.card := by
    have := Finset.card_filter_add_card_filter_not (s := S) (fun y => y.isLeft = true)
    exact_mod_cast this.symm
  have hKS : KS M S = KL M S + ∑ z ∈ SR, (K M z : ℝ) := by
    unfold KS KL
    exact (Finset.sum_filter_add_sum_filter_not S (fun y => y.isLeft = true) _).symm
  have hnL : (nLeft S : ℝ) = SL.card := rfl
  rw [hKS, hnL, hcard]
  unfold KL
  -- the left side is a double sum of differences
  have hdbl : ∑ y ∈ SL, ∑ z ∈ SR, ((K M y : ℝ) - K M z) =
      (SR.card : ℝ) * ∑ y ∈ SL, (K M y : ℝ) - SL.card * ∑ z ∈ SR, (K M z : ℝ) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have hle : ∑ y ∈ SL, ∑ z ∈ SR, ((K M y : ℝ) - K M z) ≤ ∑ y ∈ SL, ∑ z ∈ SR, D := by
    apply Finset.sum_le_sum; intro y hy
    apply Finset.sum_le_sum; intro z hz
    have hy' := Finset.mem_filter.mp hy
    have hz' := Finset.mem_filter.mp hz
    have := hD y hy'.1 z hz'.1 hy'.2 (by simpa using hz'.2)
    linarith
  simp only [Finset.sum_const, nsmul_eq_mul] at hle
  have : (SL.card : ℝ) * (↑SL.card + ↑SR.card - ↑SL.card) * D = SL.card * (SR.card * D) := by ring
  rw [this]
  nlinarith [hdbl, hle]

/-- The split lemma. -/
theorem exists_good_coord (hP : IsInducedPartition E M) {S : Finset (α ⊕ β)}
    {F : Finset (α × β)} (hFE : F ⊆ E) (hin : Inside S F) (hne : F.Nonempty) (P : α × β → ℝ)
    (hcond : (S.card : ℝ) * KL M S - nLeft S * KS M S ≤
      S.card * ∑ e ∈ F, (1 - (2 - (xe M e : ℝ)) * P e)) :
    ∃ c, 0 < cntBit M S c true ∧ 0 < cntBit M S c false ∧
      ∑ e ∈ F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c), P e ≤
        Hn (cntBit M S c true) (cntBit M S c false) / (4 * log 2) := by
  by_contra hcon
  push Not at hcon
  have hlog : 0 < 4 * log 2 := by have := log_pos (by norm_num : (1 : ℝ) < 2); linarith
  set Sp := fun c => ∑ e ∈ F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c), P e
  set Hc := fun c => Hn (cntBit M S c true) (cntBit M S c false) / (4 * log 2)
  -- every coordinate: `Hc ≤ Sp`
  have hall : ∀ c, Hc c ≤ Sp c := by
    intro c
    by_cases hA : 0 < cntBit M S c true
    · by_cases hB : 0 < cntBit M S c false
      · exact (hcon c hA hB).le
      · have hB0 : cntBit M S c false = 0 := by omega
        have hempty : F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro e he
          have h0 : ∀ y ∈ S, bit M y c = true := by
            intro y hy
            by_contra hy'
            have : 0 < cntBit M S c false := by
              unfold cntBit
              exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, by simpa using hy'⟩⟩
            omega
          rw [h0 _ (hin e he).1, h0 _ (hin e he).2]; simp
        simp only [Hc, Sp, hempty, hB0, Hn_zero_right, Finset.sum_empty, zero_div, le_refl]
    · have hA0 : cntBit M S c true = 0 := by omega
      have hempty : F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he
        have h0 : ∀ y ∈ S, bit M y c = false := by
          intro y hy
          by_contra hy'
          have : 0 < cntBit M S c true := by
            unfold cntBit
            exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, by simpa using hy'⟩⟩
          omega
        rw [h0 _ (hin e he).1, h0 _ (hin e he).2]; simp
      simp only [Hc, Sp, hempty, hA0, Hn_zero_left, Finset.sum_empty, zero_div, le_refl]
  -- the coordinate of an edge of `F` is strict
  obtain ⟨e0, he0⟩ := hne
  obtain ⟨c0, hc0, -⟩ := hP.part e0 (hFE he0)
  have hten := (ten_iff hP (hFE he0) c0).mpr hc0
  have hA0 : 0 < cntBit M S c0 true := by
    unfold cntBit
    exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨(hin e0 he0).1, hten.1⟩⟩
  have hB0 : 0 < cntBit M S c0 false := by
    unfold cntBit
    exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨(hin e0 he0).2, hten.2⟩⟩
  have hlt : ∑ c, Hc c < ∑ c, Sp c :=
    Finset.sum_lt_sum (fun c _ => hall c) ⟨c0, Finset.mem_univ _, hcon c0 hA0 hB0⟩
  have hSp : ∑ c, Sp c = ∑ e ∈ F, P e * (2 - (xe M e : ℝ)) := sum_split hP hFE P
  -- node inequality at every coordinate
  have hN : 0 < (S.card : ℝ) := by
    have : 0 < S.card := Finset.card_pos.mpr ⟨_, (hin e0 he0).1⟩
    exact_mod_cast this
  have hnode : ∀ c, (S.card : ℝ) * mc M F c ≤
      (S.card : ℝ) * Hc c + S.card * cnt M S c true true - nLeft S * cntBit M S c true := by
    intro c
    have h1 := mc_le_left hP hFE hin c
    have h2 := mc_le_right hP hFE hin c
    have e1 := cnt_add_true (M := M) S c
    have e2 := cnt_add_false (M := M) S c
    have e3 := cnt_add_left (M := M) S c
    have e4 := cntBit_add (M := M) S c
    have key := node_ineq (l1 := (cnt M S c true true : ℝ)) (l0 := (cnt M S c true false : ℝ))
      (r1 := (cnt M S c false true : ℝ)) (r0 := (cnt M S c false false : ℝ))
      (m := (mc M F c : ℝ)) (by positivity) (by positivity) (by positivity) (by positivity)
      (by exact_mod_cast h1) (by exact_mod_cast h2)
    have hent := four_log_two_mul_le_Hn (cntBit M S c true) (cntBit M S c false)
    have hNc : (S.card : ℝ) = cntBit M S c true + cntBit M S c false := by
      exact_mod_cast e4.symm
    have hA : (cntBit M S c true : ℝ) = cnt M S c true true + cnt M S c false true := by
      exact_mod_cast e1.symm
    have hB : (cntBit M S c false : ℝ) = cnt M S c true false + cnt M S c false false := by
      exact_mod_cast e2.symm
    have hL : (nLeft S : ℝ) = cnt M S c true true + cnt M S c true false := by
      exact_mod_cast e3.symm
    -- `A B ≤ N · Hc`
    have hAB : (cntBit M S c true : ℝ) * cntBit M S c false ≤ S.card * Hc c := by
      simp only [Hc]
      rw [hNc, mul_div_assoc']
      rw [le_div_iff₀ hlog]
      linarith
    have hAB' := hAB
    rw [hNc, hA, hB] at hAB'
    rw [hNc, hL, hA, hB]
    nlinarith [key, hAB']
  have hsum := Finset.sum_le_sum (fun c (_ : c ∈ (univ : Finset (Fin t))) => hnode c)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hmc : ∑ c, (mc M F c : ℝ) = F.card := by exact_mod_cast sum_mc hP hFE
  rw [hmc, sum_cnt_left, sum_cntBit] at hsum
  have hg : ∑ e ∈ F, (1 - (2 - (xe M e : ℝ)) * P e) = F.card - ∑ e ∈ F, P e * (2 - (xe M e : ℝ)) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    exact Finset.sum_congr rfl (fun e _ => by ring)
  rw [hg] at hcond
  have : (S.card : ℝ) * ∑ c, Hc c < S.card * ∑ c, Sp c := mul_lt_mul_of_pos_left hlt hN
  rw [hSp] at this
  nlinarith

end InducedMatchingCovers
