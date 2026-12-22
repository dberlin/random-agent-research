import Mathlib

/-!
# Sparse schedules for the fine fractional-cover test

A coordinate is a pair (tested block, available incidence type). The rows are the sets
of coordinates with a given first component. A column consists of all coordinates whose
type lies inside a given small cover block. Thus the rows distinguish repeated selections,
and identical column constraints need only be imposed once.
-/

namespace IntersectionProtocol.Schedule

open Finset

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Tuple (R C : Finset (Finset ι)) (h : ℕ) (y : ι → ℝ) : Prop :=
  (∀ i, y i = 0 ∨ y i = 1) ∧ (∀ r ∈ R, ∑ i ∈ r, y i = 1) ∧
    ∀ c ∈ C, ∑ i ∈ c, y i ≤ 4 * (h : ℝ)

private def free (x : ι → ℝ) := univ.filter fun i => 0 < x i ∧ x i < 1

omit [DecidableEq ι] in
@[simp] private theorem mem_free {x : ι → ℝ} {i : ι} :
    i ∈ free x ↔ 0 < x i ∧ x i < 1 := by simp [free]

private def Box (x : ι → ℝ) := ∀ i, x i ∈ Set.Icc (0 : ℝ) 1

/-- A released constraint is safe under *all* further moves fixing integral entries. -/
private def Safe (h : ℕ) (x : ι → ℝ) (c : Finset ι) :=
  (∑ i ∈ c, x i) ≤ 2 * (h : ℝ) ∨
    ∀ y : ι → ℝ, Box y → (∀ i ∉ free x, y i = x i) → ∑ i ∈ c, y i ≤ 4 * (h : ℝ)

private theorem release {x : ι → ℝ} {h : ℕ} {c : Finset ι}
    (hx : Box x) (hc : ∑ i ∈ c, x i ≤ 2 * (h : ℝ))
    (hf : ((free x).filter (· ∈ c)).card ≤ 2 * h)
    (y : ι → ℝ) (hy : Box y) (fix : ∀ i ∉ free x, y i = x i) :
    ∑ i ∈ c, y i ≤ 4 * (h : ℝ) := by
  have le : ∑ i ∈ c, y i ≤ ∑ i ∈ c, (x i + if i ∈ free x then (1 : ℝ) else 0) := by
    apply sum_le_sum
    intro i _
    split
    · linarith [(hy i).2, (hx i).1]
    · next hi => simp [fix i hi]
  rw [sum_add_distrib, sum_boole, filter_mem_eq_inter, inter_comm] at le
  rw [filter_mem_eq_inter] at hf
  have lim : (((free x ∩ c).card : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast hf
  linarith

private theorem row_two {x : ι → ℝ} (hx : Box x) {r : Finset ι}
    (hr : ∑ i ∈ r, x i = 1) (hf : 0 < ((free x).filter (· ∈ r)).card) :
    2 ≤ ((free x).filter (· ∈ r)).card := by
  by_contra! h
  obtain ⟨i, hi⟩ := card_eq_one.mp (show ((free x).filter (· ∈ r)).card = 1 by omega)
  have mi : i ∈ (free x).filter (· ∈ r) := by simp [hi]
  obtain ⟨fi, ri⟩ := mem_filter.mp mi
  obtain ⟨pi, li⟩ := mem_free.mp fi
  have eq : ∑ j ∈ r, x j = x i := by
    apply sum_eq_single_of_mem i ri
    intro j rj ne
    have sub : ({j, i} : Finset ι) ⊆ r := insert_subset rj (singleton_subset_iff.mpr ri)
    have le := sum_le_sum_of_subset_of_nonneg (f := x) sub (fun a _ _ => (hx a).1)
    rw [sum_pair ne, hr] at le
    by_contra hj
    have fj : j ∈ free x := mem_free.mpr ⟨lt_of_le_of_ne (hx j).1 (Ne.symm hj), by linarith⟩
    have mj : j ∈ (free x).filter (· ∈ r) := mem_filter.mpr ⟨fj, rj⟩
    exact ne (mem_singleton.mp (hi ▸ mj))
  linarith

/-- Count equations by incidences, not by the total number of rows and columns. -/
private theorem few_equations (R C : Finset (Finset ι)) (h : ℕ) (x : ι → ℝ)
    (hR : ∀ i, (R.filter (i ∈ ·)).card ≤ 1)
    (hC : ∀ i, (C.filter (i ∈ ·)).card ≤ h)
    (hx : Box x) (hr : ∀ r ∈ R, ∑ i ∈ r, x i = 1) (hf : 0 < (free x).card) :
    ((R.filter fun r => 0 < ((free x).filter (· ∈ r)).card) ∪
      (C.filter fun c => 2 * h < ((free x).filter (· ∈ c)).card)).card < (free x).card := by
  let A := R.filter fun r => 0 < ((free x).filter (· ∈ r)).card
  let B := C.filter fun c => 2 * h < ((free x).filter (· ∈ c)).card
  have ha : A.card * 2 ≤ (free x).card * 1 := by
    apply card_mul_le_card_mul (fun r i => i ∈ r)
    · intro r mr
      obtain ⟨mr, fp⟩ := mem_filter.mp mr
      exact row_two hx (hr r mr) fp
    · intro i _
      exact (card_le_card (filter_subset_filter (i ∈ ·) (filter_subset _ _))).trans (hR i)
  have hb : B.card * (2 * h + 1) ≤ (free x).card * h := by
    apply card_mul_le_card_mul (fun c i => i ∈ c)
    · exact fun c mc => (mem_filter.mp mc).2
    · intro i _
      exact (card_le_card (filter_subset_filter (i ∈ ·) (filter_subset _ _))).trans (hC i)
  have lt : B.card * 2 < (free x).card := by
    by_contra! bad
    have := Nat.mul_le_mul_right h bad
    nlinarith
  exact (card_union_le A B).trans_lt (by omega)

private theorem kernel_direction (F : Finset ι) (E : Finset (Finset ι)) (lt : E.card < F.card) :
    ∃ d : ι → ℝ, (∃ i, d i ≠ 0) ∧ (∀ i ∉ F, d i = 0) ∧ ∀ e ∈ E, ∑ i ∈ e, d i = 0 := by
  let v : F → E → ℝ := fun i e => if (i : ι) ∈ (e : Finset ι) then 1 else 0
  have dep : ¬ LinearIndependent ℝ v := by
    intro hi
    have le := hi.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at le
    exact lt.not_ge le
  obtain ⟨g, hg, j, hj⟩ := Fintype.not_linearIndependent_iff.mp dep
  let d : ι → ℝ := fun i => if hi : i ∈ F then g ⟨i, hi⟩ else 0
  have hz : ∀ i ∉ F, d i = 0 := fun i hi => by simp [d, hi]
  refine ⟨d, ⟨j, by simpa [d] using hj⟩, hz, ?_⟩
  intro e he
  have atE := congrFun hg (⟨e, he⟩ : E)
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at atE
  have sub : ∑ i ∈ F, (if i ∈ e then d i else 0) = 0 := by
    rw [sum_subtype F (p := (· ∈ F)) (F := inferInstanceAs (Fintype F)) (fun _ => Iff.rfl)]
    simpa [d, v, smul_eq_mul] using atE
  rw [sum_ite_mem, inter_comm] at sub
  exact (sum_subset inter_subset_left (fun i hi hif =>
    hz i (fun mi => hif (mem_inter.mpr ⟨hi, mi⟩)))).symm.trans sub

/-- The first boundary on the ray: no coordinate leaves the cube, and one freezes. -/
private theorem endpoint (x d : ι → ℝ) (hx : Box x) (hd : ∃ i, d i ≠ 0)
    (hz : ∀ i ∉ free x, d i = 0) :
    ∃ t : ℝ, 0 < t ∧ Box (x + t • d) ∧ (free (x + t • d)).card < (free x).card := by
  let T : ι → ℝ := fun i => if 0 < d i then (1 - x i) / d i else x i / (-d i)
  let S := univ.filter fun i => d i ≠ 0
  have fs : ∀ i ∈ S, i ∈ free x := fun i hi =>
    by_contra fun h => (mem_filter.mp hi).2 (hz i h)
  obtain ⟨i, hi, least⟩ := exists_min_image S T (by simpa [S, Finset.Nonempty] using hd)
  have nz := (mem_filter.mp hi).2
  obtain ⟨pi, li⟩ := mem_free.mp (fs i hi)
  have pos : 0 < T i := by
    dsimp [T]
    split
    · exact div_pos (by linarith) (by assumption)
    · next h => exact div_pos pi (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) nz))
  have fix : ∀ j ∉ free x, (x + T i • d) j = x j := by
    intro j hj
    simp [hz j hj]
  refine ⟨T i, pos, ?_, card_lt_card ⟨?_, ?_⟩⟩
  · intro j
    change 0 ≤ x j + T i * d j ∧ x j + T i * d j ≤ 1
    obtain ⟨lo, up⟩ := hx j
    rcases lt_trichotomy 0 (d j) with hj | hj | hj
    · have le := least j (mem_filter.mpr ⟨mem_univ _, hj.ne'⟩)
      rw [show T j = _ from ite_eq_left hj, le_div_iff₀ hj] at le
      constructor <;> nlinarith
    · simp [← hj, lo, up]
    · have le := least j (mem_filter.mpr ⟨mem_univ _, hj.ne⟩)
      rw [show T j = _ from ite_eq_right hj.not_gt, le_div_iff₀ (neg_pos.mpr hj)] at le
      constructor <;> nlinarith
  · intro j hj
    by_contra h
    exact h (mem_free.mpr (by rw [← fix j h]; exact mem_free.mp hj))
  · intro sub
    have bad := mem_free.mp (sub (fs i hi))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, T] at bad
    split at bad
    · rw [div_mul_cancel₀ _ nz] at bad
      linarith
    · rw [div_neg, neg_mul, div_mul_cancel₀ _ nz] at bad
      linarith

private theorem schedule_hull (R C : Finset (Finset ι)) (h : ℕ)
    (hR : ∀ i, (R.filter (i ∈ ·)).card ≤ 1)
    (hC : ∀ i, (C.filter (i ∈ ·)).card ≤ h)
    (x : ι → ℝ) (hx : Box x) (hr : ∀ r ∈ R, ∑ i ∈ r, x i = 1)
    (hc : ∀ c ∈ C, Safe h x c) : x ∈ convexHull ℝ {y | Tuple R C h y} := by
  induction hn : (free x).card using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hf : (free x).card = 0
    · apply subset_convexHull ℝ _
      refine ⟨?_, hr, ?_⟩
      · intro i
        have hi : i ∉ free x := by simp [card_eq_zero.mp hf]
        obtain ⟨lo, up⟩ := hx i
        rw [mem_free] at hi
        by_cases h0 : x i = 0
        · exact Or.inl h0
        · exact Or.inr (le_antisymm up (not_lt.mp fun h1 =>
            hi ⟨lt_of_le_of_ne lo (Ne.symm h0), h1⟩))
      · intro c mc
        rcases hc c mc with le | all
        · linarith [Nat.cast_nonneg (α := ℝ) h]
        · exact all x hx (fun _ _ => rfl)
    obtain ⟨d, hd, hz, he⟩ := kernel_direction _ _
      (few_equations R C h x hR hC hx hr (Nat.pos_of_ne_zero hf))
    have step (t : ℝ) (box : Box (x + t • d))
        (lt : (free (x + t • d)).card < (free x).card) :
        x + t • d ∈ convexHull ℝ {y | Tuple R C h y} := by
      have fix : ∀ i ∉ free x, (x + t • d) i = x i := by
        intro i hi
        simp [hz i hi]
      have eq (s : Finset ι) (hs : ∑ i ∈ s, d i = 0) :
          ∑ i ∈ s, (x + t • d) i = ∑ i ∈ s, x i := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hs,
          mul_zero, add_zero]
      refine ih _ (lt.trans_eq hn) _ box ?_ ?_ rfl
      · intro r mr
        rw [← hr r mr]
        apply eq
        by_cases act : 0 < ((free x).filter (· ∈ r)).card
        · exact he r (mem_union_left _ (mem_filter.mpr ⟨mr, act⟩))
        · apply sum_eq_zero
          intro i mi
          exact hz i (fun fi => act (card_pos.mpr ⟨i, mem_filter.mpr ⟨fi, mi⟩⟩))
      · intro c mc
        have inherit : (∀ y : ι → ℝ, Box y → (∀ i ∉ free x, y i = x i) →
            ∑ i ∈ c, y i ≤ 4 * (h : ℝ)) → Safe h (x + t • d) c := by
          intro all
          right
          intro y hy fy
          apply all y hy
          intro i hi
          exact (fy i (by simpa only [mem_free, fix i hi] using hi)).trans (fix i hi)
        rcases hc c mc with le | all
        · by_cases heavy : 2 * h < ((free x).filter (· ∈ c)).card
          · left
            rw [eq c (he c (mem_union_right _ (mem_filter.mpr ⟨mc, heavy⟩)))]
            exact le
          · exact inherit (release hx le (le_of_not_gt heavy))
        · exact inherit all
    obtain ⟨a, pa, ba, la⟩ := endpoint x d hx hd hz
    obtain ⟨b, pb, bb, lb⟩ := endpoint x (-d) hx (by simpa using hd)
      (by intro i hi; simp [hz i hi])
    rw [smul_neg, ← neg_smul] at bb lb
    have pos : 0 < a + b := by positivity
    have comb := convex_convexHull ℝ _ (step a ba la) (step (-b) bb lb)
      (div_nonneg pb.le pos.le) (div_nonneg pa.le pos.le)
      (by rw [← add_div, add_comm b a, div_self pos.ne'])
    convert comb using 1
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

/-- Sparse dependent rounding followed by Carathéodory compression. No distribution or
choice of directions is assumed: both follow from incidence bounds and feasibility. -/
theorem sparse_schedule (R C : Finset (Finset ι)) (h : ℕ) (x : ι → ℝ)
    (hR : ∀ i, (R.filter (i ∈ ·)).card ≤ 1)
    (hC : ∀ i, (C.filter (i ∈ ·)).card ≤ h)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hr : ∀ r ∈ R, ∑ i ∈ r, x i = 1)
    (hc : ∀ c ∈ C, ∑ i ∈ c, x i ≤ 2 * (h : ℝ)) :
    ∃ (s : Finset (ι → ℝ)) (w : (ι → ℝ) → ℝ), s.card ≤ Fintype.card ι + 1 ∧
      (∀ y ∈ s, Tuple R C h y ∧ 0 ≤ w y) ∧ ∑ y ∈ s, w y = 1 ∧
      ∀ i, ∑ y ∈ s, w y * y i = x i := by
  classical
  have hull := schedule_hull R C h hR hC x hx hr (fun c mc => Or.inl (hc c mc))
  rw [convexHull_eq_union] at hull
  simp only [Set.mem_iUnion] at hull
  obtain ⟨s, sub, indep, hs⟩ := hull
  obtain ⟨w, hw, total, mean⟩ := Finset.mem_convexHull.mp hs
  refine ⟨s, w, ?_, fun y hy => ⟨sub hy, hw y hy⟩, total, ?_⟩
  · have le := indep.card_le_finrank_succ.trans (Nat.add_le_add_right
      (Submodule.finrank_le _) 1)
    simpa [Module.finrank_pi] using le
  · intro i
    simpa [centerMass, total, sum_apply] using congrFun mean i

/-- Double counting point incidences gives (6) for the missing set and (7) for each
small block. Block names need not be distinct as sets. -/
theorem incidence_bound {α δ : Type*} [DecidableEq α] (D : Finset δ) (block : δ → Finset α)
    (S : Finset α) (h : ℕ) (L : ℝ) (hL : 0 < L)
    (size : ∀ d ∈ D, L ≤ ((block d).card : ℝ))
    (freq : ∀ i ∈ S, (D.filter fun d => i ∈ block d).card ≤ h) :
    ∑ d ∈ D, ((S ∩ block d).card : ℝ) / (block d).card ≤ (S.card : ℝ) * h / L := by
  have bound : ∑ d ∈ D, (S ∩ block d).card ≤ S.card * h := by
    have eq := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := D) (t := S) (fun d i => i ∈ block d)
    simp only [bipartiteAbove, bipartiteBelow, filter_mem_eq_inter] at eq
    rw [eq]
    exact (sum_le_sum freq).trans_eq (by simp)
  calc
    _ ≤ ∑ d ∈ D, ((S ∩ block d).card : ℝ) / L := by
      exact sum_le_sum fun d md => div_le_div_of_nonneg_left (by positivity) hL (size d md)
    _ ≤ _ := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast bound) hL.le

omit [Fintype ι] in
/-- The hidden cover may have arbitrary real weights. Every selected true coordinate
is charged once even if several rows select the same type. -/
theorem tuple_charge {R C : Finset (Finset ι)} {h : ℕ} {y : ι → ℝ}
    (tuple : Tuple R C h y) (Z : Finset ι) (α : Finset ι → ℝ) (w : ℝ)
    (pos : ∀ c ∈ C, 0 ≤ α c) (budget : ∑ c ∈ C, α c ≤ w)
    (cover : ∀ i ∈ Z, 1 ≤ ∑ c ∈ C with i ∈ c, α c) :
    ∑ i ∈ Z, y i ≤ 4 * (h : ℝ) * w := by
  have nonneg (i : ι) : 0 ≤ y i := by rcases tuple.1 i with hi | hi <;> simp [hi]
  calc
    _ ≤ ∑ i ∈ Z, ∑ c ∈ C with i ∈ c, y i * α c := by
      apply sum_le_sum
      intro i mi
      rw [← mul_sum]
      exact le_mul_of_one_le_right (nonneg i) (cover i mi)
    _ = ∑ c ∈ C, (∑ i ∈ Z ∩ c, y i) * α c := by
      simp_rw [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      rw [sum_mul, sum_ite_mem]
    _ ≤ ∑ c ∈ C, 4 * (h : ℝ) * α c := by
      apply sum_le_sum
      intro c mc
      exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg inter_subset_right
        (fun i _ _ => nonneg i)).trans (tuple.2.2 c mc)) (pos c mc)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left budget (by positivity)

/-- Floor the scaled probabilities, then allocate the deficit to distinct support
elements. The upper rounding error alone suffices for every nonnegative cost bound. -/
theorem uniform_copies {β : Type*} (s : Finset β) (w : β → ℝ)
    (hw : ∀ y ∈ s, 0 ≤ w y) (total : ∑ y ∈ s, w y = 1) (p : ℕ) :
    ∃ n : β → ℕ, (∑ y ∈ s, n y) = p * s.card ∧
      ∀ f : β → ℝ, (∀ y ∈ s, f y ∈ Set.Icc (0 : ℝ) p) →
        ∑ y ∈ s, (n y : ℝ) * f y ≤ (p * (s.card : ℝ)) * ((∑ y ∈ s, w y * f y) + 1) := by
  classical
  let N := p * s.card
  let a (y : β) := ⌊(N : ℝ) * w y⌋₊
  have scaled : ∑ y ∈ s, (N : ℝ) * w y = (N : ℝ) := by rw [← mul_sum, total, mul_one]
  have lo (y : β) (my : y ∈ s) : (a y : ℝ) ≤ N * w y :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hw y my))
  have below : ∑ y ∈ s, a y ≤ N := by
    exact_mod_cast (sum_le_sum lo).trans_eq scaled
  have above : N ≤ ∑ y ∈ s, a y + s.card := by
    have le := sum_le_sum (s := s) (fun y _ => (Nat.lt_floor_add_one ((N : ℝ) * w y)).le)
    rw [scaled, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at le
    exact_mod_cast le
  obtain ⟨t, sub, card⟩ := exists_subset_card_eq (show N - ∑ y ∈ s, a y ≤ s.card by omega)
  let n (y : β) := a y + if y ∈ t then 1 else 0
  refine ⟨n, ?_, ?_⟩
  · change ∑ y ∈ s, (a y + if y ∈ t then 1 else 0) = N
    rw [sum_add_distrib, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr sub, card]
    simp [Nat.add_sub_of_le below]
  · intro f hf
    calc
      _ ≤ ∑ y ∈ s, ((N : ℝ) * (w y * f y) + p) := by
        apply sum_le_sum
        intro y my
        have lim : (n y : ℝ) ≤ N * w y + 1 := by
          simp only [n, Nat.cast_add]
          split <;> push_cast <;> linarith [lo y my]
        nlinarith [mul_le_mul_of_nonneg_right lim (hf y my).1, (hf y my).2]
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        simp only [N, Nat.cast_mul]
        ring

private theorem sum_rows (R : Finset (Finset ι)) (hR : ∀ i, (R.filter (i ∈ ·)).card = 1)
    (x : ι → ℝ) : ∑ i, x i = ∑ r ∈ R, ∑ i ∈ r, x i := by
  calc
    _ = ∑ i, ∑ r ∈ R with i ∈ r, x i := by simp [hR]
    _ = ∑ r ∈ R, ∑ i ∈ r, x i := by
      simp_rw [sum_filter]
      rw [sum_comm]
      simp [sum_ite_mem]

private theorem row_mass (R : Finset (Finset ι)) (hR : ∀ i, (R.filter (i ∈ ·)).card = 1)
    (x : ι → ℝ) (hx : ∀ r ∈ R, ∑ i ∈ r, x i = 1) : ∑ i, x i = (R.card : ℝ) := by
  rw [sum_rows R hR x, sum_congr rfl hx, sum_const, nsmul_eq_mul, mul_one]

omit [Fintype ι] [DecidableEq ι] in
private theorem partition_count {α : Type*} [DecidableEq α] (r : Finset ι)
    (t : ι → Finset α) (D S : Finset α)
    (part : ∀ a, (r.filter (fun i => a ∈ t i)).card = if a ∈ D then 1 else 0) :
    ∑ i ∈ r, (S ∩ t i).card = (S ∩ D).card := by
  have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := r) (t := S) (fun i a => a ∈ t i)
  simpa only [bipartiteAbove, bipartiteBelow, filter_mem_eq_inter, part,
    sum_boole, Nat.cast_id] using e

/-- With size-proportional marginals the linear cost of the missing fractions is
exactly the block load. For a small block `S`, even just the coordinates whose types
are contained in `S` have total mass at most that load. -/
theorem type_average {α : Type*} [DecidableEq α]
    (R : Finset (Finset ι)) (block : Finset ι → Finset α) (t : ι → Finset α)
    (x : ι → ℝ) (S : Finset α) (hR : ∀ i, (R.filter (i ∈ ·)).card = 1)
    (ne : ∀ i, (t i).Nonempty)
    (part : ∀ r ∈ R, ∀ a, (r.filter (fun i => a ∈ t i)).card = if a ∈ block r then 1 else 0)
    (marg : ∀ r ∈ R, ∀ i ∈ r, x i = ((t i).card : ℝ) / (block r).card) :
    (∑ i, x i * (((S ∩ t i).card : ℝ) / (t i).card)) =
      ∑ r ∈ R, ((S ∩ block r).card : ℝ) / (block r).card ∧
    (∑ i with t i ⊆ S, x i) ≤ ∑ r ∈ R, ((S ∩ block r).card : ℝ) / (block r).card := by
  have eq : (∑ i, x i * (((S ∩ t i).card : ℝ) / (t i).card)) =
      ∑ r ∈ R, ((S ∩ block r).card : ℝ) / (block r).card := by
    rw [sum_rows R hR]
    apply sum_congr rfl
    intro r mr
    have count := partition_count r t (block r) S (part r mr)
    rw [← count, Nat.cast_sum, sum_div]
    apply sum_congr rfl
    intro i mi
    have pos : 0 < ((t i).card : ℝ) := by exact_mod_cast card_pos.mpr (ne i)
    rw [marg r mr i mi, div_mul_div_comm, mul_comm, mul_div_mul_right _ _ pos.ne']
  refine ⟨eq, ?_⟩
  rw [← eq, sum_filter]
  apply sum_le_sum
  intro i _
  have pos : 0 < ((t i).card : ℝ) := by exact_mod_cast card_pos.mpr (ne i)
  split
  · next sub => rw [inter_eq_right.mpr sub, div_self pos.ne', mul_one]
  · obtain ⟨r, mr⟩ := card_pos.mp (show 0 < (R.filter (i ∈ ·)).card by rw [hR]; decide)
    obtain ⟨mr, mi⟩ := mem_filter.mp mr
    rw [marg r mr i mi]
    positivity

/-- A single public multiset works for every subsequent choice of costs. `z i` is the
fraction of the `p` common thresholds giving `01` at coordinate `i`; `u i` is its type's
missing fraction. The discretization costs at most one and reweighting at most one more.
The `10` bound for *each* support point is supplied by `tuple_charge`. -/
theorem mismatch_schedule (R C : Finset (Finset ι)) (h p : ℕ) (x : ι → ℝ)
    (hp : 0 < p) (hpR : R.card ≤ p)
    (hR : ∀ i, (R.filter (i ∈ ·)).card = 1)
    (hC : ∀ i, (C.filter (i ∈ ·)).card ≤ h)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hr : ∀ r ∈ R, ∑ i ∈ r, x i = 1)
    (hc : ∀ c ∈ C, ∑ i ∈ c, x i ≤ 2 * (h : ℝ)) :
    ∃ (s : Finset (ι → ℝ)) (n : (ι → ℝ) → ℕ),
      s.Nonempty ∧ s.card ≤ Fintype.card ι + 1 ∧ (∀ y ∈ s, Tuple R C h y) ∧
      (∑ y ∈ s, n y) = p * s.card ∧
      ∀ (z u : ι → ℝ) (K : ℝ), (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) →
        (∀ i, z i ≤ u i + 1 / p) → (∑ i, x i * u i) ≤ K →
        ∑ y ∈ s, (n y : ℝ) * (∑ i, y i * z i) ≤ (p * (s.card : ℝ)) * (K + 2) := by
  classical
  obtain ⟨s, w, card, good, total, mean⟩ :=
    sparse_schedule R C h x (fun i => (hR i).le) hC hx hr hc
  obtain ⟨n, count, cost⟩ := uniform_copies s w (fun y my => (good y my).2) total p
  have ne : s.Nonempty := by
    by_contra! hempty
    simp [hempty] at total
  refine ⟨s, n, ne, card, fun y my => (good y my).1, count, ?_⟩
  intro z u K hz hu hK
  have rows : (R.card : ℝ) ≤ p := by exact_mod_cast hpR
  have bound (y : ι → ℝ) (my : y ∈ s) : (∑ i, y i * z i) ∈ Set.Icc (0 : ℝ) p := by
    have ty := (good y my).1
    have pos (i : ι) : 0 ≤ y i := by rcases ty.1 i with eq | eq <;> simp [eq]
    exact ⟨sum_nonneg (fun i _ => mul_nonneg (pos i) (hz i).1),
      (sum_le_sum (fun i _ => mul_le_of_le_one_right (pos i) (hz i).2)).trans
        ((row_mass R hR y ty.2.1).le.trans rows)⟩
  refine (cost (fun y => ∑ i, y i * z i) bound).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have linear : ∑ y ∈ s, w y * (∑ i, y i * z i) = ∑ i, x i * z i := by
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul, mean]
  rw [linear]
  have le := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (hu i) (hx i).1)
  simp_rw [mul_add, sum_add_distrib, ← sum_mul, row_mass R hR x hr] at le
  have extra : (R.card : ℝ) * (1 / (p : ℝ)) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
    exact rows
  linarith

/-- The public fine schedule directly from block sizes, frequencies and partitions.
Rows index the tested blocks and columns the small-block constraints. The missing
set `U` and its crossing rates are quantified *after* the schedule is fixed. -/
theorem fine_schedule {α : Type*} [DecidableEq α] (R C : Finset (Finset ι))
    (block small : Finset ι → Finset α) (t : ι → Finset α) (h p : ℕ) (L : ℝ)
    (hp : 0 < p) (hpR : R.card ≤ p) (hL : 0 < L)
    (hR : ∀ i, (R.filter (i ∈ ·)).card = 1) (ne : ∀ i, (t i).Nonempty)
    (part : ∀ r ∈ R, ∀ a, (r.filter (fun i => a ∈ t i)).card = if a ∈ block r then 1 else 0)
    (col : ∀ c ∈ C, c = univ.filter fun i => t i ⊆ small c)
    (large : ∀ r ∈ R, L ≤ ((block r).card : ℝ))
    (tiny : ∀ c ∈ C, ((small c).card : ℝ) ≤ 2 * L)
    (freqR : ∀ a, (R.filter fun r => a ∈ block r).card ≤ h)
    (freqC : ∀ a, (C.filter fun c => a ∈ small c).card ≤ h) :
    ∃ (s : Finset (ι → ℝ)) (n : (ι → ℝ) → ℕ),
      s.Nonempty ∧ s.card ≤ Fintype.card ι + 1 ∧ (∀ y ∈ s, Tuple R C h y) ∧
      (∑ y ∈ s, n y) = p * s.card ∧
      ∀ (U : Finset α) (z : ι → ℝ), (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) →
        (∀ i, z i ≤ ((U ∩ t i).card : ℝ) / (t i).card + 1 / p) →
        ∑ y ∈ s, (n y : ℝ) * (∑ i, y i * z i) ≤
          (p * (s.card : ℝ)) * ((U.card : ℝ) * h / L + 2) := by
  classical
  choose row hrow using (fun i => card_eq_one.mp (hR i))
  let x (i : ι) := ((t i).card : ℝ) / (block (row i)).card
  have marg : ∀ r ∈ R, ∀ i ∈ r, x i = ((t i).card : ℝ) / (block r).card := by
    intro r mr i mi
    have mem : r ∈ R.filter (i ∈ ·) := mem_filter.mpr ⟨mr, mi⟩
    rw [hrow, mem_singleton] at mem
    rw [mem]
  have sub (r : Finset ι) (mr : r ∈ R) (i : ι) (mi : i ∈ r) : t i ⊆ block r := by
    intro a ma
    have pos : 0 < (r.filter fun j => a ∈ t j).card :=
      card_pos.mpr ⟨i, mem_filter.mpr ⟨mi, ma⟩⟩
    by_contra hnot
    simp [part r mr a, hnot] at pos
  have hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    have mem : row i ∈ R.filter (i ∈ ·) := by rw [hrow]; exact mem_singleton_self _
    obtain ⟨mr, mi⟩ := mem_filter.mp mem
    exact ⟨by dsimp [x]; positivity, div_le_one_of_le₀
      (by exact_mod_cast card_le_card (sub _ mr i mi)) (by positivity)⟩
  have hr : ∀ r ∈ R, ∑ i ∈ r, x i = 1 := by
    intro r mr
    have count := partition_count r t (block r) (block r) (part r mr)
    rw [inter_self] at count
    calc
      _ = ∑ i ∈ r, (((block r ∩ t i).card : ℝ) / (block r).card) := by
        apply sum_congr rfl
        intro i mi
        rw [inter_eq_right.mpr (sub r mr i mi), marg r mr i mi]
      _ = 1 := by rw [← sum_div, ← Nat.cast_sum, count, div_self (hL.trans_le (large r mr)).ne']
  have hC : ∀ i, (C.filter (i ∈ ·)).card ≤ h := by
    intro i
    obtain ⟨a, ma⟩ := ne i
    refine (card_le_card ?_).trans (freqC a)
    intro c mc
    obtain ⟨mc, mi⟩ := mem_filter.mp mc
    rw [col c mc] at mi
    exact mem_filter.mpr ⟨mc, (mem_filter.mp mi).2 ma⟩
  have load (S : Finset α) := incidence_bound R block S h L hL large (fun a _ => freqR a)
  have avg (S : Finset α) := type_average R block t x S hR ne part marg
  have hc : ∀ c ∈ C, ∑ i ∈ c, x i ≤ 2 * (h : ℝ) := by
    intro c mc
    rw [col c mc]
    refine ((avg (small c)).2.trans (load _)).trans ?_
    rw [div_le_iff₀ hL]
    nlinarith [mul_le_mul_of_nonneg_right (tiny c mc) (Nat.cast_nonneg (α := ℝ) h)]
  obtain ⟨s, n, hs, card, good, copies, budget⟩ :=
    mismatch_schedule R C h p x hp hpR hR hC hx hr hc
  refine ⟨s, n, hs, card, good, copies, ?_⟩
  intro U z hz hu
  exact budget z _ _ hz hu ((avg U).1.le.trans (load U))

end

end IntersectionProtocol.Schedule
