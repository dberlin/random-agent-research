module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Purification, operation potentials and expected leaves

The coordinate type can be the free coordinates of a restriction. Occurrences
have their own indices, even when their labels and prescriptions coincide.
- p is always an original weight or a fixed law, never an updated score.
- Products of literal probabilities express surprisal bounds even at zero bias.
-/

namespace LeakyCovers
open Finset
open scoped Classical
noncomputable section

variable {I T G : Type*} [Fintype I] [DecidableEq I] [Fintype T]

abbrev Input (I : Type*) := I → Bool

def Agrees (z x : Input I) (s : Finset I) : Prop := ∀ i ∈ s, x i = z i

structure Term (I G : Type*) where
  bits : Finset I
  value : Input I
  label : G

def Term.Hit (a : Term I G) (x : Input I) : Prop := Agrees a.value x a.bits

def Term.Fits (a : Term I G) (z : Input I) (s : Finset I) : Prop :=
  ∀ i ∈ s, i ∈ a.bits → a.value i = z i

def hits (a : T → Term I G) (x : Input I) (d : G) : Finset T :=
  univ.filter fun t => (a t).Hit x ∧ (a t).label = d

omit [Fintype I] [DecidableEq I] in
@[simp] theorem mem_hits {a : T → Term I G} {x : Input I} {d : G} {t : T} :
    t ∈ hits a x d ↔ (a t).Hit x ∧ (a t).label = d := by simp [hits]

structure Cover (a : T → Term I G) (w : T → ℝ) (f : Input I → G) (ρ : ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ w t
  leakage : 0 ≤ ρ ∧ ρ ≤ 1 / 2
  correct : ∀ x, 1 ≤ ∑ t ∈ hits a x (f x), w t
  wrong : ∀ x d, d ≠ f x → ∑ t ∈ hits a x d, w t ≤ ρ

variable {a : T → Term I G} {w : T → ℝ} {f : Input I → G} {ρ A q : ℝ}

private theorem monoMass {α : Type*} {p : α → ℝ} (hp : ∀ i, 0 ≤ p i)
    {s t : Finset α} (h : s ⊆ t) : ∑ i ∈ s, p i ≤ ∑ i ∈ t, p i :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => hp i

private theorem swapMass {α β : Type*} (s : Finset α) (t : Finset β)
    (p : α → ℝ) (r : β → ℝ) (R : α → β → Prop) [∀ i, DecidablePred (R i)]
    [∀ j, DecidablePred (fun i => R i j)] :
    (∑ i ∈ s, p i * ∑ j ∈ t with R i j, r j) =
      ∑ j ∈ t, r j * ∑ i ∈ s with R i j, p i := by
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by split <;> ring

private theorem chooseSmall {α : Type*} {p : α → ℝ} (hp : ∀ i, 0 ≤ p i)
    {s : Finset α} (hs : 0 < ∑ i ∈ s, p i) {v : α → ℝ} {b : ℝ}
    (h : ∑ i ∈ s, p i * v i ≤ (∑ i ∈ s, p i) * b) : ∃ i ∈ s, v i ≤ b := by
  by_contra! bad
  obtain ⟨j, hj, hjp⟩ := exists_lt_of_sum_lt
    (show (∑ _i ∈ s, (0 : ℝ)) < ∑ i ∈ s, p i by simpa using hs)
  rw [sum_mul] at h
  exact h.not_gt (sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (bad i hi).le (hp i))
    ⟨j, hj, mul_lt_mul_of_pos_left (bad j hj) hjp⟩)

structure Bias (I : Type*) where
  prob : I → Bool → ℝ
  nonneg : ∀ i b, 0 ≤ prob i b
  total : ∀ i, ∑ b, prob i b = 1

def Bias.mass (μ : Bias I) (z : Input I) (s : Finset I) : ℝ := ∏ i ∈ s, μ.prob i (z i)

theorem Bias.cylinder (μ : Bias I) (z : Input I) (s : Finset I) :
    (∑ x : Input I with Agrees z x s, μ.mass x univ) = μ.mass z s := by
  let g := fun i b => if i ∈ s → b = z i then μ.prob i b else 0
  calc
    _ = ∑ x : Input I, ∏ i, g i (x i) := by
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split_ifs with h
      · exact prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
      · unfold Agrees at h
        push Not at h
        obtain ⟨i, hi, hd⟩ := h
        exact (prod_eq_zero (mem_univ i) (ite_eq_right (fun e => hd (e hi)))).symm
    _ = ∏ i, ∑ b, g i b := (Fintype.prod_sum g).symm
    _ = ∏ i ∈ univ.filter (· ∈ s), μ.prob i (z i) := by
      rw [prod_filter]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s
      · simp [g, hi]
      · simpa [g, hi] using μ.total i
    _ = _ := by simp [Bias.mass]

omit [Fintype I] in
theorem Bias.union (μ : Bias I) (z : Input I) (s t : Finset I) :
    μ.mass z s * μ.mass z t ≤ μ.mass z (s ∪ t) := by
  unfold mass
  rw [← prod_union_inter]
  apply mul_le_of_le_one_right (prod_nonneg fun i _ => μ.nonneg i _)
  calc
    _ ≤ ∏ _i ∈ s ∩ t, (1 : ℝ) := by
      refine Finset.prod_le_prod₀ (fun i _ => μ.nonneg i _) fun i _ => ?_
      exact (single_le_sum (f := μ.prob i) (fun b _ => μ.nonneg i b) (mem_univ (z i))).trans_eq
        (μ.total i)
    _ = _ := by simp

/-- A common anchor with at least three quarters of original mass on cheap correct hits. -/
theorem cheapAnchor (h : Cover a w f ρ) (μ : Bias I) (hA : ∑ t, w t ≤ A) (hpos : 0 < A) :
    ∃ (z : Input I) (P : Finset T), 3 / 4 ≤ ∑ t ∈ P, w t ∧
      ∀ t ∈ P, t ∈ hits a z (f z) ∧ 1 / (4*A) ≤ μ.mass z (a t).bits := by
  let p := fun x => μ.mass x univ
  have hp : ∀ x, 0 ≤ p x := fun x => prod_nonneg fun i _ => μ.nonneg i _
  have total : ∑ x, p x = 1 := by
    simpa [Agrees, Bias.mass, p] using μ.cylinder (fun _ => false) ∅
  let small := fun t => μ.mass (a t).value (a t).bits < 1 / (4*A)
  let S := univ.filter small
  have avg : (∑ x, p x * ∑ t ∈ S with (a t).Hit x, w t) ≤ (∑ x, p x) * (1/4) := by
    rw [swapMass, total]
    calc
      _ ≤ ∑ t ∈ S, w t * (1 / (4*A)) := by
        refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (h.nonneg t)
        exact (μ.cylinder (a t).value (a t).bits).trans_le (le_of_lt (mem_filter.mp ht).2)
      _ ≤ A * (1 / (4*A)) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right ((monoMass h.nonneg (subset_univ S)).trans hA) (by positivity)
      _ = _ := by field_simp
  obtain ⟨z, _, hz⟩ := chooseSmall hp (by rw [total]; norm_num) avg
  let H := hits a z (f z)
  refine ⟨z, H.filter (fun t => ¬ small t), ?_, ?_⟩
  · have sub : H.filter small ⊆ S.filter (fun t => (a t).Hit z) := by
      intro t ht
      obtain ⟨ht, hs⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hs⟩, (mem_hits.mp ht).1⟩
    have h₁ := (monoMass h.nonneg sub).trans hz
    have h₂ : 1 ≤ ∑ t ∈ H, w t := h.correct z
    linarith [sum_filter_add_sum_filter_not H small w]
  · intro t ht
    obtain ⟨ht, hn⟩ := mem_filter.mp ht
    refine ⟨ht, (le_of_not_gt hn).trans_eq ?_⟩
    exact prod_congr rfl fun i hi => congrArg (μ.prob i) ((mem_hits.mp ht).1 i hi).symm

omit [Fintype I] in
/-- At a nearest opposite point, a term through the anchor which misses the
point can be compatible with at most `ρ` of its correct weight. -/
theorem nearestCompatibility (h : Cover a w f ρ) {z y : Input I}
    (near : ∀ i, y i ≠ z i → f (Function.update y i (z i)) = f z)
    (opp : f y ≠ f z) {t : T} (hz : (a t).Hit z) (hy : ¬ (a t).Hit y) :
    (∑ u ∈ hits a y (f y) with (a u).Fits z (a t).bits, w u) ≤ ρ := by
  unfold Term.Hit Agrees at hy
  push Not at hy
  obtain ⟨i, hi, hd⟩ := hy
  have diff : y i ≠ z i := fun e => hd (e.trans (hz i hi))
  apply le_trans _ (h.wrong (Function.update y i (z i)) (f y) (by rwa [near i diff]))
  apply monoMass h.nonneg
  intro u hu
  obtain ⟨hu, fit⟩ := mem_filter.mp hu
  obtain ⟨hit, lab⟩ := mem_hits.mp hu
  refine mem_hits.mpr ⟨?_, lab⟩
  intro j hj
  by_cases hj' : j = i
  · subst j
    simpa using (fit i hi hj).symm
  · simpa [Function.update_of_ne hj'] using hit j hj

def marked (a : T → Term I G) (w : T → ℝ) (z : Input I) (P : Finset T) (q : ℝ) : Finset T :=
  univ.filter fun u => (∑ t ∈ P with (a u).Fits z (a t).bits, w t) ≤ q * ∑ t ∈ P, w t

omit [Fintype I] in
/-- A single marking rule works for every minimal counterexample. -/
theorem markedWeight (h : Cover a w f ρ) {z y : Input I} {P : Finset T}
    (hP : P ⊆ hits a z (f z)) (heavy : 3 / 4 ≤ ∑ t ∈ P, w t)
    (near : ∀ i, y i ≠ z i → f (Function.update y i (z i)) = f z)
    (opp : f y ≠ f z) (hq : 0 < q) (regime : 1 - (1 - 4*ρ/3)*(1 - ρ) ≤ 11*q/12) :
    1 / 12 ≤ ∑ u ∈ hits a y (f y) with u ∈ marked a w z P q, w u := by
  let Q := hits a y (f y)
  let W := ∑ u ∈ Q, w u
  let H := ∑ t ∈ P, w t
  have hW : 1 ≤ W := h.correct y
  have hH : 3/4 ≤ H := heavy
  have hρ := h.leakage
  have pos : 0 < H := by linarith
  let M := marked a w z P q
  let U := Q.filter (fun u => u ∉ M)
  let R := fun t u => (a u).Fits z (a t).bits
  have miss : (∑ t ∈ P with (a t).Hit y, w t) ≤ 4*ρ/3 * H := by
    refine le_trans ?_ (show ρ ≤ 4*ρ/3 * H by nlinarith [hρ.1])
    apply le_trans _ (h.wrong y (f z) (Ne.symm opp))
    apply monoMass h.nonneg
    intro t ht
    obtain ⟨ht, hy⟩ := mem_filter.mp ht
    exact mem_hits.mpr ⟨hy, (mem_hits.mp (hP ht)).2⟩
  have upper : (∑ u ∈ U, w u) * (q*H) ≤ 11*q/12 * H * W := by
    calc
      _ ≤ ∑ u ∈ U, w u * ∑ t ∈ P with R t u, w t := by
        rw [sum_mul]
        refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (h.nonneg u)
        exact le_of_not_ge fun e => (mem_filter.mp hu).2 (mem_filter.mpr ⟨mem_univ _, e⟩)
      _ = ∑ t ∈ P, w t * ∑ u ∈ U with R t u, w u := swapMass U P w w (fun u t => R t u)
      _ ≤ ∑ t ∈ P, (w t * (ρ*W) + if (a t).Hit y then w t * ((1-ρ)*W) else 0) := by
        refine sum_le_sum fun t ht => ?_
        have sub : U.filter (R t) ⊆ Q.filter (R t) := filter_subset_filter _ (filter_subset _ _)
        split_ifs with hy
        · have bound : (∑ u ∈ U with R t u, w u) ≤ W :=
            monoMass h.nonneg (sub.trans (filter_subset _ _))
          exact (mul_le_mul_of_nonneg_left bound (h.nonneg t)).trans_eq (by ring)
        · rw [add_zero]
          apply mul_le_mul_of_nonneg_left _ (h.nonneg t)
          exact (monoMass h.nonneg sub).trans ((nearestCompatibility h near opp
            (mem_hits.mp (hP ht)).1 hy).trans (le_mul_of_one_le_right hρ.1 hW))
      _ ≤ H * (ρ*W) + (4*ρ/3 * H) * ((1-ρ)*W) := by
        rw [sum_add_distrib, ← sum_filter, ← sum_mul, ← sum_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right miss
          (mul_nonneg (by linarith [hρ.2]) (by linarith)))
      _ = (1 - (1 - 4*ρ/3)*(1 - ρ)) * H * W := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right regime pos.le) (by linarith)
  have small : (∑ u ∈ U, w u) ≤ 11/12 * W := by
    apply le_of_mul_le_mul_right _ (mul_pos hq pos)
    exact upper.trans_eq (by ring)
  have part : (∑ u ∈ Q with u ∈ M, w u) + (∑ u ∈ U, w u) = W :=
    sum_filter_add_sum_filter_not Q (fun u => u ∈ M) w
  change 1 / 12 ≤ ∑ u ∈ Q with u ∈ M, w u
  linarith

omit [Fintype I] in
/-- Conditional expectation, implemented as greedy choices, not a union bound
on the number of witnesses. -/
theorem thinMarked (h : Cover a w f ρ) (μ : Bias I) {z : Input I} {P : Finset T}
    (heavy : 3 / 4 ≤ ∑ t ∈ P, w t) (cheap : ∀ t ∈ P, 1/(4*A) ≤ μ.mass z (a t).bits)
    (hA : 0 < A) (hq : 0 < q) (k : ℕ) (S : Finset T) (sub : S ⊆ marked a w z P q) :
    ∃ s : Finset I, (1/(4*A))^k ≤ μ.mass z s ∧
      (∑ u ∈ S with (a u).Fits z s, w u) ≤ (∑ u ∈ S, w u) * q^k := by
  induction k generalizing S with
  | zero => exact ⟨∅, by simp [Bias.mass], by simp [Term.Fits]⟩
  | succ k ih =>
    have avg : (∑ t ∈ P, w t * ∑ u ∈ S with (a u).Fits z (a t).bits, w u) ≤
        (∑ t ∈ P, w t) * ((∑ u ∈ S, w u) * q) := by
      rw [swapMass]
      calc
        _ ≤ ∑ u ∈ S, w u * (q * ∑ t ∈ P, w t) := sum_le_sum fun u hu =>
          mul_le_mul_of_nonneg_left (mem_filter.mp (sub hu)).2 (h.nonneg u)
        _ = _ := by rw [← sum_mul]; ring
    obtain ⟨t, ht, small⟩ := chooseSmall h.nonneg (by linarith) avg
    let S' := S.filter fun u => (a u).Fits z (a t).bits
    obtain ⟨s, hs, b⟩ := ih S' ((filter_subset _ _).trans sub)
    refine ⟨s ∪ (a t).bits, ?_, ?_⟩
    · rw [pow_succ]
      exact (mul_le_mul hs (cheap t ht) (by positivity)
        (prod_nonneg fun i _ => μ.nonneg i _)).trans (μ.union z _ _)
    · have inc : S.filter (fun u => (a u).Fits z (s ∪ (a t).bits)) ⊆
          S'.filter (fun u => (a u).Fits z s) := by
        intro u hu
        obtain ⟨hu, fit⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu, fun i hi => fit i (mem_union_right _ hi)⟩,
          fun i hi => fit i (mem_union_left _ hi)⟩
      exact (monoMass h.nonneg inc).trans (b.trans
        ((mul_le_mul_of_nonneg_right small (pow_nonneg hq.le k)).trans_eq (by rw [pow_succ]; ring)))

/-- A certificate pure on the entire cube, including points of product mass zero. -/
theorem purify (h : Cover a w f ρ) (μ : Bias I) (hA : ∑ t, w t ≤ A) (hpos : 0 < A)
    (k : ℕ) (hq : 0 < q) (regime : 1 - (1 - 4*ρ/3)*(1 - ρ) ≤ 11*q/12)
    (decay : A * q^k ≤ 1/24) :
    ∃ (z : Input I) (s : Finset I), (1/(4*A))^k ≤ μ.mass z s ∧
      ∀ x, Agrees z x s → f x = f z := by
  obtain ⟨z, P, heavy, good⟩ := cheapAnchor h μ hA hpos
  let M := marked a w z P q
  obtain ⟨s, cost, thin⟩ := thinMarked h μ heavy (fun t ht => (good t ht).2) hpos hq k M
    (Finset.Subset.refl _)
  refine ⟨z, s, cost, ?_⟩
  intro x hx
  by_contra bad
  let B := univ.filter (fun y => Agrees z y s ∧ f y ≠ f z)
  let diff := fun y : Input I => univ.filter fun i => y i ≠ z i
  obtain ⟨y, hy, least⟩ := exists_min_image B (fun y => (diff y).card)
    ⟨x, mem_filter.mpr ⟨mem_univ _, hx, bad⟩⟩
  obtain ⟨agree, opp⟩ := (mem_filter.mp hy).2
  have near : ∀ i, y i ≠ z i → f (Function.update y i (z i)) = f z := by
    intro i hi
    by_contra ne
    let v := Function.update y i (z i)
    have hv : v ∈ B := by
      refine mem_filter.mpr ⟨mem_univ _, ?_, ne⟩
      intro j hj
      have hji : j ≠ i := by rintro rfl; exact hi (agree j hj)
      simpa [v, hji] using agree j hj
    have strict : diff v ⊂ diff y := by
      constructor
      · intro j hj
        by_cases e : j = i
        · simp [diff, v, e] at hj
        · simpa [diff, v, e] using hj
      · intro sub
        have hmem := sub (show i ∈ diff y from mem_filter.mpr ⟨mem_univ _, hi⟩)
        simp [diff, v] at hmem
    exact (least v hv).not_gt (card_lt_card strict)
  have lower := markedWeight h (fun t ht => (good t ht).1) heavy near opp hq regime
  have sub : (hits a y (f y)).filter (· ∈ M) ⊆ M.filter (fun u => (a u).Fits z s) := by
    intro u hu
    obtain ⟨hu, hm⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hm, fun i hi hb => ((mem_hits.mp hu).1 i hb).symm.trans (agree i hi)⟩
  have upper := thin.trans ((mul_le_mul_of_nonneg_right
    ((monoMass h.nonneg (subset_univ M)).trans hA) (pow_nonneg hq.le k)).trans decay)
  have absurd := lower.trans ((monoMass h.nonneg sub).trans upper)
  norm_num at absurd

def draws (A ρ : ℝ) : ℕ :=
  if ρ = 0 then 1 else if ρ ≤ 1/16 then ⌈Real.log (24*A) / Real.log (1/(4*ρ))⌉₊
  else ⌈12 * Real.log (24*A)⌉₊

theorem biasedPurification (h : Cover a w f ρ) (μ : Bias I) (hA : ∑ t, w t ≤ A) (hp : 0 < A) :
    ∃ (z : Input I) (s : Finset I), (1/(4*A))^(draws A ρ) ≤ μ.mass z s ∧
      ∀ x, Agrees z x s → f x = f z := by
  have reduce : ∀ (q : ℝ) (k : ℕ), 0 < q → Real.log (24*A) ≤ k * (-Real.log q) →
      A * q^k ≤ 1/24 := by
    intro q k hq hlog
    have h₁ : Real.log (q^k) ≤ Real.log (1/(24*A)) := by
      rw [Real.log_pow, one_div, Real.log_inv]
      linarith
    have h₂ : q^k ≤ 1/(24*A) := by
      simpa only [Real.exp_log (show 0 < q^k by positivity),
        Real.exp_log (show 0 < 1/(24*A) by positivity)] using Real.exp_le_exp.mpr h₁
    exact (mul_le_mul_of_nonneg_left h₂ hp.le).trans_eq (by field_simp)
  unfold draws
  split_ifs with zero small
  · apply purify h μ hA hp 1 (show 0 < 1/(24*A) by positivity)
    · rw [zero]; norm_num; positivity
    · rw [pow_one]; exact le_of_eq (by field_simp)
  · have hr := lt_of_le_of_ne h.leakage.1 (Ne.symm zero)
    apply purify h μ hA hp _ (show 0 < 4*ρ by positivity)
    · nlinarith
    apply reduce _ _ (by positivity)
    have logpos : 0 < Real.log (1/(4*ρ)) :=
      Real.log_pos ((one_lt_div (by positivity : 0 < 4*ρ)).mpr (by linarith))
    have hceil := (div_le_iff₀ logpos).mp (Nat.le_ceil (Real.log (24*A) / Real.log (1/(4*ρ))))
    simpa only [one_div, Real.log_inv] using hceil
  · apply purify h μ hA hp _ (show (0 : ℝ) < 11/12 by norm_num)
    · nlinarith [h.leakage.2]
    apply reduce _ _ (by norm_num)
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 11/12 by norm_num)
    have hc := Nat.le_ceil (12 * Real.log (24*A))
    have hn : 0 ≤ (⌈12 * Real.log (24*A)⌉₊ : ℝ) := Nat.cast_nonneg _
    nlinarith

/-! ## Powered decisions and fixed-law charging -/

def price (D p : ℝ) := (2 : ℝ) ^ (-(D*p))

theorem poweredSplit {V D p₀ p₁ : ℝ} (hv : 0 ≤ V) (hd : 0 ≤ D)
    (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h : price D p₀ + price D p₁ ≤ 1) :
    (V * (1-p₀))^D + (V * (1-p₁))^D ≤ V^D := by
  have side : ∀ p ∈ Set.Icc (0 : ℝ) 1, (V * (1-p))^D ≤ V^D * price D p := by
    intro p hp
    have hn := sub_nonneg.mpr hp.2
    rw [Real.mul_rpow hv hn]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hv _)
    have small : 1-p ≤ (2 : ℝ)^(-p) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      apply le_trans _ (Real.add_one_le_exp _)
      nlinarith [hp.1, Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    unfold price
    rw [show -(D*p) = -p * D by ring, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.rpow_le_rpow hn small hd
  apply (add_le_add (side _ h₀) (side _ h₁)).trans
  rw [← mul_add]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hv _) h

/-- When no split passes, normalization and purification control the sum of
loss fractions of a pure certificate. -/
theorem cheapTest (h : Cover a w f ρ) (hA : ∑ t, w t ≤ A) (hp : 0 < A)
    (p : I → Bool → ℝ) {D : ℝ} (hd : 0 < D)
    (scale : D * Real.log 2 = 16 * (draws A ρ : ℝ) * Real.log (4*A))
    (noSplit : ∀ i, 1 < ∑ b, price D (p i b)) :
    ∃ (z : Input I) (s : Finset I), (∑ i ∈ s, p i (z i)) ≤ 1/16 ∧
      ∀ x, Agrees z x s → f x = f z := by
  let Z := fun i => ∑ b, price D (p i b)
  have zp : ∀ i, 0 < Z i := fun i => lt_trans zero_lt_one (noSplit i)
  have pp : ∀ i b, 0 < price D (p i b) := fun i b => Real.rpow_pos_of_pos (by norm_num) _
  let μ : Bias I := {
    prob := fun i b => price D (p i b) / Z i
    nonneg := fun i b => div_nonneg (pp i b).le (zp i).le
    total := fun i => by
      simp only [div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ (zp i).ne' }
  obtain ⟨z, s, cost, pure⟩ := biasedPurification h μ hA hp
  refine ⟨z, s, ?_, pure⟩
  have hlog := Real.log_le_log (by positivity) cost
  have pos : ∀ i, 0 < μ.prob i (z i) := fun i => div_pos (pp i _) (zp i)
  rw [Bias.mass, Real.log_prod (fun i _ => (pos i).ne'), Real.log_pow, one_div,
    Real.log_inv] at hlog
  have ub : (∑ i ∈ s, Real.log (μ.prob i (z i))) ≤
      -(D * Real.log 2) * ∑ i ∈ s, p i (z i) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have upper : μ.prob i (z i) ≤ price D (p i (z i)) :=
      div_le_self (pp i _).le (noSplit i).le
    apply (Real.log_le_log (pos i) upper).trans_eq
    rw [price, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    ring
  apply le_of_mul_le_mul_left _ (mul_pos hd (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
  linarith

omit [Fintype I] in
/-- Each conflicting occurrence is doubled only once, even if several
literals would delete it. The subset `U` may omit same-colour occurrences. -/
theorem testGrowth (z : Input I) (s : Finset I) (U : Finset T)
    (conflict : ∀ t ∈ U, ¬ (a t).Fits z s)
    (v : T → ℝ) (hv : ∀ t, 0 ≤ v t) (loss : I → ℝ)
    (deleted : ∀ i ∈ s, (∑ t with i ∈ (a t).bits ∧ (a t).value i ≠ z i, v t) ≤
      (∑ t, v t) * loss i) (cheap : (∑ i ∈ s, loss i) ≤ 1/16) :
    (∑ t, v t) + (∑ t ∈ U, v t) ≤ 17/16 * ∑ t, v t := by
  let R := fun i t => i ∈ (a t).bits ∧ (a t).value i ≠ z i
  have bound : (∑ t ∈ U, v t) ≤ (∑ t, v t) * (1/16) := by
    calc
      _ ≤ ∑ t ∈ U, v t * ∑ i ∈ s with R i t, (1 : ℝ) := by
        refine sum_le_sum fun t ht => le_mul_of_one_le_right (hv t) ?_
        have bad := conflict t ht
        unfold Term.Fits at bad
        push Not at bad
        obtain ⟨i, hi, hb, hn⟩ := bad
        exact single_le_sum (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
          (mem_filter.mpr ⟨hi, hb, hn⟩)
      _ = ∑ i ∈ s, (1 : ℝ) * ∑ t ∈ U with R i t, v t := swapMass U s v (fun _ => 1) (fun t i => R i t)
      _ ≤ ∑ i ∈ s, (∑ t, v t) * loss i := by
        refine sum_le_sum fun i hi => ?_
        rw [one_mul]
        exact (monoMass hv (filter_subset_filter (R i) (subset_univ _))).trans (deleted i hi)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left cheap (sum_nonneg fun t _ => hv t)
  linarith

def project (y z : Input I) (s : Finset I) : Input I := fun i => if i ∈ s then z i else y i

omit [Fintype I] in
theorem projectedCharge (h : Cover a w f ρ) (y z : Input I) (s : Finset I)
    (different : f (project y z s) ≠ f y) :
    (∑ t ∈ hits a y (f y), w t) - ρ ≤
      ∑ t ∈ hits a y (f y) with ¬ (a t).Fits z s, w t := by
  have compatible : (∑ t ∈ hits a y (f y) with (a t).Fits z s, w t) ≤ ρ := by
    apply le_trans _ (h.wrong _ _ different.symm)
    apply monoMass h.nonneg
    intro t ht
    obtain ⟨ht, fit⟩ := mem_filter.mp ht
    obtain ⟨hy, lab⟩ := mem_hits.mp ht
    refine mem_hits.mpr ⟨?_, lab⟩
    intro i hi
    by_cases hs : i ∈ s
    · simpa [project, hs] using (fit i hs hi).symm
    · simpa [project, hs] using hy i hi
  linarith [sum_filter_add_sum_filter_not (hits a y (f y)) (fun t => (a t).Fits z s) w]

omit [Fintype I] in
/-- The selected earlier operations may be dependent. Every one is projected
onto its whole certificate, not merely onto the queried prefix. -/
theorem fixedWitness {J : Type*} (h : Cover a w f ρ) (y : Input I)
    (z : J → Input I) (bits : J → Finset I) (ops : Finset J)
    (different : ∀ j ∈ ops, f (project y (z j) (bits j)) ≠ f y)
    (N : T → ℕ) (doubled : ∀ t ∈ hits a y (f y),
      (ops.filter (fun j => ¬ (a t).Fits (z j) (bits j))).card ≤ N t) :
    (2 : ℝ) ^ ((ops.card : ℝ) / 2) ≤ ∑ t ∈ hits a y (f y), w t * 2 ^ N t := by
  let S := hits a y (f y)
  let H := ∑ t ∈ S, w t
  have hH : 1 ≤ H := h.correct y
  have hp : 0 < H := by linarith
  have count : (ops.card : ℝ) * (H/2) ≤ ∑ t ∈ S, w t * (N t : ℝ) := by
    calc
      _ = ∑ _j ∈ ops, (1 : ℝ) * (H/2) := by simp
      _ ≤ ∑ j ∈ ops, (1 : ℝ) * ∑ t ∈ S with ¬ (a t).Fits (z j) (bits j), w t := by
        refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ zero_le_one
        exact le_trans (show H/2 ≤ H - ρ by linarith [h.leakage.2])
          (projectedCharge h y (z j) (bits j) (different j hj))
      _ ≤ _ := by
        rw [swapMass]
        refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (h.nonneg t)
        simpa using (Nat.cast_le (α := ℝ)).mpr (doubled t ht)
  let p := fun t => w t * H⁻¹
  have hn : ∀ t ∈ S, 0 ≤ p t := fun t _ => mul_nonneg (h.nonneg t) (inv_nonneg.mpr hp.le)
  have norm : ∑ t ∈ S, p t = 1 := by
    simp only [p, ← sum_mul]
    exact mul_inv_cancel₀ hp.ne'
  have jensen := convexOn_exp.map_sum_le (p := fun t => (N t : ℝ) * Real.log 2)
    hn norm (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at jensen
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine le_trans (Real.exp_le_exp.mpr ?_) (jensen.trans (sum_le_sum ?_))
  · calc
      _ ≤ (∑ t ∈ S, w t * (N t : ℝ)) * H⁻¹ * Real.log 2 := by
        apply le_trans _ (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right count (inv_nonneg.mpr hp.le))
          (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)
        exact le_of_eq (by field_simp)
      _ = _ := by
        rw [sum_mul, sum_mul]
        exact sum_congr rfl fun t _ => by unfold p; ring
  · intro t _
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (h.nonneg t)
      (inv_le_one_of_one_le₀ hH)) (by positivity)

omit [Fintype I] in
/-- At a nonconstant boundary two extensions suffice. For each extension
the hypotheses track the original correct hits that survived the prefix. -/
theorem testBudget (h : Cover a w f ρ) {j : ℕ} (z : Fin j → Input I)
    (bits : Fin j → Finset I) (c : Fin j → G) {V : ℝ} (ha : 0 < A)
    (growth : V ≤ A * (17/16 : ℝ)^j) (x y : Input I) (diff : f x ≠ f y)
    (history : ∀ u, u = x ∨ u = y →
      (∀ i, f (project u (z i) (bits i)) = c i) ∧
      ∃ N : T → ℕ, (∑ t ∈ hits a u (f u), w t * 2 ^ N t) ≤ V ∧
        ∀ t ∈ hits a u (f u),
          (univ.filter (fun i => c i ≠ f u ∧ ¬ (a t).Fits (z i) (bits i))).card ≤ N t) :
    j ≤ ⌊Real.log A / (Real.log 2 / 4 - Real.log (17/16))⌋₊ := by
  have pick : ∃ (u : Input I) (S : Finset (Fin j)), (u = x ∨ u = y) ∧
      j ≤ 2 * S.card ∧ ∀ i ∈ S, c i ≠ f u := by
    let P := fun i => c i ≠ f x
    have part := card_filter_add_card_filter_not (s := univ) P
    rw [card_univ, Fintype.card_fin] at part
    by_cases many : j ≤ 2 * (univ.filter P).card
    · exact ⟨x, univ.filter P, Or.inl rfl, many, fun _ hi => (mem_filter.mp hi).2⟩
    · refine ⟨y, univ.filter (fun i => ¬P i), Or.inr rfl, by omega, ?_⟩
      intro i hi
      have eq : c i = f x := not_not.mp (mem_filter.mp hi).2
      exact eq ▸ diff
  obtain ⟨u, S, hu, many, assigned⟩ := pick
  obtain ⟨projected, N, score, charge⟩ := history u hu
  have lower : (2 : ℝ)^((j : ℝ)/4) ≤ V := by
    have hj : (j : ℝ) ≤ 2 * S.card := by exact_mod_cast many
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show (j : ℝ)/4 ≤ S.card/2 by linarith)) ?_
    refine le_trans (fixedWitness h u z bits S (fun i hi => ?_) N ?_) score
    · rw [projected]; exact assigned i hi
    · intro t ht
      apply le_trans _ (charge t ht)
      apply card_le_card
      intro i hi
      obtain ⟨hi, hf⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_univ _, assigned i hi, hf⟩
  have logs := Real.log_le_log (by positivity) (lower.trans growth)
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_mul ha.ne' (by positivity),
    Real.log_pow] at logs
  have half : 1/2 ≤ Real.log 2 := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have gap : 0 < Real.log 2 / 4 - Real.log (17/16) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 17/16)]
  exact Nat.le_floor ((le_div_iff₀ gap).mpr (by linarith))

/-- Counting first-disagreement exits as children. The index `j` counts whole
certificate operations, not individual bit queries. -/
inductive Operations (D : ℝ) (r B : ℕ) : ℕ → ℝ → ℕ → Prop
  | terminal {j V} (budget : j ≤ B) (mass : 1 ≤ V) : Operations D r B j V 1
  | split {j V U W m n} (power : U^D + W^D ≤ V^D)
      (left : Operations D r B j U m) (right : Operations D r B j W n) :
      Operations D r B j V (m+n)
  | test {j V m} (U : Fin m → ℝ) (n : Fin m → ℕ) (arity : m ≤ r+1) (mass : 1 ≤ V)
      (growth : ∀ i, U i ∈ Set.Icc (0 : ℝ) (17/16 * V))
      (children : ∀ i, Operations D r B (j+1) (U i) (n i)) :
      Operations D r B j V (∑ i, n i)

theorem treeBound {D V : ℝ} {r B j M : ℕ} (hd : 0 ≤ D)
    (tree : Operations D r B j V M) :
    (M : ℝ) * ((r+1 : ℝ) * (17/16 : ℝ)^D)^j ≤
      V^D * ((r+1 : ℝ) * (17/16 : ℝ)^D)^B := by
  let F := (r+1 : ℝ) * (17/16 : ℝ)^D
  have base : 1 ≤ (17/16 : ℝ)^D := Real.one_le_rpow (by norm_num) hd
  have one : 1 ≤ F := one_le_mul_of_one_le_of_one_le (by simp) base
  have fp : 0 ≤ F := zero_le_one.trans one
  change (M : ℝ) * F^j ≤ V^D * F^B
  induction tree with
  | terminal budget mass =>
    rw [Nat.cast_one, one_mul]
    exact (pow_le_pow_right₀ one budget).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow mass hd))
  | split power _ _ left right =>
    rw [Nat.cast_add, add_mul]
    apply (add_le_add left right).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right power (by positivity)
  | @test j V m U n arity mass growth _ ih =>
    have vp : 0 ≤ V := zero_le_one.trans mass
    have bound : (∑ i, (n i : ℝ) * F^(j+1)) ≤ (V^D * F^B) * F := by
      calc
        _ ≤ ∑ _i : Fin m, (17/16 * V)^D * F^B := by
          exact sum_le_sum fun i _ => (ih i).trans (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (growth i).1 (growth i).2 hd) (by positivity))
        _ = (m : ℝ) * ((17/16 * V)^D * F^B) := by simp
        _ ≤ (r+1 : ℝ) * ((17/16 * V)^D * F^B) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast arity) (by positivity)
        _ = _ := by
          rw [Real.mul_rpow (by norm_num) vp]
          unfold F
          ring
    rw [← sum_mul, pow_succ, ← mul_assoc] at bound
    rw [Nat.cast_sum]
    exact le_of_mul_le_mul_right bound (lt_of_lt_of_le zero_lt_one one)

/-! ## From an expected whole-tree budget to a finite cover -/

inductive Tree (I G : Type*) where
  | leaf (d : G)
  | query (i : I) (yes no : Tree I G)

def Tree.run : Tree I G → Input I → G
  | .leaf d, _ => d
  | .query i yes no, x => if x i then yes.run x else no.run x

def Tree.leaves : Tree I G → ℕ
  | .leaf _ => 1
  | .query _ yes no => yes.leaves + no.leaves

/-- The vector outside the mask is immaterial; paths start with a fixed vector. -/
abbrev Code (I G : Type*) := Finset I × Input I × G

def decode (t : Code I G) : Term I G := ⟨t.1, t.2.1, t.2.2⟩

variable [Fintype G]

/-- Count occurrences at the end of consistent paths. A repeated query
follows the forced answer and does not count its impossible branch. -/
def Tree.tally : Tree I G → Finset I → Input I → Code I G → ℕ
  | .leaf d, s, z, t => if (s,z,d) = t then 1 else 0
  | .query i yes no, s, z, t =>
      if i ∈ s then
        if z i then yes.tally s z t else no.tally s z t
      else
        yes.tally (insert i s) (Function.update z i true) t +
        no.tally (insert i s) (Function.update z i false) t

theorem Tree.totalTally (tree : Tree I G) (s : Finset I) (z : Input I) :
    (∑ t, tree.tally s z t) ≤ tree.leaves := by
  induction tree generalizing s z with
  | leaf d => simp [tally, leaves]
  | query i yes no hy hn =>
    simp only [tally, leaves]
    by_cases hi : i ∈ s
    · simp only [hi, ↓reduceIte]
      cases z i
      · simpa using (hn s z).trans (Nat.le_add_left no.leaves yes.leaves)
      · simpa using (hy s z).trans (Nat.le_add_right yes.leaves no.leaves)
    · simp only [hi, ↓reduceIte, sum_add_distrib]
      exact Nat.add_le_add (hy _ _) (hn _ _)

omit [Fintype I] in
private theorem extendPath {s : Finset I} {i : I} (hi : i ∉ s) (x z : Input I) (b : Bool) :
    Agrees (Function.update z i b) x (insert i s) ↔ Agrees z x s ∧ x i = b := by
  constructor
  · intro h
    constructor
    · intro j hj
      have ne : j ≠ i := fun e => hi (e ▸ hj)
      simpa [ne] using h j (mem_insert_of_mem hj)
    · simpa using h i (mem_insert_self _ _)
  · rintro ⟨h, hx⟩ j hj
    rcases mem_insert.mp hj with rfl | hj
    · simpa using hx
    · have ne : j ≠ i := fun e => hi (e ▸ hj)
      simpa [ne] using h j hj

theorem Tree.tallyHit (tree : Tree I G) (s : Finset I) (z x : Input I) (d : G) :
    (∑ t ∈ hits decode x d, tree.tally s z t) =
      if Agrees z x s ∧ tree.run x = d then 1 else 0 := by
  induction tree generalizing s z with
  | leaf c =>
    simp [tally, sum_ite_eq, decode, Term.Hit, run]
    split_ifs with hit <;> simp [hit]
  | query i yes no hy hn =>
    by_cases hi : i ∈ s
    · by_cases path : Agrees z x s
      · have hx := path i hi
        cases e : z i <;> simp [tally, hi, e, hy, hn, run, hx]
      · cases e : z i <;> simp [tally, hi, e, hy, hn, path]
    · cases e : x i <;> simp [tally, hi, sum_add_distrib, hy, hn, extendPath hi, e, run]

variable {Ω : Type*}

/-- Countably supported random trees, without a bound on individual sizes.
The sample index can be arbitrary; all probability and cost hypotheses are
series, and only the finite set of codes is retained. -/
theorem expectedCover (tree : Ω → Tree I G) (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (law : HasSum p 1) {s : ℝ} (finite : Summable (fun ω => p ω * (tree ω).leaves))
    (budget : (∑' ω, p ω * (tree ω).leaves) ≤ s)
    (selector : ∀ x, 2/3 ≤ ∑' ω, if (tree ω).run x = f x then p ω else 0) :
    ∃ w : Code I G → ℝ, Cover decode w f (1/2) ∧ ∑ t, w t ≤ 3/2*s := by
  let count := fun ω => (tree ω).tally ∅ (fun _ => false)
  let mass := fun t ω => p ω * (count ω t : ℝ)
  let weight := fun t => 3/2 * ∑' ω, mass t ω
  have nn : ∀ t ω, 0 ≤ mass t ω := fun t ω => mul_nonneg (hp ω) (Nat.cast_nonneg _)
  have cost : ∀ ω, ∑ t, mass t ω ≤ p ω * (tree ω).leaves := by
    intro ω
    simp only [mass, ← mul_sum, ← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((tree ω).totalTally _ _)) (hp ω)
  have sm : ∀ t, Summable (mass t) := fun t => Summable.of_nonneg_of_le (nn t)
    (fun ω => (single_le_sum (f := fun u => mass u ω) (fun u _ => nn u ω)
      (mem_univ t)).trans (cost ω)) finite
  have exchange : ∀ S : Finset (Code I G),
      (∑ t ∈ S, weight t) = 3/2 * (∑' ω, ∑ t ∈ S, mass t ω) := by
    intro S
    simp only [weight, ← mul_sum, Summable.tsum_finsetSum (f := mass) (s := S) (fun t _ => sm t)]
  have identity : ∀ x d, (∑ t ∈ hits decode x d, weight t) =
      3/2 * ∑' ω, if (tree ω).run x = d then p ω else 0 := by
    intro x d
    rw [exchange]
    congr 1
    refine tsum_congr fun ω => ?_
    simp only [mass, count, ← mul_sum, ← Nat.cast_sum, Tree.tallyHit]
    by_cases e : (tree ω).run x = d <;> simp [Agrees, e]
  refine ⟨weight, ⟨fun t => mul_nonneg (by norm_num) (tsum_nonneg (nn t)),
    by norm_num, ?_, ?_⟩, ?_⟩
  · intro x
    rw [identity]
    linarith [selector x]
  · intro x d hd
    rw [identity]
    let event := fun c ω => if (tree ω).run x = c then p ω else 0
    have summ : ∀ c, Summable (event c) := by
      intro c
      apply Summable.of_nonneg_of_le _ _ law.summable
      · intro ω; unfold event; split <;> simp [hp]
      · intro ω; unfold event; split <;> simp [hp]
    have joint : (∑' ω, event d ω) + (∑' ω, event (f x) ω) ≤ 1 := by
      rw [← (summ d).tsum_add (summ (f x)), ← law.tsum_eq]
      apply ((summ d).add (summ (f x))).tsum_le_tsum _ law.summable
      intro ω
      by_cases hit : (tree ω).run x = d
      · simp [event, hit, hd]
      · simp [event, hit]; split <;> simp [hp]
    change 3/2 * (∑' ω, event d ω) ≤ 1/2
    have correct : 2/3 ≤ ∑' ω, event (f x) ω := selector x
    linarith
  · rw [exchange]
    have total := summable_sum (f := mass) (s := univ) (fun t _ => sm t)
    exact mul_le_mul_of_nonneg_left ((total.tsum_le_tsum cost finite).trans budget) (by norm_num)

end
end LeakyCovers
