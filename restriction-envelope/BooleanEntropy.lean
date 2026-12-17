import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RestrictionEnvelope
open Finset Real
noncomputable section

/-! Finite conditional Shannon entropy, in bits. Only the sample space must be
finite: observations and labels are summed over their realized values. -/

variable {Ω α β γ ι : Type} [Fintype Ω]

/-- Unnormalized mass of an observation fibre. -/
def fibreMass (p : Ω → ℝ) (Y : Ω → α) (y : α) : ℝ := by
  classical
  exact ∑ ω, if Y ω = y then p ω else 0

/-- Average conditional surprisal `H(X | Y)`, using joint and conditioning
fibre masses. Terms at zero-weight samples vanish. -/
def conditionalEntropy (p : Ω → ℝ) (X : Ω → β) (Y : Ω → α) : ℝ :=
  (∑ ω, p ω * (log (fibreMass p Y (Y ω)) -
    log (fibreMass p (fun u => (Y u, X u)) (Y ω, X ω)))) / log 2

section Mass

variable {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)

include hp in
theorem mass_nonneg (Y : Ω → α) (y : α) : 0 ≤ fibreMass p Y y := by
  classical
  unfold fibreMass
  exact sum_nonneg fun ω _ => ite_nonneg (hp ω) le_rfl

include hp in
theorem atom_le_mass (Y : Ω → α) (ω : Ω) : p ω ≤ fibreMass p Y (Y ω) := by
  classical
  unfold fibreMass
  exact le_trans (by simp : p ω ≤ if Y ω = Y ω then p ω else 0)
    (single_le_sum (f := fun u => if Y u = Y ω then p u else 0)
      (fun u _ => ite_nonneg (hp u) le_rfl) (mem_univ ω))

include hp in
private theorem mass_mono {Y : Ω → α} {Z : Ω → β} {y : α} {z : β}
    (h : ∀ ω, Y ω = y → Z ω = z) : fibreMass p Y y ≤ fibreMass p Z z := by
  unfold fibreMass
  apply sum_le_sum
  intro ω _
  by_cases he : Y ω = y
  · simp [he, h ω he]
  · simp [he, ite_nonneg (hp ω) le_rfl]

private theorem mass_equiv (p : Ω → ℝ) (Y : Ω → α) (Z : Ω → β)
    (h : ∀ u v, Y u = Y v ↔ Z u = Z v) (ω : Ω) :
    fibreMass p Y (Y ω) = fibreMass p Z (Z ω) := by
  unfold fibreMass
  apply sum_congr rfl
  intro u _
  by_cases he : Y u = Y ω
  · rw [ite_eq_left he, ite_eq_left ((h u ω).mp he)]
  · rw [ite_eq_right he, ite_eq_right (mt (h u ω).mpr he)]

theorem mass_split (p : Ω → ℝ) (Y : Ω → α) (B : Ω → γ) (y : α)
    (s : Finset γ) (hs : ∀ ω, B ω ∈ s) :
    ∑ b ∈ s, fibreMass p (fun ω => (Y ω, B ω)) (y, b) = fibreMass p Y y := by
  unfold fibreMass
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  rw [sum_eq_single_of_mem (B ω) (hs ω)]
  · by_cases h : Y ω = y <;> simp [h]
  · intro b _ hb
    simp [Ne.symm hb]

/-- Disintegrate an expectation by its observation and outcome. -/
theorem by_fibres [DecidableEq α] (p : Ω → ℝ) (Y : Ω → α) (B : Ω → γ)
    (s : Finset γ) (hs : ∀ ω, B ω ∈ s) (f : α → γ → ℝ) :
    ∑ ω, p ω * f (Y ω) (B ω) =
    ∑ y ∈ univ.image Y, ∑ b ∈ s,
      fibreMass p (fun u => (Y u, B u)) (y, b) * f y b := by
  unfold fibreMass
  simp_rw [sum_mul]
  conv_rhs =>
    arg 2
    ext y
    rw [sum_comm]
  rw [sum_comm (s := univ.image Y)]
  apply sum_congr rfl
  intro ω _
  rw [sum_eq_single_of_mem (Y ω) (mem_image_of_mem Y (mem_univ ω))]
  · rw [sum_eq_single_of_mem (B ω) (hs ω)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
  · intro y _ hy
    simp [Ne.symm hy]

end Mass

private theorem log_two_pos : 0 < log (2 : ℝ) := log_pos (by norm_num)

/-- The tangent bound for a single outcome, including the case of zero mass. -/
private theorem entropy_tangent {a c q : ℝ} (ha : 0 ≤ a) (hc : a ≤ c)
    (hq : 0 ≤ q) (hs : 0 < a → 0 < q) :
    a * (log c - log a) ≤ a * (-log q) + (c * q - a) := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simpa using mul_nonneg hc hq
  have cp := h.trans_le hc
  have qp := hs h
  have e := log_le_sub_one_of_pos (div_pos (mul_pos cp qp) h)
  rw [log_div (mul_pos cp qp).ne' h.ne', log_mul cp.ne' qp.ne'] at e
  have r := mul_le_mul_of_nonneg_left e h.le
  rw [mul_sub a (c * q / a), mul_div_cancel₀ _ h.ne'] at r
  linarith

/-- Predicting the outcome using any supported subprobability kernel cannot
improve on its conditional Shannon entropy. -/
theorem gibbs_finite (p : Ω → ℝ) (B : Ω → γ) (Y : Ω → α)
    (s : Finset γ) (hs : ∀ ω, B ω ∈ s)
    (hp : ∀ ω, 0 ≤ p ω) (q : α → γ → ℝ)
    (hq : ∀ y b, 0 ≤ q y b) (hn : ∀ y, ∑ b ∈ s, q y b ≤ 1)
    (hsupp : ∀ y b, 0 < fibreMass p (fun u => (Y u, B u)) (y, b) → 0 < q y b) :
    conditionalEntropy p B Y ≤ (∑ ω, p ω * (-log (q (Y ω) (B ω)))) / log 2 := by
  classical
  unfold conditionalEntropy
  apply div_le_div_of_nonneg_right _ log_two_pos.le
  rw [by_fibres p Y B s hs (fun y b => log (fibreMass p Y y) -
    log (fibreMass p (fun u => (Y u, B u)) (y, b))),
    by_fibres p Y B s hs (fun y b => -log (q y b))]
  apply sum_le_sum
  intro y _
  have bound (b : γ) := entropy_tangent
    (mass_nonneg hp (fun u => (Y u, B u)) (y, b))
    (mass_mono hp (Z := Y) (z := y) (fun _ e => congrArg Prod.fst e))
    (hq y b) (hsupp y b)
  refine (sum_le_sum (s := s) fun b _ => bound b).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, mass_split p Y B y s hs]
  apply add_le_of_nonpos_right
  exact sub_nonpos.mpr (mul_le_of_le_one_right (mass_nonneg hp _ _) (hn y))

theorem conditionalEntropy_nonneg (p : Ω → ℝ) (X : Ω → β) (Y : Ω → α)
    (hp : ∀ ω, 0 ≤ p ω) : 0 ≤ conditionalEntropy p X Y := by
  apply div_nonneg _ log_two_pos.le
  apply sum_nonneg
  intro ω _
  rcases (hp ω).eq_or_lt with h | h
  · simp [← h]
  apply mul_nonneg h.le
  apply sub_nonneg.mpr
  exact log_le_log (h.trans_le (atom_le_mass hp _ ω))
    (mass_mono hp fun _ e => congrArg Prod.fst e)

theorem conditionalEntropy_bit_le_one (p : Ω → ℝ) (B : Ω → Bool) (Y : Ω → α)
    (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1) : conditionalEntropy p B Y ≤ 1 := by
  refine (gibbs_finite p B Y univ (fun _ => mem_univ _) hp (fun _ _ => (2 : ℝ)⁻¹)
    (by intros; norm_num) (by intros; norm_num [Fintype.sum_bool])
    (by intros; norm_num)).trans ?_
  simp only [log_inv, neg_neg, ← sum_mul, hsum, one_mul, div_self log_two_pos.ne', le_refl]

/-- Use the coarse posterior as a predictor in each fine fibre. -/
theorem conditionalEntropy_coarsen (p : Ω → ℝ) (B : Ω → γ)
    (Y : Ω → α) (f : α → β) (hp : ∀ ω, 0 ≤ p ω) :
    conditionalEntropy p B Y ≤ conditionalEntropy p B (fun ω => f (Y ω)) := by
  classical
  let s := univ.image B
  have cover : ∀ ω, B ω ∈ s := fun ω => mem_image_of_mem B (mem_univ ω)
  let Z := fun ω => f (Y ω)
  let J := fun ω => (Z ω, B ω)
  let q := fun y b => fibreMass p J (f y, b) / fibreMass p Z (f y)
  have hq : ∀ y b, 0 ≤ q y b :=
    fun _ _ => div_nonneg (mass_nonneg hp _ _) (mass_nonneg hp _ _)
  have hn : ∀ y, ∑ b ∈ s, q y b ≤ 1 := by
    intro y
    unfold q J
    simp only [div_eq_mul_inv, ← sum_mul, mass_split p Z B _ s cover]
    rw [← div_eq_mul_inv]
    by_cases h : fibreMass p Z (f y) = 0
    · simp [h]
    · rw [div_self h]
  have hs : ∀ y b, 0 < fibreMass p (fun u => (Y u, B u)) (y, b) → 0 < q y b := by
    intro y b h
    have pos : 0 < fibreMass p J (f y, b) := h.trans_le (mass_mono hp (by
      intro ω he
      exact congrArg (fun z : α × γ => (f z.1, z.2)) he))
    exact div_pos pos (pos.trans_le (mass_mono hp fun _ e => congrArg Prod.fst e))
  refine (gibbs_finite p B Y s cover hp q hq hn hs).trans (le_of_eq ?_)
  change _ = conditionalEntropy p B Z
  unfold conditionalEntropy
  congr 1
  apply sum_congr rfl
  intro ω _
  rcases (hp ω).eq_or_lt with e | e
  · simp [← e]
  have hj := e.trans_le (atom_le_mass hp J ω)
  have hz := e.trans_le (atom_le_mass hp Z ω)
  change p ω * (-log (fibreMass p J (J ω) / fibreMass p Z (Z ω))) =
    p ω * (log (fibreMass p Z (Z ω)) - log (fibreMass p J (J ω)))
  rw [log_div hj.ne' hz.ne', neg_sub]

theorem conditionalEntropy_bit_coarsen (p : Ω → ℝ) (B : Ω → Bool)
    (Y : Ω → α) (f : α → β) (hp : ∀ ω, 0 ≤ p ω) :
    conditionalEntropy p B Y ≤ conditionalEntropy p B (fun ω => f (Y ω)) :=
  conditionalEntropy_coarsen p B Y f hp

/-- Unconditional Shannon entropy, in bits. -/
def entropy (p : Ω → ℝ) (X : Ω → α) : ℝ :=
  conditionalEntropy p X (fun _ => ())

/-- Expected code lengths dominate entropy even when the code weights sum
    to less than one. We only need positive weights on realized symbols. -/
theorem entropy_le_code [Fintype α] (p : Ω → ℝ) (X : Ω → α) (hp : ∀ ω, 0 ≤ p ω)
    (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (hn : ∑ a, q a ≤ 1)
    (hs : ∀ ω, 0 < q (X ω)) :
    entropy p X ≤ (∑ ω, p ω * (-log (q (X ω)))) / log 2 := by
  apply gibbs_finite p X (fun _ => ()) univ (fun _ => mem_univ _) hp
    (fun _ => q) (fun _ => hq) (fun _ => hn)
  intro y b h
  by_cases yes : ∃ ω, X ω = b
  · obtain ⟨ω,rfl⟩ := yes
    exact hs ω
  push Not at yes
  simp [fibreMass, yes] at h

/-- Entropies depend only on the partitions induced by the variables. -/
theorem conditionalEntropy_equiv {δ : Type} (p : Ω → ℝ)
    (X : Ω → α) (Z : Ω → β) (Y : Ω → γ) (W : Ω → δ)
    (hx : ∀ u v, X u = X v ↔ Z u = Z v)
    (hy : ∀ u v, Y u = Y v ↔ W u = W v) :
    conditionalEntropy p X Y = conditionalEntropy p Z W := by
  have joint := mass_equiv p (fun u => (Y u, X u)) (fun u => (W u, Z u)) (by
    intro u v
    simp only [Prod.mk.injEq, hx, hy])
  unfold conditionalEntropy
  simp only [mass_equiv p Y W hy, joint]

/-- Chain rule with an arbitrary conditioning observation. -/
theorem conditionalEntropy_chain (p : Ω → ℝ) (X : Ω → α) (Z : Ω → β) (Y : Ω → γ) :
    conditionalEntropy p (fun ω => (X ω, Z ω)) Y =
    conditionalEntropy p X Y + conditionalEntropy p Z (fun ω => (Y ω, X ω)) := by
  unfold conditionalEntropy
  rw [← add_div, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro ω _
  rw [mass_equiv p (fun u => (Y u, X u, Z u)) (fun u => ((Y u, X u), Z u))
    (by simp [and_assoc]) ω]
  ring

theorem entropy_chain (p : Ω → ℝ) (X : Ω → α) (Z : Ω → β) :
    entropy p (fun ω => (X ω, Z ω)) = entropy p X + conditionalEntropy p Z X := by
  unfold entropy
  rw [conditionalEntropy_chain]
  congr 1
  exact conditionalEntropy_equiv p _ _ _ _ (by simp) (by simp)

/-- Adding another variable never decreases joint entropy. -/
theorem entropy_le_joint (p : Ω → ℝ) (X : Ω → α) (Z : Ω → β)
    (hp : ∀ ω, 0 ≤ p ω) : entropy p X ≤ entropy p (fun ω => (Z ω, X ω)) := by
  have swap : entropy p (fun ω => (Z ω, X ω)) = entropy p (fun ω => (X ω, Z ω)) :=
    conditionalEntropy_equiv p _ _ _ _ (by simp [and_comm]) (by simp)
  rw [swap, entropy_chain]
  exact le_add_of_nonneg_right (conditionalEntropy_nonneg p Z X hp)

section Tuples

variable {κ : Type}

/-- Tuple indexed by a finite set, without a distinguished padding value. -/
def labelTuple (L : κ → Ω → α) (I : Finset κ) (ω : Ω) : ↥I → α :=
  fun i => L i ω

omit [Fintype Ω] in
theorem labelTuple_eq_iff (L : κ → Ω → α) (I : Finset κ) (u v : Ω) :
    labelTuple L I u = labelTuple L I v ↔ ∀ i ∈ I, L i u = L i v := by
  simp [labelTuple, funext_iff]

/-- Conditional subadditivity for a tuple of labels, with no independence
or determinism assumption on the labels. -/
theorem conditionalEntropy_tuple_le_sum (p : Ω → ℝ) (L : κ → Ω → α) (Y : Ω → β)
    (hp : ∀ ω, 0 ≤ p ω) (I : Finset κ) :
    conditionalEntropy p (labelTuple L I) Y ≤ ∑ i ∈ I, conditionalEntropy p (L i) Y := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have key := mass_equiv p (fun ω => (Y ω, labelTuple L ∅ ω)) Y
      (by simp [labelTuple_eq_iff])
    simp [conditionalEntropy, key]
  | @insert j I hj ih =>
    have split : conditionalEntropy p (labelTuple L (insert j I)) Y =
        conditionalEntropy p (fun ω => (labelTuple L I ω, L j ω)) Y :=
      conditionalEntropy_equiv p _ _ _ _ (by simp [labelTuple_eq_iff, and_comm]) (by simp)
    rw [split, conditionalEntropy_chain, sum_insert hj, add_comm (conditionalEntropy p (L j) Y)]
    exact add_le_add ih (conditionalEntropy_coarsen p (L j)
      (fun ω => (Y ω, labelTuple L I ω)) Prod.fst hp)

end Tuples

section Residual

variable [DecidableEq ι] (p : Ω → ℝ) (X : Ω → ι → Bool) (L : Ω → α)

/-- The label and all frozen coordinates; live bits are masked by a constant. -/
def observation (s : Finset ι) (ω : Ω) : α × (ι → Bool) :=
  (L ω, fun i => if i ∈ s then false else X ω i)

/-- Given the observation, uncertainty in the word is precisely uncertainty
in its live coordinates. -/
def residualEntropy (s : Finset ι) : ℝ :=
  conditionalEntropy p X (observation X L s)

theorem residualEntropy_empty : residualEntropy p X L ∅ = 0 := by
  have key := mass_equiv p (observation X L ∅)
    (fun u => (observation X L ∅ u, X u)) (by
      intro u v
      simp [observation])
  unfold residualEntropy conditionalEntropy
  simp [key]

theorem residualEntropy_nonneg (hp : ∀ ω, 0 ≤ p ω) (s : Finset ι) :
    0 ≤ residualEntropy p X L s := conditionalEntropy_nonneg p X _ hp

private theorem full_fibre (s : Finset ι) (ω : Ω) :
    fibreMass p (fun u => (observation X L s u, X u)) (observation X L s ω, X ω) =
    fibreMass p (fun u => (L u, X u)) (L ω, X ω) := by
  apply mass_equiv
  intro u v
  simp only [Prod.mk.injEq]
  constructor
  · exact fun h => ⟨congrArg Prod.fst h.1, h.2⟩
  · rintro ⟨hl, hx⟩
    simp [observation, hl, hx]

private theorem reveal_fibre (s : Finset ι) (j : ι) (hj : j ∉ s) (ω : Ω) :
    fibreMass p (fun u => (observation X L (insert j s) u, X u j))
      (observation X L (insert j s) ω, X ω j) =
    fibreMass p (observation X L s) (observation X L s ω) := by
  apply mass_equiv
  intro u v
  simp only [observation, Prod.mk.injEq, funext_iff]
  constructor
  · rintro ⟨⟨hl, h⟩, he⟩
    refine ⟨hl, fun i => ?_⟩
    by_cases e : i = j
    · simp [e, he]
    · simpa [e] using h i
  · rintro ⟨hl, h⟩
    refine ⟨⟨hl, fun i => ?_⟩, by simpa [hj] using h j⟩
    by_cases e : i = j
    · simp [e]
    · simpa [e] using h i

/-- Chain rule: revealing the newly live bit restores exactly the old
observation. The increment is the bit's actual conditional entropy. -/
theorem residualEntropy_insert (s : Finset ι) (j : ι) (hj : j ∉ s) :
    residualEntropy p X L (insert j s) - residualEntropy p X L s =
      conditionalEntropy p (fun ω => X ω j) (observation X L (insert j s)) := by
  unfold residualEntropy conditionalEntropy
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro ω _
  rw [full_fibre, full_fibre, reveal_fibre p X L s j hj]
  ring

theorem residualEntropy_le_card (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (s : Finset ι) : residualEntropy p X L s ≤ (s.card : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp [residualEntropy_empty]
  | @insert j s hj ih =>
    have step := (residualEntropy_insert p X L s j hj).le.trans
      (conditionalEntropy_bit_le_one p _ _ hp hsum)
    rw [card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    linarith

theorem residualEntropy_supermodular (hp : ∀ ω, 0 ≤ p ω)
    (s t : Finset ι) (j : ι) (hst : s ⊆ t) (hj : j ∉ t) :
    residualEntropy p X L (insert j s) - residualEntropy p X L s ≤
    residualEntropy p X L (insert j t) - residualEntropy p X L t := by
  rw [residualEntropy_insert p X L s j (fun h => hj (hst h)),
    residualEntropy_insert p X L t j hj]
  let hide := fun z : α × (ι → Bool) =>
    (z.1, fun i => if i ∈ insert j t then false else z.2 i)
  have coarser : observation X L (insert j t) =
      fun ω => hide (observation X L (insert j s) ω) := by
    funext ω
    refine Prod.ext rfl ?_
    funext i
    by_cases hi : i ∈ insert j s
    · have ht := insert_subset_insert j hst hi
      simp only [hide, observation, ite_eq_left ht]
    · simp only [hide, observation, ite_eq_right hi]
  rw [coarser]
  exact conditionalEntropy_bit_coarsen p _ _ hide hp

/-- Frozen bits of a restriction with live set `F`. -/
def frozen (X : Ω → ι → Bool) (F : Finset ι) (ω : Ω) : ι → Bool :=
  fun i => if i ∈ F then false else X ω i

variable [Fintype ι]

/-- Frozen bits convey at most one bit each. -/
theorem entropy_frozen_le (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (F : Finset ι) : entropy p (frozen X F) ≤ (Fintype.card ι : ℝ) - F.card := by
  let B := fun i ω => X ω i
  have eq : entropy p (frozen X F) = entropy p (labelTuple B (univ \ F)) := by
    apply conditionalEntropy_equiv
    · intro u v
      rw [labelTuple_eq_iff]
      simp only [mem_sdiff, mem_univ, true_and, frozen, funext_iff]
      constructor
      · intro h i hi
        simpa [hi, B] using h i
      · intro h i
        by_cases hi : i ∈ F
        · simp [hi]
        · simpa [hi, B] using h i hi
    · simp
  rw [eq]
  refine (conditionalEntropy_tuple_le_sum p B (fun _ => ()) hp (univ \ F)).trans ?_
  calc
    _ ≤ ∑ _i ∈ univ \ F, (1 : ℝ) :=
      sum_le_sum fun i _ => conditionalEntropy_bit_le_one p (B i) _ hp hsum
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset (subset_univ F),
        card_univ, Nat.cast_sub (card_le_univ F)]

/-- Joint live-bit deficit is bounded by the original entropy deficit plus
the conditional information budget of the label. Labels can even be random. -/
theorem residualEntropy_deficit (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (F : Finset ι) :
    (F.card : ℝ) - residualEntropy p X L F ≤
      (Fintype.card ι : ℝ) - entropy p X + conditionalEntropy p L (frozen X F) := by
  have joint := entropy_le_joint p X (fun ω => (frozen X F ω, L ω)) hp
  rw [entropy_chain, entropy_chain] at joint
  have swap : conditionalEntropy p X (fun ω => (frozen X F ω, L ω)) =
      residualEntropy p X L F := by
    apply conditionalEntropy_equiv
    · simp
    · intro u v
      change (frozen X F u, L u) = (frozen X F v, L v) ↔
        (L u, frozen X F u) = (L v, frozen X F v)
      simp [and_comm]
  rw [swap] at joint
  linarith only [joint, entropy_frozen_le p X hp hsum F]

/-- A whole level of disjoint groups pays the original word deficit once
per group, and each individual label budget only once. -/
theorem residualEntropy_level_deficit {κ η : Type} [DecidableEq κ]
    (labels : κ → Ω → α) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (F : Finset ι) (nodes : Finset η) (I : η → Finset κ)
    (hd : (nodes : Set η).PairwiseDisjoint I) :
    ∑ v ∈ nodes, ((F.card : ℝ) - residualEntropy p X (labelTuple labels (I v)) F) ≤
      (nodes.card : ℝ) * ((Fintype.card ι : ℝ) - entropy p X) +
        ∑ i ∈ nodes.biUnion I, conditionalEntropy p (labels i) (frozen X F) := by
  rw [sum_biUnion hd, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  apply sum_le_sum
  intro v _
  exact (residualEntropy_deficit p X _ hp hsum F).trans
    (add_le_add_right (conditionalEntropy_tuple_le_sum p labels (frozen X F) hp (I v)) _)

end Residual

#print axioms conditionalEntropy_coarsen
#print axioms conditionalEntropy_tuple_le_sum
#print axioms residualEntropy_deficit
#print axioms residualEntropy_level_deficit
#print axioms conditionalEntropy_bit_coarsen
#print axioms residualEntropy_nonneg
#print axioms residualEntropy_empty
#print axioms residualEntropy_insert
#print axioms residualEntropy_le_card
#print axioms residualEntropy_supermodular
end
end RestrictionEnvelope
