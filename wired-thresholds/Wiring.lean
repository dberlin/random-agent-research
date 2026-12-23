import RowLaw

/-!
# Charged representations and the collision obstruction

Port constants are absorbed into the truth tables; unused ports have zero
mask. All integer data can be reduced modulo six first. Allowing arbitrary
real functions of each test residue includes a weighted membership test.
-/

namespace WiredThresholds
open Finset
open scoped BigOperators
noncomputable section

/-- Discarding a maximum never increases the average load. -/
theorem low_load {X : Type} (w : X → ℕ) (s : Finset X) (k : ℕ) (hk : k ≤ s.card) :
    ∃ t ⊆ s, t.card = k ∧ (∑ x ∈ t, w x) * s.card ≤ (∑ x ∈ s, w x) * k := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h0 : k = 0
    · exact ⟨∅, empty_subset _, by simp [h0]⟩
    by_cases he : k = s.card
    · exact ⟨s, Subset.rfl, he.symm, by rw [he]⟩
    obtain ⟨a, ha, hmax⟩ := exists_max_image s w (card_pos.mp (by omega))
    have hcard : (s.erase a).card + 1 = s.card := by rw [card_erase_of_mem ha]; omega
    obtain ⟨t, ht, ht', hu⟩ := ih (s.erase a) (erase_ssubset ha) (by omega)
    have htop := sum_le_card_nsmul s w (w a) hmax
    rw [smul_eq_mul] at htop
    have hs : (∑ x ∈ s.erase a, w x) * s.card ≤ (∑ x ∈ s, w x) * (s.erase a).card := by
      rw [← sum_erase_add _ _ ha] at htop ⊢
      rw [← hcard] at htop ⊢
      nlinarith
    refine ⟨t, ht.trans (erase_subset _ _), ht', ?_⟩
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (s.erase a).card by omega)
    calc
      _ = (∑ x ∈ t, w x) * (s.erase a).card * s.card := by ring
      _ ≤ (∑ x ∈ s.erase a, w x) * k * s.card := Nat.mul_le_mul_right _ hu
      _ = (∑ x ∈ s.erase a, w x) * s.card * k := by ring
      _ ≤ (∑ x ∈ s, w x) * (s.erase a).card * k := Nat.mul_le_mul_right _ hs
      _ = _ := by ring

structure Wiring (X : Type) (d : ℕ) where
  tables : ℕ
  port : Fin tables → Fin d → X → ZMod 2
  value : Fin tables → (Fin d → ZMod 2) → ZMod 6
  tests : ℕ
  fan : Fin tests → ℕ
  source : ∀ i, Fin (fan i) → Fin tables
  coeff : ∀ i, Fin (fan i) → ZMod 6
  score : Fin tests → ZMod 6 → ℝ
  bias : ℝ

namespace Wiring
variable {X : Type} [Fintype X] {d : ℕ} (W : Wiring X d)

/-- A coordinate is charged once at each port reading it. -/
def load (x : X) := ∑ t, ∑ p, if W.port t p x = 0 then 0 else 1

def cost : ℕ := (∑ x, W.load x) + (∑ i, W.fan i) + W.tests

def args (x : X → ZMod 2) (t : Fin W.tables) (p : Fin d) := ∑ v, W.port t p v * x v

def test (i : Fin W.tests) (a : Fin W.tables → Fin d → ZMod 2) : ZMod 6 :=
  ∑ e, W.coeff i e * W.value (W.source i e) (a (W.source i e))

def Computes : Prop := ∀ x, 0 < W.bias + (∑ i, W.score i (W.test i (W.args x))) ↔ weight x = 0

variable [DecidableEq X] (s : Finset X)

abbrev Col (s : Finset X) := {v : X // v ∉ s}

def join (x : s → ZMod 2) (y : Col s → ZMod 2) (v : X) :=
  if h : v ∈ s then x ⟨v,h⟩ else y ⟨v,h⟩

theorem weight_join (x : s → ZMod 2) (y : Col s → ZMod 2) :
    weight (join s x y) = weight x + weight y := by
  unfold weight
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ s)]
  congr 1
  · apply sum_congr (by ext; simp)
    intro i _
    rw [join, dite_eq_left i.property]
  · apply sum_congr (by ext; simp)
    intro i _
    rw [join, dite_eq_right i.property]

def rows (x : s → ZMod 2) (t : Fin W.tables) (p : Fin d) := ∑ v : s, W.port t p v * x v

def cols (y : Col s → ZMod 2) (t : Fin W.tables) (p : Fin d) := ∑ v : Col s, W.port t p v * y v

lemma args_join (x : s → ZMod 2) (y : Col s → ZMod 2) :
    W.args (join s x y) = W.rows s x + W.cols s y := by
  funext t p
  unfold args
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ s)]
  rw [Pi.add_apply, Pi.add_apply]
  unfold rows cols
  congr 1
  · apply sum_congr (by ext; simp)
    intro i _
    rw [join, dite_eq_left i.property]
  · apply sum_congr (by ext; simp)
    intro i _
    rw [join, dite_eq_right i.property]

def rowCharge (t : Fin W.tables) : ℕ :=
  ∑ x ∈ s, ∑ p, if W.port t p x = 0 then 0 else 1

abbrev Touched := {t // 0 < W.rowCharge s t}

/-- Record every port of each touched table, including column-only ports. -/
def sketch : (Col s → ZMod 2) →+ (W.Touched s × Fin d → ZMod 2) :=
  AddMonoidHom.mk' (fun y z => W.cols s y z.1 z.2) (by
    intro y z
    funext a
    simp [cols, mul_add, sum_add_distrib])

omit [Fintype X] [DecidableEq X] in
lemma sketch_charge : Fintype.card (W.Touched s × Fin d) ≤ d * ∑ x ∈ s, W.load x := by
  have h : Fintype.card (W.Touched s) ≤ ∑ t, W.rowCharge s t := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun t => 0 < W.rowCharge s t)]
    refine le_trans ?_ (Nat.le_add_right _ _)
    simpa using (sum_le_sum (s := (univ : Finset (W.Touched s)))
      (f := fun _ => 1) (g := fun t : W.Touched s => W.rowCharge s t) (fun t _ => t.property))
  unfold rowCharge at h
  rw [sum_comm] at h
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  exact Nat.mul_le_mul_left d h

omit [Fintype X] [DecidableEq X] in
lemma untouched {t : Fin W.tables} (ht : ¬0 < W.rowCharge s t) (x : s → ZMod 2) :
    W.rows s x t = 0 := by
  have h := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
    (Nat.eq_zero_of_not_pos ht : (∑ v ∈ s, ∑ p, if W.port t p v = 0 then 0 else 1) = 0)
  funext p
  refine sum_eq_zero fun v _ => ?_
  have hv := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
    (h v v.property) p (mem_univ _)
  split at hv
  · simp_all only [zero_mul]
  · contradiction

variable (b : ℕ)
abbrev Heavy := {i // b < d * W.fan i}
abbrev Light := {i // ¬b < d * W.fan i}

omit [DecidableEq X] in
theorem heavy_charge : Fintype.card (W.Heavy b) * b ≤ d * W.cost := by
  calc
    _ = ∑ _ : W.Heavy b, b := by simp
    _ ≤ ∑ i : W.Heavy b, d * W.fan i := sum_le_sum fun i _ => i.property.le
    _ ≤ ∑ i, d * W.fan i := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun i => b < d * W.fan i)]
      exact Nat.le_add_right _ _
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (by unfold cost; omega)

/-- Only untouched terms enter the recorded sum. -/
def residue (y : Col s → ZMod 2) (i : W.Heavy b) : ZMod 6 :=
  ∑ e, if 0 < W.rowCharge s (W.source i e) then 0 else
    W.coeff i e * W.value (W.source i e) (W.cols s y (W.source i e))

private def touchedPart (x : s → ZMod 2) (A : W.Touched s × Fin d → ZMod 2)
    (i : W.Heavy b) : ZMod 6 :=
  ∑ e, if h : 0 < W.rowCharge s (W.source i e) then
    W.coeff i e * W.value (W.source i e)
      (W.rows s x (W.source i e) + fun p => A (⟨W.source i e,h⟩, p)) else 0

lemma heavy_decomposition (x : s → ZMod 2) (y : Col s → ZMod 2) (i : W.Heavy b) :
    W.test i (W.rows s x + W.cols s y) =
      W.touchedPart s b x (W.sketch s y) i + W.residue s b y i := by
  unfold test touchedPart residue
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : 0 < W.rowCharge s (W.source i e)
  · rw [dite_eq_left h, ite_eq_left h, add_zero]; rfl
  · rw [dite_eq_right h, ite_eq_right h, zero_add, Pi.add_apply, W.untouched s h, zero_add]

abbrev Arguments (i : W.Light b) := Fin (W.fan i) × Fin d → ZMod 2

def lightSketch (i : W.Light b) : (s → ZMod 2) →+ W.Arguments b i :=
  AddMonoidHom.mk' (fun x z => W.rows s x (W.source i z.1) z.2) (by
    intro x z
    funext a
    simp [rows, mul_add, sum_add_distrib])

def lightScore (i : W.Light b) (y : Col s → ZMod 2) (v : W.Arguments b i) : ℝ :=
  W.score i (∑ e, W.coeff i e * W.value (W.source i e)
    ((fun p => v (e,p)) + W.cols s y (W.source i e)))

def heavyScore (x : s → ZMod 2) (y : Col s → ZMod 2) : ℝ :=
  W.bias + ∑ i : W.Heavy b, W.score i
    (W.touchedPart s b x (W.sketch s y) i + W.residue s b y i)

lemma split_score (hw : W.Computes) (x : s → ZMod 2) (y : Col s → ZMod 2) :
    0 < W.heavyScore s b x y +
      (∑ i, W.lightScore s b i y (W.lightSketch s b i x)) ↔ weight x + weight y = 0 := by
  rw [← weight_join, ← hw, args_join, ← Fintype.sum_subtype_add_sum_subtype
    (fun i => b < d * W.fan i), ← add_assoc]
  unfold heavyScore
  have eq (i : W.Heavy b) := W.heavy_decomposition s b x y i
  simp_rw [← eq]
  rfl

omit [Fintype X] [DecidableEq X] in
lemma light_modes : (∑ i, Fintype.card (W.Arguments b i)) ≤ W.tests * 2 ^ b := by
  have hl : Fintype.card (W.Light b) ≤ W.tests := by
    simp
  calc
    _ ≤ ∑ _ : W.Light b, 2 ^ b := by
      refine sum_le_sum fun i _ => ?_
      unfold Arguments
      rw [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, mul_comm]
      exact Nat.pow_le_pow_right (by decide) (le_of_not_gt i.property)
    _ = Fintype.card (W.Light b) * 2 ^ b := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hl

/-- Lemma 2. No sampler, score decomposition or collision hypothesis is
required. The finite inequality is the union bound for the actual tests. -/
theorem determines (hw : W.Computes) {J : ℕ} (hJ : 0 < J) (hk : J * 12 ≤ s.card)
    (h : W.tests * 2 ^ b * 80 ^ J < 81 ^ J) (y z : Col s → ZMod 2)
    (ha : W.sketch s y = W.sketch s z) (hr : W.residue s b y = W.residue s b z) :
    weight y = weight z := by
  obtain ⟨sample, hweight, hmean⟩ := balanced_light (W.lightSketch s b) (W.lightScore s b)
    hJ (by simpa using hk) (lt_of_le_of_lt (Nat.mul_le_mul_right _ (W.light_modes b)) h)
  apply collision_obstruction weight weight (W.heavyScore s b)
    (fun x u => ∑ i, W.lightScore s b i u (W.lightSketch s b i x))
    (W.split_score s b hw) y z (sample (-weight y)) (sample (-weight z))
    (hweight _) (hweight _) _ (hmean _ _ _) (hmean _ _ _)
  intro x
  unfold heavyScore
  rw [ha, hr]

omit [DecidableEq X] in
/-- A least-load cut of any prescribed size satisfies the port charge,
even if a touched table is shared by all of the tests. -/
theorem charged_cut (k : ℕ) (hk : k ≤ Fintype.card X) :
    ∃ s : Finset X, s.card = k ∧
      Fintype.card (W.Touched s × Fin d) * Fintype.card X ≤ d * W.cost * k := by
  obtain ⟨s, _, hs, h⟩ := low_load W.load univ k (by simpa using hk)
  rw [card_univ] at h
  refine ⟨s, hs, ?_⟩
  calc
    _ ≤ (d * ∑ x ∈ s, W.load x) * Fintype.card X :=
      Nat.mul_le_mul_right _ (W.sketch_charge s)
    _ = d * ((∑ x ∈ s, W.load x) * Fintype.card X) := mul_assoc _ _ _
    _ ≤ d * ((∑ x, W.load x) * k) := Nat.mul_le_mul_left _ h
    _ ≤ _ := by rw [← mul_assoc]; gcongr; unfold cost; omega

end Wiring
end
end WiredThresholds
