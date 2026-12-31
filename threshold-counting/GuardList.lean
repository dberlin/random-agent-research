module

public import GuardPanel
public import FamilySetup

@[expose] public section

/-! The single-family supported list in Theorem 7. Round the repaired law by
identity-kernel selection and recover one supported word per drawn label.
Only labels of small true mass can fail recovery; charge their entire mass.
No enumeration of the input cube occurs in the list construction. -/

namespace ThresholdCounting.ProjectionGuard.GuardList
open Finset Filter Topology GuardPanel
open scoped Classical
noncomputable section

variable {D Ω : Type} [DecidableEq D] [DecidableEq Ω]

/-- Prefixes are represented by a coordinate set and a full word, of which
only the coordinates already fixed are read. -/
def fixed (μ : D → Bool → ℚ) (s : Finset D) (x : D → Bool) := pinQ μ s (restrictBits s x)

private theorem fixed_empty (μ : D → Bool → ℚ) (x : D → Bool) : fixed μ ∅ x = μ := by
  funext i b
  simp [fixed, pinQ]

private theorem fixed_law {μ : D → Bool → ℚ} (hw : ∀ i b, 0 ≤ μ i b)
    (total : ∀ i, ∑ b, μ i b = 1) (s : Finset D) (x : D → Bool) :
    (∀ i b, 0 ≤ fixed μ s x i b) ∧ ∀ i, ∑ b, fixed μ s x i b = 1 := by
  constructor
  · intro i b
    by_cases hi : i ∈ s
    · simp [fixed, pinQ, hi]; split <;> simp
    · simpa only [fixed, pinQ, dite_eq_right hi] using hw i b
  · intro i
    by_cases hi : i ∈ s
    · simp [fixed, pinQ, hi]
    · simpa only [fixed, pinQ, dite_eq_right hi] using total i

/-- Maximize the estimate, breaking ties in alphabet order and never taking
an unsupported branch. -/
def pick (w score : Bool → ℚ) : Bool :=
  if w false = 0 then true else if w true = 0 then false else
    firstMinimum (fun b => -score b) letters.head letters.tail

private theorem pick_spec (w score : Bool → ℚ) (hw : ∀ b, 0 ≤ w b) (total : ∑ b, w b = 1) :
    0 < w (pick w score) ∧ ∀ b, 0 < w b → score b ≤ score (pick w score) := by
  rw [Fintype.sum_bool] at total
  unfold pick
  split
  · exact ⟨by linarith, by rintro (_ | _) hb <;> linarith⟩
  split
  · exact ⟨by linarith, by rintro (_ | _) hb <;> linarith⟩
  constructor
  · have pos (b) : 0 < w b := (hw b).lt_of_ne (by cases b <;> exact Ne.symm ‹_›)
    exact pos _
  · exact fun b _ => neg_le_neg_iff.mp
      (firstMinimum_le (fun a => -score a) letters.head letters.tail b (letters.all b))

def recover (μ : D → Bool → ℚ) (v : Finset D → (D → Bool) → Ω → ℚ) (o : Ω) :
    List D → D → Bool
  | [] => fun _ => false
  | i :: is =>
    let x := recover μ v o is
    let score := fun b => v (insert i is.toFinset) (Function.update x i b) o
    Function.update x i (pick (μ i) score)

variable [Fintype D] (μ : D → Bool → ℚ) (out : (D → Bool) → Ω)

def atom (o : Ω) : ℚ := ∑ x, if out x = o then wordMass (A := fun _ : D => Bool) μ x else 0

/-- Splitting an unread coordinate is valid even for zero-mass children. -/
private theorem split_atom (s : Finset D) (x : D → Bool) (i : D) (hi : i ∉ s) (o : Ω) :
    atom (fixed μ s x) out o = ∑ b, μ i b *
      atom (fixed μ (insert i s) (Function.update x i b)) out o := by
  unfold atom
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : out y = o
  · simp only [hy, ↓reduceIte]
    let child := fun b => fixed μ (insert i s) (Function.update x i b)
    have h (b) : μ i b * wordMass (A := fun _ : D => Bool) (child b) y =
        if y i = b then wordMass (A := fun _ : D => Bool) (fixed μ s x) y else 0 := by
      unfold wordMass
      rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _
        (fun j => fixed μ s x j (y j)) (mem_univ i)]
      have rest : (∏ j ∈ univ.erase i, child b j (y j)) =
          ∏ j ∈ univ.erase i, fixed μ s x j (y j) := by
        refine prod_congr rfl fun j hj => ?_
        by_cases hjs : j ∈ s <;> by_cases eq : y j = x j <;>
          simp [child, fixed, pinQ, restrictBits, (mem_erase.mp hj).1, hjs, eq]
      rw [rest]
      by_cases e : y i = b <;> simp [child, fixed, pinQ, restrictBits, hi, e]
    exact (Fintype.sum_congr _ _ h).trans (Fintype.sum_ite_eq _ _) |>.symm
  · simp [hy]

variable {μ out} {δ : ℚ} {v : Finset D → (D → Bool) → Ω → ℚ}

private theorem recover_spec (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1)
    (good : ∀ s x o, |v s x o - atom (fixed μ s x) out o| ≤ δ)
    (o : Ω) (is : List D) (nd : is.Nodup) :
    let x := recover μ v o is
    (∀ i ∈ is, 0 < μ i (x i)) ∧
      atom μ out o ≤ atom (fixed μ is.toFinset x) out o + is.length * (2 * δ) := by
  induction is with
  | nil => simp [fixed_empty]
  | cons i is ih =>
    obtain ⟨hi,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨supp,old⟩ := ih tail
    let x := recover μ v o is
    let s := insert i is.toFinset
    let y := fun b => Function.update x i b
    let score := fun b => v s (y b) o
    let a := pick (μ i) score
    obtain ⟨pos,best⟩ := pick_spec (μ i) score (hw i) (total i)
    change (∀ j ∈ i :: is, 0 < μ j (y a j)) ∧ _
    constructor
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · simpa only [y, Function.update_self] using pos
      · rw [show y a j = x j from Function.update_of_ne (by rintro rfl; contradiction) _ _]
        exact supp j hj
    · let p := fun b => atom (fixed μ s (y b)) out o
      have step : atom (fixed μ is.toFinset x) out o ≤ p a + 2 * δ := by
        rw [split_atom μ out _ x i (by simpa using hi)]
        calc
          _ ≤ ∑ b, μ i b * (p a + 2 * δ) := by
            refine sum_le_sum fun b _ => ?_
            rcases (hw i b).eq_or_lt with zero | hb
            · simp [← zero]
            apply mul_le_mul_of_nonneg_left _ hb.le
            have err (r) : |score r - p r| ≤ δ := good s (y r) o
            change p b ≤ _
            linarith only [(abs_le.mp (err b)).1, (abs_le.mp (err a)).2, best b hb]
          _ = _ := by rw [← sum_mul, total, one_mul]
      rw [List.toFinset_cons, recover]
      change atom μ out o ≤ p a + (i :: is).length * (2 * δ)
      change atom μ out o ≤ atom (fixed μ is.toFinset x) out o + _ at old
      rw [List.length_cons, Nat.cast_succ]
      linarith only [old, step]

/-- The output of the search is supported even when the requested label is
impossible. A failed search costs at most `2δ` per coordinate. -/
theorem recover_word (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1)
    (good : ∀ s x o, |v s x o - atom (fixed μ s x) out o| ≤ δ) (o : Ω) :
    let x := recover μ v o (panelOrder D).items
    0 < wordMass (A := fun _ : D => Bool) μ x ∧
      (out x ≠ o → atom μ out o ≤ Fintype.card D * (2 * δ)) := by
  intro x
  obtain ⟨supp,bound⟩ := recover_spec hw total good o _ (panelOrder D).unique
  refine ⟨prod_pos fun i _ => supp i ((panelOrder D).all i), fun h => ?_⟩
  have zero : atom (fixed μ univ x) out o = 0 := by
    apply sum_eq_zero
    intro y _
    split
    next hy =>
      have ne : y ≠ x := by rintro rfl; contradiction
      obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
      exact prod_eq_zero (mem_univ i) (by simp [fixed, pinQ, restrictBits, hi])
    · rfl
  rw [ProductPanel.Order.complete, ProductPanel.Order.length, zero, zero_add] at bound
  exact bound

section Round
variable [Fintype Ω]

def diagonal (p q : Ω) : ℚ := if p = q then 1 else 0

/-- For the identity kernel the selected label has a strict deficit before
its increment, since the total deficit is one. This sharper rounding bound
needs only linearly many draws in the reciprocal tolerance. -/
private theorem discrepancy {w : Ω → ℝ} (hw : ∀ p, 0 ≤ w p) (total : ∑ p, w p = 1)
    {n : ℕ} {c : Ω → ℕ} (run : Greedy (fun p q => (diagonal p q : ℝ)) w n c) :
    (∑ p, c p) = n ∧ ∀ p, (c p : ℝ) ≤ n * w p + 1 := by
  induction run with
  | start => simp
  | @draw n c _ q best ih =>
    refine ⟨by simp [sum_add_distrib, ih.1], fun p => ?_⟩
    by_cases he : p = q
    · subst p
      have deficit : (∑ p, (c p : ℝ)) < ∑ p, (↑(n + 1 : ℕ) : ℝ) * w p := by
        rw [← Nat.cast_sum, ih.1, ← mul_sum, total, mul_one, Nat.cast_succ]
        exact lt_add_one _
      obtain ⟨r,_,hr⟩ := exists_lt_of_sum_lt deficit
      have h := best r
      simp [score, diagonal, residual, apply_ite Rat.cast] at h
      simp only [Nat.cast_succ, ↓reduceIte] at hr ⊢
      linarith only [hr, h]
    · simp only [he, ↓reduceIte, add_zero, Nat.cast_succ]
      linarith only [ih.2 p, hw p]

private theorem rounded_counts (a : Roster Ω) (w : Ω → ℚ) (hw : ∀ p, 0 ≤ w p)
    (total : ∑ p, w p = 1) (n : ℕ) :
    let r := rationalDraws a diagonal w n
    (∀ p, (r.1 p : ℚ) ≤ n * w p + 1) ∧
      ∀ f : Ω → ℚ, ∑ j, f (r.2 j) = ∑ p, (r.1 p : ℚ) * f p := by
  obtain ⟨run, count⟩ := rationalDraws_spec a diagonal w n
  have h := discrepancy (fun p => Rat.cast_nonneg.mpr (hw p)) (by exact_mod_cast total) run
  refine ⟨fun p => ?_, fun f => ?_⟩
  · exact_mod_cast h.2 p
  · rw [← Rat.cast_inj (α := ℂ)]
    push_cast
    exact count (fun p => (f p : ℂ))

end Round

variable [Fintype Ω]

/-- Enumerate the answer patterns from the comparison order. The same stored
list drives the draw count and the order used for breaking ties. -/
def labelTable (K : Type) [Fintype K] [DecidableEq K] : Counted (Roster (K → Bool)) :=
  let o := panelOrder K
  let rs := FamilySetup.rows o.items
  ⟨Roster.fromList rs.val (List.ne_nil_of_mem (FamilySetup.rows_all o (fun _ => false)))
    (FamilySetup.rows_unique o) (FamilySetup.rows_all o), rs.cost⟩

/-- The occurrences are actual input words, not formal labels. The empty
prefix supplies the label distribution, independently of the desired event. -/
def sample (roster : Roster Ω) (μ : D → Bool → ℚ) (v : Finset D → (D → Bool) → Ω → ℚ) (n : ℕ) :
    Fin n → D → Bool :=
  let draws := rationalDraws roster diagonal (v ∅ (fun _ => false)) n
  fun j => recover μ v (draws.2 j) (panelOrder D).items

private theorem sum_atom (μ : D → Bool → ℚ) (out : (D → Bool) → Ω) (event : Ω → Bool) :
    (∑ o, if event o then atom μ out o else 0) =
      eventMass (A := fun _ : D => Bool) μ (event ∘ out) := by
  rw [← sum_filter]
  unfold atom
  rw [sum_comm]
  simp [eventMass]

private theorem sample_upper (roster : Roster Ω) (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1)
    (hδ : 0 ≤ δ) (good : ∀ s x o, |v s x o - atom (fixed μ s x) out o| ≤ δ)
    (nn : ∀ o, 0 ≤ v ∅ (fun _ => false) o) (one : ∑ o, v ∅ (fun _ => false) o = 1)
    {n : ℕ} (hn : 0 < n) (event : Ω → Bool) :
    eventFrequency (A := fun _ : D => Bool) (sample roster μ v n) (event ∘ out) ≤
      eventMass (A := fun _ : D => Bool) μ (event ∘ out) +
        Fintype.card Ω * ((n : ℚ)⁻¹ + (2 * Fintype.card D + 1) * δ) := by
  let w := v ∅ (fun _ => false)
  let x := fun o => recover μ v o (panelOrder D).items
  let r := rationalDraws roster diagonal w n
  let f := fun o => if event (out (x o)) then (n : ℚ)⁻¹ else 0
  obtain ⟨disc, count⟩ := rounded_counts roster w nn one n
  change ∑ j, f (r.2 j) ≤ _
  rw [count, ← sum_atom]
  let slack := (n : ℚ)⁻¹ + (2 * Fintype.card D + 1) * δ
  have hs : ∑ _ : Ω, slack = Fintype.card Ω * slack := by simp
  rw [← hs, ← sum_add_distrib]
  refine sum_le_sum fun o _ => ?_
  have pos : 0 ≤ atom μ out o := by
    refine sum_nonneg fun _ _ => ?_
    split
    · exact prod_nonneg fun i _ => hw i _
    · exact le_rfl
  have err : w o - atom μ out o ≤ δ := by
    have h := good ∅ (fun _ => false) o
    rw [fixed_empty] at h
    exact (abs_le.mp h).2
  have rd : (r.1 o : ℚ) * (n : ℚ)⁻¹ ≤ w o + (n : ℚ)⁻¹ := by
    have h := mul_le_mul_of_nonneg_right (disc o) (by positivity : 0 ≤ (n : ℚ)⁻¹)
    rw [add_mul, one_mul, mul_comm (n : ℚ), mul_assoc,
      mul_inv_cancel₀ (by positivity : (n : ℚ) ≠ 0), mul_one] at h
    exact h
  by_cases success : event (out (x o)) = true
  · rw [show f o = (n : ℚ)⁻¹ from ite_eq_left success]
    change (r.1 o : ℚ) * (n : ℚ)⁻¹ ≤ _
    split
    · unfold slack
      linarith only [rd, err, show 0 ≤ (Fintype.card D : ℚ) * δ by positivity]
    next he =>
      have fail : out (x o) ≠ o := fun e => he (e ▸ success)
      have small := (recover_word hw total good o).2 fail
      unfold slack
      linarith only [small, rd, err]
  · rw [show f o = 0 from ite_eq_right success, mul_zero]
    unfold slack
    split <;> positivity

/-- A rational conditional estimator for finite-output tests gives a supported
list. The absolute error bound charges one rounding unit per label, the root
error, and two errors per prefix step. -/
theorem sample_spec (roster : Roster Ω) (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1)
    (hδ : 0 ≤ δ) (good : ∀ s x o, |v s x o - atom (fixed μ s x) out o| ≤ δ)
    (nn : ∀ o, 0 ≤ v ∅ (fun _ => false) o) (one : ∑ o, v ∅ (fun _ => false) o = 1)
    {n : ℕ} (hn : 0 < n) :
    let xs := sample roster μ v n
    (∀ j, 0 < wordMass (A := fun _ : D => Bool) μ (xs j)) ∧
    ∀ event : Ω → Bool, |eventFrequency (A := fun _ : D => Bool) xs (event ∘ out) -
      eventMass (A := fun _ : D => Bool) μ (event ∘ out)| ≤
        Fintype.card Ω * ((n : ℚ)⁻¹ + (2 * Fintype.card D + 1) * δ) := by
  intro xs
  refine ⟨fun j => (recover_word hw total good _).1, fun event => ?_⟩
  have upper := sample_upper roster hw total hδ good nn one hn
  let neg := fun o => !event o
  have emp : eventFrequency (A := fun _ : D => Bool) xs (event ∘ out) +
      eventFrequency (A := fun _ : D => Bool) xs (neg ∘ out) = 1 := by
    rw [eventFrequency, eventFrequency, ← sum_add_distrib]
    refine (sum_congr rfl (g := fun _ => (n : ℚ)⁻¹) fun j _ => ?_).trans ?_
    · by_cases he : event (out (xs j)) = true <;> simp [neg, he]
    · simp [mul_inv_cancel₀ (by positivity : (n : ℚ) ≠ 0)]
  have mass : eventMass (A := fun _ : D => Bool) μ (event ∘ out) +
      eventMass (A := fun _ : D => Bool) μ (neg ∘ out) = 1 := by
    rw [eventMass, eventMass, ← sum_add_distrib]
    refine (sum_congr rfl (g := wordMass (A := fun _ : D => Bool) μ) fun x _ => ?_).trans ?_
    · by_cases he : event (out x) = true <;> simp [neg, he]
    · unfold wordMass
      rw [← Fintype.prod_sum]
      exact prod_eq_one fun i _ => total i
  unfold xs at *
  exact abs_le.mpr ⟨by linarith only [emp, mass, upper neg], by linarith only [upper event]⟩

section Budget

def length (Ω : Type) [Fintype Ω] (ε : ℚ) := ⌈2 * (Fintype.card Ω : ℚ) / ε⌉₊

def accuracy (D Ω : Type) [Fintype D] [Fintype Ω] (ε : ℚ) :=
  ε / (2 * Fintype.card Ω * (2 * Fintype.card D + 1))

variable {ε : ℚ}

theorem length_pos (Ω : Type) [Fintype Ω] [Nonempty Ω] (he : 0 < ε) :
    0 < length Ω ε := Nat.ceil_pos.mpr (by positivity)

theorem accuracy_pos (D Ω : Type) [Fintype D] [Fintype Ω] [Nonempty Ω] (he : 0 < ε) :
    0 < accuracy D Ω ε := by unfold accuracy; positivity

theorem accuracy_le (D Ω : Type) [Fintype D] [Fintype Ω] [Nonempty Ω]
    (he : 0 < ε) : accuracy D Ω ε ≤ ε := by
  have hΩ : (1 : ℚ) ≤ Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  refine div_le_self he.le (one_le_mul_of_one_le_of_one_le ?_ ?_)
  · linarith
  · exact le_add_of_nonneg_left (by positivity)

theorem error_budget (D Ω : Type) [Fintype D] [Fintype Ω] [Nonempty Ω] (he : 0 < ε) :
    Fintype.card Ω * ((length Ω ε : ℚ)⁻¹ + (2 * Fintype.card D + 1) * accuracy D Ω ε) ≤ ε := by
  have hn : (0 : ℚ) < length Ω ε := Nat.cast_pos.mpr (length_pos Ω he)
  have hΩ : (0 : ℚ) < Fintype.card Ω := by positivity
  have round : (Fintype.card Ω : ℚ) * (length Ω ε : ℚ)⁻¹ ≤ ε / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hn]
    have h := (div_le_iff₀ he).mp (Nat.le_ceil (2 * (Fintype.card Ω : ℚ) / ε))
    unfold length
    linarith only [h]
  have search : Fintype.card Ω * ((2 * Fintype.card D + 1) * accuracy D Ω ε) = ε / 2 := by
    unfold accuracy
    field_simp
  rw [mul_add, search]
  linarith only [round]

end Budget

section Guards
variable {ι K : Type} [DecidableEq ι] [Fintype ι] [Fintype K] [DecidableEq K]
    (L E : ι → D → ℚ) (θ : ι → ℚ) (β : K → ι → ℚ) (τ : K → ℚ)
    {d : ℕ} (sparse : ∀ i, (rowSupport (realRows E) i).card ≤ d)

abbrev Projections (L E : ι → D → ℚ) (θ : ι → ℚ) (t : ℝ) :=
  SparseProjections (realRows L) (realRows E) (realVec θ)
    (fun i => (Fintype.equivFin ι i).val) (fun _ => true) t 0

def projections (t : ℝ) : Projections L E θ t :=
  fun I _ => Classical.choice (projection_exists I.property _ _)

/-- Only selected multipliers are unique. Neither the oriented guards nor
the local tables depend on how unused multipliers were filled in. -/
private theorem estimate_eq {t : ℝ} (p q : Projections L E θ t) (μ : D → Bool → ℚ)
    {δ : ℚ} (hδ : 0 < δ) :
    estimate (L + E) β τ sparse p μ hδ = estimate (L + E) β τ sparse q μ hδ := by
  have co (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val) :=
    (p I a).coeff_unique (q I a) I.property
  have point (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val) :
      (p I a).point = (q I a).point := by
    rw [← sub_zero (p I a).point, ← sub_zero (q I a).point, (p I a).normal, (q I a).normal]
    exact sum_congr rfl fun i hi => by rw [co I a i hi]
  have orient (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val)
      (i : I.val) : (p I a).orientation i = (q I a).orientation i := by
    simp only [Projection.orientation, co I a i i.property]
  have bits_eq (z : Term (realRows L)) (a : SparseKey (realRows E) z.1.val) :
      patchBits p z a = patchBits q z a := by
    funext x i
    simp only [patchBits, patchTable, answerTable, point]
  have tab (z : Term (realRows L)) (a : SparseKey (realRows E) z.1.val) :
      tables (L + E) β τ sparse p z a = tables (L + E) β τ sparse q z a := by
    funext k
    cases k with
    | inl => rfl
    | inr l =>
      simp only [tables]
      congr 1
      exact bits_eq z a
  have ok (z : Term (realRows L)) (a : SparseKey (realRows E) z.1.val) :
      patchOK (Ω := K → Bool) p z a = patchOK q z a := by
    funext v
    simp only [patchOK, orient]
  simp only [estimate, jointLaw, tab, Projection.weight, ok, orient]

variable (μ : D → Bool → ℚ)

/-- Original weak comparisons at both layers, before any pinning. -/
def answer (x : D → Bool) := test β τ (test (L + E) θ x)

def prefixLaw (t : ℝ) {ξ : ℚ} (hξ : 0 < ξ) (s : Finset D) (x : D → Bool) :=
  estimate (L + E) β τ sparse (projections L E θ t) (fixed μ s x)
    (perCall_pos (realRows L) hξ)

/-- One perturbation and one family of projections suffice for every
prefix and every precision, not just the prefixes visited by a run. -/
theorem prefixLaw_spec (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (s : Finset D) (x : D → Bool) (ξ : ℚ) (hξ : 0 < ξ), ξ ≤ 1 →
      let w := prefixLaw L E θ β τ sparse μ t hξ s x
      (∀ o, 0 ≤ w o) ∧ (∑ o, w o = 1) ∧
        SignedLaw.Close w (atom (fixed μ s x) (answer L E θ β τ)) (3 * ξ / 4) := by
  apply eventually_all.mpr
  intro s
  apply eventually_all.mpr
  intro x
  obtain ⟨pos,mass⟩ := fixed_law hw total s x
  filter_upwards [rational_estimate β τ L E θ sparse _ pos mass] with t ht
  obtain ⟨q,hq⟩ := ht
  intro ξ hξ h1
  unfold prefixLaw
  rw [estimate_eq L E θ β τ sparse (projections L E θ t) q]
  exact hq ξ hξ h1

def construct (t : ℝ) {ε : ℚ} (he : 0 < ε) :=
  sample (labelTable K).val μ (prefixLaw L E θ β τ sparse μ t (accuracy_pos D (K → Bool) he))
    (length (K → Bool) ε)

/-- Explicit single-family construction. As in the guard estimator, the real
parameter represents a sufficiently small positive perturbation. -/
theorem construct_spec (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (ε : ℚ) (he : 0 < ε), ε ≤ 1 →
      let xs := construct L E θ β τ sparse μ t he
      (∀ j, 0 < wordMass (A := fun _ : D => Bool) μ (xs j)) ∧
      ∀ event : (K → Bool) → Bool,
        let f := event ∘ answer L E θ β τ
        eventFrequency (A := fun _ : D => Bool) xs f ∈ Set.Icc (0 : ℚ) 1 ∧
        |eventFrequency (A := fun _ : D => Bool) xs f -
          eventMass (A := fun _ : D => Bool) μ f| ≤ ε := by
  filter_upwards [prefixLaw_spec L E θ β τ sparse μ hw total] with t ht
  intro ε he h1 xs
  have hξ := accuracy_pos D (K → Bool) he
  have h (s x) := ht s x _ hξ ((accuracy_le _ _ he).trans h1)
  have good (s x o) : |prefixLaw L E θ β τ sparse μ t hξ s x o -
      atom (fixed μ s x) (answer L E θ β τ) o| ≤ accuracy D (K → Bool) ε := by
    have h' := (h s x).2.2 {o}
    rw [sum_singleton, sum_singleton] at h'
    exact h'.trans (by linarith only [hξ])
  have hn := length_pos (K → Bool) he
  obtain ⟨supp,err⟩ := sample_spec (labelTable K).val hw total hξ.le good (h ∅ (fun _ => false)).1
    (h ∅ (fun _ => false)).2.1 hn
  exact ⟨supp, fun event => ⟨eventFrequency_mem hn xs _,
    (err event).trans (error_budget D (K → Bool) he)⟩⟩

include sparse in
/-- Theorem 7, single family. No conditional-law or projection hypotheses
remain. The length is `⌈2 · 2^k / ε⌉`; this is not a bit-operation bound. -/
theorem rational_list (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1)
    {ε : ℚ} (he : 0 < ε) (h1 : ε ≤ 1) :
    0 < length (K → Bool) ε ∧
    ∃ xs : Fin (length (K → Bool) ε) → D → Bool,
      (∀ j, 0 < wordMass (A := fun _ : D => Bool) μ (xs j)) ∧
      ∀ event : (K → Bool) → Bool,
        let f := fun x => event (test β τ (test (L + E) θ x))
        eventFrequency (A := fun _ : D => Bool) xs f ∈ Set.Icc (0 : ℚ) 1 ∧
        |eventFrequency (A := fun _ : D => Bool) xs f -
          eventMass (A := fun _ : D => Bool) μ f| ≤ ε := by
  obtain ⟨t,ht⟩ := (construct_spec L E θ β τ sparse μ hw total).exists
  exact ⟨length_pos _ he, construct L E θ β τ sparse μ t he, ht ε he h1⟩

end Guards
end
end ThresholdCounting.ProjectionGuard.GuardList
