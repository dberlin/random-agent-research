module

public import GaussianExecute
public import FamiliesTables

@[expose] public section

/-! Gaussian families (Theorem 5). One grid, one pinned-product solver and one
list, even for families with different numbers of comparisons and summands. -/

namespace ThresholdCounting.Normal.Family
open Finset MeasureTheory ProductPanel

variable {I F : Type} {K : F → Type} {J : ∀ i, K i → Type} {ε : ℚ} {n : ℕ}

/-- Output the rational coordinates, not indices into the grid. -/
def rationalLift (g : Grid n) (x : I → Fin n) : I → ℚ := fun r => g.point (x r)

def eval (m : Monomial I) (x : I → ℚ) : ℚ :=
  m.coeff * (m.powers.map fun p => x p.1 ^ p.2).prod

lemma eval_lift (g : Grid n) (m : Monomial I) (x : I → Fin n) :
    (eval m (rationalLift g x) : ℝ) = m.realValue (g.lift x) := by
  rw [eval, Monomial.realValue, Rat.cast_mul, Rat.cast_list_prod, List.map_map]
  simp only [Function.comp_def, Rat.cast_pow, Grid.lift, rationalLift]

variable [Fintype F] [∀ i, Fintype (K i)]

def count (K : F → Type) [∀ i, Fintype (K i)] : ℕ :=
  max 1 (univ.sup fun i => Fintype.card (K i))

lemma count_le (i : F) : Fintype.card (K i) ≤ count K :=
  (le_sup (f := fun i => Fintype.card (K i)) (mem_univ i)).trans (le_max_right ..)

/-- The list length uses the actual pattern counts, not the padded count. -/
def size (K : F → Type) [∀ i, Fintype (K i)] (ε : ℚ) :=
  Families.listLength (Families.patterns K) (Fintype.card F) (ε / 2)

theorem size_eq : size K ε =
    ⌈32 * ((Families.patterns K : ℚ) + Nat.clog 2 (Fintype.card F)) / ε ^ 2⌉₊ := by
  unfold size Families.listLength
  congr 1
  rw [div_pow, div_div_eq_mul_div]
  ring

theorem size_bounds [Nonempty F] (he : 0 < ε) (hr : ε ≤ 1) :
    0 < size K ε ∧ (size K ε : ℚ) ≤
      65 * ((Families.patterns K : ℚ) + Nat.log 2 (Fintype.card F)) / ε ^ 2 := by
  obtain ⟨i⟩ := ‹Nonempty F›
  have hp : 0 < Families.patterns K :=
    lt_of_lt_of_le (by positivity : 0 < 2 ^ Fintype.card (K i))
      (le_sup (f := fun i => 2 ^ Fintype.card (K i)) (mem_univ i))
  refine ⟨Families.listLength_pos (by positivity : 0 < ε / 2) hp, ?_⟩
  rw [size_eq]
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  have hc : Nat.clog 2 (Fintype.card F) ≤ Nat.log 2 (Fintype.card F) + 1 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_pow_succ_log_self (by decide) _).le
  have hc' : (Nat.clog 2 (Fintype.card F) : ℚ) ≤ Nat.log 2 (Fintype.card F) + 1 := by
    exact_mod_cast hc
  have hp' : (1 : ℚ) ≤ Families.patterns K := by exact_mod_cast hp
  have hs : ε ^ 2 ≤ 1 := by nlinarith
  field_simp
  linarith [Nat.cast_nonneg (α := ℚ) (Nat.log 2 (Fintype.card F))]

variable [∀ i k, Fintype (J i k)] (f : ∀ i k, J i k → Monomial I)

/-- Maximum syntactic degree, raised to one even for empty inputs. -/
def degree : ℕ :=
  max 1 (univ.sup fun i => univ.sup fun k => univ.sup fun j => (f i k j).degree)

lemma degree_le (i : F) (k : K i) (j : J i k) : (f i k j).degree ≤ degree f := by
  unfold degree
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_sup (f := fun i => univ.sup fun k =>
    univ.sup fun j => (f i k j).degree) (mem_univ i))
  apply le_trans _ (le_sup (f := fun k => univ.sup fun j => (f i k j).degree) (mem_univ k))
  exact le_sup (f := fun j => (f i k j).degree) (mem_univ j)

variable [Fintype I]

def precision (ε : ℚ) := Grid.tolerance (Fintype.card I) (count K) (degree f) ε

def commonGrid (he : 0 < ε) : Grid (cells (radius (precision f ε))) :=
  grid (radius_pos (tolerance_pos (Fintype.card I) (count K) (degree f) he))

private lemma replacement_budget {v k b d : ℕ} (hk : k ≤ b) (he : 0 < ε) :
    (v : ℝ) * (2 * (k : ℝ) * d * (Grid.tolerance v b d ε : ℝ)) ≤ (ε : ℝ) / 32 := by
  let D := max 1 (v * b * d)
  have hp : (0 : ℝ) < D := by unfold D; positivity
  have hD : v * k * d ≤ D :=
    (Nat.mul_le_mul_right d (Nat.mul_le_mul_left v hk)).trans (le_max_right ..)
  have h : (v : ℝ) * k * d ≤ D := by exact_mod_cast hD
  have ht : (0 : ℝ) ≤ (Grid.tolerance v b d ε : ℝ) :=
    Rat.cast_nonneg.mpr (tolerance_pos _ _ _ he).le
  refine le_trans (b := 2 * (D : ℝ) * (Grid.tolerance v b d ε : ℝ)) ?_ ?_
  · linarith [mul_le_mul_of_nonneg_right h ht]
  · change 2 * _ * ((ε / (64 * (D : ℚ)) : ℚ) : ℝ) ≤ _
    rw [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]
    norm_num
    field_simp
    linarith

variable [DecidableEq I]

/-- The family tables retain the original powers on the shared grid. -/
def tablesOn (g : Grid n) := fun i => g.localTables (f i) (degree_le f i)

variable (a : ∀ i, K i → ℚ)

omit [Fintype I] in
lemma answers_lift (g : Grid n) (i : F) (x : I → Fin n) :
    comparisons (A := fun _ : I => ℚ) eval (f i) (a i) (rationalLift g x) =
    Families.answers (tablesOn f g) a i x := by
  funext k
  unfold Families.answers comparisons
  apply decide_eq_decide.mpr
  have e (j : J i k) : eval (f i k j) (rationalLift g x) = (tablesOn f g i k j).value x := by
    apply Rat.cast_injective (α := ℝ)
    exact (eval_lift g _ x).trans (g.monomial_value _ (degree_le f i k j) x).symm
  simp only [e]

/-- Replacement is per event of a single family. Neither the size nor the
number of the other families multiplies the error. -/
theorem replacement (he : 0 < ε) (i : F) (event : (K i → Bool) → Bool) :
    let g := commonGrid f he
    |(∫ x, Independent.query (f i) (a i) event x ∂Measure.pi (fun _ => standard)) -
      (eventMass g.weights (event ∘ Families.answers (tablesOn f g) a i) : ℝ)| ≤
      (ε : ℝ) / 32 := by
  let g := commonGrid f he
  have ht : 0 < precision f ε := tolerance_pos _ _ _ he
  have h := Independent.polynomial_product (μ := standard) (ν := g.law)
    (Rat.cast_nonneg.mpr ht.le)
    (fun r => (ray (radius_pos ht) r _ Set.Ioi_subset_Ici_self Set.Subset.rfl).trans (radius_le ht))
    (fun r => (ray (radius_pos ht) r _ Set.Subset.rfl Set.Ioi_subset_Ici_self).trans (radius_le ht))
    (f i) (a i) (degree_le f i) event
  rw [g.expectation_event _ (event ∘ Families.answers (tablesOn f g) a i)
    (g.query_value (f i) (degree_le f i) (a i) event)] at h
  exact h.trans (replacement_budget (count_le (K := K) i) he)

variable [∀ i, DecidableEq (K i)] (io : Order I) (ko : ∀ i, Order (K i))
  (js : ∀ i k, Order (J i k))

/-- Theorem 5 on the common product with its pinned-prefix table estimator. -/
def indices (he : 0 < ε) (g : Grid n) : Fin (size K ε) → I → Fin n :=
  Families.tableList g.weights (fun _ => Roster.indices g.size_pos) io ko js
    (tablesOn f g) a (ε := ε / 2) (by positivity)

variable (he : 0 < ε)

/-- The same list of rational points is used for every family and event. -/
def points : Fin (size K ε) → I → ℚ :=
  let g := commonGrid f he
  rationalLift g ∘ indices f a io ko js he g

theorem on_grid (hr : ε ≤ 1) (g : Grid n) :
    let xs := indices f a io ko js he g
    (∀ j, 0 < wordMass g.weights (xs j)) ∧
    ∀ (i : F) (event : (K i → Bool) → Bool),
      |eventFrequency (rationalLift g ∘ xs)
          (event ∘ comparisons (A := fun _ : I => ℚ) eval (f i) (a i)) -
        eventMass g.weights (event ∘ Families.answers (tablesOn f g) a i)| ≤ ε / 2 := by
  have s := Families.family_list g.weights (fun _ => Roster.indices g.size_pos) io ko js
    (tablesOn f g) a (ε := ε / 2) (by positivity) (fun _ => g.nonneg) (fun _ => g.mass)
    (by linarith)
  refine ⟨s.1, fun i event => ?_⟩
  simp only [eventFrequency, Function.comp_apply, answers_lift f a g]
  exact s.2 i event

/-- Gaussian version of Theorem 5. The output is independent of `i` and
`event`; the comparisons on its rational coordinates are evaluated exactly. -/
theorem simultaneous [Nonempty F] (hr : ε ≤ 1) :
    0 < size K ε ∧ (size K ε : ℚ) ≤
      65 * ((Families.patterns K : ℚ) + Nat.log 2 (Fintype.card F)) / ε ^ 2 ∧
    ∀ (i : F) (event : (K i → Bool) → Bool),
      |(∫ x, Independent.query (f i) (a i) event x ∂Measure.pi (fun _ => standard)) -
        (eventFrequency (points f a io ko js he)
          (event ∘ comparisons (A := fun _ : I => ℚ) eval (f i) (a i)) : ℝ)| ≤ (ε : ℝ) := by
  obtain ⟨pos, bound⟩ := size_bounds (K := K) he hr
  refine ⟨pos, bound, fun i event => ?_⟩
  let g := commonGrid f he
  have h := (on_grid f a io ko js he hr g).2 i event
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  rw [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, abs_sub_comm] at h'
  refine (abs_sub_le _ (eventMass g.weights (event ∘ Families.answers (tablesOn f g) a i) : ℝ) _).trans
    ((add_le_add (replacement f a he i event) h').trans ?_)
  linarith [show (0 : ℝ) < ε by exact_mod_cast he]

#print axioms size_eq
#print axioms replacement
#print axioms answers_lift
#print axioms on_grid
#print axioms simultaneous

end ThresholdCounting.Normal.Family
