module

public import GaussianAtomic
public import RationalQueries

@[expose] public section

namespace ThresholdCounting
open MeasureTheory Finset

namespace Grid
variable {n : ℕ} {I K : Type} {J : K → Type} {d : ℕ} {ε : ℚ}

lemma size_pos (g : Grid n) : 0 < n := by
  cases n with
  | zero => have h := g.mass; simp at h
  | succ n => exact Nat.succ_pos _

variable [DecidableEq I]

/-- A factor of exponent zero, even on a new variable, requires no input. -/
def used : List (I × ℕ) → Finset I
  | [] => ∅
  | (i,e)::l => if e = 0 then used l else insert i (used l)

lemma used_le (l : List (I × ℕ)) : (used l).card ≤ (l.map Prod.snd).sum := by
  induction l with
  | nil => simp [used]
  | cons p l ih =>
    obtain ⟨i,e⟩ := p
    simp only [used,List.map_cons,List.sum_cons]
    have := card_insert_le i (used l)
    split <;> omega

lemma mono_congr (l : List (I × ℕ)) (x y : I → ℚ) (h : ∀ i ∈ used l, x i = y i) :
    (l.map fun p => x p.1 ^ p.2).prod = (l.map fun p => y p.1 ^ p.2).prod := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨i,e⟩ := p
    by_cases he : e = 0
    · simp only [used,he,ite_true] at h
      simp [he,ih h]
    · rw [used,ite_eq_right he] at h
      simp only [List.map_cons,List.prod_cons,h i (mem_insert_self _ _),
        ih (fun j hj => h j (mem_insert_of_mem hj))]

/-- Do not reduce powers modulo two: values are rational midpoints, not signs. -/
def monomial (g : Grid n) (m : Monomial I) (hd : m.degree ≤ d) :
    RationalTable (fun _ : I => Fin n) d where
  scope := used m.powers
  size := (used_le m.powers).trans hd
  entry x :=
    let z := fun i => if hi : i ∈ used m.powers then g.point (x ⟨i,hi⟩) else 0
    m.coeff * (m.powers.map fun p => z p.1 ^ p.2).prod

lemma monomial_value (g : Grid n) (m : Monomial I) (hd : m.degree ≤ d) (x : I → Fin n) :
    ((g.monomial m hd).value x : ℝ) = m.realValue (g.lift x) := by
  let z := fun i => if i ∈ used m.powers then g.point (x i) else 0
  have h := mono_congr m.powers z (fun i => g.point (x i)) (fun i hi => ite_eq_left hi)
  change ((m.coeff * (m.powers.map fun p => z p.1 ^ p.2).prod : ℚ) : ℝ) = _
  rw [h,Monomial.realValue,Rat.cast_mul,Rat.cast_list_prod,List.map_map]
  simp only [Function.comp_def,Rat.cast_pow,lift]

variable [Fintype I] [Fintype K] [DecidableEq K] [∀ k, Fintype (J k)]

def localTables (g : Grid n) (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d) :=
  fun k j => g.monomial (f k j) (hd k j)

omit [Fintype I] [Fintype K] [DecidableEq K] in
lemma query_value (g : Grid n) (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d)
    (a : K → ℚ) (event : (K → Bool) → Bool) (x : I → Fin n) :
    Independent.query f a event (g.lift x) = if event
      (comparisons (J := J) RationalTable.value (g.localTables f hd) a x) then 1 else 0 := by
  have e (k) : decide ((a k : ℝ) ≤ ∑ j, (f k j).realValue (g.lift x)) =
      comparisons (J := J) RationalTable.value (g.localTables f hd) a x k := by
    unfold comparisons
    apply decide_eq_decide.mpr
    rw [← Rat.cast_le (K := ℝ),Rat.cast_sum]
    simp only [localTables,monomial_value]
  simp only [Independent.query,funext e]

/-- For an arbitrary input grid the solver computes the answer without ever
forming a distribution on the entire Cartesian product. -/
def estimate (g : Grid n) (io : ProductPanel.Order I) (ko : ProductPanel.Order K)
    (js : ∀ k, ProductPanel.Order (J k)) (he : 0 < ε)
    (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d)
    (a : K → ℚ) (event : (K → Bool) → Bool) : ℚ :=
  let T := g.localTables f hd
  let D := ProductPanel.tables g.weights (fun _ => Roster.indices g.size_pos) io ko js
    (ε := ε/2) (by positivity) T a
  eventFrequency D.1 (event ∘ comparisons (J := J) RationalTable.value T a)

theorem estimate_error (g : Grid n) (io : ProductPanel.Order I) (ko : ProductPanel.Order K)
    (js : ∀ k, ProductPanel.Order (J k)) (he : 0 < ε) (hr : ε ≤ 1)
    (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d)
    (a : K → ℚ) (event : (K → Bool) → Bool)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {η : ℝ} (hη : 0 ≤ η)
    (hw : ∀ r, |μ.real (Set.Ici r) - g.law.real (Set.Ici r)| ≤ η)
    (hs : ∀ r, |μ.real (Set.Ioi r) - g.law.real (Set.Ioi r)| ≤ η) :
    |(∫ x, Independent.query f a event x ∂Measure.pi (fun _ => μ)) -
      (g.estimate io ko js he f hd a event : ℝ)| ≤
        Fintype.card I * (2 * (Fintype.card K : ℝ) * d * η) + 3 * (ε : ℝ) / 8 := by
  let T := g.localTables f hd
  let accept := event ∘ comparisons (J := J) RationalTable.value T a
  have t := Independent.polynomial_product hη hw hs f a hd event
  rw [g.expectation_event _ accept (g.query_value f hd a event)] at t
  have s := ProductPanel.tables_spec g.weights (fun _ => Roster.indices g.size_pos) io ko js
    (ε := ε/2) (by positivity) (by linarith) T a (fun _ => g.nonneg) (fun _ => g.mass)
  have h : |g.estimate io ko js he f hd a event - eventMass g.weights accept| ≤ 3 * (ε / 2) / 4 :=
    (s.2.2.1 event).2
  refine (abs_sub_le _ (eventMass g.weights accept : ℝ) _).trans (add_le_add t ?_)
  rw [abs_sub_comm,← Rat.cast_sub,← Rat.cast_abs]
  exact (Rat.cast_le.mpr h).trans_eq (by push_cast; ring)

/-- The maximum handles empty coordinate sets, no comparisons and degree zero
without dividing by zero or excluding constant slices. -/
def tolerance (v k d : ℕ) (ε : ℚ) := ε / (64 * ((max 1 (v*k*d) : ℕ) : ℚ))

theorem estimate_spec (g : Grid n) (io : ProductPanel.Order I) (ko : ProductPanel.Order K)
    (js : ∀ k, ProductPanel.Order (J k)) (he : 0 < ε) (hr : ε ≤ 1)
    (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d)
    (a : K → ℚ) (event : (K → Bool) → Bool)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hw : ∀ r, |μ.real (Set.Ici r) - g.law.real (Set.Ici r)| ≤
      (tolerance (Fintype.card I) (Fintype.card K) d ε : ℝ))
    (hs : ∀ r, |μ.real (Set.Ioi r) - g.law.real (Set.Ioi r)| ≤
      (tolerance (Fintype.card I) (Fintype.card K) d ε : ℝ)) :
    |(∫ x, Independent.query f a event x ∂Measure.pi (fun _ => μ)) -
      (g.estimate io ko js he f hd a event : ℝ)| ≤ 13 * (ε : ℝ) / 32 := by
  let D := Fintype.card I * Fintype.card K * d
  let η := (tolerance (Fintype.card I) (Fintype.card K) d ε : ℝ)
  have hn : 0 ≤ η := by unfold η tolerance; positivity
  refine (g.estimate_error io ko js he hr f hd a event hn hw hs).trans ?_
  have hp : (0 : ℝ) < ↑(max 1 D) := by positivity
  have e : 2 * ((max 1 D : ℕ) : ℝ) * η = (ε : ℝ) / 32 := by
    change 2 * _ * ((ε / (64 * ((max 1 D : ℕ) : ℚ)) : ℚ) : ℝ) = _
    rw [Rat.cast_div,Rat.cast_mul,Rat.cast_natCast]
    norm_num; field_simp; ring
  have h := mul_le_mul_of_nonneg_right
    (show (D : ℝ) ≤ ↑(max 1 D) by exact_mod_cast le_max_right 1 D) hn
  unfold D at h e
  simp only [Nat.cast_mul] at h
  linarith

end Grid
end ThresholdCounting
