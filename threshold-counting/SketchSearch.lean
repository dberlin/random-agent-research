module

public import SketchFourier

@[expose] public section

/-!
# Prefix search for the large Fourier coefficients (Theorem 4, "Finding large coefficients")

The search is stated relative to an arbitrary rational estimator of the prefix masses; the
estimator built from the Theorem 1 solver is supplied in `SketchEstimate.lean`.
-/

namespace ThresholdCounting.Sketch
open Finset

variable {n : ℕ}

/-- Selector of the first `j` coordinates. -/
def pre (j : ℕ) : Fin n → Bool := fun i => decide (i.val < j)

/-- A label is a `j`-prefix when it vanishes from coordinate `j` on. -/
def Canon (j : ℕ) (u : Fin n → Bool) : Prop := ∀ i, u i = true → i.val < j

lemma mask_pre_of_canon {j : ℕ} {u : Fin n → Bool} (h : Canon j u) : mask (pre j) u = u := by
  funext i
  cases hu : u i
  · simp [mask, hu]
  · simp [mask, pre, hu, h i hu]

lemma canon_mask_pre (j : ℕ) (w : Fin n → Bool) : Canon j (mask (pre j) w) := by
  intro i hi
  simp only [mask, pre, Bool.and_eq_true, decide_eq_true_eq] at hi
  exact hi.1

lemma pre_zero : (pre 0 : Fin n → Bool) = fun _ => false := by
  funext i; simp [pre]

lemma pre_full : (pre n : Fin n → Bool) = fun _ => true := by
  funext i; simp [pre]

/-- The two extensions of a prefix by the next bit. -/
def children (i : Fin n) (u : Fin n → Bool) : List (Fin n → Bool) :=
  [u, Function.update u i true]

/-- Level `j` holds the retained prefixes of length `j`: start from the empty prefix and keep
each child whose estimated mass reaches the threshold. -/
def search (est : ℕ → (Fin n → Bool) → ℚ) (thr : ℚ) : ℕ → List (Fin n → Bool)
  | 0 => [zero]
  | j + 1 =>
    if h : j < n then
      ((search est thr j).flatMap (children ⟨j, h⟩)).filter fun c => decide (thr ≤ est (j + 1) c)
    else search est thr j

variable (est : ℕ → (Fin n → Bool) → ℚ) (thr : ℚ)

lemma search_succ {j : ℕ} (h : j < n) : search est thr (j + 1) =
    ((search est thr j).flatMap (children ⟨j, h⟩)).filter
      fun c => decide (thr ≤ est (j + 1) c) := by
  simp only [search, h, ↓reduceDIte]

lemma canon_child {j : ℕ} (h : j < n) {p c : Fin n → Bool} (hp : Canon j p)
    (hc : c ∈ children ⟨j, h⟩ p) : Canon (j + 1) c := by
  intro i hi
  simp only [children, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact Nat.lt_succ_of_lt (hp i hi)
  · by_cases e : i = ⟨j, h⟩
    · subst e; exact Nat.lt_succ_self _
    · rw [Function.update_of_ne e] at hi
      exact Nat.lt_succ_of_lt (hp i hi)

lemma parent_child {j : ℕ} (h : j < n) {p c : Fin n → Bool} (hp : Canon j p)
    (hc : c ∈ children ⟨j, h⟩ p) : Function.update c ⟨j, h⟩ false = p := by
  have hpj : p ⟨j, h⟩ = false := by
    by_contra hne
    exact lt_irrefl j (hp ⟨j, h⟩ (by simpa using hne))
  simp only [children, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · rw [← hpj, Function.update_eq_self]
  · rw [Function.update_idem, ← hpj, Function.update_eq_self]

lemma search_canon : ∀ j, j ≤ n → ∀ u ∈ search est thr j, Canon j u
  | 0, _, u, hu => by
    simp only [search, List.mem_singleton] at hu
    subst hu
    intro i hi
    simp [zero] at hi
  | j + 1, hj, u, hu => by
    have h : j < n := hj
    rw [search_succ est thr h, List.mem_filter, List.mem_flatMap] at hu
    obtain ⟨⟨p, hp, hc⟩, -⟩ := hu
    exact canon_child h (search_canon j h.le p hp) hc

lemma search_nodup : ∀ j, j ≤ n → (search est thr j).Nodup
  | 0, _ => by simp [search]
  | j + 1, hj => by
    have h : j < n := hj
    rw [search_succ est thr h]
    refine List.Nodup.filter _ ?_
    rw [List.nodup_flatMap]
    refine ⟨fun p hp => ?_, ?_⟩
    · have hpj : p ⟨j, h⟩ = false := by
        by_contra hne
        exact lt_irrefl j (search_canon est thr j h.le p hp ⟨j, h⟩ (by simpa using hne))
      simp only [children, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true]
      intro e
      have := congrFun e ⟨j, h⟩
      rw [Function.update_self, hpj] at this
      exact Bool.false_ne_true this
    · refine (search_nodup j h.le).pairwise_of_forall_ne ?_
      intro a ha b hb hab
      rw [Function.onFun, List.disjoint_left]
      intro c hca hcb
      exact hab ((parent_child h (search_canon est thr j h.le a ha) hca).symm.trans
        (parent_child h (search_canon est thr j h.le b hb) hcb))

/-- The candidate prefixes examined at coordinate `j`. -/
lemma mask_succ_mem_children {j : ℕ} (h : j < n) (w : Fin n → Bool) :
    mask (pre (j + 1)) w ∈ children ⟨j, h⟩ (mask (pre j) w) := by
  simp only [children, List.mem_cons, List.not_mem_nil, or_false]
  cases hw : w ⟨j, h⟩
  · left
    funext i
    by_cases e : i = ⟨j, h⟩
    · subst e; simp [mask, hw]
    · have : i.val ≠ j := fun hh => e (Fin.ext hh)
      have e2 : (i.val < j + 1) = (i.val < j) := by
        apply propext; omega
      simp [mask, pre, e2]
  · right
    funext i
    by_cases e : i = ⟨j, h⟩
    · subst e; simp [mask, pre, hw]
    · have : i.val ≠ j := fun hh => e (Fin.ext hh)
      have e2 : (i.val < j + 1) = (i.val < j) := by
        apply propext; omega
      rw [Function.update_of_ne e]
      simp [mask, pre, e2]

section Correct
variable (f : (Fin n → Bool) → ℝ) (τ : ℚ)

/-- The estimator is within `τ²/4` of the true prefix mass at every level. -/
def EstimatorAccurate : Prop :=
  ∀ j, j ≤ n → ∀ u, |(est j u : ℝ) - mass f (pre j) u| ≤ (τ : ℝ) ^ 2 / 4

variable {est f τ}

/-- Every retained prefix has true mass at least `τ²/2`. -/
theorem search_mass (hest : EstimatorAccurate est f τ) (hf : ∑ x, f x ^ 2 = cubeSize (Fin n))
    (hτ1 : τ ≤ 1) (hτ0 : 0 < τ) :
    ∀ j, j ≤ n → ∀ u ∈ search est (3 * τ ^ 2 / 4) j, (τ : ℝ) ^ 2 / 2 ≤ mass f (pre j) u
  | 0, _, u, _ => by
    rw [pre_zero, mass_none, hf, div_self cubeSize_pos.ne']
    have h1 : (τ : ℝ) ≤ 1 := by exact_mod_cast hτ1
    have h0 : (0 : ℝ) < τ := by exact_mod_cast hτ0
    nlinarith
  | j + 1, hj, u, hu => by
    have h : j < n := hj
    rw [search_succ _ _ h, List.mem_filter, decide_eq_true_eq] at hu
    have h1 : ((3 * τ ^ 2 / 4 : ℚ) : ℝ) ≤ est (j + 1) u := by exact_mod_cast hu.2
    have h2 := abs_le.mp (hest (j + 1) hj u)
    push_cast at h1
    linarith [h2.1]

/-- Every label with a coefficient of magnitude at least `τ` survives at every level. -/
theorem search_complete (hest : EstimatorAccurate est f τ) (hτ0 : 0 < τ) (w : Fin n → Bool)
    (hw : (τ : ℝ) ≤ |coef f w|) :
    ∀ j, j ≤ n → mask (pre j) w ∈ search est (3 * τ ^ 2 / 4) j
  | 0, _ => by
    simp only [search, List.mem_singleton]
    funext i; simp [mask, pre, zero]
  | j + 1, hj => by
    have h : j < n := hj
    rw [search_succ _ _ h, List.mem_filter, decide_eq_true_eq, List.mem_flatMap]
    refine ⟨⟨_, search_complete hest hτ0 w hw j h.le, mask_succ_mem_children h w⟩, ?_⟩
    have h2 := abs_le.mp (hest (j + 1) hj (mask (pre (j + 1)) w))
    rw [mass_mask] at h2
    have h3 := coef_sq_le_mass f (pre (j + 1)) w
    have h0 : (0 : ℝ) < τ := by exact_mod_cast hτ0
    have h4 : (τ : ℝ) ^ 2 ≤ coef f w ^ 2 := by
      rw [← sq_abs (coef f w)]
      exact pow_le_pow_left₀ h0.le hw 2
    have : ((3 * τ ^ 2 / 4 : ℚ) : ℝ) ≤ est (j + 1) (mask (pre (j + 1)) w) := by
      push_cast
      linarith [h2.1]
    exact_mod_cast this

/-- Distinct prefixes of one length own disjoint sets of labels, so their masses add up to at
most the total Fourier weight. -/
theorem sum_mass_le (hf : ∑ x, f x ^ 2 = cubeSize (Fin n)) (j : ℕ) (T : Finset (Fin n → Bool))
    (hT : ∀ u ∈ T, Canon j u) : ∑ u ∈ T, mass f (pre j) u ≤ 1 := by
  have h1 : ∑ u ∈ T, mass f (pre j) u =
      ∑ w, if mask (pre j) w ∈ T then coef f w ^ 2 else 0 := by
    unfold mass
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [← sum_ite_eq T (mask (pre j) w) (fun _ => coef f w ^ 2)]
    refine sum_congr rfl fun u hu => ?_
    rw [mask_pre_of_canon (hT u hu)]
  rw [h1]
  calc ∑ w, (if mask (pre j) w ∈ T then coef f w ^ 2 else 0)
      ≤ ∑ w, coef f w ^ 2 := sum_le_sum fun w _ => by
        split
        · exact le_rfl
        · exact sq_nonneg _
    _ = 1 := by rw [parseval_sq, hf, div_self cubeSize_pos.ne']

/-- At most `2/τ²` prefixes are retained per level. -/
theorem search_length (hest : EstimatorAccurate est f τ) (hf : ∑ x, f x ^ 2 = cubeSize (Fin n))
    (hτ1 : τ ≤ 1) (hτ0 : 0 < τ) (j : ℕ) (hj : j ≤ n) :
    ((search est (3 * τ ^ 2 / 4) j).length : ℝ) ≤ 2 / (τ : ℝ) ^ 2 := by
  classical
  set L := search est (3 * τ ^ 2 / 4) j with hL
  have hnd : L.Nodup := search_nodup _ _ j hj
  have hc := sum_mass_le hf j L.toFinset
    (fun u hu => search_canon _ _ j hj u (List.mem_toFinset.mp hu))
  have hm : ∑ _u ∈ L.toFinset, (τ : ℝ) ^ 2 / 2 ≤ ∑ u ∈ L.toFinset, mass f (pre j) u :=
    sum_le_sum fun u hu => search_mass hest hf hτ1 hτ0 j hj u (List.mem_toFinset.mp hu)
  rw [sum_const, List.toFinset_card_of_nodup hnd, nsmul_eq_mul] at hm
  have h0 : (0 : ℝ) < τ := by exact_mod_cast hτ0
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The final labels: all large coefficients are found, and every label found is supported. -/
theorem search_final (hest : EstimatorAccurate est f τ) (hf : ∑ x, f x ^ 2 = cubeSize (Fin n))
    (hτ1 : τ ≤ 1) (hτ0 : 0 < τ) :
    (∀ w, (τ : ℝ) ≤ |coef f w| → w ∈ search est (3 * τ ^ 2 / 4) n) ∧
    (∀ u ∈ search est (3 * τ ^ 2 / 4) n, (τ : ℝ) ^ 2 / 2 ≤ coef f u ^ 2) := by
  constructor
  · intro w hw
    have h := search_complete hest hτ0 w hw n le_rfl
    have e : mask (pre n) w = w := by funext i; simp [mask, pre]
    rwa [e] at h
  · intro u hu
    have h := search_mass hest hf hτ1 hτ0 n le_rfl u hu
    rwa [pre_full, mass_all] at h

end Correct

end ThresholdCounting.Sketch
