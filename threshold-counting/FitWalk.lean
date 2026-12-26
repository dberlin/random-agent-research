module
public import FitCore

/-!
# Short walks for implicit recovery

A word of generators specifies the observations *after* its starting vertex.
The walk search uses neither agreement nor viability. Its completeness from
one viable vertex is independent of the two analytic inputs used to find one.
-/

@[expose] public section
namespace ThresholdCounting.ImplicitRecovery
open Finset Matrix Module Submodule

variable {V G ι τ : Type*}

/-- Generators need not give different neighbors or move the vertex. -/
def destinations (step : V → G → V) : (n : ℕ) → V → (Fin n → G) → Fin n → V
  | 0, _, _ => Fin.elim0
  | n + 1, v, w =>
    let a := step v (w 0)
    Fin.cons a (destinations step n a (Fin.tail w))

/-- Only generators ending in `S` contribute to the span. -/
def neighborSpan (step : V → G → V) (y : V → τ → ℝ) (S : Set V) (v : V) :=
  span ℝ {a | ∃ g, step v g ∈ S ∧ y (step v g) = a}

def viable (step : V → G → V) (y : V → τ → ℝ) (good : Set V) : ℕ → Set V
  | 0 => Set.univ
  | n + 1 => {v | neighborSpan step y (good ∩ viable step y good n) v = ⊤}

variable [Fintype τ] {step : V → G → V} {y : V → τ → ℝ} {good : Set V} {v : V}

/-- `H` is the span already chosen. Each step increases its dimension by one. -/
private theorem extend_walk {n : ℕ} (hv : v ∈ viable step y good n)
    (H : Submodule ℝ (τ → ℝ)) (hd : finrank ℝ H + n = Fintype.card τ) :
    ∃ w : Fin n → G, (∀ i, destinations step n v w i ∈ good) ∧
      H ⊔ span ℝ (Set.range (y ∘ destinations step n v w)) = ⊤ := by
  induction n generalizing v H with
  | zero =>
    have htop : H = ⊤ := eq_top_of_finrank_eq (by rw [finrank_pi]; exact hd)
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by rw [htop, top_sup_eq]⟩
  | succ n ih =>
    have pick : ∃ g, step v g ∈ good ∩ viable step y good n ∧ y (step v g) ∉ H := by
      by_contra! h
      have hle : neighborSpan step y (good ∩ viable step y good n) v ≤ H := by
        apply span_le.mpr
        rintro _ ⟨g, hg, rfl⟩
        exact h g hg
      change neighborSpan step y (good ∩ viable step y good n) v = ⊤ at hv
      rw [hv] at hle
      rw [top_unique hle, finrank_top, finrank_pi] at hd
      omega
    obtain ⟨g, ⟨hg, hv'⟩, ho⟩ := pick
    obtain ⟨w, hw, hs⟩ := ih hv' (H ⊔ ℝ ∙ y (step v g)) (by
      rw [finrank_sup_span_singleton ho]; omega)
    refine ⟨Fin.cons g w, ?_, ?_⟩
    · intro i
      rw [destinations, Fin.cons_zero, Fin.tail_cons]
      exact Fin.cases hg hw i
    · rw [destinations, Fin.cons_zero, Fin.tail_cons, Fin.comp_cons, Fin.range_cons,
        span_insert, ← sup_assoc]
      exact hs

/-- A viable start supplies a full ordered basis, with agreement required at
all destinations, not at the start. This includes dimension zero. -/
theorem viable_basis_walk (hv : v ∈ viable step y good (Fintype.card τ)) :
    ∃ w : Fin (Fintype.card τ) → G,
      (∀ i, destinations step _ v w i ∈ good) ∧
      LinearIndependent ℝ (y ∘ destinations step _ v w) := by
  obtain ⟨w, hw, hs⟩ := extend_walk hv ⊥ (by rw [finrank_bot, zero_add])
  rw [bot_sup_eq] at hs
  refine ⟨w, hw, linearIndependent_iff_card_eq_finrank_span.mpr ?_⟩
  rw [Set.finrank, hs, finrank_top, finrank_pi, Fintype.card_fin]

section Analysis
open scoped Classical
variable [Fintype V] [Fintype G]

/-- At least a `1/k` fraction of all vertices are in `S` and miss each
hyperplane. The denominator is the entire vertex set, even after pruning. -/
def OutsideFraction (y : V → τ → ℝ) (S : Set V) (k : ℕ) : Prop :=
  ∀ a : τ → ℝ, a ≠ 0 → Fintype.card V ≤ k *
    (univ.filter fun v => v ∈ S ∧ (∑ i, y v i * a i) ≠ 0).card

/-- Normalization input for the masked predictors. Scale the paper's vectors
by `1 / √b`, where `b = 1/(16t²)`, so the mean matrix is the identity. -/
def WalkNormalization (y : V → τ → ℝ) : Prop :=
  ∀ S : Set V, OutsideFraction y S (8 * Fintype.card τ) →
    ∃ (e : (τ → ℝ) ≃ₗ[ℝ] (τ → ℝ)) (c : V → ℝ) (z : V → τ → ℝ),
      (∀ v, z v = c v • e (if v ∈ S then y v else 0)) ∧
      (∀ v, ∑ i, z v i ^ 2 ≤ 16 * (Fintype.card τ : ℝ) ^ 2) ∧
      ∀ i j, ∑ v, z v i * z v j = (Fintype.card V : ℝ) * (1 : Matrix τ τ ℝ) i j

/-- Scalar spectral input: the squared RMS estimate, using the uncentered
second moment as an upper bound on the variance on the right. -/
def WalkContraction (step : V → G → V) (t : ℕ) : Prop :=
  ∀ (f : V → ℝ) (m : ℝ), ∑ v, f v = (Fintype.card V : ℝ) * m →
    (16 * (t : ℝ) ^ 2) ^ 2 * ∑ v, ((Fintype.card G : ℝ)⁻¹ * ∑ g, f (step v g) - m) ^ 2 ≤
      ∑ v, f v ^ 2

private noncomputable def covariance (step : V → G → V) (z : V → τ → ℝ) (v : V) : Matrix τ τ ℝ :=
  Matrix.of fun i j => (Fintype.card G : ℝ)⁻¹ * ∑ g, z (step v g) i * z (step v g) j

private noncomputable def deviation (A : Matrix τ τ ℝ) :=
  ∑ i, ∑ j, (A i j - (1 : Matrix τ τ ℝ) i j) ^ 2

/-- A missing direction costs at least one unit of squared deviation. -/
private theorem singular_deviation {A : Matrix τ τ ℝ} (ha : ¬ Function.Surjective A.mulVec) :
    1 ≤ deviation A := by
  rw [mulVec_surjective_iff_isUnit, ← mulVec_injective_iff_isUnit] at ha
  obtain ⟨x, y, he, hn⟩ := Function.not_injective_iff.mp ha
  let u := x - y
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (show u ≠ 0 from sub_ne_zero.mpr hn)
  have hu : 0 < ∑ j, u j ^ 2 := sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩
  have hker : (A - 1) *ᵥ u = -u := by
    rw [sub_mulVec, one_mulVec, show A *ᵥ u = 0 by rw [show u = x - y from rfl,
      mulVec_sub, he, sub_self], zero_sub]
  apply le_of_mul_le_mul_right _ hu
  rw [one_mul, deviation, sum_mul]
  refine sum_le_sum fun j _ => ?_
  have h := sum_mul_sq_le_sq_mul_sq univ ((A - 1) j) u
  change ((A - 1) *ᵥ u) j ^ 2 ≤ _ at h
  rw [hker, Pi.neg_apply, neg_sq] at h
  exact h

omit [Fintype V] in
private theorem bad_deviation {S : Set V} {e : (τ → ℝ) ≃ₗ[ℝ] (τ → ℝ)}
    {c : V → ℝ} {z : V → τ → ℝ} (hz : ∀ w, z w = c w • e (if w ∈ S then y w else 0))
    (h : neighborSpan step y S v ≠ ⊤) : 1 ≤ deviation (covariance step z v) := by
  let H := neighborSpan step y S v
  let K := H.map e.toLinearMap
  have hK : K ≠ ⊤ := by
    intro hk
    apply h
    apply map_injective_of_injective (f := e.toLinearMap) e.injective
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
    exact hk
  have hm (g : G) : z (step v g) ∈ K := by
    rw [hz]
    apply K.smul_mem
    apply Submodule.mem_map_of_mem (f := e.toLinearMap) (p := H)
    split
    · next hg => exact subset_span ⟨g, hg, rfl⟩
    · exact H.zero_mem
  apply singular_deviation
  intro hs
  apply hK
  apply top_unique
  intro b _
  obtain ⟨a, rfl⟩ := hs b
  have he : covariance step z v *ᵥ a = (Fintype.card G : ℝ)⁻¹ •
      ∑ g, (∑ j, z (step v g) j * a j) • z (step v g) := by
    funext i
    simp only [mulVec, dotProduct, covariance, of_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, mul_assoc, sum_mul]
    rw [← mul_sum, sum_comm]
    congr 1
    exact sum_congr rfl fun g _ => sum_congr rfl fun j _ => by ring
  rw [he]
  exact K.smul_mem _ (K.sum_mem fun g _ => K.smul_mem _ (hm g))

/-- Apply scalar mixing to each entry and sum the rank-one second moments. -/
private theorem total_deviation (hc : WalkContraction step (Fintype.card τ)) {z : V → τ → ℝ}
    (hb : ∀ v, ∑ i, z v i ^ 2 ≤ 16 * (Fintype.card τ : ℝ) ^ 2)
    (hm : ∀ i j, ∑ v, z v i * z v j = (Fintype.card V : ℝ) * (1 : Matrix τ τ ℝ) i j) :
    (16 * (Fintype.card τ : ℝ) ^ 2) ^ 2 * ∑ v, deviation (covariance step z v) ≤
      16 * (Fintype.card τ : ℝ) ^ 2 * ((Fintype.card τ : ℝ) * Fintype.card V) := by
  let d := 16 * (Fintype.card τ : ℝ) ^ 2
  have htrace : ∑ v, ∑ i, z v i ^ 2 = (Fintype.card τ : ℝ) * Fintype.card V := by
    rw [sum_comm]
    simp only [sq, hm, one_apply_eq, mul_one, sum_const, card_univ, nsmul_eq_mul]
  calc
    _ ≤ ∑ i, ∑ j, ∑ v, (z v i * z v j) ^ 2 := by
      rw [show (∑ v, deviation (covariance step z v)) = ∑ i, ∑ v, ∑ j,
          (covariance step z v i j - (1 : Matrix τ τ ℝ) i j) ^ 2 from sum_comm, mul_sum]
      apply sum_le_sum
      intro i _
      rw [sum_comm, mul_sum]
      exact sum_le_sum fun j _ => hc (fun v => z v i * z v j) _ (hm i j)
    _ = ∑ v, (∑ i, z v i ^ 2) ^ 2 := by
      simp_rw [sum_comm (s := (univ : Finset τ)) (t := (univ : Finset V))]
      apply sum_congr rfl
      intro v _
      rw [sq, sum_mul_sum]
      simp only [mul_pow]
    _ ≤ d * ∑ v, ∑ i, z v i ^ 2 := by
      rw [mul_sum]
      exact sum_le_sum fun v _ => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hb v) (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by rw [htrace]

/-- The two analytic inputs imply the one-step pruning bound. -/
theorem missing_neighbors [Nonempty τ] (hn : WalkNormalization y)
    (hc : WalkContraction step (Fintype.card τ)) {S : Set V}
    (hS : OutsideFraction y S (8 * Fintype.card τ)) :
    16 * Fintype.card τ * (univ.filter fun v => neighborSpan step y S v ≠ ⊤).card ≤
      Fintype.card V := by
  obtain ⟨e, c, z, hz, hb, hm⟩ := hn S hS
  let B := univ.filter fun v => neighborSpan step y S v ≠ ⊤
  have hbad : (B.card : ℝ) ≤ ∑ v, deviation (covariance step z v) := by
    calc
      _ = ∑ _v ∈ B, (1 : ℝ) := by simp
      _ ≤ ∑ v ∈ B, deviation (covariance step z v) :=
        sum_le_sum fun _ hv => bad_deviation hz (mem_filter.mp hv).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h := (mul_le_mul_of_nonneg_left hbad (sq_nonneg _)).trans (total_deviation hc hb hm)
  let t : ℝ := Fintype.card τ
  have ht : 0 < t := Nat.cast_pos.mpr Fintype.card_pos
  have h' : 16 * t * B.card ≤ (Fintype.card V : ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < 16 * t ^ 2 * t by positivity)
    convert h using 1 <;> dsimp [t] <;> ring
  dsimp only [t] at h'
  exact_mod_cast h'

/-- Deleting the previous exceptional vertices loses at most half of the
initial outside count. The induction never requires independence of steps. -/
theorem viable_missing [Nonempty τ] (hn : WalkNormalization y)
    (hc : WalkContraction step (Fintype.card τ)) (hg : OutsideFraction y good (4 * Fintype.card τ))
    (n : ℕ) : 8 * Fintype.card τ * (univ.filter fun v => v ∉ viable step y good n).card ≤
      Fintype.card V := by
  induction n with
  | zero => simp [viable]
  | succ n ih =>
    let S := good ∩ viable step y good n
    have hs : OutsideFraction y S (8 * Fintype.card τ) := by
      intro a ha
      let outside (T : Set V) := univ.filter fun v => v ∈ T ∧ (∑ i, y v i * a i) ≠ 0
      let B := univ.filter fun v => v ∉ viable step y good n
      have mem (T : Set V) (w : V) (hw : w ∈ T) (ho : (∑ i, y w i * a i) ≠ 0) :
          w ∈ outside T := mem_filter.mpr ⟨mem_univ _, hw, ho⟩
      have hsub : outside good ⊆ outside S ∪ B := by
        intro v hv
        obtain ⟨hu, hvg, hvo⟩ := mem_filter.mp hv
        by_cases h : v ∈ viable step y good n
        · exact mem_union_left _ (mem S v ⟨hvg, h⟩ hvo)
        · exact mem_union_right _ (mem_filter.mpr ⟨hu, h⟩)
      have hle := (hg a ha).trans (Nat.mul_le_mul_left _
        ((card_le_card hsub).trans (card_union_le _ _)))
      rw [Nat.mul_add] at hle
      change 8 * Fintype.card τ * B.card ≤ _ at ih
      change _ ≤ 8 * Fintype.card τ * (outside S).card
      rw [Nat.mul_assoc] at ih ⊢
      rw [Nat.mul_assoc, Nat.mul_assoc 4] at hle
      omega
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 8 ≤ 16)))
      (missing_neighbors hn hc hs)

theorem viable_nonempty [Nonempty V] [Nonempty τ] (hn : WalkNormalization y)
    (hc : WalkContraction step (Fintype.card τ)) (hg : OutsideFraction y good (4 * Fintype.card τ))
    (n : ℕ) : (viable step y good n).Nonempty := by
  by_contra h
  have hm := viable_missing hn hc hg n
  rw [Set.not_nonempty_iff_eq_empty.mp h] at hm
  simp only [Set.notMem_empty, not_false_eq_true, filter_true, card_univ] at hm
  have hcard := Nat.le_mul_of_pos_left (Fintype.card V) (Fintype.card_pos (α := τ))
  have hv := Fintype.card_pos (α := V)
  rw [Nat.mul_assoc] at hm
  omega

end Analysis

section Search
variable [DecidableEq τ] [Fintype ι]

/-- Solve the sampled system through its normal equations. The determinant
test skips singular tuples and the final check uses the original data. -/
def walkCandidate (M : Matrix ι τ ℚ) (f : ι → ℚ) (u : ℕ)
    (idx : Fin (Fintype.card τ) → ι) : Option (τ → ℚ) :=
  let A := M.submatrix idx id
  let B := Aᵀ * A
  if B.det = 0 then none else
    let x := B.det⁻¹ • B.cramer (Aᵀ *ᵥ (f ∘ idx))
    if hammingNorm (M *ᵥ x - f) ≤ u then some x else none

variable {M : Matrix ι τ ℚ} {f : ι → ℚ} {u : ℕ} {x : τ → ℚ}

theorem walkCandidate_pass {idx : Fin (Fintype.card τ) → ι}
    (h : walkCandidate M f u idx = some x) : Pass M f u x := by
  simp only [walkCandidate] at h
  split at h
  · contradiction
  · split at h
    · next hp => exact Option.some.inj h ▸ hp
    · contradiction

/-- Real independence makes the rational normal matrix invertible. The
right side is sampled at exactly the same ordered indices as the rows. -/
theorem walkCandidate_of_equations (hp : Pass M f u x) {idx : Fin (Fintype.card τ) → ι}
    (hi : LinearIndependent ℝ (fun i k => (M (idx i) k : ℝ)))
    (he : ∀ i, (M *ᵥ x) (idx i) = f (idx i)) : walkCandidate M f u idx = some x := by
  let A := M.submatrix idx id
  let B := Aᵀ * A
  let R := A.map (Rat.castHom ℝ)
  have hr : R.rank = Fintype.card τ := by
    rw [rank_eq_finrank_span_row, finrank_span_eq_card (show LinearIndependent ℝ R.row from hi),
      Fintype.card_fin]
  have hd : B.det ≠ 0 := by
    intro h
    have hreal : (Rat.castHom ℝ) B.det ≠ 0 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, show B = Aᵀ * A from rfl,
        Matrix.map_mul, transpose_map, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
        ← mulVec_surjective_iff_isUnit, mulVec_surjective_iff_rank_eq_card,
        rank_transpose_mul_self]
      exact hr
    exact hreal (by rw [h, map_zero])
  have hb : Aᵀ *ᵥ (f ∘ idx) = B *ᵥ x := by
    rw [show f ∘ idx = A *ᵥ x from funext fun i => (he i).symm, mulVec_mulVec]
  have hx : B.det⁻¹ • B.cramer (Aᵀ *ᵥ (f ∘ idx)) = x := by
    apply (mulVec_injective_iff_isUnit.mpr (B.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)))
    rw [mulVec_smul, mulVec_cramer, inv_smul_smul₀ hd, hb]
  simp only [walkCandidate, show M.submatrix idx id = A from rfl,
    show Aᵀ * A = B from rfl, ite_eq_right hd, hx,
    ite_eq_left (show hammingNorm (M *ᵥ x - f) ≤ u from hp)]

variable [Fintype V] [Fintype G]

/-- Return all passing outputs. Only the vertex-to-observation map, graph,
observations and error budget are inputs to this enumeration. -/
def walkSearch (step : V → G → V) (idx : V → ι) (M : Matrix ι τ ℚ) (f : ι → ℚ) (u : ℕ) :=
  (univ : Finset (V × (Fin (Fintype.card τ) → G))).biUnion fun w =>
    (walkCandidate M f u (idx ∘ destinations step _ w.1 w.2)).toFinset

/-- Count generator words, not distinct paths, so loops and multiplicities
require no correction. -/
theorem walk_count (V G : Type*) [Fintype V] [Fintype G] (t : ℕ) :
    Fintype.card (V × (Fin t → G)) = Fintype.card V * Fintype.card G ^ t := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]

theorem walk_count_square {p : ℕ} (hG : Fintype.card G = p ^ 2) (V : Type*) [Fintype V] (t : ℕ) :
    Fintype.card (V × (Fin t → G)) = Fintype.card V * p ^ (2 * t) := by
  rw [walk_count, hG, pow_mul]

variable {idx : V → ι}

/-- Even before deduplicating the observations, there is at most one
candidate per start and word. -/
theorem walkSearch_card (step : V → G → V) (idx : V → ι) (M : Matrix ι τ ℚ)
    (f : ι → ℚ) (u : ℕ) :
    (walkSearch step idx M f u).card ≤ Fintype.card V * Fintype.card G ^ Fintype.card τ := by
  let trials := (univ : Finset (V × (Fin (Fintype.card τ) → G)))
  let trial (w : V × (Fin (Fintype.card τ) → G)) :=
    walkCandidate M f u (idx ∘ destinations step _ w.1 w.2)
  have h (w) (_ : w ∈ trials) : (trial w).toFinset.card ≤ 1 := by
    cases trial w <;> simp
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul trials (fun w => (trial w).toFinset.card) 1 h).trans
  simp only [trials, card_univ, smul_eq_mul, mul_one, walk_count, le_refl]

theorem walkSearch_pass (hx : x ∈ walkSearch step idx M f u) : Pass M f u x := by
  obtain ⟨w, _, hw⟩ := mem_biUnion.mp hx
  exact walkCandidate_pass (Option.mem_toFinset.mp hw)

/-- The combinatorial completeness result only needs a single viable start. -/
theorem walkSearch_of_viable (hp : Pass M f u x)
    (hv : v ∈ viable step (fun a k => (M (idx a) k : ℝ))
      {a | (M *ᵥ x) (idx a) = f (idx a)} (Fintype.card τ)) :
    x ∈ walkSearch step idx M f u := by
  obtain ⟨w, hw, hi⟩ := viable_basis_walk hv
  exact mem_biUnion.mpr ⟨(v, w), mem_univ _,
    Option.mem_toFinset.mpr (walkCandidate_of_equations hp hi hw)⟩

/-- With the two analytic estimates and the outside fraction on assigned
vertices, the search recovers the fit and accepts only full residual passes. -/
theorem walk_search [Nonempty V] [Nonempty τ] (hp : Pass M f u x)
    (hn : WalkNormalization (fun a k => (M (idx a) k : ℝ)))
    (hc : WalkContraction step (Fintype.card τ))
    (hg : OutsideFraction (fun a k => (M (idx a) k : ℝ))
      {a | (M *ᵥ x) (idx a) = f (idx a)} (4 * Fintype.card τ))
    {p : ℕ} (hG : Fintype.card G = p ^ 2) :
    x ∈ walkSearch step idx M f u ∧ (∀ a ∈ walkSearch step idx M f u, Pass M f u a) ∧
      Fintype.card (V × (Fin (Fintype.card τ) → G)) = Fintype.card V * p ^ (2 * Fintype.card τ) := by
  obtain ⟨v, hv⟩ := viable_nonempty hn hc hg (Fintype.card τ)
  exact ⟨walkSearch_of_viable hp hv, fun _ => walkSearch_pass, walk_count_square hG V _⟩

end Search
end ThresholdCounting.ImplicitRecovery
