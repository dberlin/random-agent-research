import RestrictionEnvelope
import ScaleBound
import BooleanEntropy

noncomputable section
namespace RestrictionEnvelope
open Finset
variable {Ω α ι κ : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  (w : Ω → ℝ) (X : Ω → ι → Bool)

/-- At a fixed live set, average the individual marginal entropies given the
    entire observation. No independence of these bits is assumed. -/
def liveMarginals (L : Ω → α) (s : Finset ι) : ℝ :=
  ∑ j ∈ s, conditionalEntropy w (fun ω => X ω j) (observation X L s)

omit [Fintype ι] in
theorem liveMarginals_eq (L : Ω → α) :
    liveMarginals w X L = marginalSum (residualEntropy w X L) := by
  funext s
  apply sum_congr rfl
  intro j hj
  have h := residualEntropy_insert w X L (s.erase j) j (notMem_erase j s)
  rw [insert_erase hj] at h
  exact h.symm

/-- Expected total correlation in bits, normalized by the expected live count. -/
def liveCorrelation (L : Ω → α) (p : ℝ) : ℝ :=
  (sample p univ.toList (liveMarginals w X L) - sample p univ.toList (residualEntropy w X L)) /
    (p * Fintype.card ι)

variable [Nonempty ι] [Fintype κ] [Nonempty κ]

/-- Theorem 2 for arbitrary positive tolerance and any admissible dyadic interval. -/
theorem entropy_envelope_exact (L : κ → Ω → α) (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = 1)
    {u a δ : ℝ} {N : ℕ} (hu : 0 < u) (ha : 0 < a) (hd : 0 < δ)
    (start : ∃ k, a ≤ fraction (residualEntropy w X (L k)) u)
    (room : 2^N * u ≤ 1) (long : 1 < a * (1+δ/2)^N) :
    ∃ i < N, ∃ k, let p := 2^i * u;
      (∀ b, fraction (residualEntropy w X (L b)) p ≤ fraction (residualEntropy w X (L k)) p) ∧
      a ≤ fraction (residualEntropy w X (L k)) p ∧
      liveCorrelation w X (L k) p ≤ δ * fraction (residualEntropy w X (L k)) p := by
  obtain ⟨i,hi,k,win,lo,tc⟩ := envelope (fun k => residualEntropy w X (L k))
    (fun k => residualEntropy_empty w X (L k))
    (fun k => residualEntropy_le_card w X (L k) hw hs)
    (fun k => residualEntropy_supermodular w X (L k) hw)
    hu ha hd start room long
  refine ⟨i,hi,k,win,lo,?_⟩
  unfold liveCorrelation
  rw [liveMarginals_eq]
  exact tc

/-- Explicit uniform logarithmic bound, for any nonempty finite family of labels. -/
theorem entropy_envelope (L : κ → Ω → α) (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = 1)
    {u a δ : ℝ} (hu : 0 < u) (ha : 0 < a) (hd : 0 < δ) (small : δ ≤ 1)
    (start : ∃ k, a ≤ fraction (residualEntropy w X (L k)) u)
    (room : 2^(scales a δ) * u ≤ 1) :
    ∃ i < scales a δ, ∃ k, let p := 2^i * u;
      (i : ℝ) < 4 * Real.log (1/a) / δ + 1 ∧
      (∀ b, fraction (residualEntropy w X (L b)) p ≤ fraction (residualEntropy w X (L k)) p) ∧
      a ≤ fraction (residualEntropy w X (L k)) p ∧
      liveCorrelation w X (L k) p ≤ δ * fraction (residualEntropy w X (L k)) p := by
  have cap k := residualEntropy_le_card w X (L k) hw hs
  obtain ⟨k₀, hk₀⟩ := start
  have hu' : u ≤ 1 := (le_mul_of_one_le_left hu.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans room
  have ha' := hk₀.trans (fraction_cap (cap k₀) hu hu')
  obtain ⟨i,hi,k,win,lo,tc⟩ := entropy_envelope_exact w X L hw hs
    hu ha hd ⟨k₀,hk₀⟩ room (scales_suffice ha hd small)
  exact ⟨i,hi,k,lt_of_lt_of_le (Nat.cast_lt.mpr hi) (scales_le ha ha' hd),win,lo,tc⟩

omit [Fintype ι] [Nonempty ι] in
private theorem sample_nonneg (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1)
    (l : List ι) (g : Finset ι → ℝ) (h : ∀ s, 0 ≤ g s) : 0 ≤ sample p l g := by
  induction l generalizing g with
  | nil => exact h ∅
  | cons j l ih =>
    rw [sample]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq) (ih g h))
      (mul_nonneg hp (ih _ fun s => h (insert j s)))

/-- A single label's dyadic charge, before discarding its starting entropy. -/
theorem entropy_charge (L : Ω → α) (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = 1)
    {u : ℝ} {N : ℕ} (hu : 0 < u) (room : 2^N * u ≤ 1) :
    ∑ i ∈ range N, liveCorrelation w X L (2^i*u) ≤
      2 * (1 - fraction (residualEntropy w X L) u) := by
  let f := fun i : ℕ => fraction (residualEntropy w X L) (2^i*u)
  have h0 : f 0 = fraction (residualEntropy w X L) u := by simp [f]
  rw [← h0]
  apply total_charge N f (fun i => liveCorrelation w X L (2^i*u))
  · intro i hi
    have h : 2*(2^i*u) ≤ 1 := by
      rw [← mul_assoc, ← pow_succ']
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hu.le).trans room
    unfold f liveCorrelation
    rw [liveMarginals_eq, pow_succ', mul_assoc 2 (2^i) u]
    exact (correlation_bounds (residualEntropy_empty w X L)
      (residualEntropy_supermodular w X L hw) (by positivity) h).2
  · exact fraction_cap (residualEntropy_le_card w X L hw hs) (by positivity) room

omit [Nonempty κ] in
/-- The simultaneous estimate retains the initial entropy in each term. -/
theorem weighted_rate (L : κ → Ω → α) (c : κ → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = 1) (hc : ∀ k, 0 ≤ c k)
    {u : ℝ} {N : ℕ} (hu : 0 < u) (hn : 0 < N) (room : 2^N * u ≤ 1) :
    ∃ i < N, (N : ℝ) * (∑ k, c k * liveCorrelation w X (L k) (2^i*u)) ≤
      2 * ∑ k, c k * (1 - fraction (residualEntropy w X (L k)) u) := by
  let cost := fun i : ℕ => ∑ k, c k * liveCorrelation w X (L k) (2^i*u)
  have total : ∑ i ∈ range N, cost i ≤
      2 * ∑ k, c k * (1 - fraction (residualEntropy w X (L k)) u) := by
    unfold cost
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [← mul_sum, mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (entropy_charge w X (L k) hw hs hu room) (hc k)
  obtain ⟨i,hi,hmin⟩ := exists_min_image (range N) cost (nonempty_range_iff.mpr hn.ne')
  refine ⟨i,mem_range.mp hi,?_⟩
  have avg := sum_le_sum (s := range N) (fun j hj => hmin j hj)
  simpa [cost] using avg.trans total

omit [Nonempty κ] in
theorem common_rate (L : κ → Ω → α) (c : κ → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = 1) (hc : ∀ k, 0 ≤ c k)
    {u : ℝ} {N : ℕ} (hu : 0 < u) (hn : 0 < N) (room : 2^N * u ≤ 1) :
    ∃ i < N, (N : ℝ) * (∑ k, c k * liveCorrelation w X (L k) (2^i*u)) ≤ 2 * ∑ k, c k := by
  have hu' : u ≤ 1 :=
    (le_mul_of_one_le_left hu.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans room
  obtain ⟨i,hi,h⟩ := weighted_rate w X L c hw hs hc hu hn room
  refine ⟨i,hi,h.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num))⟩
  intro k _
  have base : 0 ≤ fraction (residualEntropy w X (L k)) u :=
    div_nonneg (sample_nonneg u hu.le hu' _ _ (residualEntropy_nonneg w X (L k) hw))
      (by positivity)
  exact mul_le_of_le_one_right (hc k) (sub_le_self 1 base)

omit [Nonempty κ] in
/-- For at most 2^H groups, 2^(12H-1) doublings suffice to bring the sum of
    the normalized correlations down to 4/2^(11H), simultaneously. -/
theorem growing_common_rate (L : κ → Ω → α) (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = 1)
    {u : ℝ} {H : ℕ} (hH : 1 ≤ H) (hu : 0 < u) (size : Fintype.card κ ≤ 2^H)
    (room : 2^(2^(12*H-1) : ℕ) * u ≤ 1) :
    ∃ i < (2^(12*H-1) : ℕ),
      ∑ k, liveCorrelation w X (L k) (2^i*u) ≤ 4 / 2^(11*H) := by
  obtain ⟨i,hi,h⟩ := common_rate w X L (fun _ => 1) hw hs (by simp) hu
    (show 0 < (2^(12*H-1) : ℕ) by positivity) room
  refine ⟨i,hi,?_⟩
  simp only [one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.cast_pow,
    Nat.cast_ofNat] at h
  have c : (Fintype.card κ : ℝ) ≤ 2^H := by exact_mod_cast size
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^(12*H-1) by positivity)
  refine h.trans ((mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_assoc, ← pow_add]
  have ident : 2^(12*H-1) * (4:ℝ) = 2 * 2^(H+11*H) := by
    rw [show H+11*H = (12*H-1)+1 by omega, pow_succ]
    ring
  exact ident.ge

#print axioms growing_common_rate
#print axioms entropy_charge
#print axioms weighted_rate
#print axioms common_rate
#print axioms liveMarginals_eq
#print axioms entropy_envelope_exact
#print axioms entropy_envelope
end RestrictionEnvelope
