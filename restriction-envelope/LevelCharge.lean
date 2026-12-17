import EntropyEnvelope

/-! Averaging the finite entropy deficit over erasures and disjoint levels. -/
noncomputable section
namespace RestrictionEnvelope
open Finset

variable {Ω ι α κ η : Type} [DecidableEq ι]

/-- Average a deficit inequality by exposing one Bernoulli bit at a time.
The inclusion branch pays one additional bit per node. -/
private theorem average_deficit {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (nodes : Finset η) (l : List ι) (hl : l.Nodup)
    (g : η → Finset ι → ℝ) (a : ℝ) (q : Finset ι → ℝ)
    (h : ∀ F, (∀ j ∈ F, j ∈ l) → ∑ v ∈ nodes, ((F.card : ℝ) - g v F) ≤ a + q F) :
    (nodes.card : ℝ) * (u * l.length) - ∑ v ∈ nodes, sample u l (g v) ≤ a + sample u l q := by
  induction l generalizing g a q with
  | nil => simpa [sample] using h ∅ (by simp)
  | cons j l ih =>
    obtain ⟨hj, hn⟩ := List.nodup_cons.mp hl
    have no := ih hn g a q (fun F hF => h F (fun i hi => List.mem_cons_of_mem _ (hF i hi)))
    have yes := ih hn (fun v F => g v (insert j F)) (a - nodes.card)
      (fun F => q (insert j F)) (by
        intro F hF
        have hjF : j ∉ F := fun hmem => hj (hF j hmem)
        have bound := h (insert j F) (by
          intro i hi
          rcases mem_insert.mp hi with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hF i hmem))
        rw [card_insert_of_notMem hjF, Nat.cast_add, Nat.cast_one] at bound
        simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at bound ⊢
        linarith only [bound])
    simp only [sample, sum_add_distrib, ← mul_sum, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left no (sub_nonneg.mpr hu'),
      mul_le_mul_of_nonneg_left yes hu]

private theorem average_mono {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (l : List ι)
    (f g : Finset ι → ℝ) (h : ∀ F, f F ≤ g F) : sample u l f ≤ sample u l g := by
  induction l generalizing f g with
  | nil => exact h ∅
  | cons j l ih =>
    rw [sample, sample]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih f g h) (sub_nonneg.mpr hu'))
      (mul_le_mul_of_nonneg_left (ih _ _ (fun F => h (insert j F))) hu)

variable [Fintype Ω] [Fintype ι] [Nonempty ι] [DecidableEq κ]
  (w : Ω → ℝ) (X : Ω → ι → Bool) (L : κ → Ω → α)
  (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = 1)
  {u : ℝ} {N : ℕ} (hu : 0 < u) (room : 2^N * u ≤ 1)

include hw hs hu room

/-- Dyadic total correlation on a disjoint level, paying each participating
label's conditional entropy at the starting rate only once. -/
theorem level_charge (nodes : Finset η) (I : η → Finset κ)
    (hd : (nodes : Set η).PairwiseDisjoint I) :
    ∑ i ∈ range N, ∑ v ∈ nodes, liveCorrelation w X (labelTuple L (I v)) (2^i * u) ≤
      2 * ((nodes.card : ℝ) * ((Fintype.card ι : ℝ) - entropy w X) +
        sample u univ.toList (fun F => ∑ k ∈ nodes.biUnion I,
          conditionalEntropy w (L k) (frozen X F))) / (u * Fintype.card ι) := by
  have hu' : u ≤ 1 :=
    (le_mul_of_one_le_left hu.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans room
  have avg := average_deficit hu.le hu' nodes univ.toList univ.nodup_toList
    (fun v => residualEntropy w X (labelTuple L (I v)))
    ((nodes.card : ℝ) * ((Fintype.card ι : ℝ) - entropy w X))
    (fun F => ∑ k ∈ nodes.biUnion I, conditionalEntropy w (L k) (frozen X F))
    (fun F _ => residualEntropy_level_deficit w X L hw hs F nodes I hd)
  rw [length_toList, card_univ] at avg
  have denom : 0 < u * Fintype.card ι := mul_pos hu (by exact_mod_cast Fintype.card_pos)
  rw [sum_comm, le_div_iff₀ denom, sum_mul]
  calc
    _ ≤ ∑ v ∈ nodes, 2 * (u * Fintype.card ι -
        sample u univ.toList (residualEntropy w X (labelTuple L (I v)))) := by
      apply sum_le_sum
      intro v _
      refine (mul_le_mul_of_nonneg_right (entropy_charge w X _ hw hs hu room) denom.le).trans ?_
      unfold fraction
      rw [mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ denom.ne']
    _ ≤ _ := by
      rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left avg (by norm_num)

variable [Fintype κ]

/-- Any finite sequence of nonempty-node levels is charged to a single
initial budget. Levels need not be nested or even cover the entire index set. -/
theorem tree_charge {h : ℕ} {U : ℝ} (levels : Fin (h+1) → Finset η)
    (groups : Fin (h+1) → η → Finset κ)
    (hd : ∀ d, (levels d : Set η).PairwiseDisjoint (groups d))
    (filled : ∀ d v, v ∈ levels d → (groups d v).Nonempty)
    (budget : ((Fintype.card κ : ℝ) * ((Fintype.card ι : ℝ) - entropy w X) +
      sample u univ.toList (fun F => ∑ k, conditionalEntropy w (L k) (frozen X F))) /
        (u * Fintype.card ι) ≤ U) :
    ∑ i ∈ range N, ∑ d, ∑ v ∈ levels d,
      liveCorrelation w X (labelTuple L (groups d v)) (2^i * u) ≤ 2 * ((h : ℝ) + 1) * U := by
  have hu' : u ≤ 1 :=
    (le_mul_of_one_le_left hu.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans room
  have deficit : 0 ≤ (Fintype.card ι : ℝ) - entropy w X := by
    have base := entropy_frozen_le w X hw hs ∅
    rw [show frozen X ∅ = X by funext ω j; simp [frozen]] at base
    exact sub_nonneg.mpr (by simpa using base)
  rw [sum_comm]
  calc
    _ ≤ ∑ _d : Fin (h+1), 2 * U := by
      apply sum_le_sum
      intro d _
      have size : (levels d).card ≤ Fintype.card κ := by
        calc
          _ = ∑ _v ∈ levels d, (1 : ℕ) := by simp
          _ ≤ ∑ v ∈ levels d, (groups d v).card :=
            sum_le_sum fun v hv => card_pos.mpr (filled d v hv)
          _ = ((levels d).biUnion (groups d)).card := (card_biUnion (hd d)).symm
          _ ≤ _ := card_le_univ _
      refine (level_charge w X L hw hs hu room (levels d) (groups d) (hd d)).trans ?_
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine le_trans (div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) deficit) ?_) (by positivity)) budget
      apply average_mono hu.le hu'
      intro F
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun k _ _ => conditionalEntropy_nonneg w (L k) (frozen X F) hw)
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring

#print axioms level_charge
#print axioms tree_charge
end RestrictionEnvelope
