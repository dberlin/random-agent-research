import SpectralTail

/-! Theorem 9, including the passage from a real label to the sorted probability law.
Zero coefficients are retained at the end of the enumeration and contribute zero. -/
namespace AffineCoverRank
open Finset Real
noncomputable section
variable {d : ℕ}

def spectralLaw (f : Cube d → ℝ) (u : Cube d) : ℝ :=
  walsh f u ^ 2 / ∑ v, walsh f v ^ 2

def spectralEntropy (f : Cube d → ℝ) : ℝ :=
  ∑ u, spectralLaw f u * logb 2 (1 / spectralLaw f u)

private theorem spectrum_pos {f : Cube d → ℝ} (hf : f ≠ 0) : 0 < ∑ u, walsh f u ^ 2 := by
  rw [parseval_walsh]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
  exact mul_pos (by positivity) (sum_pos' (fun _ _ => sq_nonneg _) ⟨x, mem_univ _, sq_pos_of_ne_zero hx⟩)

private theorem entropy_of_enumeration {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (e : Fin n ≃ α)
    (w : α → ℝ) (hn : ∀ u, 0 ≤ w u) (hp : 0 < ∑ u, w u)
    (desc : Antitone (w ∘ e)) (r : ℕ) {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1)
    (tail : ∀ (T : Finset α) (v : α), (∀ u, u ∉ T → w u ≤ w v) →
      δ * ∑ u ∈ univ.filter (· ∉ T), w u ≤ w v * ((r : ℝ) + T.card)) :
    let p := fun u => w u / ∑ v, w v
    let H := ∑ u, p u * logb 2 (1 / p u)
    1 ≤ r ∧ H ≤ logb 2 r + (1 / (1 - (2 : ℝ) ^ (-δ)) - 1) +
      logb 2 (exp 1 * (1 / (1 - (2 : ℝ) ^ (-δ)) + 1)) ∧ H ≤ logb 2 r + 3 / δ + 2 := by
  classical
  let E := ∑ u, w u
  let p (i : ℕ) := if hi : i < n then w (e ⟨i,hi⟩) / E else 0
  let idx (u : α) := (e.symm u).val
  have inj : Function.Injective idx := fun _ _ h => e.symm.injective (Fin.ext h)
  have atIdx (u : α) : p (idx u) = w u / E := by simp [p, idx]
  have reindex (g : ℝ → ℝ) : (∑ u, g (w u / E)) = ∑ i ∈ range n, g (p i) := by
    refine sum_bij (fun u _ => idx u) (fun u _ => mem_range.mpr (e.symm u).isLt)
      (fun _ _ _ _ he => inj he) ?_ (fun u _ => by rw [atIdx])
    intro i hi
    exact ⟨e ⟨i,mem_range.mp hi⟩, mem_univ _, by simp [idx]⟩
  have total : ∑ i ∈ range n, p i = 1 := by
    rw [← reindex (fun z => z), ← sum_div]
    exact div_self hp.ne'
  have nn (i : ℕ) : 0 ≤ p i := by
    unfold p; split
    · exact div_nonneg (hn _) hp.le
    · exact le_rfl
  have ht (t : ℕ) (lt : t < n) : δ * ∑ i ∈ Ico t n, p i ≤ (r + t) * p t := by
    let T := univ.filter (fun u => idx u < t)
    have outside (u : α) : u ∉ T ↔ t ≤ idx u := by simp [T]
    have card : T.card ≤ t := by
      rw [← card_range t]
      exact card_le_card_of_injOn idx (fun _ hu => mem_range.mpr (mem_filter.mp hu).2) inj.injOn
    have upper := tail T (e ⟨t,lt⟩) fun u hu => by
      have h := desc (show (⟨t,lt⟩ : Fin n) ≤ e.symm u from (outside u).mp hu)
      simpa using h
    have changeIndex : (∑ u ∈ univ.filter (· ∉ T), w u / E) = ∑ i ∈ Ico t n, p i := by
      refine sum_bij (fun u _ => idx u) (fun u hu => mem_Ico.mpr
        ⟨(outside u).mp (mem_filter.mp hu).2, (e.symm u).isLt⟩)
        (fun _ _ _ _ he => inj he) ?_ (fun u _ => (atIdx u).symm)
      intro i hi
      obtain ⟨lo, hi⟩ := mem_Ico.mp hi
      exact ⟨e ⟨i,hi⟩, mem_filter.mpr ⟨mem_univ _, (outside _).mpr (by simpa [idx])⟩,
        by simp [idx]⟩
    rw [← changeIndex, ← sum_div, ← mul_div_assoc, show p t = w (e ⟨t,lt⟩) / E by simp [p, lt],
      ← mul_div_assoc, mul_comm ((r : ℝ) + t)]
    exact div_le_div_of_nonneg_right (upper.trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (r : ℝ)) (Nat.cast_le.mpr card : (T.card : ℝ) ≤ t)) (hn _))) hp.le
  have hr : 1 ≤ r := by
    have ln : 0 < n := Nat.pos_of_ne_zero fun hz => by simp [hz] at total
    have h := ht 0 ln
    rw [Nat.Ico_zero_eq_range, total] at h
    by_contra! bad
    have : r = 0 := by omega
    simp [this] at h
    linarith
  refine ⟨hr, ?_⟩
  dsimp only
  rw [reindex (fun z => z * logb 2 (1 / z))]
  exact entropy_of_tail_ineq p n r hr hδ h1 nn total ht

/-- **Theorem 9.** There is no list of pieces, rank premise, ordering, or tail hypothesis. -/
theorem spectral_entropy_rank (f : Cube d → ℝ) (hf : f ≠ 0) (X Y : Finset (Cube d))
    {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ d ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)) :
    let r := (tbl f X Y).rank
    1 ≤ r ∧ spectralEntropy f ≤ logb 2 r + (1 / (1 - (2 : ℝ) ^ (-δ)) - 1) +
      logb 2 (exp 1 * (1 / (1 - (2 : ℝ) ^ (-δ)) + 1)) ∧
    spectralEntropy f ≤ logb 2 r + 3 / δ + 2 := by
  let w (u : Cube d) := walsh f u ^ 2
  let e := (Fintype.equivFin (Cube d)).symm
  exact entropy_of_enumeration ((Tuple.sortDesc (w ∘ e)).trans e) w (fun u => sq_nonneg _)
    (spectrum_pos hf) (Tuple.antitone_sortDesc (w ∘ e)) (tbl f X Y).rank hδ h1
    (fun T v hm => tail_rank f X Y T floor hm (sq_nonneg (walsh f v)))

/-- **Corollary 5(a).** The power bound for the actual Walsh support. -/
theorem spectral_support_power (f : Cube d → ℝ) (hf : f ≠ 0) (X Y : Finset (Cube d))
    {δ α : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) (ha : 0 < α)
    (floor : ∀ z, δ * 2 ^ d ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    (high : α * logb 2 (2 * (sp f : ℝ)) ≤ spectralEntropy f) :
    2 * (sp f : ℝ) ≤ (2 : ℝ) ^ ((3 / δ + 2) / α) * ((tbl f X Y).rank : ℝ) ^ (1 / α) := by
  obtain ⟨hr, _, bound⟩ := spectral_entropy_rank f hf X Y hδ h1 floor
  have b := ent_power (L := logb 2 (2 * (sp f : ℝ))) (r := (tbl f X Y).rank)
    (E := 3 / δ + 2) ha (by exact_mod_cast hr) (high.trans (by linarith))
  by_cases zero : sp f = 0
  · rw [zero, Nat.cast_zero, mul_zero]; positivity
  rwa [Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) (by positivity)] at b

end
end AffineCoverRank
