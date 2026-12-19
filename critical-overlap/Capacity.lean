module
public import Packing

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} (p : Source n) (m : Mask n)

/-- On an arbitrary input cylinder, the revealed suffix determines the observation. -/
theorem prefix_compatible_card {f : Bits n → Bits n} (hf : Causal f) (t : Time n) (x : Bits n) :
    ((univ.filter fun y => stamp t y = stamp t x).image (observe m f)).card ≤
      2 ^ (suffixMask m t).card := by
  let I := suffixMask m t
  let restrict := fun (z : Bits n) (i : I) => z i.val
  have hcard : (univ : Finset (I → Bool)).card = 2 ^ I.card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool]
  rw [← hcard]
  refine card_le_card_of_injOn restrict (fun _ _ => mem_univ _) ?_
  intro u hu v hv he
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
  have hyz := (stamp_eq t y z).mp ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
  funext i
  by_cases hi : i ∈ m
  · by_cases ht : i.val < t.val
    · simp [observe, hi, hf t y z hyz i ht]
    · exact congrFun he (⟨i, mem_filter.mpr ⟨hi, ht⟩⟩ : I)
  · simp [observe, hi]

/-- An atomwise reference cap forces all tree-prefix capacity constraints. -/
theorem load_le_of_atom_cap {f : Bits n → Bits n} (hf : Causal f) {w : Bits n → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hc : ∀ y, cell w (observe m f) y ≤ ((2 : ℝ) ^ m.card)⁻¹)
    (x : Bits n) (t : Time n) : load m w x t ≤ 1 := by
  let s := univ.filter fun y => stamp t y = stamp t x
  let g := observe m f
  have hs : ∀ y ∈ s, g y ∈ s.image g := fun y hy => mem_image_of_mem g hy
  have hsum : cell w (stamp t) (stamp t x) ≤ (2 : ℝ) ^ (suffixMask m t).card * (2 ^ m.card)⁻¹ := by
    change ∑ y ∈ s, w y ≤ _
    rw [← sum_fiberwise_of_maps_to hs]
    calc
      _ ≤ ∑ _z ∈ s.image g, ((2 : ℝ) ^ m.card)⁻¹ := by
        refine sum_le_sum fun z _ => le_trans ?_ (hc z)
        have hsub : (s.filter fun y => g y = z) ⊆ (univ.filter fun y => g y = z) :=
          fun y hy => mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hy).2⟩
        exact sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hw y
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast prefix_compatible_card m hf t x
  unfold load
  refine (mul_le_mul_of_nonneg_left hsum (by unfold factor; positivity)).trans ?_
  rw [factor, ← mul_assoc, ← pow_add, suffixMask, card_filter_add_card_filter_not,
    mul_inv_cancel₀ (by positivity)]

/-- Retain the same fraction of every source word in an observation atom. The
retained mass of the atom is exactly its overlap with the uniform reference. -/
theorem exists_packing {f : Bits n → Bits n} (hf : Causal f) :
    ∃ w, feasible p m w ∧ ∑ x, w x = overlap p m f := by
  let g := observe m f
  let c := ((2 : ℝ) ^ m.card)⁻¹
  let r := fun y => min (cell (mass p) g y) c / cell (mass p) g y
  let w := fun x => mass p x * r (g x)
  have hc : 0 ≤ c := by unfold c; positivity
  have hw (x) : 0 ≤ w x := by
    have h := (realized_pos p g x).le
    exact mul_nonneg (mass_pos p x).le (div_nonneg (le_min h hc) h)
  have hmw (x) : w x ≤ mass p x := mul_le_of_le_one_right (mass_pos p x).le
    ((div_le_one (realized_pos p g x)).mpr (min_le_left _ _))
  have hatom (y) : cell w g y = min (cell (mass p) g y) c := by
    calc
      _ = cell (mass p) g y * r y := by
        rw [cell, cell, sum_mul]
        exact sum_congr rfl fun x hx => by rw [show w x = mass p x * r (g x) from rfl,
          (mem_filter.mp hx).2]
      _ = _ := by
        by_cases hz : cell (mass p) g y = 0
        · rw [hz, zero_mul, min_eq_left hc]
        · exact mul_div_cancel₀ _ hz
  refine ⟨w, ⟨hw, hmw, load_le_of_atom_cap m hf hw (fun y => (hatom y).trans_le
    (min_le_right _ _))⟩, ?_⟩
  rw [← sum_fiberwise univ g]
  exact sum_congr rfl fun y _ => hatom y

lemma stamp_mass (t : Time n) (x : Bits n) :
    cell (mass p) (stamp t) (stamp t x) = prefixMass p x t := by
  rw [cell_eq_prob, ← prob_prefix]
  exact congrArg (prob p) (funext fun y => propext (stamp_eq t y x))

lemma exp_score_eq_load (x : Bits n) (t : Time n) :
    Real.exp (score p m x t) = load m (mass p) x t := by
  have hp : 0 < prefixMass p x t := prod_pos fun i _ => p.pos i _
  rw [score, Real.exp_add, Real.exp_log hp, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2),
    load, stamp_mass, factor, mul_comm]

/-- At a high-scoring prefix, any feasible packing occupies at most an `exp (-A)`
fraction of the source mass of the cylinder. -/
lemma cylinder_barrier {w : Bits n → ℝ} (hw : feasible p m w) (A : ℝ) (x : Bits n) (t : Time n)
    (h : A ≤ score p m x t) :
    cell w (stamp t) (stamp t x) ≤ Real.exp (-A) * cell (mass p) (stamp t) (stamp t x) := by
  apply (mul_le_mul_iff_right₀ (show 0 < factor m t by unfold factor; positivity)).mp
  refine (hw.2.2 x t).trans ?_
  have he := Real.one_le_exp_iff.mpr (sub_nonneg.mpr h)
  rw [sub_eq_add_neg, Real.exp_add, exp_score_eq_load, load] at he
  rwa [mul_comm (Real.exp (-A)), ← mul_assoc]

/-- Use a first crossing rather than a maximizing time: this event, unlike the
maximizing-time event, is measurable on a single input prefix. -/
def Crosses (A : ℝ) (t : Time n) (x : Bits n) : Prop :=
  A < score p m x t ∧ ∀ s < t, score p m x s ≤ A

private lemma cross_agrees (A : ℝ) (t : Time n) (x y : Bits n) (h : stamp t x = stamp t y) :
    Crosses p m A t x ↔ Crosses p m A t y := by
  have hs (s : Time n) (hle : s ≤ t) : score p m x s = score p m y s := by
    have hs' : stamp s x = stamp s y := (stamp_eq s x y).mpr fun i hi =>
      (stamp_eq t x y).mp h i (lt_of_lt_of_le hi hle)
    rw [score, score, ← stamp_mass, ← stamp_mass, hs']
  rw [Crosses, Crosses, hs t le_rfl]
  exact and_congr_right fun _ => forall_congr' fun s => forall_congr' fun hst => by
    rw [hs s hst.le]

private lemma cross_partition (A : ℝ) (x : Bits n) (v : ℝ) :
    (if A < peak p m x then v else 0) = ∑ t, if Crosses p m A t x then v else 0 := by
  by_cases h : A < peak p m x
  · let s := univ.filter fun t => A < score p m x t
    have hs : s.Nonempty := ⟨tau p m x, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    let t := s.min' hs
    have ht : Crosses p m A t x := by
      refine ⟨(mem_filter.mp (min'_mem s hs)).2, fun u hu => le_of_not_gt fun ha => ?_⟩
      exact hu.not_ge (min'_le s u (mem_filter.mpr ⟨mem_univ u, ha⟩))
    rw [ite_eq_left h, sum_eq_single_of_mem t (mem_univ t), ite_eq_left ht]
    intro u _ hu
    refine ite_eq_right fun h' => ?_
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · exact h'.1.not_ge (ht.2 u hlt)
    · exact ht.1.not_ge (h'.2 t hgt)
  · rw [ite_eq_right h]
    exact (sum_eq_zero fun t _ => ite_eq_right fun ht => h (ht.1.trans_le (score_le_peak p m x t))).symm

private lemma crossing_residual {w : Bits n → ℝ} (hw : feasible p m w) (A : ℝ) (t : Time n) :
    (∑ x, if Crosses p m A t x then w x - Real.exp (-A) * mass p x else 0) ≤ 0 := by
  have h : ∀ x ∈ (univ : Finset (Bits n)), stamp t x ∈ univ.image (stamp t) :=
    fun x hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_nonpos fun a ha => ?_
  obtain ⟨x, _, rfl⟩ := mem_image.mp ha
  by_cases ht : Crosses p m A t x
  · have he := cylinder_barrier p m hw A x t ht.1.le
    rw [cell, cell, mul_sum] at he
    refine le_trans ?_ (sub_nonpos.mpr he)
    rw [← sum_sub_distrib]
    refine sum_le_sum fun y hy => le_of_eq (ite_eq_left ?_)
    exact (cross_agrees p m A t y x (mem_filter.mp hy).2).mpr ht
  · refine le_of_eq (sum_eq_zero fun y hy => ite_eq_right ?_)
    exact fun h' => ht ((cross_agrees p m A t y x (mem_filter.mp hy).2).mp h')

/-- The disjoint crossing cylinders control the entire high-peak region. -/
theorem feasible_high_mass {w : Bits n → ℝ} (hw : feasible p m w) (A : ℝ) :
    (∑ x, if A < peak p m x then w x else 0) ≤ Real.exp (-A) * prob p (fun x => A < peak p m x) := by
  rw [prob, mul_sum, ← sub_nonpos, ← sum_sub_distrib]
  calc
    _ = ∑ x, ∑ t, if Crosses p m A t x then w x - Real.exp (-A) * mass p x else 0 := by
      refine sum_congr rfl fun x _ => ?_
      rw [← cross_partition]
      by_cases h : A < peak p m x <;> simp [h]
    _ ≤ _ := by rw [sum_comm]; exact sum_nonpos fun t _ => crossing_residual p m hw A t

theorem feasible_barrier {w : Bits n → ℝ} (hw : feasible p m w) (A : ℝ) :
    ∑ x, w x ≤ prob p (fun x => peak p m x ≤ A) + Real.exp (-A) := by
  calc
    _ ≤ prob p (fun x => peak p m x ≤ A) + ∑ x, if A < peak p m x then w x else 0 := by
      rw [prob, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      rcases lt_or_ge A (peak p m x) with h | h
      · simp [h, h.not_ge]
      · simpa [h, h.not_gt] using hw.2.1 x
    _ ≤ _ := add_le_add le_rfl ((feasible_high_mass p m hw A).trans
      (mul_le_of_le_one_right (Real.exp_pos _).le (prob_le_one p _)))

theorem overlap_barrier {f : Bits n → Bits n} (hf : Causal f) (A : ℝ) :
    overlap p m f ≤ prob p (fun x => peak p m x ≤ A) + Real.exp (-A) := by
  obtain ⟨w, hw, he⟩ := exists_packing p m hf
  exact he ▸ feasible_barrier p m hw A

end
end CriticalOverlap
