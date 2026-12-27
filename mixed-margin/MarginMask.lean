module

public import MarginSolve
public import MarginFrame
public import MarginFlat
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace MixedMargin.Mask

open Finset Gram

/-- Balancing the two exceptional fractions at the chosen row cap. -/
theorem exceptional_fractions {m n K τ d r s : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hk : 0 < K) (ht : τ = √(n / m) / K) (hr : r * τ ≤ d) (hs : s ≤ τ * K ^ 2 * d) :
    r / m ≤ d * K / √(m * n) ∧ s / n ≤ d * K / √(m * n) := by
  have hroot := Real.sqrt_pos_of_pos (mul_pos hm hn)
  have he : √(n / m) * m = √(m * n) := by
    rw [Real.sqrt_div hn.le, Real.sqrt_mul hm.le]
    have hx := Real.sqrt_pos_of_pos hm
    field_simp
    rw [Real.sq_sqrt hm.le]
  constructor
  · rw [div_le_div_iff₀ hm hroot, ← he, ← mul_assoc, mul_assoc d]
    rw [ht, ← mul_div_assoc, div_le_iff₀ hk] at hr
    exact (mul_le_mul_of_nonneg_right hr hm.le).trans_eq (mul_assoc _ _ _)
  · rw [div_le_div_iff₀ hn hroot]
    refine (mul_le_mul_of_nonneg_right hs hroot.le).trans_eq ?_
    rw [ht, ← he]
    have hx := Real.sq_sqrt (div_nonneg hn.le hm.le)
    calc
      _ = d * K * ((√(n / m)) ^ 2 * m) := by field_simp
      _ = _ := by rw [hx, div_mul_cancel₀ _ hm.ne']

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
variable {H G A : I → J → ℝ} {h g α δ σH σG K : ℝ}

omit [Nonempty I] [Nonempty J] in
private theorem centered_zero (hz : Centered H h 0) (i : I) (j : J) : H i j = h := by
  classical
  have hsum := hz (fun k => if k = i then 1 else 0)
  simp at hsum
  have ht := (single_le_sum (s := univ) (f := fun r => (H i r - h) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans hsum
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ht (sq_nonneg _)))

/-- One diagonal and one exceptional column set work simultaneously for
all vectors in the subspace, with no positivity requirement on the scores. -/
theorem restore (U : Submodule ℝ (EuclideanSpace ℝ I))
    (hh : Centered H h σH) (hg : Centered G g σG) (hr : h = α * g)
    (gp : 0 < g) (hd : 0 < δ) (ha : δ ≤ α) (sh : 0 ≤ σH) (sg : 0 ≤ σG)
    (hK : K = (σG + (σH + α * σG) / δ) / g) :
    ∃ (W : I → ℝ) (E : Finset I) (s : Finset J),
      (∀ i, 0 ≤ W i ∧ W i ≤ 1) ∧ (∀ i, i ∉ E → W i = 1) ∧
      (E.card : ℝ) / Fintype.card I ≤ Module.finrank ℝ U * K / √((Fintype.card I : ℝ) * Fintype.card J) ∧
      (s.card : ℝ) / Fintype.card J ≤ Module.finrank ℝ U * K / √((Fintype.card I : ℝ) * Fintype.card J) ∧
      ∀ j, j ∉ s → ∃ w : I → ℝ, (∀ i, α - δ ≤ w i ∧ w i ≤ α + δ) ∧
        ∀ x : U, ∑ i, H i j * (W i * x.val i) = ∑ i, G i j * w i * (W i * x.val i) := by
  classical
  have ha0 := hd.le.trans ha
  have hk0 : 0 ≤ K := by rw [hK]; positivity
  rcases hk0.eq_or_lt with hk | hk
  · have hz : σG + (σH + α * σG) / δ = 0 := by
      have hz := (div_eq_iff gp.ne').mp (hK.symm.trans hk.symm)
      simpa using hz
    have sg0 : σG = 0 := by
      have hp := div_nonneg (add_nonneg sh (mul_nonneg ha0 sg)) hd.le
      linarith only [hp, hz, sg]
    rw [sg0, mul_zero, add_zero, zero_add] at hz
    have sh0 := (div_eq_zero_iff.mp hz).resolve_right hd.ne'
    rw [sh0] at hh
    rw [sg0] at hg
    refine ⟨1, ∅, ∅, fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ => rfl,
      by simp [← hk], by simp [← hk], fun j _ => ⟨fun _ => α,
        fun _ => ⟨sub_le_self _ hd.le, le_add_of_nonneg_right hd.le⟩, fun x => ?_⟩⟩
    refine sum_congr rfl fun i _ => ?_
    rw [centered_zero hh i j, centered_zero hg i j, hr, mul_comm α g]
  let τ := √((Fintype.card J : ℝ) / Fintype.card I) / K
  have ht : 0 < τ := div_pos (Real.sqrt_pos_of_pos (div_pos
    (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos))) hk
  obtain ⟨W, E, hw, he, hc, hb⟩ := Flat.flatten U (ε := fun _ => τ) (fun _ => ht)
  have budget : (E.card : ℝ) * τ ≤ Module.finrank ℝ U := by
    simpa using (le_add_of_nonneg_right (sum_nonneg fun i _ => Leverage.p_nonneg U W i)).trans hb
  obtain ⟨P, hp, hp', hx⟩ := Frame.basis U W
  have cap (i : I) := (hp' i).le.trans (hc i)
  let s := univ.filter fun j => g ≤ √(gramSq P G g j) + √τ * √(∑ u, a P H G α j u ^ 2) / δ
  have dim : Fintype.card (Fin (Module.finrank ℝ (Leverage.image U W))) ≤ Module.finrank ℝ U := by
    rw [Fintype.card_fin]
    exact Submodule.finrank_map_le (Leverage.scale W) U
  have hs : (s.card : ℝ) ≤ τ * K ^ 2 * Module.finrank ℝ U := by
    rw [hK]
    exact (bad_card hp cap hh hg hr ha0 sh sg ht.le hd gp s
      (fun _ hj => (mem_filter.mp hj).2)).trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr dim) (mul_nonneg ht.le (sq_nonneg _)))
  obtain ⟨he', hs'⟩ := exceptional_fractions
    (Nat.cast_pos.mpr (Fintype.card_pos (α := I)))
    (Nat.cast_pos.mpr (Fintype.card_pos (α := J))) hk rfl budget hs
  refine ⟨W, E, s, hw, fun i hi => by simpa [he] using hi, he', hs', fun j hj => ?_⟩
  have good : √(gramSq P G g j) + √τ * √(∑ u, a P H G α j u ^ 2) / δ < g :=
    lt_of_not_ge fun hbad => hj (mem_filter.mpr ⟨mem_univ _, hbad⟩)
  obtain ⟨c, hsolve, hw'⟩ := Solve.good_solution cap hd good
  refine ⟨fun i => α + ∑ v, P i v * c v, fun i => ?_, fun x => ?_⟩
  · obtain ⟨hlo, hhi⟩ := abs_lt.mp (hw' i)
    constructor <;> linarith only [hlo, hhi]
  · obtain ⟨b, hb'⟩ := hx x
    exact Transfer.corrected_moment (fun i => H i j) (fun i => G i j) W x.val P α c b hsolve hb'

/-- Full signed-score comparison, including the zero-norm case. -/
theorem mean_le (U : Submodule ℝ (EuclideanSpace ℝ I))
    (hH : ∀ i j, H i j = 0 ∨ H i j = 1) (hG : ∀ i j, G i j = 0 ∨ G i j = 1)
    (hA : ∀ i j, H i j = 1 → A i j ≤ 1) (hU : ∀ j, WithLp.toLp 2 (fun i => A i j) ∈ U)
    (hh : Centered H h σH) (hg : Centered G g σG) (hr : h = α * g)
    (gp : 0 < g) (hd : 0 < δ) (ha : δ ≤ α) (sh : 0 ≤ σH) (sg : 0 ≤ σG)
    (hK : K = (σG + (σH + α * σG) / δ) / g) :
    (∑ i, ∑ j, H i j * A i j) / ((Fintype.card I : ℝ) * Fintype.card J) ≤
      2 * Module.finrank ℝ U * K / √((Fintype.card I : ℝ) * Fintype.card J) +
      (α + δ) * ((∑ i, ∑ j, G i j * max (A i j) 0) / ((Fintype.card I : ℝ) * Fintype.card J)) := by
  classical
  obtain ⟨W, E, s, hw, hfix, he, hs, hmatch⟩ := restore U hh hg hr gp hd ha sh sg hK
  refine (Transfer.signed_mean_le hH hG hA hw (E := E) (fun i hi => hfix i (mem_compl.mp hi))
    (add_nonneg (hd.le.trans ha) hd.le) (J := s) (fun j hj => ?_)).trans
    (add_le_add ((add_le_add he hs).trans_eq (by ring)) le_rfl)
  obtain ⟨w, hw', hx⟩ := hmatch j (mem_compl.mp hj)
  exact ⟨w, fun i => ⟨(sub_nonneg.mpr ha).trans (hw' i).1, (hw' i).2⟩, hx ⟨_, hU j⟩⟩

/-- At quarter density the loss is forty times dimension times normalized norm. -/
theorem quarter_mean_le (U : Submodule ℝ (EuclideanSpace ℝ I)) {L : ℝ} (hl : 0 ≤ L)
    (hH : ∀ i j, H i j = 0 ∨ H i j = 1) (hG : ∀ i j, G i j = 0 ∨ G i j = 1)
    (hA : ∀ i j, H i j = 1 → A i j ≤ 1) (hU : ∀ j, WithLp.toLp 2 (fun i => A i j) ∈ U)
    (hh : Centered H (1 / 4) (L * √((Fintype.card I : ℝ) * Fintype.card J)))
    (hg : Centered G (1 / 4) (L * √((Fintype.card I : ℝ) * Fintype.card J))) :
    (∑ i, ∑ j, H i j * A i j) / ((Fintype.card I : ℝ) * Fintype.card J) ≤
      40 * Module.finrank ℝ U * L + 3 / 2 * ((∑ i, ∑ j, G i j * max (A i j) 0) /
        ((Fintype.card I : ℝ) * Fintype.card J)) := by
  have hr : 0 < √((Fintype.card I : ℝ) * Fintype.card J) := Real.sqrt_pos_of_pos
    (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos))
  have hs := mul_nonneg hl hr.le
  refine (mean_le U (α := 1) (δ := 1 / 2) hH hG hA hU hh hg (by ring) (by norm_num)
    (by norm_num) (by norm_num) hs hs rfl).trans_eq ?_
  congr 1 <;> field_simp <;> ring

end MixedMargin.Mask
