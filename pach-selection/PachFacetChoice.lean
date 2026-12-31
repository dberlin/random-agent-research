module

public import Mathlib

@[expose] public section
noncomputable section
namespace PachSelection
open Finset

/-- `n+2` facets. The diagonal of `x` is unused. -/
structure FacetWeights (n : ℕ) where
  w : Fin (n+2) → ℝ
  x : Fin (n+2) → Fin (n+2) → ℝ
  pos : ∀ i, 0 < w i
  mass : ∑ i, w i = 1
  symm : ∀ i j, x i j = x j i
  dependence : ∀ i, ∑ j ∈ univ.erase i, w j * x i j = w i

namespace FacetWeights
variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

/-- Dot the positive dependence of unit normals with each normal, separating
its diagonal contribution before changing the sign of the correlations. -/
theorem normal_row {k : ℕ} (u : ι → Fin k → ℝ) (w : ι → ℝ)
    (hu : ∀ i, u i ⬝ᵥ u i = 1) (hw : ∑ j, w j • u j = 0) (i : ι) :
    ∑ j ∈ univ.erase i, w j * (-(u i ⬝ᵥ u j)) = w i := by
  have h : (∑ j, w j * (-(u i ⬝ᵥ u j))) = 0 := by
    simp only [mul_neg, sum_neg_distrib, dotProduct, mul_sum]
    rw [sum_comm]
    have hz (l : Fin k) : ∑ j, w j * u j l = 0 := by
      simpa [sum_apply] using congrFun hw l
    have he (l : Fin k) : (∑ j, w j * (u i l * u j l)) = 0 := by
      rw [show (∑ j, w j * (u i l * u j l)) = u i l * ∑ j, w j * u j l by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring, hz, mul_zero]
    simp [he]
  rw [← sum_erase_add _ _ (mem_univ i), hu] at h
  linarith

def ofNormals {k : ℕ} (u : ι → Fin k → ℝ) (w : ι → ℝ)
    (hu : ∀ i, u i ⬝ᵥ u i = 1) (hw : ∑ j, w j • u j = 0)
    (hp : ∀ i, 0 < w i) (hm : ∑ i, w i = 1) : FacetWeights n where
  x i j := -(u i ⬝ᵥ u j)
  w := w
  pos := hp
  mass := hm
  symm i j := by rw [dotProduct_comm]
  dependence := normal_row u w hu hw

def s (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
def y (i : ι) := (1 + s n) * (F.w i - 1 / ((n : ℝ) + 2))
def H (i j : ι) := if i = j then 0 else F.x i j - s n
def d (i : ι) := max 0 (-F.y i)
def W (I : Finset ι) := ∑ i ∈ I, F.w i
def Y (I : Finset ι) := ∑ i ∈ I, F.y i
def D (I : Finset ι) := ∑ i ∈ I, F.d i
def V (I : Finset ι) := ∑ i ∈ I, F.w i * F.y i
def S (I : Finset ι) := (∑ i ∈ I, ∑ j ∈ I, F.H i j) / 2
def B (I : Finset ι) := (∑ i ∈ I, ∑ j ∈ I, max 0 (F.H i j)) / 2
/-- The unordered sum of `(w i + w j) H i j`, written with oriented edges. -/
def internal (I : Finset ι) := ∑ i ∈ I, ∑ j ∈ I, F.w j * F.H i j

def edgeMax (f : ι → ι → ℝ) : ℝ :=
  (univ : Finset ι).offDiag.sup' (by exact ⟨(0,1), by simp⟩) (fun e => f e.1 e.2)

theorem edge_le (f : ι → ι → ℝ) {i j : ι} (h : i ≠ j) : f i j ≤ edgeMax f :=
  le_sup' (fun e : ι × ι => f e.1 e.2) (show (i,j) ∈ (univ : Finset ι).offDiag by simp [h])

theorem edge_attained (f : ι → ι → ℝ) : ∃ i j, i ≠ j ∧ f i j = edgeMax f := by
  unfold edgeMax
  obtain ⟨⟨i,j⟩, hm, he⟩ := exists_mem_eq_sup'
    (show (univ : Finset ι).offDiag.Nonempty from ⟨(0,1), by simp⟩) (fun e => f e.1 e.2)
  exact ⟨i,j, (mem_offDiag.mp hm).2.2, he.symm⟩

def M := edgeMax F.x
def U := univ.sup' univ_nonempty F.y
def P (a : ℝ) := edgeMax (fun i j => F.H i j + a * (F.y i + F.y j))

theorem H_symm (i j : ι) : F.H i j = F.H j i := by
  simp only [H, F.symm i j, eq_comm (a := i) (b := j)]

theorem y_eq (i : ι) : F.y i = F.w i - (1 - F.w i) * s n := by
  unfold y s
  field_simp
  ring

theorem erase_sum (f : ι → ℝ) (i : ι) : ∑ j ∈ univ.erase i, f j = (∑ j, f j) - f i := by
  exact eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ i))

theorem row (i : ι) : ∑ j ∈ univ.erase i, F.w j * F.H i j = F.y i := by
  calc
    _ = ∑ j ∈ univ.erase i, (F.w j * F.x i j - F.w j * s n) := by
      refine sum_congr rfl fun j hj => ?_
      rw [H, ite_eq_right (ne_of_mem_erase hj).symm, mul_sub]
    _ = _ := by rw [sum_sub_distrib, F.dependence, ← sum_mul, erase_sum, F.mass, F.y_eq]

theorem row_full (i : ι) : ∑ j, F.w j * F.H i j = F.y i := by
  rw [← sum_erase_add _ _ (mem_univ i), F.row]
  simp [H]

theorem centered : ∑ i, F.y i = 0 := by
  simp only [y, ← mul_sum, sum_sub_distrib, F.mass, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
  field_simp
  ring

theorem variance : (1 + s n) * F.V univ = ∑ i, F.y i ^ 2 := by
  have h := congrArg (fun z : ℝ => ((1 + s n) / ((n : ℝ) + 2)) * z) F.centered
  rw [mul_zero] at h
  rw [← add_zero (∑ i, F.y i ^ 2), ← h, V, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold y
  ring

theorem V_nonneg : 0 ≤ F.V univ := by
  have hs : 0 < 1 + s n := by unfold s; positivity
  apply nonneg_of_mul_nonneg_right _ hs
  rw [F.variance]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem y_le (i : ι) : F.y i ≤ F.U := le_sup' F.y (mem_univ i)

theorem U_nonneg : 0 ≤ F.U := by
  calc
    _ ≤ F.V univ := F.V_nonneg
    _ ≤ ∑ i, F.w i * F.U := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (F.y_le i) (F.pos i).le
    _ = _ := by rw [← sum_mul, F.mass, one_mul]

theorem weight_lt (i : ι) : F.w i < 1 := by
  obtain ⟨j,hj⟩ := exists_ne i
  have h := sum_pos (s := univ.erase i) (fun k _ => F.pos k) ⟨j, by simp [hj]⟩
  rw [erase_sum, F.mass] at h
  exact sub_pos.mp h

theorem weight_row (i : ι) : F.w i ≤ (1 - F.w i) * F.M := by
  calc
    _ = _ := (F.dependence i).symm
    _ ≤ ∑ j ∈ univ.erase i, F.w j * F.M := sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (edge_le F.x (ne_of_mem_erase hj).symm) (F.pos j).le
    _ = _ := by rw [← sum_mul, erase_sum, F.mass]

theorem s_le : s n ≤ F.M := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty F.y
  have h := F.U_nonneg
  unfold U at h
  rw [hi, F.y_eq] at h
  exact le_of_mul_le_mul_left (by linarith [F.weight_row i]) (sub_pos.mpr (F.weight_lt i))

theorem M_pos : 0 < F.M := lt_of_lt_of_le (by unfold s; positivity) F.s_le

theorem weight_bound (i : ι) : F.w i ≤ F.M / (1 + F.M) := by
  have hm := F.M_pos
  apply (le_div_iff₀ (by positivity : 0 < 1 + F.M)).2
  linarith [F.weight_row i]

theorem weight_le (i : ι) : F.w i ≤ F.M := by
  nlinarith [F.weight_row i, mul_pos (F.pos i) F.M_pos]

theorem uniform_of_U_zero (h : F.U = 0) (i : ι) : F.w i = 1 / ((n : ℝ) + 2) := by
  have hy : F.y i = 0 := by
    refine le_antisymm ((F.y_le i).trans h.le) ?_
    have hsum := sum_nonpos (s := univ.erase i) (fun j _ => (F.y_le j).trans h.le)
    rw [erase_sum, F.centered] at hsum
    linarith
  have hp : 0 < 1 + s n := by unfold s; positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hp.ne')

theorem U_zero_iff : F.U = 0 ↔ ∀ i, F.w i = 1 / ((n : ℝ) + 2) := by
  refine ⟨F.uniform_of_U_zero, fun hw => le_antisymm ?_ F.U_nonneg⟩
  unfold U
  exact sup'_le _ _ (fun i _ => by simp [y, hw])

theorem positive_edge (hu : F.U = 0) (hn : ∃ i j, i ≠ j ∧ F.x i j ≠ s n) :
    ∃ i j, i ≠ j ∧ 0 < F.H i j := by
  obtain ⟨i,j,hij,hx⟩ := hn
  by_contra! h
  have hy : F.y i = 0 := by simp [y, F.uniform_of_U_zero hu]
  have hj : F.H i j ≠ 0 := by rw [H, ite_eq_right hij]; exact sub_ne_zero.mpr hx
  have ht := sum_neg' (s := univ.erase i) (f := fun k => F.w k * F.H i k)
    (fun k hk => mul_nonpos_of_nonneg_of_nonpos (F.pos k).le (h i k (ne_of_mem_erase hk).symm))
    ⟨j, by simp [hij.symm], mul_neg_of_pos_of_neg (F.pos j) (lt_of_le_of_ne (h i j hij) hj)⟩
  rw [F.row, hy] at ht
  exact lt_irrefl _ ht

def coeff (a t : ℝ) := a + (1 - a * t) / (1 - t)

theorem start_at (a : ℝ) (ha : 0 ≤ a) (i : ι) : coeff a (F.w i) * F.y i ≤ F.P a := by
  have h := sum_le_sum (s := univ.erase i) (fun j hj => mul_le_mul_of_nonneg_left
    (edge_le (fun k l => F.H k l + a * (F.y k + F.y l)) (ne_of_mem_erase hj).symm) (F.pos j).le)
  change (∑ j ∈ univ.erase i, F.w j * (F.H i j + a * (F.y i + F.y j))) ≤
    ∑ j ∈ univ.erase i, F.w j * F.P a at h
  simp only [mul_add, ← mul_assoc, sum_add_distrib] at h
  rw [F.row, ← sum_mul, ← sum_mul, ← sum_mul, erase_sum, F.mass] at h
  have e : (∑ j ∈ univ.erase i, F.w j * a * F.y j) = a * (F.V univ - F.w i * F.y i) := by
    unfold V
    rw [← erase_sum (fun j => F.w j * F.y j) i, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [e] at h
  unfold coeff
  rw [add_mul, div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ (sub_pos.mpr (F.weight_lt i))]
  linarith only [h, mul_nonneg ha F.V_nonneg]

theorem start_bound (a : ℝ) (ha : 1 ≤ a) (hm : F.M < 1) : coeff a F.M * F.U ≤ F.P a := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty F.y
  have hi' : F.U = F.y i := hi
  refine le_trans (b := coeff a (F.w i) * F.U) (mul_le_mul_of_nonneg_right ?_ F.U_nonneg) ?_
  · unfold coeff
    apply add_le_add_right
    rw [div_le_div_iff₀ (sub_pos.mpr hm) (sub_pos.mpr (F.weight_lt i))]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (F.weight_le i))]
  · rw [hi']
    exact F.start_at a (by linarith) i

theorem start_positive (a : ℝ) (ha : 1 ≤ a) (hm : F.M < 1) (hc : 0 < coeff a F.M)
    (hn : ∃ i j, i ≠ j ∧ F.x i j ≠ s n) : 0 < F.P a := by
  rcases F.U_nonneg.eq_or_lt with h | h
  · obtain ⟨i,j,hij,hp⟩ := F.positive_edge h.symm hn
    refine lt_of_lt_of_le ?_ (edge_le (fun k l => F.H k l + a * (F.y k + F.y l)) hij)
    simpa [y, F.uniform_of_U_zero h.symm] using hp
  · exact (mul_pos hc h).trans_le (F.start_bound a ha hm)

theorem d_nonneg (i : ι) : 0 ≤ F.d i := le_max_left _ _

theorem D_nonneg (I : Finset ι) : 0 ≤ F.D I := sum_nonneg fun i _ => F.d_nonneg i

theorem positive_parts (I : Finset ι) : F.Y I + F.D I ≤ I.card * F.U := by
  unfold Y D
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ _i ∈ I, F.U := sum_le_sum fun i _ => by
      unfold d
      rcases le_total 0 (-F.y i) with h | h
      · rw [max_eq_right h, add_neg_cancel]
        exact F.U_nonneg
      · rw [max_eq_left h, add_zero]
        exact F.y_le i
    _ = _ := by simp

theorem B_bound (I : Finset ι) (a : ℝ) (ha : 0 ≤ a) (hp : 0 ≤ F.P a) :
    F.B I ≤ I.card * ((I.card : ℝ) - 1) / 2 * F.P a +
      ((I.card : ℝ) - 1) * a * F.D I := by
  have he (i j : ι) (hij : i ≠ j) :
      max 0 (F.H i j) ≤ F.P a + a * (F.d i + F.d j) := by
    refine max_le (add_nonneg hp (mul_nonneg ha (add_nonneg (F.d_nonneg i) (F.d_nonneg j)))) ?_
    have h : F.H i j + a * (F.y i + F.y j) ≤ F.P a :=
      edge_le (fun k l => F.H k l + a * (F.y k + F.y l)) hij
    have hd (k : ι) : -F.y k ≤ F.d k := le_max_right _ _
    linarith only [h, mul_le_mul_of_nonneg_left (add_le_add (hd i) (hd j)) ha]
  have hr (i : ι) (hi : i ∈ I) :
      (∑ j ∈ I, max 0 (F.H i j)) ≤
        ((I.card : ℝ) - 1) * F.P a + a * (((I.card : ℝ) - 2) * F.d i + F.D I) := by
    have hd := sum_erase_add I F.d hi
    have hc : ((I.erase i).card : ℝ) = I.card - (1 : ℝ) := by
      rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr ⟨i,hi⟩), Nat.cast_one]
    calc
      _ = ∑ j ∈ I.erase i, max 0 (F.H i j) := by
        rw [← sum_erase_add _ _ hi]
        simp [H]
      _ ≤ ∑ j ∈ I.erase i, (F.P a + a * (F.d i + F.d j)) :=
        sum_le_sum fun j hj => he i j (ne_of_mem_erase hj).symm
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, sum_const,
          nsmul_eq_mul, nsmul_eq_mul, hc, eq_sub_of_add_eq hd]
        unfold D
        ring
  unfold B
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  refine (sum_le_sum hr).trans_eq ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib,
    ← mul_sum, sum_const, nsmul_eq_mul]
  unfold D
  ring

theorem internal_bound (I : Finset ι) : F.internal I ≤ 2 * F.M * F.B I := by
  unfold internal B
  rw [show ∀ z : ℝ, 2 * F.M * (z / 2) = F.M * z from fun z => by ring, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (le_max_right _ _) (F.pos j).le).trans
    (mul_le_mul_of_nonneg_right (F.weight_le j) (le_max_left _ _))

def score (a : ℝ) (I : Finset ι) := F.S I + a * F.Y I

theorem score_insert (I : Finset ι) (j : ι) (hj : j ∉ I) (b e : ℝ) :
    F.score b (insert j I) - F.score (b + 1 + e) I =
      (∑ i ∈ I, F.H i j) + b * F.y j - (1 + e) * F.Y I := by
  unfold score S Y
  rw [sum_insert hj, sum_insert hj, sum_insert hj]
  simp only [sum_insert hj, sum_add_distrib, show F.H j j = 0 by simp [H]]
  rw [show (∑ i ∈ I, F.H j i) = ∑ i ∈ I, F.H i j from
    sum_congr rfl fun i _ => F.H_symm j i]
  ring

theorem cut (I : Finset ι) (f : ι → ℝ) : ∑ j ∈ Iᶜ, f j = (∑ j, f j) - ∑ j ∈ I, f j :=
  eq_sub_of_add_eq (sum_compl_add_sum I f)

theorem average_identity (I : Finset ι) (b e : ℝ) :
    (∑ j ∈ Iᶜ, F.w j * (F.score b (insert j I) - F.score (b + 1 + e) I)) =
      F.Y I + b * (F.V univ - F.V I) - F.internal I -
        (1 - F.W I) * ((1 + e) * F.Y I) := by
  have h : (∑ j ∈ Iᶜ, F.w j * ∑ i ∈ I, F.H i j) = F.Y I - F.internal I := by
    simp only [mul_sum]
    rw [sum_comm]
    unfold Y internal
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [cut, F.row_full]
  calc
    _ = ∑ j ∈ Iᶜ, (F.w j * (∑ i ∈ I, F.H i j) + b * (F.w j * F.y j) -
        F.w j * ((1 + e) * F.Y I)) := by
      refine sum_congr rfl fun j hj => ?_
      rw [F.score_insert I j (mem_compl.mp hj)]
      ring
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, h, ← mul_sum, ← sum_mul, cut, cut, F.mass]
      unfold V W
      ring

theorem W_bound (I : Finset ι) : F.W I ≤ I.card * F.M := by
  simpa [W] using sum_le_sum (s := I) (fun i _ => F.weight_le i)

theorem V_bound (I : Finset ι) : F.V I ≤ I.card * F.M * F.U := by
  calc
    _ ≤ ∑ i ∈ I, F.w i * F.U := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (F.y_le i) (F.pos i).le
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (F.W_bound I) F.U_nonneg

def average (I : Finset ι) (b e : ℝ) :=
  (1 / (1 - F.W I) - 1 - e) * F.Y I +
    (b * (F.V univ - F.V I) - F.internal I) / (1 - F.W I)

theorem maximizing_step (I : Finset ι) (b e : ℝ) (hw : F.W I < 1) :
    ∃ j ∉ I, (∀ k ∉ I, F.score b (insert k I) ≤ F.score b (insert j I)) ∧
      F.average I b e ≤ F.score b (insert j I) - F.score (b + 1 + e) I := by
  have hw' : (∑ j ∈ Iᶜ, F.w j) = 1 - F.W I := by rw [cut, F.mass]; rfl
  have hne : Iᶜ.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hw'
    linarith
  obtain ⟨j,hj,hm⟩ := exists_max_image Iᶜ (fun k => F.score b (insert k I)) hne
  refine ⟨j, mem_compl.mp hj, fun k hk => hm k (mem_compl.mpr hk), ?_⟩
  have hsum : (∑ k ∈ Iᶜ, F.w k * (F.score b (insert k I) - F.score (b + 1 + e) I)) ≤
      ∑ k ∈ Iᶜ, F.w k * (F.score b (insert j I) - F.score (b + 1 + e) I) :=
    sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (by linarith only [hm k hk]) (F.pos k).le
  rw [F.average_identity, ← sum_mul, hw'] at hsum
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hw)
  refine le_trans (le_of_eq ?_) hsum
  unfold average
  have ht := (sub_pos.mpr hw).ne'
  field_simp
  ring

def increment (r a b e t : ℝ) :=
  -(e * r + b * r * F.M / (1 - r * F.M)) * F.U -
    r * (r - 1) * F.M / (1 - r * F.M) * F.P a +
    (e - (r * F.M + 2 * F.M * (r - 1) * a) / (1 - r * F.M)) * t

theorem average_bound (I : Finset ι) (a b e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ e) (hp : 0 ≤ F.P a) (hm : I.card * F.M < 1) :
    F.increment I.card a b e (F.D I) ≤ F.average I b e := by
  let r : ℝ := I.card
  let C := r * (r - 1) / 2 * F.P a + (r - 1) * a * F.D I
  let L := r * F.M * F.D I + b * (r * F.M * F.U) + 2 * F.M * C
  have hw := F.W_bound I
  have hwp : 0 ≤ F.W I := sum_nonneg fun i _ => (F.pos i).le
  have hw1 := sub_pos.mpr (hw.trans_lt hm)
  have ht := sub_pos.mpr hm
  have hc : F.B I ≤ C := F.B_bound I a ha hp
  have hc0 : 0 ≤ C := le_trans (by unfold B; positivity) hc
  have hu := F.U_nonneg
  have hd := F.D_nonneg I
  have hM := F.M_pos
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hl : 0 ≤ L := by unfold L; positivity
  have hY : 0 ≤ F.Y I + F.D I := by
    unfold Y D
    rw [← sum_add_distrib]
    exact sum_nonneg fun i _ => by linarith [show -F.y i ≤ F.d i from le_max_right _ _]
  have hn : -L ≤ F.W I * F.Y I + b * (F.V univ - F.V I) - F.internal I := by
    have h1 := mul_nonneg hwp hY
    have h2 := mul_le_mul_of_nonneg_right hw hd
    have h3 := mul_le_mul_of_nonneg_left (F.V_bound I) hb
    have h4 := (F.internal_bound I).trans (mul_le_mul_of_nonneg_left hc (by positivity))
    unfold L r
    linarith only [h1,h2,h3,h4,mul_nonneg hb F.V_nonneg]
  calc
    _ = -e * (r * F.U - F.D I) + -L / (1 - r * F.M) := by
      unfold increment L C r
      ring
    _ ≤ -e * F.Y I + (F.W I * F.Y I + b * (F.V univ - F.V I) - F.internal I) /
        (1 - F.W I) := by
      apply add_le_add
      · exact mul_le_mul_of_nonpos_left (le_sub_iff_add_le.mpr (F.positive_parts I)) (neg_nonpos.mpr he)
      · rw [neg_div]
        have hden : 1 - r * F.M ≤ 1 - F.W I := by unfold r; linarith only [hw]
        refine le_trans (neg_le_neg (div_le_div_of_nonneg_left hl ht hden)) ?_
        rw [← neg_div]
        exact div_le_div_of_nonneg_right hn hw1.le
    _ = _ := by
      unfold average
      field_simp
      ring

theorem extension (I : Finset ι) (a b e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ e) (hp : 0 ≤ F.P a) (hm : I.card * F.M < 1) :
    ∃ j ∉ I, (∀ k ∉ I, F.score b (insert k I) ≤ F.score b (insert j I)) ∧
      F.increment I.card a b e (F.D I) ≤ F.score b (insert j I) - F.score (b + 1 + e) I := by
  obtain ⟨j,hj,hmax,h⟩ := F.maximizing_step I b e ((F.W_bound I).trans_lt hm)
  exact ⟨j,hj,hmax,(F.average_bound I a b e ha hb he hp hm).trans h⟩

def a (q : ℕ) (e : ℝ) (r : ℕ) : ℝ := ((q : ℝ) - r) * (1 + e) + 1/5

theorem pair_start (t : ℝ) : ∃ I : Finset ι, I.card = 2 ∧ F.score t I = F.P t := by
  obtain ⟨i,j,hij,h⟩ := edge_attained (fun k l => F.H k l + t * (F.y k + F.y l))
  refine ⟨{i,j}, by simp [hij], ?_⟩
  unfold P
  rw [← h]
  simp only [score, S, Y, sum_insert (show i ∉ ({j} : Finset ι) by simp [hij]),
    sum_singleton, F.H_symm j i, show F.H i i = 0 by simp [H], show F.H j j = 0 by simp [H]]
  ring

/-- A path retains the negative-part payment of each actual intermediate set. -/
theorem selection (q : ℕ) (hq : 4 ≤ q) (e : ℝ) (he : 0 < e)
    (hm : ((q : ℝ) - 1) * F.M < 1) (hc : 0 < coeff (a q e 2) F.M)
    (hn : ∃ i j, i ≠ j ∧ F.x i j ≠ s n) :
    0 < F.P (a q e 2) ∧ ∃ I : ℕ → Finset ι,
      (∀ r, 2 ≤ r → r ≤ q → (I r).card = r) ∧
      F.score (a q e 2) (I 2) = F.P (a q e 2) ∧
      (∀ r, 2 ≤ r → r < q → ∃ j ∉ I r, I (r+1) = insert j (I r) ∧
        (∀ k ∉ I r, F.score (a q e (r+1)) (insert k (I r)) ≤ F.score (a q e (r+1)) (I (r+1)))) ∧
      F.P (a q e 2) + (∑ r ∈ Ico 2 q,
        F.increment r (a q e 2) (a q e (r+1)) e (F.D (I r))) ≤
        F.S (I q) + 1/5 * F.Y (I q) := by
  have hq' : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have ha : 1 ≤ a q e 2 := by unfold a; push_cast; nlinarith
  have hM : F.M < 1 := by nlinarith [F.M_pos]
  have hp := F.start_positive _ ha hM hc hn
  obtain ⟨J,hJ,hJ'⟩ := F.pair_start (a q e 2)
  let nextSet (r : ℕ) (I : Finset ι) : Finset ι :=
    if h : Iᶜ.Nonempty then insert (exists_max_image Iᶜ
      (fun j => F.score (a q e (r+1)) (insert j I)) h).choose I else I
  let I (r : ℕ) : Finset ι := Nat.rec (motive := fun _ => Finset ι) J (fun t K => nextSet (t+2) K) (r-2)
  have h2 : I 2 = J := rfl
  have step (r : ℕ) (hr : 2 ≤ r) (hrq : r < q) (hcard : (I r).card = r) :
      (∃ j ∉ I r, I (r+1) = insert j (I r) ∧
        (∀ k ∉ I r, F.score (a q e (r+1)) (insert k (I r)) ≤ F.score (a q e (r+1)) (I (r+1)))) ∧
      F.increment r (a q e 2) (a q e (r+1)) e (F.D (I r)) ≤
        F.score (a q e (r+1)) (I (r+1)) - F.score (a q e r) (I r) := by
    have hr' : (r : ℝ) + 1 ≤ q := by exact_mod_cast hrq
    have hb : 0 ≤ a q e (r+1) := by unfold a; push_cast; nlinarith
    have hmr : ((I r).card : ℝ) * F.M < 1 := by rw [hcard]; nlinarith [F.M_pos]
    obtain ⟨j,hj,_,hinc⟩ := F.extension (I r) _ _ _ (by linarith : 0 ≤ a q e 2) hb he.le hp.le hmr
    have hne : (I r)ᶜ.Nonempty := ⟨j,mem_compl.mpr hj⟩
    have hrec : I (r+1) = nextSet r (I r) := by
      unfold I
      rw [show r + 1 - 2 = (r - 2) + 1 by omega]
      change nextSet (r - 2 + 2) (I r) = nextSet r (I r)
      rw [Nat.sub_add_cancel hr]
    let Hm := exists_max_image (I r)ᶜ (fun k => F.score (a q e (r+1)) (insert k (I r))) hne
    have heq : I (r+1) = insert Hm.choose (I r) := by
      rw [hrec]
      unfold nextSet
      split
      · rfl
      · contradiction
    have hmax (k) (hk : k ∉ I r) :
        F.score (a q e (r+1)) (insert k (I r)) ≤ F.score (a q e (r+1)) (I (r+1)) := by
      rw [heq]
      exact Hm.choose_spec.2 k (mem_compl.mpr hk)
    refine ⟨⟨_,mem_compl.mp Hm.choose_spec.1,heq,hmax⟩,?_⟩
    rw [hcard, show a q e (r+1) + 1 + e = a q e r by unfold a; push_cast; ring] at hinc
    linarith only [hinc,hmax j hj]
  have cards (r : ℕ) (hr : 2 ≤ r) (hrq : r ≤ q) : (I r).card = r := by
    induction r, hr using Nat.le_induction with
    | base => exact hJ
    | succ r hr ih =>
      have h := ih (by omega)
      obtain ⟨j,hj,hj',_⟩ := (step r hr hrq h).1
      rw [hj', card_insert_of_notMem hj, h]
  refine ⟨hp,I,cards,hJ',fun r hr hrq => (step r hr hrq (cards r hr hrq.le)).1,?_⟩
  have total (m : ℕ) (h : 2 ≤ m) (hmq : m ≤ q) :
      F.P (a q e 2) + (∑ r ∈ Ico 2 m,
        F.increment r (a q e 2) (a q e (r+1)) e (F.D (I r))) ≤ F.score (a q e m) (I m) := by
    induction m, h using Nat.le_induction with
    | base => simp [h2,hJ']
    | succ r hr ih =>
      rw [sum_Ico_succ_top hr]
      linarith only [ih (by omega), (step r hr hmq (cards r hr (by omega))).2]
  have ht := total q (by omega) le_rfl
  rw [show a q e q = 1/5 by simp [a]] at ht
  exact ht

#print axioms normal_row
#print axioms U_zero_iff
#print axioms row
#print axioms variance
#print axioms weight_bound
#print axioms s_le
#print axioms uniform_of_U_zero
#print axioms positive_edge
#print axioms start_bound
#print axioms start_positive
#print axioms B_bound
#print axioms average_identity
#print axioms extension
#print axioms selection

end FacetWeights
end PachSelection
