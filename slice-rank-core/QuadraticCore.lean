module

public import TensorDelete

/-! Small coordinate boxes preserving reoptimized quadratic cover energy. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport
open Classical Module Finset

variable {I F : Type*} [Fintype I] [Nonempty I] [Field F]
  {X Y J : I → Type*} [∀ i, Fintype (X i)]

/-- The minimum over product bases and unit-threshold covers. -/
def quadraticEnergy (T : (∀ i, X i) → F) : ℝ :=
  cost (fun x => x ^ 2)
    (exists_quadratic_minimum (fun i => Pi.basisFun F (X i)) T).choose_spec.choose

theorem quadraticEnergy_attained (T : (∀ i, X i) → F) :
    ∃ (a : ∀ i, Basis (X i) F (X i → F)) (w : ∀ i, X i → ℝ), Covers a T w 1 ∧
      cost (fun x => x ^ 2) w = quadraticEnergy T := by
  let h := exists_quadratic_minimum (fun i => Pi.basisFun F (X i)) T
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1, rfl⟩

theorem quadraticEnergy_nonneg (T : (∀ i, X i) → F) : 0 ≤ quadraticEnergy T := by
  obtain ⟨_, _, _, he⟩ := quadraticEnergy_attained T
  rw [← he]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- A cover with arbitrary basis labels bounds the minimum on any axiswise image. -/
theorem Covers.quadraticEnergy_act_le [∀ i, Fintype (J i)] [∀ i, Fintype (Y i)]
    {a : ∀ i, Basis (J i) F (X i → F)} {T : (∀ i, X i) → F} {w : ∀ i, J i → ℝ}
    (hw : Covers a T w 1) (L : ∀ i, (X i → F) →ₗ[F] (Y i → F)) :
    quadraticEnergy (act L T) ≤ cost (fun x => x ^ 2) w := by
  obtain ⟨b, u, hu, hc⟩ := hw.exists_transport L (fun i => Pi.basisFun F (Y i))
  have hmin := (exists_quadratic_minimum (fun i => Pi.basisFun F (Y i))
    (act L T)).choose_spec.choose_spec.2
  exact (hmin b u hc).trans ((hu.cost_le hw.1 _ (by simp) (fun _ _ => sq_nonneg _)).trans
    (surviving_le _ _ _ hw.1 (fun _ _ => sq_nonneg _)))

theorem Covers.quadraticEnergy_le [∀ i, Fintype (J i)]
    {a : ∀ i, Basis (J i) F (X i → F)} {T : (∀ i, X i) → F} {w : ∀ i, J i → ℝ}
    (hw : Covers a T w 1) : quadraticEnergy T ≤ cost (fun x => x ^ 2) w := by
  simpa only [act_id] using hw.quadraticEnergy_act_le (fun _ => LinearMap.id)

@[simp] theorem quadraticEnergy_zero :
    quadraticEnergy (0 : (∀ i, X i) → F) = 0 := by
  have h : Covers (fun i => Pi.basisFun F (X i)) (0 : (∀ i, X i) → F) 0 1 := by
    exact ⟨le_rfl, fun j hj => False.elim (hj (by simp [coeff]))⟩
  exact le_antisymm (by simpa [cost] using h.quadraticEnergy_le) (quadraticEnergy_nonneg _)

theorem quadraticEnergy_of_isEmpty (T : (∀ i, X i) → F) (i : I) [IsEmpty (X i)] :
    quadraticEnergy T = 0 := by
  have h : T = 0 := funext fun j => isEmptyElim (j i)
  rw [h, quadraticEnergy_zero]

theorem quadraticEnergy_act_le [∀ i, Fintype (Y i)]
    (L : ∀ i, (X i → F) →ₗ[F] (Y i → F)) (T : (∀ i, X i) → F) :
    quadraticEnergy (act L T) ≤ quadraticEnergy T := by
  obtain ⟨_, _, hw, he⟩ := quadraticEnergy_attained T
  exact (hw.quadraticEnergy_act_le L).trans_eq he

theorem quadraticEnergy_restrict_le [∀ i, Fintype (Y i)]
    (f : ∀ i, Y i → X i) (T : (∀ i, X i) → F) :
    quadraticEnergy (fun y : ∀ i, Y i => T (fun i => f i (y i))) ≤ quadraticEnergy T := by
  rw [← act_funLeft]
  exact quadraticEnergy_act_le _ T

theorem quadraticEnergy_relabel [∀ i, Fintype (Y i)]
    (e : ∀ i, Y i ≃ X i) (T : (∀ i, X i) → F) :
    quadraticEnergy (fun y : ∀ i, Y i => T (fun i => e i (y i))) = quadraticEnergy T := by
  apply le_antisymm (quadraticEnergy_restrict_le _ T)
  simpa only [Equiv.apply_symm_apply] using quadraticEnergy_restrict_le
    (fun i => (e i).symm) (fun y : ∀ i, Y i => T (fun i => e i (y i)))

/-- Choose an original slice and reoptimize on the remaining box. -/
theorem quadraticEnergy_deletion (T : (∀ i, X i) → F) (i : I) [Nonempty (X i)] :
    ∃ x : X i, quadraticEnergy (deleteTable T i x) ≤ quadraticEnergy T ∧
      quadraticEnergy T - quadraticEnergy (deleteTable T i x) ≤
        (Fintype.card I : ℝ) * (quadraticEnergy T / Fintype.card (X i)) ^ 2 := by
  obtain ⟨a, w, hw, he⟩ := quadraticEnergy_attained T
  obtain ⟨x, hx⟩ := exists_coordinate_deletion a T hw
    (fun _ _ hv => he.trans_le hv.quadraticEnergy_le) i
  obtain ⟨b, v, hv, he'⟩ := quadraticEnergy_attained (deleteTable T i x)
  refine ⟨x, quadraticEnergy_restrict_le (Y := Retained i x) (fun _ => Subtype.val) T, ?_⟩
  rw [← he, ← he']
  exact hx b v hv

/-- With `n = m + 1`, the loss estimate spends at most the difference
of the reciprocal side charges. The bound also rules out a zero minimum. -/
private theorem reciprocal_step {M N d m n : ℝ} (hp : 0 < M) (hm : 0 < m)
    (hn : n = m + 1) (hd : 0 ≤ d) (hcap : d * M ≤ m)
    (hloss : M - N ≤ d * (M / n) ^ 2) :
    0 < N ∧ 1 / N ≤ 1 / M + (d / m - d / n) := by
  have hn' : 0 < n := by linarith
  have h : (M - N) * n ^ 2 ≤ d * M ^ 2 := by
    rw [div_pow, ← mul_div_assoc] at hloss
    exact (le_div_iff₀ (sq_pos_of_pos hn')).mp hloss
  have hmul : M * m ≤ N * n := by
    apply le_of_mul_le_mul_right _ hn'
    rw [hn] at h ⊢
    nlinarith only [h, mul_le_mul_of_nonneg_right hcap hp.le, hp]
  have hN := pos_of_mul_pos_left ((mul_pos hp hm).trans_le hmul) hn'.le
  refine ⟨hN, ?_⟩
  field_simp
  apply le_of_mul_le_mul_right _ hn'
  subst n
  linarith only [mul_le_mul_of_nonneg_right h hm.le,
    mul_le_mul_of_nonneg_left hmul (mul_nonneg hd hp.le)]

omit [Nonempty I] [Fintype I] in
theorem card_retained_self (i : I) (x : X i) :
    Fintype.card (Retained i x i) = Fintype.card (X i) - 1 := by
  rw [Fintype.card_subtype_compl (fun y => cut i x i = some y)]
  simp [cut]

omit [Nonempty I] [Fintype I] in
theorem card_retained_of_ne {i k : I} (x : X i) (h : k ≠ i) :
    Fintype.card (Retained i x k) = Fintype.card (X k) := by
  simp [Retained, cut, Function.update_of_ne h]

/-- Remaining reciprocal budget on a side of length `n`. -/
private def charge (d : ℝ) (b n : ℕ) : ℝ := d / b - d / (max b n : ℕ)

/-- The sharpened bound retains the charge only on axes actually shortened.
Any prescribed labels of the correct cardinalities can index the box. -/
theorem quadratic_small_box_exact [∀ i, Fintype (Y i)]
    (T : (∀ i, X i) → F) {b : ℕ} (hb : 0 < b) (hM : 0 < quadraticEnergy T)
    (hcap : (Fintype.card I : ℝ) * quadraticEnergy T ≤ b)
    (hY : ∀ i, Fintype.card (Y i) = min b (Fintype.card (X i))) :
    ∃ f : ∀ i, Y i ↪ X i, let S := fun y : ∀ i, Y i => T (fun i => f i (y i))
      0 < quadraticEnergy S ∧ 1 / quadraticEnergy S ≤ 1 / quadraticEnergy T +
        ∑ i, ((Fintype.card I : ℝ) / b -
          (Fintype.card I : ℝ) / (max b (Fintype.card (X i)) : ℕ)) := by
  generalize hsize : (∑ i, Fintype.card (X i)) = size
  induction size using Nat.strong_induction_on generalizing X with
  | ind size ih =>
    by_cases done : ∀ i, Fintype.card (X i) ≤ b
    · let e (i : I) := Fintype.equivOfCardEq ((hY i).trans (min_eq_right (done i)))
      refine ⟨fun i => (e i).toEmbedding, ?_⟩
      dsimp only
      have he := quadraticEnergy_relabel e T
      simpa only [Equiv.toEmbedding_apply, he, max_eq_left (done _), sub_self,
        sum_const_zero, add_zero, le_refl, and_true] using hM
    push Not at done
    obtain ⟨i, hi⟩ := done
    have : Nonempty (X i) := Fintype.card_pos_iff.mp (hb.trans hi)
    obtain ⟨x, hle, hloss⟩ := quadraticEnergy_deletion T i
    let R := Retained i x
    have hcard : Fintype.card (R i) + 1 = Fintype.card (X i) := by
      rw [show Fintype.card (R i) = _ from card_retained_self i x]
      omega
    have hlarge : b ≤ Fintype.card (R i) := by omega
    have hother (k : I) (hk : k ≠ i) : Fintype.card (R k) = Fintype.card (X k) :=
      card_retained_of_ne x hk
    have hsize' : (∑ k, Fintype.card (R k)) < size := by
      rw [← hsize]
      apply sum_lt_sum _ ⟨i, mem_univ _, by omega⟩
      intro k _
      by_cases hk : k = i
      · subst k; omega
      exact (hother k hk).le
    have hY' (k : I) : Fintype.card (Y k) = min b (Fintype.card (R k)) := by
      rw [hY]
      by_cases hk : k = i
      · subst k; rw [min_eq_left hi.le, min_eq_left hlarge]
      rw [hother k hk]
    have hn : (Fintype.card (X i) : ℝ) = (Fintype.card (R i) : ℝ) + 1 := by
      exact_mod_cast hcard.symm
    obtain ⟨hpos, hstep⟩ := reciprocal_step hM (Nat.cast_pos.mpr (hb.trans_le hlarge))
      hn (Nat.cast_nonneg _) (hcap.trans (Nat.cast_le.mpr hlarge)) hloss
    have hcap' := (mul_le_mul_of_nonneg_left hle
      (Nat.cast_nonneg (α := ℝ) (Fintype.card I))).trans hcap
    obtain ⟨f, hf, hrec⟩ := ih _ hsize' (deleteTable T i x) hpos hcap' hY' rfl
    refine ⟨fun k => (f k).trans ⟨Subtype.val, Subtype.val_injective⟩, hf, hrec.trans ?_⟩
    let d := (Fintype.card I : ℝ)
    change 1 / quadraticEnergy (deleteTable T i x) + (∑ k, charge d b (Fintype.card (R k))) ≤
      1 / quadraticEnergy T + ∑ k, charge d b (Fintype.card (X k))
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i, Fintype.sum_eq_add_sum_subtype_ne
      (fun k => charge d b (Fintype.card (X k))) i]
    simp_rw [fun k : {k // k ≠ i} => hother k k.property]
    rw [← add_assoc, ← add_assoc]
    apply add_le_add_left
    unfold charge d
    rw [max_eq_right hlarge, max_eq_right hi.le]
    linarith only [hstep]

/-- Quadratic small-box lemma: a restriction in original coordinates,
with every side exactly the smaller of its old size and the cap. -/
theorem quadratic_small_box (T : (∀ i, X i) → F) {b : ℕ} (hb : 0 < b)
    (hM : 0 < quadraticEnergy T) (hcap : (Fintype.card I : ℝ) * quadraticEnergy T ≤ b) :
    ∃ f : ∀ i, Fin (min b (Fintype.card (X i))) ↪ X i,
      let S := fun y : ∀ i, Fin (min b (Fintype.card (X i))) => T (fun i => f i (y i))
      0 < quadraticEnergy S ∧
        1 / quadraticEnergy S ≤ 1 / quadraticEnergy T + (Fintype.card I : ℝ) ^ 2 / b := by
  obtain ⟨f, hf, hrec⟩ := quadratic_small_box_exact
    (Y := fun i => Fin (min b (Fintype.card (X i)))) T hb hM hcap (fun _ => Fintype.card_fin _)
  refine ⟨f, hf, hrec.trans (add_le_add_right ?_ _)⟩
  calc
    _ ≤ ∑ _ : I, (Fintype.card I : ℝ) / b :=
      sum_le_sum fun _ _ => sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, sq]

end SliceCore.TensorTransport
