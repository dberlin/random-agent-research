module

public import FormulaComposition.ParityLift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition

open Finset Real

variable {q m : ℕ}

/-- Independent uniform m-ary coins, one per parity-block input. -/
abbrev Coins (q m : ℕ) := Fin q → Fin m → Fin m

def live (z : Coins q m) : MatrixBits q m := fun j i => decide ((z j i).val < 16)

/-- The fixed bits are fair, independent of each other and of the mask.
`H` picks a minimum realization of each restriction; there is no computational
requirement on that choice. -/
def TalAt (C : ℝ) : Prop :=
  ∀ (q m : ℕ) [NeZero m], 16 ≤ m → ∀ f : Formula (Fin q × Fin m),
    ∃ H : Coins q m → MatrixBits q m → Formula (Fin q × Fin m),
      (∀ z w (x : MatrixBits q m), (H z w).eval (fun p => x p.1 p.2) =
        f.eval (fun p => restrictBits (live z) w x p.1 p.2)) ∧
      expUnif (fun z => expUnif (fun w => ((H z w).leaves : ℝ))) ≤
        C * ((16 / (m : ℝ)) ^ 2 * f.leaves + (16 / (m : ℝ)) * sqrt f.leaves)

/-- Tal, *Shrinkage of De Morgan formulae by spectral techniques*, FOCS 2014,
Theorem 1.1, specialized to `p = 16/m`. -/
def TalShrinkage : Prop := ∃ C : ℝ, 1 ≤ C ∧ TalAt C

private theorem off_mean (hm : 16 ≤ m) :
    expUnif (fun z : Fin m => if z.val < 16 then (0 : ℝ) else 1) ≤ exp (-16 / (m : ℝ)) := by
  let A := univ.filter fun z : Fin m => z.val < 16
  have hA : 16 ≤ A.card := by
    let e (i : Fin 16) : Fin m := ⟨i.val, i.isLt.trans_le hm⟩
    have he : Function.Injective e := fun _ _ h => Fin.ext (congrArg (@Fin.val m) h)
    have hi : univ.image e ⊆ A := by
      intro j hj
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨mem_univ _, i.isLt⟩
    simpa [card_image_of_injective _ he] using card_le_card hi
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have he (z : Fin m) : (if z.val < 16 then (0 : ℝ) else 1) =
      1 - (if z.val < 16 then (1 : ℝ) else 0) := by split <;> norm_num
  refine le_trans ?_ (add_one_le_exp _)
  unfold expUnif
  simp_rw [he]
  rw [sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  change ((m : ℝ) * 1 - A.card) / m ≤ _
  have hh : (16 : ℝ) ≤ A.card := by exact_mod_cast hA
  field_simp
  linarith


private theorem dead_mean (hm : 16 ≤ m) :
    expUnif (fun z : Fin m → Fin m => if ∀ i, ¬(z i).val < 16 then (1 : ℝ) else 0) ≤
      exp (-16) := by
  let f (i : Fin m) : ℝ := if i.val < 16 then 0 else 1
  have he (z : Fin m → Fin m) : (if ∀ i, ¬(z i).val < 16 then (1 : ℝ) else 0) =
      ∏ i, f (z i) := by
    split
    · next h => exact (prod_eq_one fun i _ => ite_eq_right (h i)).symm
    · next h =>
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact (prod_eq_zero (mem_univ i) (show f (z i) = 0 from ite_eq_left hi)).symm
  simp_rw [he]
  rw [expUnif_iid m f]
  have h₀ : 0 ≤ expUnif f := expUnif_nonneg fun i => by unfold f; split <;> norm_num
  refine (pow_le_pow_left₀ h₀ (off_mean hm) m).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  exact le_of_eq (by field_simp)

/-- Exponential moment of the number of killed parity blocks, obtained by
factoring over the blocks and then over the input bits of a single block. -/
theorem killed_moment (hm : 16 ≤ m) :
    expUnif (fun z : Coins q m => exp (((killed (live z)).card : ℝ) / 2)) ≤
      exp ((q : ℝ) / 100) := by
  let : Nonempty (Fin m → Fin m) := ⟨id⟩
  let d (z : Fin m → Fin m) : ℝ := if ∀ i, ¬(z i).val < 16 then 1 else 0
  have hd : expUnif d ≤ exp (-16) := dead_mean hm
  have hsmall : exp (-16) ≤ 1 / 100 := by
    have h : (3 : ℝ) ≤ exp 2 := by linarith [add_one_le_exp (2 : ℝ)]
    have hh := pow_le_pow_left₀ (by norm_num) h 8
    rw [← exp_nat_mul] at hh
    norm_num at hh
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hhalf : exp (1 / 2) ≤ 2 := by
    have h := add_one_le_exp (-(1 / 2 : ℝ))
    rw [exp_neg, inv_eq_one_div, le_div_iff₀ (exp_pos _)] at h
    linarith
  have hblock : expUnif (fun z => exp (d z / 2)) ≤ exp (1 / 100) := by
    have he (z) : exp (d z / 2) ≤ 1 + d z := by
      unfold d; split <;> norm_num; linarith
    refine (expUnif_mono he).trans ?_
    rw [expUnif_add, expUnif_const]
    linarith [add_one_le_exp (1 / 100 : ℝ)]
  have he (z : Coins q m) : exp (((killed (live z)).card : ℝ) / 2) =
      ∏ j, exp (d (z j) / 2) := by
    rw [← exp_sum, ← sum_div]
    unfold d killed live
    rw [sum_boole]
    simp only [decide_eq_false_iff_not]
  simp_rw [he]
  rw [expUnif_iid q (fun z => exp (d z / 2))]
  refine (pow_le_pow_left₀ (expUnif_nonneg fun _ => (exp_pos _).le) hblock q).trans ?_
  rw [← exp_nat_mul, exp_le_exp]; exact le_of_eq (by ring)

/-- The unused random bits in the two full assignments may be swapped. This
proves distribution preservation, including conditional sampling within blocks. -/
theorem restrict_average (σ : MatrixBits q m) (F : MatrixBits q m → ℝ) :
    expUnif (fun w => expUnif fun x => F (restrictBits σ w x)) = expUnif F := by
  let T (p : MatrixBits q m × MatrixBits q m) :=
    (restrictBits σ p.1 p.2, restrictBits σ p.2 p.1)
  have hi : Function.Involutive T := by
    intro p
    apply Prod.ext <;> funext j i <;> cases h : σ j i <;> simp [T, restrictBits, h]
  let e : Equiv.Perm (MatrixBits q m × MatrixBits q m) := ⟨T, T, hi, hi⟩
  have he : (∑ w, ∑ x, F (restrictBits σ w x)) = ∑ w, ∑ _x : MatrixBits q m, F w := by
    rw [← Fintype.sum_prod_type' (fun w x => F (restrictBits σ w x)),
      ← Fintype.sum_prod_type' (fun w (_ : MatrixBits q m) => F w)]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  calc
    _ = expUnif (fun w => expUnif fun _x : MatrixBits q m => F w) := by
      unfold expUnif; simp_rw [← sum_div, he]
    _ = _ := by simp_rw [expUnif_const]

/-- A finite-parameter version of the average-case lift. Bad restrictions
are charged directly to their exponential mask moment or normalized leaf
count. No high-probability strengthening of Tal's theorem is assumed. -/
theorem shrinkage_lift [NeZero m] (hm : 16 ≤ m) (f : Formula (Fin q × Fin m))
    (g : (Fin q → Bool) → ℝ) (hg : ∀ x, |g x| = 1) {L B S : ℝ} (hL : 0 < L) (hB : 0 ≤ B)
    (H : Coins q m → MatrixBits q m → Formula (Fin q × Fin m))
    (he : ∀ z w (x : MatrixBits q m), (H z w).eval (fun p => x p.1 p.2) =
        f.eval (fun p => restrictBits (live z) w x p.1 p.2))
    (hs : expUnif (fun z => expUnif (fun w => ((H z w).leaves : ℝ))) ≤ S)
    (hc : ∀ A : Finset (Fin q), 10 * A.card ≤ q → ∀ c : Fin q → Bool, ∀ ψ : Formula (Fin q),
      (ψ.leaves : ℝ) ≤ L → |overlap (fun x => boolSign (ψ.eval x)) (fun x => g (pin A c x))| ≤ B) :
    |expUnif (fun x : MatrixBits q m => boolSign (f.eval (fun p => x p.1 p.2)) * g (parities x))| ≤
      B + exp (-(q : ℝ) / 25) + S / L := by
  let F (x : MatrixBits q m) := boolSign (f.eval (fun p => x p.1 p.2)) * g (parities x)
  let A (z : Coins q m) := killed (live z)
  let U (z : Coins q m) := exp (-(q : ℝ) / 20) * exp (((A z).card : ℝ) / 2)
  have hu : expUnif U ≤ exp (-(q : ℝ) / 25) := by
    unfold U A
    rw [expUnif_mul]
    refine (mul_le_mul_of_nonneg_left (killed_moment hm) (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]; exact le_of_eq (by ring)
  have bound (z : Coins q m) (w : MatrixBits q m) :
      |expUnif (fun x => F (restrictBits (live z) w x))| ≤
        B + U z + L⁻¹ * ((H z w).leaves : ℝ) := by
    have hu0 : 0 ≤ U z := by unfold U; positivity
    have hl0 : 0 ≤ L⁻¹ * ((H z w).leaves : ℝ) := by positivity
    have ht : |expUnif (fun x => F (restrictBits (live z) w x))| ≤ 1 := by
      have hh : |(Fintype.card (MatrixBits q m) : ℝ)| = Fintype.card (MatrixBits q m) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      rw [expUnif, abs_div, hh, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simp [F, abs_mul, hg]
    by_cases hk : 10 * (A z).card ≤ q
    · by_cases hl : ((H z w).leaves : ℝ) ≤ L
      · refine le_trans ?_ (show B ≤ _ by linarith)
        have hp := parity_lift (live z) w (H z w) g B (fun c ψ hψ =>
          hc _ hk c ψ ((Nat.cast_le.mpr hψ).trans hl))
        simp_rw [he] at hp
        exact hp
      · have h1 : 1 ≤ L⁻¹ * ((H z w).leaves : ℝ) := by
          rw [inv_mul_eq_div, le_div_iff₀ hL, one_mul]; exact (lt_of_not_ge hl).le
        linarith
    · have hkr : (q : ℝ) < 10 * ((A z).card : ℝ) := by exact_mod_cast lt_of_not_ge hk
      have h1 : 1 ≤ U z := by unfold U; rw [← exp_add]; exact one_le_exp (by linarith)
      linarith
  have avg {X : Type} [Fintype X] (a : X → ℝ) : |expUnif a| ≤ expUnif (fun x => |a x|) := by
    have hh : |(Fintype.card X : ℝ)| = Fintype.card X := abs_of_nonneg (Nat.cast_nonneg _)
    rw [expUnif, abs_div, hh]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  have outer (z : Coins q m) : |expUnif F| ≤
      B + U z + L⁻¹ * expUnif (fun w => ((H z w).leaves : ℝ)) := by
    rw [← restrict_average (live z) F]
    refine (avg _).trans ((expUnif_mono (bound z)).trans ?_)
    rw [expUnif_add, expUnif_const, expUnif_mul]
  change |expUnif F| ≤ _
  have hh := expUnif_mono outer
  rw [expUnif_const, expUnif_add, expUnif_add, expUnif_const, expUnif_mul L⁻¹] at hh
  rw [div_eq_inv_mul S L]
  exact hh.trans (add_le_add (add_le_add le_rfl hu) (mul_le_mul_of_nonneg_left hs (by positivity)))

end FormulaComposition
