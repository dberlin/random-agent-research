module

public import PromiseAnnulusOrdinary

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard.Annulus
open Finset
open scoped Classical

variable {G : Type} [Fintype G] {K R : ℕ}

def headSize (K : ℕ) (y : G → ℝ) (i : G) := ⌈8*|y i|⌉₊+K

def load (v : G → ℕ) (u : G → Option (Fin R)) :=
  ∑ i, v i * ((u i).elim 0 Fin.val)

def retain (v : G → ℕ) (K L : ℕ) (y : G → ℝ) (x : G → Fin R) :=
  load v (fun i => bucket (headSize K y i) (x i)) ≤ L

lemma retained_low (v : G → ℕ) (K : ℕ) {L : ℕ} (y : G → ℝ) (x : G → Fin R)
    (low : order v x ≤ L) : retain v K L y x := by
  apply le_trans _ low
  apply sum_le_sum
  intro i _
  apply Nat.mul_le_mul_left
  change (bucket (headSize K y i) (x i)).elim 0 Fin.val ≤ (x i).val
  unfold bucket
  split <;> simp

lemma heads (v : G → ℕ) {d : ℕ} (K : ℕ) (y : G → ℝ) (budget : ∑ i, v i * |y i| ≤ d) :
    ∑ i, v i * headSize K y i ≤ 8*d+(K+1)*(∑ i, v i) := by
  have bound (i) : (headSize K y i:ℝ) ≤ 8*|y i|+(K+1) := by
    rw [headSize,Nat.cast_add]
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*|y i|)]
  have cap : ∑ i, (v i:ℝ)*headSize K y i ≤ 8*d+((K:ℝ)+1)*(∑ i, (v i:ℝ)) := by
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left budget (by norm_num : (0:ℝ) ≤ 8)) le_rfl)
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    exact (mul_le_mul_of_nonneg_left (bound i) (Nat.cast_nonneg (v i))).trans_eq (by ring)
  exact_mod_cast cap

theorem retained_high {v : G → ℕ} {y : G → ℝ} {d L : ℕ} (x : G → Fin R)
    (budget : ∑ i, v i * |y i| ≤ d) (room : (K+1)*(∑ i, v i)+L ≤ 2*d)
    (keep : retain v K L y x) : order v x ≤ 10*d := by
  have bound : order v x ≤ (∑ i, v i * headSize K y i) +
      load v (fun i => bucket (headSize K y i) (x i)) := by
    unfold order load
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    change (x i).val ≤ headSize K y i + (bucket (headSize K y i) (x i)).elim 0 Fin.val
    unfold bucket
    split
    · exact Nat.le_add_left _ _
    rename_i h
    exact (lt_of_not_ge h).le.trans (Nat.le_add_right _ _)
  apply bound.trans
  apply (Nat.add_le_add (heads v K y budget) keep).trans
  omega

lemma priced_to_plain {v : G → ℕ} (p : ∀ i, 1 ≤ v i) (y : G → ℝ) :
    ∑ i, |y i| ≤ ∑ i, v i * |y i| := by
  apply sum_le_sum
  intro i _
  exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast p i)

/-- The inside of each retained base factor is summed as one piece. Its
mass costs 1+O(2⁻ᴷ), even if summing the separate moduli would cost exp d. -/
theorem weighted (v : G → ℕ) (p : ∀ i, 1 ≤ v i) {d : ℕ} (L : ℕ)
    (y t : G → ℝ) (unit : ∀ i, |t i| ≤ 1)
    (budget : ∑ i, v i * |y i| ≤ d) (size : 8*d+K ≤ R) :
    ‖partialSum (R:=R) (retain v K L y) y t - phase y t‖ ≤ inflation K (Fintype.card G) := by
  have cheap := (priced_to_plain p y).trans budget
  have fit (i : G) : headSize K y i ≤ R := by
    have h := (single_le_sum (f:=fun j => |y j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans cheap
    have cap : ⌈8*|y i|⌉₊ ≤ 8*d := Nat.ceil_le.mpr (by push_cast; linarith only [h])
    exact (Nat.add_le_add cap le_rfl).trans size
  have cut (i : G) : 8*|y i|+K ≤ (headSize K y i:ℝ) := by
    rw [headSize,Nat.cast_add]
    exact add_le_add (Nat.le_ceil _) le_rfl
  exact mask y t unit (headSize K y) fit cut (fun u => load v u ≤ L) (by simp [load])

end PartialComposition.PromiseGuard.Annulus
