module

public import FormulaComposition.CountSeven
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real FormulaComposition.Count
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι]

abbrev Mask (ι : Type) := ι → ι → Option Bool
abbrev Row (ι : Type) := ι → Bool
abbrev Part (ι : Type) := ι → Option Bool

def paints (M : Mask ι) : ℕ → Finset (Part ι)
  | 0 => {fun _ => none}
  | n+1 => paints M n ∪ ((univ ×ˢ paints M n).image fun a : (ι × Bool) × Part ι =>
    fun i => (M i a.1.1).elim (a.2 i) fun v => some (xor v a.1.2))

theorem paints_card (M : Mask ι) (n : ℕ) :
    (paints M n).card ≤ (1 + Fintype.card ι * 2) ^ n := by
  induction n with
  | zero => simp [paints]
  | succ n ih =>
    rw [paints,pow_succ',add_mul,one_mul]
    refine (card_union_le _ _).trans (Nat.add_le_add ih (card_image_le.trans ?_))
    rw [card_product,card_univ,Fintype.card_prod,Fintype.card_bool]
    exact Nat.mul_le_mul_left _ ih

theorem paints_mono (M : Mask ι) {n m : ℕ} (h : n ≤ m) : paints M n ⊆ paints M m := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => rw [paints]; exact ih.trans (subset_union_left)

def avg (P : ι → ι → Prop) := expUnif (fun j => prob (fun i => P i j))

def wrong (M : Mask ι) (X Y : Row ι) (i j : ι) := M i j ≠ none ∧ M i j ≠ some (xor (X i) (Y j))

def loss (X : Row ι) (t : ℝ) (U : Part ι) :=
  prob (fun i => U i = none) + t * prob (fun i => U i ≠ none ∧ U i ≠ some (X i))

theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> norm_num

theorem bit_le (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> norm_num

theorem prob_le [Nonempty ι] (P : ι → Prop) : prob P ≤ 1 := mean_upper _ (fun i => bit_le (P i))

theorem avg_mono {P Q : ι → ι → Prop} (h : ∀ i j, P i j → Q i j) : avg P ≤ avg Q :=
  expUnif_mono fun j => prob_mono fun i => h i j

theorem avg_swap (P : ι → ι → Prop) : avg (fun i j => P j i) = avg P :=
  expUnif_swap (fun i j => bit (P i j))

theorem avg_split {P Q R : ι → ι → Prop} (h : ∀ i j, R i j → P i j ∨ Q i j) :
    avg R ≤ avg P + avg Q := by
  unfold avg; rw [← expUnif_add]
  exact expUnif_mono fun j => Smooth.prob_split fun i => h i j

private theorem step_point (t : ℝ) (ht : 0 ≤ t) (u v : Option Bool) (x y : Bool) :
    let w := v.elim u fun z => some (xor z y)
    bit (w = none) + t * bit (w ≠ none ∧ w ≠ some x) + bit (u = none ∧ v ≠ none) ≤
    bit (u = none) + t * bit (u ≠ none ∧ u ≠ some x) + t * bit (v ≠ none ∧ v ≠ some (xor x y)) := by
  intro w
  cases v with
  | none =>
    have hb : bit False = 0 := by simp [bit]
    simp [w,hb]
  | some b =>
    have he : xor b y = x ↔ b = xor x y := by cases b <;> cases y <;> cases x <;> decide
    simp only [w,Option.elim_some,Option.some.injEq,ne_eq,he,not_false_eq_true,
      reduceCtorEq,true_and,and_true]
    unfold bit; split_ifs <;> first | contradiction | linarith

private theorem step_loss (M : Mask ι) (X Y : Row ι) (t : ℝ) (ht : 0 ≤ t) (U : Part ι) (j : ι) :
    loss X t (fun i => (M i j).elim (U i) fun v => some (xor v (Y j))) +
      prob (fun i => U i = none ∧ M i j ≠ none) ≤
    loss X t U + t * prob (fun i => wrong M X Y i j) := by
  have hh := expUnif_mono (fun i => step_point t ht (U i) (M i j) (X i) (Y j))
  simp only [expUnif_add,expUnif_mul] at hh
  exact hh

/-- Score each erroneous prediction `t` times as heavily as an erasure.
When an overwrite cannot improve the score, only a small residual set of
forced entries can remain, irrespective of the dependence of the masks. -/
theorem greedy [Nonempty ι] (M : Mask ι) (X Y : Row ι) (t : ℝ) (ht : 0 < t)
    (n : ℕ) (hn : t ≤ n) : ∃ U ∈ paints M n,
    prob (fun i => U i ≠ none ∧ U i ≠ some (X i)) ≤ 1 / t ∧
    avg (fun i j => U i = none ∧ M i j ≠ none) ≤ 1 / t + t * avg (wrong M X Y) := by
  by_contra! bad
  have aux (k : ℕ) (hk : k ≤ n) : ∃ U ∈ paints M k, loss X t U ≤ 1 - k / t := by
    induction k with
    | zero =>
      refine ⟨fun _ => none,by simp [paints],?_⟩
      simp [loss,prob,expUnif_const]
    | succ k ih =>
      obtain ⟨U,hu,hl⟩ := ih (by omega)
      have he : prob (fun i => U i ≠ none ∧ U i ≠ some (X i)) ≤ 1 / t := by
        rw [le_div_iff₀ ht,mul_comm]
        unfold loss at hl
        linarith [prob_nonneg (fun i => U i = none),div_nonneg (Nat.cast_nonneg k) ht.le]
      have hb := bad U (paints_mono M (by omega : k ≤ n) hu) he
      have hj : ∃ j, 1 / t + t * prob (fun i => wrong M X Y i j) <
          prob (fun i => U i = none ∧ M i j ≠ none) := by
        by_contra! hh
        have hv := expUnif_mono hh
        rw [expUnif_add,expUnif_const,expUnif_mul] at hv
        exact not_le.mpr hb hv
      obtain ⟨j,hj⟩ := hj
      rw [paints]
      refine ⟨_,mem_union.mpr (.inr (mem_image.mpr ⟨((j,Y j),U),mem_product.mpr ⟨mem_univ _,hu⟩,rfl⟩)),?_⟩
      change loss X t (fun i => (M i j).elim (U i) fun v => some (xor v (Y j))) ≤ _
      rw [Nat.cast_succ,add_div]
      linarith [step_loss M X Y t ht.le U j]
  obtain ⟨U,hu,hl⟩ := aux n le_rfl
  unfold loss at hl
  have hz := one_le_div ht |>.mpr hn
  have he := prob_nonneg (fun i => U i ≠ none ∧ U i ≠ some (X i))
  have hem : prob (fun i => U i = none) ≤ 0 := by linarith [mul_nonneg ht.le he]
  have hint := bad U hu ((le_div_iff₀ ht).mpr (by rw [mul_comm]; linarith [prob_nonneg (fun i => U i = none)]))
  have hh : avg (fun i j => U i = none ∧ M i j ≠ none) ≤ 0 :=
    mean_upper _ fun _ => (prob_mono fun _ h => h.1).trans hem
  have hp : 0 ≤ avg (wrong M X Y) := expUnif_nonneg (fun _ => prob_nonneg _)
  linarith [mul_nonneg ht.le hp,one_div_pos.mpr ht]

end
end FormulaComposition.Entropy

#print axioms FormulaComposition.Entropy.greedy
