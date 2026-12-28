module

public import PowerTrialHalf
public import PowerTrialRestore

/-! Uniform stage accounting for the prescribed-direction iteration.
Positive maxima pay for rounding; a zero trial has zero cost. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Passive
open Classical Finset ListPack

def capRate (u ε k : ℝ) := (u+1)*(k+1)^(1/u)/2*(k+1)/ε + (k+1)^(1/u)

def pivotRate (s h k : ℝ) := k / h^(s-1)

def roundPrice (k t B P : ℝ) := (t+1)*(k*(k+t)*B + (k+1)*P)

theorem cap_rate {u ε A : ℝ} {k : ℕ} (hu : 1 ≤ u) (he : 0 < ε) (hn : 0 ≤ A)
    (floor : 0 < A → 1 ≤ ((k : ℝ)+1)^((1+1/u)-1)*A) :
    (listCap u ε A k : ℝ) ≤ capRate u ε k * A := by
  rcases hn.eq_or_lt with eq|pos
  · subst A
    simp [listCap]
  have f := floor pos
  rw [add_sub_cancel_left] at f
  unfold listCap capRate
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  rw [add_mul _ _ A,div_mul_eq_mul_div _ ε A]
  exact add_le_add le_rfl f

namespace Stage
variable {I J K L F : Type} [Fintype I] [Fintype J] [Field F]
  {X : I → Type} {Y : J → Type} [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]
  {H : SimpleGraph I} {G : SimpleGraph J} {C : I → J → Prop}
  {a : ∀ i, X i → L} {b : ∀ j, Y j → L}
  {T : (∀ j, Y j) → (∀ i, X i) → F} {c : I → K}
  {s E h ε : ℝ} {cap : ℝ → ℕ}
  (draw : ∀ B, Stage H G C a b T c s E h ε cap B)

theorem price (hs : 1 < s) (hh : 0 < h) (proper : ∀ i j, H.Adj i j → c i ≠ c j)
    {A B : ℝ} (hB : 0 ≤ B) (top : ∀ i, maximum draw i ≤ A)
    (caps : ∀ i, (cap (maximum draw i) : ℝ) ≤ B * maximum draw i)
    (inj : ∀ i, Function.Injective (a i)) :
    let k := (Fintype.card I : ℝ)
    let t := (Fintype.card J : ℝ)
    (((∑ i, pivotCount draw i) + ∑ i, (univ \ finalSide draw i).card : ℕ) : ℝ) ≤
      roundPrice k t B (pivotRate s h k) * A := by
  intro k t
  let P := pivotRate s h k
  have piv (i : Index J) : (pivotCount draw i : ℝ) ≤ P*A := by
    refine (TrialData.price (draw (before draw i)) hs hh proper).trans ?_
    change k * (maximum draw i / h^(s-1)) ≤ k / h^(s-1)*A
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (top i) (by positivity)) (by positivity)
  have tags (i : Index J) : ((draw (before draw i)).used.all.card : ℝ) ≤
      (k+t)*(B*A)+P*A := by
    have u := (Nat.cast_le (α:=ℝ)).mpr (draw (before draw i)).used_card
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add] at u
    exact u.trans (add_le_add (mul_le_mul_of_nonneg_left
      ((caps i).trans (mul_le_mul_of_nonneg_left (top i) hB)) (by positivity)) (piv i))
  have count : ((finalMask draw).card : ℝ) ≤ (t+1)*((k+t)*(B*A)+P*A) := by
    refine (Nat.cast_le.mpr (past_card (use draw) id (Fintype.card J+1))).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum fun i hi => tags ⟨i,mem_range.mp hi⟩).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have total : ((∑ i, pivotCount draw i : ℕ) : ℝ) ≤ (t+1)*(P*A) := by
    rw [Nat.cast_sum]
    refine (sum_le_sum (s:=univ) fun i _ => piv i).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  have out := (Nat.cast_le (α:=ℝ)).mpr (discarded draw inj)
  rw [Nat.cast_mul] at out
  rw [Nat.cast_add]
  refine (add_le_add total (out.trans (mul_le_mul_of_nonneg_left count (by positivity)))).trans_eq ?_
  change (t+1)*(P*A) + k*((t+1)*((k+t)*(B*A)+P*A)) = roundPrice k t B P*A
  unfold roundPrice
  ring

end Stage
#print axioms Stage.price
#print axioms cap_rate
end SliceCore.TensorTransport.Power.Passive
