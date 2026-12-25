module
public import SlotPolynomial
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot.Triangle
open Finset
open scoped Classical
noncomputable section
variable {S : Type}

def weight (j : ℕ) : ℝ := 8^j / (j+1 : ℝ)

theorem weight_pos (j : ℕ) : 0 < weight j := by unfold weight; positivity

def alt (T : Finset S) : ℝ := (-1)^T.card

@[simp] theorem abs_alt (T : Finset S) : |alt T| = 1 := by simp [alt, abs_pow]

theorem alt_insert [DecidableEq S] {i : S} {T : Finset S} (h : i ∉ T) :
    alt (insert i T) = -alt T := by simp [alt, card_insert_of_notMem h, pow_succ]

private theorem inversion (T : Finset S) (f : Finset S → ℝ) :
    alt T * (∑ L ∈ T.powerset, alt L * ∑ V ∈ L.powerset, f V) = f T := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp [alt]
  | @insert i T hi ih =>
    rw [alt_insert hi, sum_powerset_insert hi]
    have step (L : Finset S) (hL : L ∈ T.powerset) :
        alt (insert i L) * (∑ V ∈ (insert i L).powerset, f V) =
        -(alt L * ∑ V ∈ L.powerset, f V) - alt L * ∑ V ∈ L.powerset, f (insert i V) := by
      have ne := notMem_mono (mem_powerset.mp hL) hi
      rw [alt_insert ne, sum_powerset_insert ne]; ring
    rw [sum_congr rfl step, sum_sub_distrib, sum_neg_distrib]
    refine Eq.trans ?_ (ih (fun V => f (insert i V)))
    ring

def row (m : ℕ) (L : Finset S) : ℝ :=
  if L.card ≤ m then alt L * ∑ V ∈ L.powerset, if 2*V.card ≤ m then weight V.card else 0
  else 0

/-- At the terminal scale use the full positive weights. Earlier scales truncate
    the two subset sums separately, at `m` and `m/2`. -/
def coeff (N m : ℕ) (T : Finset S) : ℝ :=
  if N ≤ m then weight T.card else alt T * ∑ L ∈ T.powerset, row m L

theorem exact_small {N m : ℕ} {T : Finset S} (h : T.card ≤ m) :
    coeff N m T = if N ≤ m ∨ 2*T.card ≤ m then weight T.card else 0 := by
  unfold coeff
  split
  · rename_i e; simp [e]
  rename_i e
  simp only [e, false_or]
  refine Eq.trans ?_ (inversion T (fun V => if 2*V.card ≤ m then weight V.card else 0))
  congr 1
  apply sum_congr rfl
  intro L hL
  simp only [row, ite_eq_left ((card_le_card (mem_powerset.mp hL)).trans h)]

private theorem dilute (v j : ℕ) (h : 2*v < j) :
    weight v ≤ (2:ℝ)^j / (j+1 : ℝ) * 2^v := by
  let k := j - 2*v
  have kp : 0 < k := by unfold k; omega
  have eq : j = 2*v+k := by unfold k; omega
  have small : (j:ℝ)+1 ≤ ((v:ℝ)+1)*2^k := by
    exact_mod_cast (show j+1 ≤ (v+1)*2^k from calc
      _ ≤ (v+1)*(k+1) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=k)))
  unfold weight
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ (8:ℝ)^v)).trans_eq ?_
  rw [eq, pow_add, pow_mul, show (8:ℝ)^v = (2^2:ℝ)^v * 2^v by rw [← mul_pow]; norm_num]
  ring

private theorem subsets (T : Finset S) (a : ℝ) :
    ∑ L ∈ T.powerset, a^L.card = (1+a)^T.card := by
  simpa using (prod_one_add (f := fun _ : S => a) T).symm

theorem envelope (N m : ℕ) (T : Finset S) : |coeff N m T| ≤ weight T.card := by
  have pos := (weight_pos T.card).le
  by_cases h : T.card ≤ m
  · rw [exact_small h]; split <;> simp [abs_of_nonneg pos, pos]
  unfold coeff
  split
  · exact (abs_of_nonneg pos).le
  rw [abs_mul, abs_alt, one_mul]
  let b := (2:ℝ)^T.card / (T.card+1 : ℝ)
  calc
    _ ≤ ∑ L ∈ T.powerset, |row m L| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ L ∈ T.powerset, b * 3^L.card := by
      apply sum_le_sum; intro L _
      unfold row
      split
      · rw [abs_mul, abs_alt, one_mul, show (3:ℝ) = 1+2 by norm_num, ← subsets, mul_sum]
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum; intro V _
        split
        · rename_i hv; rw [abs_of_pos (weight_pos _)]
          exact dilute _ _ (by omega)
        · rw [abs_zero]; unfold b; positivity
      · rw [abs_zero]; unfold b; positivity
    _ = weight T.card := by
      rw [← mul_sum, subsets, show (1:ℝ)+3 = 4 by norm_num]
      unfold b weight
      rw [div_mul_eq_mul_div, ← mul_pow]; norm_num

/-- A jump between consecutive dyadic scales retains a factor `1/m`. -/
theorem jump (N m : ℕ) (T : Finset S) :
    (m:ℝ) * |coeff N m T - coeff N (m/2) T| ≤ 4 * 8^T.card := by
  have w := weight_pos T.card
  have cancel : ((T.card:ℝ)+1) * weight T.card = 8^T.card := by
    unfold weight; field_simp
  by_cases h : T.card ≤ m/2
  · rw [exact_small h, exact_small (show T.card ≤ m by omega)]
    by_cases small : 2*T.card ≤ m/2
    · simp [small, show 2*T.card ≤ m by omega]
    have le : (m:ℝ) ≤ 4*((T.card:ℝ)+1) := by exact_mod_cast (show m ≤ 4*(T.card+1) by omega)
    have diff : |(if N ≤ m ∨ 2*T.card ≤ m then weight T.card else 0) -
        (if N ≤ m/2 ∨ 2*T.card ≤ m/2 then weight T.card else 0)| ≤ weight T.card := by
      split <;> split <;> rw [abs_le] <;> constructor <;> linarith
    exact (mul_le_mul le diff (abs_nonneg _) (by positivity)).trans_eq (by rw [mul_assoc, cancel])
  have le : (m:ℝ) ≤ 2*((T.card:ℝ)+1) := by exact_mod_cast (show m ≤ 2*(T.card+1) by omega)
  have diff := (abs_sub _ _).trans (add_le_add (envelope N m T) (envelope N (m/2) T))
  refine (mul_le_mul le diff (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [← cancel]; ring

#check exact_small
#print axioms exact_small
#check envelope
#print axioms envelope
#check jump
#print axioms jump
end
end PartialComposition.Secret.Linear.Slot.Triangle
