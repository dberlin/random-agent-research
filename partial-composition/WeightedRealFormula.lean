module
public import WeightedMargins
public import WeightedComposition
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset
open scoped Classical

variable {n : ℕ} {u v : Fin n → ℝ} {L : ℝ}

def realCut (w : Fin n → ℝ) (a c h : ℕ) :=
  gauge (fun j : Fin (n-h) => w ⟨h+j.val,by omega⟩) (min c (n-a)-h) / ((c-a-h : ℕ) : ℝ)

def realPair (w : Fin n → ℝ) (a c : ℕ) :=
  if h : a < c then (range (c-a)).inf' ⟨0,mem_range.mpr (by omega)⟩ (realCut w a c) else 0

/-- The same max–min formula without rounding the coordinate prices. -/
def realFormula (f : Promise (Cube (Fin n))) (w : Fin n → ℝ) : ℝ :=
  (insert 0 ((layerPairs f).image fun z => realPair w z.1 z.2.1)).max' (insert_nonempty _ _)

theorem realFormula_nat (f : Promise (Cube (Fin n))) (w : Fin n → ℕ) :
    realFormula f (fun i => (w i : ℝ)) = formula f w := rfl

theorem realFormula_nn (f : Promise (Cube (Fin n))) (w : Fin n → ℝ) : 0 ≤ realFormula f w :=
  le_max' _ _ (mem_insert_self ..)

private theorem scale_gauge (r : ℕ) (hl : 0 ≤ L) (nn : ∀ i, 0 ≤ u i)
    (h : ∀ i, L * u i ≤ v i) : L * gauge u r ≤ gauge v r := by
  unfold gauge
  rw [mul_add,mul_sum]
  refine add_le_add (sum_le_sum fun i _ => h i) ?_
  rw [← Real.sqrt_sq hl, ← Real.sqrt_mul (sq_nonneg L), mul_left_comm, mul_sum]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hl (nn i)) (h i) 2) (Nat.cast_nonneg _))

theorem scale_formula (f : Promise (Cube (Fin n))) (hl : 0 < L) (nn : ∀ i, 0 ≤ u i)
    (h : ∀ i, L * u i ≤ v i) : L * realFormula f u ≤ realFormula f v := by
  rw [mul_comm, ← le_div_iff₀ hl]
  apply max'_le
  intro z hz
  rw [le_div_iff₀ hl,mul_comm]
  rcases mem_insert.mp hz with rfl | hz
  · rw [mul_zero]; exact realFormula_nn _ _
  obtain ⟨⟨a,c,b⟩,hp,rfl⟩ := mem_image.mp hz
  have ac := (mem_pairs.mp hp).1
  have top : realPair v a c ≤ realFormula f v := by
    unfold realFormula
    apply le_max'
    exact mem_insert_of_mem (mem_image.mpr ⟨(a,c,b),hp,rfl⟩)
  change L * realPair u a c ≤ _
  apply le_trans _ top
  rw [realPair,dite_eq_left ac,realPair,dite_eq_left ac]
  apply le_inf'
  intro j hj
  refine (mul_le_mul_of_nonneg_left (inf'_le _ hj) hl.le).trans ?_
  unfold realCut
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (scale_gauge _ hl.le (fun _ => nn _) (fun _ => h _))
    (Nat.cast_nonneg _)

/-- Produce the witness for real prices by a common upward rounding. -/
theorem real_witness {f : Promise (Cube (Fin n))} (layer : Layered f)
    (pos : ∀ i, 0 < u i) (ord : Antitone u) :
    HasWitness u {x | f x = some false} {y | f y = some true} (307200 * realFormula f u) := by
  obtain ⟨L,hl,lo⟩ := integer_prices pos
  let w (i : Fin n) := ⌈L * u i⌉₊
  have ord' : Antitone w := fun _ _ hij => Nat.ceil_mono (mul_le_mul_of_nonneg_left (ord hij) hl.le)
  have low (i) : u i ≤ L⁻¹ * (w i : ℝ) := (le_inv_mul_iff₀ hl).mpr (Nat.le_ceil _)
  have up (i) : (2*L)⁻¹ * (w i : ℝ) ≤ u i := by
    rw [inv_mul_le_iff₀ (by positivity : 0 < 2*L)]
    have hi : (w i : ℝ) < L * u i + 1 := Nat.ceil_lt_add_one (mul_pos hl (pos i)).le
    linarith [lo i]
  have cmp := scale_formula f (by positivity : 0 < (2*L)⁻¹) (fun i => Nat.cast_nonneg (w i)) up
  rw [realFormula_nat] at cmp
  obtain ⟨H,U,V,hu,hv,eq⟩ := (formula_witness layer w ord').reweight (inv_nonneg.mpr hl.le) low
  have cost : L⁻¹ * (153600 * formula f w) ≤ 307200 * realFormula f u := by
    rw [mul_inv_rev] at cmp
    norm_num at cmp
    linarith
  exact ⟨H,U,V,fun x hx => (hu x hx).trans cost,fun y hy => (hv y hy).trans cost,eq⟩

#check realFormula_nat
#print axioms realFormula_nat
#check scale_formula
#print axioms scale_formula
#check real_witness
#print axioms real_witness
end PartialComposition.Weighted
