module

public import FormulaComposition.Composition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth

open Finset Real

variable {k D : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

def character (S : Finset (Fin k)) (z : Bits k) := ∏ i ∈ S, boolSign (z i)

noncomputable def fourier (ψ : Bits k → ℝ) (S : Finset (Fin k)) := overlap ψ (character S)

/-- All coefficients use uniform probability, not counting measure. -/
structure Dual (D : ℕ) (C γ : ℝ) (H : Bits k → Bool) (ψ : Bits k → ℝ) : Prop where
  pure : ∀ S, S.card < D → fourier ψ S = 0
  normalized : expUnif (fun z => |ψ z|) = 1
  aligned : γ ≤ overlap ψ (fun z => boolSign (H z))
  smooth : expUnif (fun z => ψ z ^ 2) ≤ (2 : ℝ) ^ (2 * C * D)

def output (R : Tables k X) (x : Fin k → X) : Bits k := fun j => R j (x j)

noncomputable def mass (r : X → Bool) (b : Bool) := expUnif fun x => if r x = b then (1 : ℝ) else 0

noncomputable def law (R : Tables k X) (z : Bits k) : ℝ := ∏ j, mass (R j) (z j)

/-- Exact inverse-probability weighting on each fibre. -/
noncomputable def density (ψ : Bits k → ℝ) (R : Tables k X) (x : Fin k → X) : ℝ :=
  ψ (output R x) / (Fintype.card (Bits k) * law R (output R x) : ℝ)

noncomputable def error (H : Bits k → Bool) (ψ : Bits k → ℝ) (R : Tables k X)
    (f : (Fin k → X) → Bool) :=
  expUnif fun x => |density ψ R x| * boolInd (f x != H (output R x))

def Full (R : Tables k X) : Prop := ∀ i b, 0 < mass (R i) b

def Balanced (R : Tables k X) : Prop := ∀ i, bias (R i) = 0

theorem mass_identity [Nonempty X] (r : X → Bool) (b : Bool) :
    mass r b = (1 + boolSign b * bias r) / 2 := by
  have he (x : X) : (if r x = b then (1 : ℝ) else 0) =
      1 / 2 * (1 + boolSign b * boolSign (r x)) := by
    cases b <;> cases r x <;> norm_num [boolSign]
  unfold mass bias
  simp_rw [he, expUnif_mul, expUnif_add, expUnif_const, expUnif_mul]
  ring

theorem Balanced.mass_eq [Nonempty X] {R : Tables k X} (h : Balanced R) (j : Fin k) (b) :
    mass (R j) b = 1 / 2 := by rw [mass_identity, h j, mul_zero, add_zero]

theorem Balanced.full [Nonempty X] {R : Tables k X} (h : Balanced R) : Full R :=
  fun i b => by rw [h.mass_eq]; norm_num

theorem Balanced.density_eq [Nonempty X] {R : Tables k X} (h : Balanced R) (ψ : Bits k → ℝ)
    (x : Fin k → X) : density ψ R x = ψ (output R x) := by
  simp [density, law, h.mass_eq, Bits]

theorem mean_sum {ι : Type} (I : Finset ι) (f : ι → X → ℝ) :
    expUnif (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, expUnif (f i) := by
  unfold expUnif; rw [sum_comm, sum_div]

theorem output_fibre (R : Tables k X) (z : Bits k) :
    expUnif (fun x => if output R x = z then (1 : ℝ) else 0) = law R z := by
  have he (x : Fin k → X) : (if output R x = z then (1 : ℝ) else 0) =
      ∏ i, if R i (x i) = z i then (1 : ℝ) else 0 := by
    split
    · next h => exact (prod_eq_one fun i _ => ite_eq_left (congrFun h i)).symm
    · next h =>
      have hh : ∃ i, R i (x i) ≠ z i := not_forall.mp fun e => h (funext e)
      obtain ⟨i, hi⟩ := hh
      exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
  simp_rw [he]
  exact expUnif_pi (fun i x => if R i x = z i then (1 : ℝ) else 0)

theorem change_measure {R : Tables k X} (h : Full R) (ψ f : Bits k → ℝ) :
    overlap (density ψ R) (fun x => f (output R x)) = overlap ψ f := by
  let c (z : Bits k) := ψ z * f z / Fintype.card (Bits k) / law R z
  have he (x : Fin k → X) : density ψ R x * f (output R x) = ∑ z : Bits k,
      c z * (if output R x = z then (1 : ℝ) else 0) := by
    simp [density, c, mul_ite, div_eq_mul_inv]; ring
  rw [overlap]
  simp_rw [he]
  rw [mean_sum univ (fun z x => c z * (if output R x = z then (1 : ℝ) else 0))]
  simp_rw [expUnif_mul, output_fibre]
  rw [overlap, expUnif, sum_div]
  apply sum_congr rfl
  intro z _
  exact div_mul_cancel₀ _ (prod_pos (fun j _ => h j (z j))).ne'

theorem density_norm {R : Tables k X} (h : Full R) (ψ : Bits k → ℝ) :
    expUnif (fun x => |density ψ R x|) = expUnif (fun z => |ψ z|) := by
  have he (x : Fin k → X) : |density ψ R x| = density (fun z => |ψ z|) R x := by
    have hp : 0 < law R (output R x) := prod_pos fun i _ => h i _
    rw [density, abs_div, abs_of_pos (by positivity : (0 : ℝ) <
      Fintype.card (Bits k) * law R (output R x))]; rfl
  simp_rw [he]
  simpa [overlap] using change_measure h (fun z => |ψ z|) (fun _ => 1)

theorem dual_error {H : Bits k → Bool} {ψ : Bits k → ℝ} {γ η : ℝ}
    (ha : γ ≤ overlap ψ (fun z => boolSign (H z))) {R : Tables k X} (h : Full R)
    (f : (Fin k → X) → Bool) (hc : |overlap (fun x => boolSign (f x)) (density ψ R)| < η) :
    (γ - η) / 2 < error H ψ R f := by
  have hm := ha.trans_eq (change_measure h _ _).symm
  have hid (x : Fin k → X) : density ψ R x * boolSign (H (output R x)) ≤
      boolSign (f x) * density ψ R x + 2 * (|density ψ R x| * boolInd (f x != H (output R x))) := by
    cases f x <;> cases H (output R x) <;> norm_num [boolSign, boolInd] <;>
      linarith [le_abs_self (density ψ R x), neg_le_abs (density ψ R x)]
  have hh := expUnif_mono hid
  rw [expUnif_add, expUnif_mul 2] at hh
  unfold overlap at hc hm
  unfold error
  linarith [(abs_lt.mp hc).2]

end FormulaComposition.Smooth
