module
public import SudanCore
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical
namespace Sudan

def bits (N : ℕ) := Nat.log 4 N
def order (N : ℕ) := 2^(bits N)
def width (C N : ℕ) := Nat.sqrt (order N / (384*C*bits N))

theorem dimension {N : ℕ} (hn : 0 < N) : order N ^ 2 ≤ N ∧ N < 4 * order N ^ 2 := by
  have e : order N ^ 2 = 4^bits N := by rw [order,← pow_mul,mul_comm,pow_mul]; rfl
  rw [e,mul_comm,← pow_succ]
  exact ⟨Nat.pow_log_le_self 4 hn.ne',Nat.lt_pow_succ_log_self (by decide : 1 < 4) N⟩

theorem bits_pos {N : ℕ} (h : 4 ≤ N) : 0 < bits N :=
  (Nat.le_log_iff_pow_le (by decide : 1 < 4) (by omega : N ≠ 0)).mpr (by simpa)

theorem bits_exact (N : ℕ) : bits N = Nat.log 2 N / 2 := by
  by_cases hn : N = 0
  · simp [bits,hn]
  obtain ⟨l,u⟩ := dimension (Nat.pos_of_ne_zero hn)
  have low : 2 * bits N ≤ Nat.log 2 N := by
    rw [Nat.le_log_iff_pow_le (by decide : 1 < 2) hn,mul_comm,pow_mul]
    exact l
  have high : ¬ 2 * (bits N + 1) ≤ Nat.log 2 N := by
    rw [Nat.le_log_iff_pow_le (by decide : 1 < 2) hn,pow_mul,pow_succ,← pow_mul,mul_comm 2 (bits N),pow_mul]
    exact not_le.mpr (by simpa [order,mul_comm] using u)
  omega

namespace Binary

/-- Index monic degree-n polynomials by the binary integer formed by the n
low coefficients, in power-basis order (highest coefficient compared first). -/
def enumerate (n : ℕ) : {P : (ZMod 2)[X] // P.Monic ∧ P.natDegree = n} ≃ Fin (2^n) :=
  ((monicEquivDegreeLT n).trans (degreeLTEquiv (ZMod 2) n).toEquiv).trans finFunctionFinEquiv

def good (n : ℕ) := univ.filter fun i : Fin (2^n) => Irreducible ((enumerate n).symm i).val

theorem exists_good {n : ℕ} (hn : n ≠ 0) : (good n).Nonempty := by
  obtain ⟨a,ha⟩ := Field.exists_primitive_element_of_finite_top (ZMod 2) (GaloisField 2 n)
  have d := (Field.primitive_element_iff_minpoly_natDegree_eq (ZMod 2) a).mp ha
  rw [GaloisField.finrank 2 hn] at d
  have int := IsIntegral.of_finite (ZMod 2) a
  let P := minpoly (ZMod 2) a
  refine ⟨enumerate n ⟨P,minpoly.monic int,d⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  rw [Equiv.symm_apply_apply]
  exact minpoly.irreducible int

/-- The first successful candidate, not an arbitrary polynomial witness. -/
def first (n : ℕ) (hn : n ≠ 0) := (good n).min' (exists_good hn)

theorem first_spec {n : ℕ} (hn : n ≠ 0) :
    Irreducible ((enumerate n).symm (first n hn)).val ∧
    ∀ i, i < first n hn → ¬Irreducible ((enumerate n).symm i).val := by
  have h := min'_mem (good n) (exists_good hn)
  exact ⟨(mem_filter.mp h).2,fun i hi h' => hi.not_ge (min'_le (good n) i
    (mem_filter.mpr ⟨mem_univ _,h'⟩))⟩

/-- The auxiliary width one is used only for the type at guarded lengths. -/
def deg (N : ℕ) := max 1 (bits N)
theorem positive (N : ℕ) : deg N ≠ 0 := by unfold deg; omega

def modulus (N : ℕ) := ((enumerate (deg N)).symm (first _ (positive N))).val

theorem monic (N : ℕ) : (modulus N).Monic :=
  ((enumerate (deg N)).symm (first _ (positive N))).property.1

theorem degree (N : ℕ) : (modulus N).natDegree = deg N :=
  ((enumerate (deg N)).symm (first _ (positive N))).property.2

instance irreducible (N : ℕ) : Fact (Irreducible (modulus N)) := ⟨(first_spec (positive N)).1⟩

abbrev F (N : ℕ) := AdjoinRoot (modulus N)

/-- The canonical integer encoding of field elements by remainders modulo
our chosen irreducible, in the same coefficient order as the search. -/
def index (N : ℕ) : F N ≃ Fin (2^deg N) :=
  (((AdjoinRoot.powerBasisAux' (monic N)).equivFun.toEquiv).trans finFunctionFinEquiv).trans
    (finCongr (congrArg (fun n => 2^n) (degree N)))

instance elements (N : ℕ) : Fintype (F N) := Fintype.ofEquiv _ (index N).symm

theorem size {N : ℕ} (hn : 4 ≤ N) : Fintype.card (F N) = order N := by
  rw [Fintype.card_congr (index N),Fintype.card_fin,deg,max_eq_right (bits_pos hn)]
  rfl

/-- The first Q² coordinates, row-major. -/
def coord {N : ℕ} (hn : 4 ≤ N) : (F N × F N) ↪ Fin N :=
  let e := ((index N).prodCongr (index N)).trans finProdFinEquiv
  e.toEmbedding.trans (Fin.castLEEmb (by
    rw [deg,max_eq_right (bits_pos hn),← sq]
    exact (dimension (show 0 < N by omega)).1))

end Binary
end Sudan
