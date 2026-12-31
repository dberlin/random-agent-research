module

public import HardAddress
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section
noncomputable section
namespace Multi.Hard.LogRows
open Finset Polynomial

/-- The characteristic polynomial is used only to prove coverage. Neither
    its coefficients nor a presentation of the field are algorithm inputs. -/
theorem field_recurrence {F : Type} [Field F] [Algebra (ZMod 2) F]
    [FiniteDimensional (ZMod 2) F] {d : ℕ} (dim : Module.finrank (ZMod 2) F = d)
    (z : F) (lam : F →ₗ[ZMod 2] ZMod 2) :
    ∃ taps : ℕ → ZMod 2, ∀ j : ℕ, lam (z^(j+d)) =
      ∑ i ∈ range d, taps i * lam (z^(j+i)) := by
  let poly := (Algebra.lmul (ZMod 2) F z).charpoly
  have monic : poly.Monic := LinearMap.charpoly_monic _
  have deg : poly.natDegree = d := (LinearMap.charpoly_natDegree _).trans dim
  have root : aeval z poly = 0 := Algebra.aeval_self_charpoly_lmul _
  rw [aeval_eq_sum_range,sum_range_succ,← leadingCoeff,monic.leadingCoeff,one_smul,deg] at root
  refine ⟨fun i => -poly.coeff i,fun j => ?_⟩
  have e : z^d = -(∑ i ∈ range d, poly.coeff i • z^i) := (eq_neg_of_add_eq_zero_right root)
  rw [pow_add,e,mul_neg,mul_sum,map_neg,map_sum,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm,map_smul,smul_eq_mul,pow_add,neg_mul]

/-- One candidate is addressed by 2d bits: d initial values, then d taps. -/
def dot (d seed t : ℕ) (xs : List Bool) :=
  ∑ i ∈ range d, (seed.testBit (d+i)).toNat * (xs[t-d+i]?.getD false).toNat

def next (d seed t : ℕ) (xs : List Bool) :=
  if t < d then seed.testBit t else decide (dot d seed t xs % 2 = 1)

def stream (d seed : ℕ) : ℕ → List Bool
  | 0 => []
  | t+1 => let xs := stream d seed t; xs ++ [next d seed t xs]

@[simp] theorem stream_length (d seed t : ℕ) : (stream d seed t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [stream,ih]

private def read (x : ZMod 2) := decide (x = 1)

private theorem read_val (x : ZMod 2) : ((read x).toNat : ZMod 2) = x := by
  revert x; decide

private theorem read_nat (x : ℕ) : read (x : ZMod 2) = decide (x%2 = 1) := by
  have h : (x : ZMod 2) = 1 ↔ x%2 = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff' x 1 2)
  simp [read,h]

/-- The uniform binary stream generator covers every sequence satisfying
    the recurrence, including the zero seed. -/
theorem covers {d : ℕ} (f taps : ℕ → ZMod 2)
    (recurs : ∀ j, f (j+d) = ∑ i ∈ range d, taps i * f (j+i)) :
    ∃ seed < 2^(d+d), ∀ t, stream d seed t = (List.range t).map (fun i => decide (f i = 1)) := by
  let first := (List.range d).map (fun i => read (f i))
  let second := (List.range d).map (fun i => read (taps i))
  let seed := rank (first ++ second)
  have init (i : ℕ) (hi : i < d) : seed.testBit i = read (f i) := by
    rw [test_rank,List.getElem?_append_left (by simpa [first] using hi)]
    simp [first,hi]
  have coeff (i : ℕ) (hi : i < d) : seed.testBit (d+i) = read (taps i) := by
    rw [test_rank,List.getElem?_append_right (by simp [first])]
    simp [first,second,hi]
  refine ⟨seed,by simpa [first,second] using rank_lt (first ++ second),?_⟩
  intro t
  change stream d seed t = (List.range t).map (fun i => read (f i))
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [stream,List.range_succ,List.map_append,List.map_singleton,ih]
    congr 2
    by_cases ht : t < d
    · exact (ite_eq_left ht).trans (init t ht)
    have bound (i : ℕ) (hi : i < d) : t-d+i < t := by omega
    let xs := (List.range t).map (fun i => read (f i))
    have e : (dot d seed t xs : ZMod 2) = f t := by
      refine Eq.trans ?_ ((recurs (t-d)).symm.trans (by rw [Nat.sub_add_cancel (by omega : d ≤ t)]))
      rw [dot,Nat.cast_sum]
      refine sum_congr rfl fun i hi => ?_
      have lt := mem_range.mp hi
      rw [Nat.cast_mul,coeff i lt,read_val,List.getElem?_eq_getElem (by simpa [xs] using bound i lt)]
      simp [xs,read_val]
    rw [next,ite_eq_right ht]
    exact (read_nat _).symm.trans (congrArg read e)

end Multi.Hard.LogRows
