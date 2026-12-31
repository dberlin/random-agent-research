module

public import WorstMatrix
public import ParityExtend
import all RankParity

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Worst
open Interpolate Finset
open scoped Classical
variable {m k : ℕ} {X : Table m k}

def raw (X : Table m k) (z : Cube (Fin k)) : Cube (Fin m) := word m (readBits (signs m) X z)

lemma raw_add (X : Table m k) (a b : Cube (Fin k)) (i : Fin m) :
    raw X (fun j => a j ^^ b j) i = (raw X a i ^^ raw X b i) :=
  congrFun (readBits_add X a b) i

lemma raw_zero (X : Table m k) (i : Fin m) : raw X (fun _ => false) i = false := by
  simpa using raw_add X (fun _ => false) (fun _ => false) i

lemma raw_sign (X : Table m k) (z : Cube (Fin k)) (i : Fin m) :
    -sgn (raw X z i) = ∏ j, if z j then sgn (X j i) else 1 := by
  have e : -sgn (raw X z i) = sgn (signs m (readBits (signs m) X z) i) := by
    change -sgn (raw X z i) = sgn (!(raw X z i))
    cases raw X z i <;> norm_num [sgn]
  rw [e,readBits,Equiv.apply_symm_apply,parity_sign]

lemma column_test (X : Table m k) (S : Finset (Fin m)) (j : Fin k) :
    ∏ i ∈ S, -sgn (raw X (fun z => decide (z = j)) i) = χ S (X j) := by
  simp only [raw_sign,decide_eq_true_eq,prod_ite_eq',mem_univ,ite_true,χ,bit]

lemma row_test (i : Fin m) (J : Finset (Fin k)) (inside : line X {i} ⊆ J) :
    -sgn (raw X (fun j => decide (j ∈ J)) i) = (-1:ℝ)^(line X {i}).card := by
  rw [raw_sign,← prod_const]
  have h (j) : (if decide (j ∈ J) then sgn (X j i) else 1) =
      if j ∈ line X {i} then (-1:ℝ) else 1 := by
    by_cases b : X j i = false
    · have l := (line_single X i j).mpr b
      simp [inside l,l,b,sgn]
    have t : X j i = true := by cases e : X j i <;> simp_all
    simp [line_single,t,sgn]
  simp only [h,prod_ite_mem,univ_inter]

lemma only_one (h : Separated X) (J : Finset (Fin k)) (small : 100*J.card < 42*k)
    {i u : Fin m} (a : line X {i} ⊆ J) (b : line X {u} ⊆ J) : i = u := by
  by_contra ne
  have sub : line X {i,u} ⊆ J := by
    intro j hj
    by_contra out
    have hi : X j i = true := by
      cases e : X j i
      · exact (out (a ((line_single X i j).mpr e))).elim
      rfl
    have hu : X j u = true := by
      cases e : X j u
      · exact (out (b ((line_single X u j).mpr e))).elim
      rfl
    norm_num [line,χ,ne,bit,hi,hu,sgn] at hj
  have le := card_le_card sub
  have := h.other {i,u} (by simp [ne])
  omega

end PartialComposition.Secret.Linear.Worst
