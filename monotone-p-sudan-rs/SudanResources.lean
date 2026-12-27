module
public import SudanDecide

@[expose] public section
noncomputable section
open Finset Sudan.Binary
open scoped Classical
namespace Sudan

/-- Support-set inputs and N-bit inputs are exact inverse encodings. -/
def inputEquiv (N : ℕ) : (Fin N → Bool) ≃ Input N where
  toFun := boolInput
  invFun s i := decide (i ∈ s)
  left_inv x := by funext i; simp [boolInput]
  right_inv s := by ext i; simp [boolInput]

theorem guarded {C N : ℕ} (small : N < 4 ∨ width C N = 0 ∨ order N ≤ 2*width C N)
    (x : Input N) : (Machine.run C x).bit = false := by
  have h : ¬ Active C N := by unfold Active; omega
  exact Bool.eq_false_iff.mpr (fun e => inactive h x ((Machine.deterministicP _ _ _).1.mp e))

namespace Machine
open RR Solve

/-- Concatenated upper bounds on field initialization, equations and
workspace. Entries are field words, each indexed by the binary integer
`indexQ`; arrays may even be addressed by sequential scan. -/
theorem storage {C N : ℕ} (h : Active C N) (x : Input N)
    (sparse : (readGrid h.1 x).card ≤ cutoff (order N) (2*width C N)) :
    let d := 2*width C N
    let Q := order N
    let S := readGrid h.1 x
    let R := interpolate (indexQ h.1) d S
    bits N ≤ N ∧ Q ≤ N ∧
    Q * (∑ j ∈ Ioc 0 (bits N / 2), 2^j) ≤ N^2 ∧
    (rows (indexQ h.1) S).length * (cols Q d).card ≤ N^2 ∧
    (nodes R d) * Q ≤ N ∧
    (candidates R d).card * Q * (d+1) ≤ N^2 ∧
    ∀ i T, i ≤ d → Reached R i T →
      (T.natDegree + 1) * ((Finset.range (T.natDegree+1)).sup
        (fun j => (T.coeff j).natDegree) + 1) ≤ 2*N := by
  let d := 2*width C N
  let Q := order N
  let S := readGrid h.1 x
  let R := interpolate (indexQ h.1) d S
  have dp : 1 ≤ d := by unfold d; have := h.2.1; omega
  have lt : d < Q := h.2.2
  have hp : 1 ≤ Q := by omega
  have q2 : Q^2 ≤ N := (dimension (by have := h.1; omega)).1
  have qn : Q ≤ N := by nlinarith
  have w : bits N ≤ N := Nat.log_le_self _ _
  obtain ⟨nz,y,b,_⟩ := interpolated (indexQ h.1) dp sparse
  have ht : height Q d ≤ Q-1 := Nat.div_le_self _ _
  have td : d * height Q d ≤ Q-1 := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have a : (headPoly R).natDegree ≤ height Q d := (head_height R).trans y
  have visit : nodes R d ≤ Q := (nodes_bound nz d).trans
    ((Nat.add_le_add (Nat.le_refl 1) ((Nat.mul_le_mul_left d a).trans td)).trans (by omega))
  have out : (candidates R d).card ≤ Q := (candidates_bound nz d).trans (a.trans (ht.trans (Nat.sub_le _ _)))
  have mult : Q*Q ≤ N := by simpa only [sq] using q2
  have len : (rows (indexQ h.1) S).length ≤ N := by
    rw [rows,List.length_map,length_sort]
    exact card_image_le.trans (sparse.trans (Nat.div_le_self _ _ |>.trans q2))
  have co : (cols Q d).card ≤ N := (count_bounds hp dp).2.trans q2
  refine ⟨w,qn,?_,(Nat.mul_le_mul len co).trans_eq (sq N).symm,
    (Nat.mul_le_mul_right _ visit).trans mult,?_,?_⟩
  · have u : (∑ j ∈ Ioc 0 (bits N / 2), 2^j) ≤ bits N * Q := by
      refine (sum_le_sum (g := fun _ => Q) (fun j hj => Nat.pow_le_pow_right (by decide : 0 < 2)
        ((mem_Ioc.mp hj).2.trans (Nat.div_le_self _ _)))).trans ?_
      simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
      exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    exact (Nat.mul_le_mul_left Q u).trans (by rw [mul_left_comm,sq]; exact Nat.mul_le_mul w mult)
  · exact (Nat.mul_le_mul ((Nat.mul_le_mul_right Q out).trans mult)
      (show d+1 ≤ N by omega)).trans_eq (sq N).symm
  · intro i T hi reach
    have e := all_boxes hp hi (show Box R (Q-1) (height Q d) from ⟨y,b⟩) reach
    have t : T.natDegree+1 ≤ Q := by have := e.1.trans ht; omega
    have l : (range (T.natDegree+1)).sup (fun j => (T.coeff j).natDegree) ≤ 2*Q-1 :=
      Finset.sup_le fun j _ => e.2 j
    exact (Nat.mul_le_mul t (Nat.succ_le_of_lt (l.trans_lt (by omega)) : _ ≤ 2*Q)).trans (by nlinarith)

/-- Conservative bit-access charge: even scanning a cubic-sized store
on every operation of the finite-field RAM remains polynomial. -/
theorem scan_time (C N : ℕ) (x : Input N) :
    (run C x).profile.time * (N+1)^3 ≤ 10000*(N+1)^14 := by
  exact (Nat.mul_le_mul_right _ (deterministicP C N x).2).trans_eq (by ring)

end Machine
end Sudan
