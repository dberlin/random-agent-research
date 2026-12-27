module

public import RankReleaseForms

@[expose] public section
noncomputable section
namespace PartitionRank.Release
open Classical Finset Chart Cube MvPolynomial Matrix

variable {k : ℕ} {F X J : Type*} [Field F] {s : Finset (Fin k)} {i : Fin k}

abbrev Forms (s : Finset (Fin k)) (X F : Type*) [Field F] := Tensor k X (RingOf s X F)

def outputs (i : Fin k) (R : Forms s X F) : Matrix (Axis k → X) X (RingOf s X F) :=
  Matrix.of fun x b => R (Function.update x (some i) b)

def clear (p : Block J X) (M : Matrix J X (RingOf s X F)) (D : Matrix (Axis k → X) X (RingOf s X F)) :=
  Drop.cleared (M.submatrix p.u p.v) (M.submatrix p.u id) (D.submatrix id p.v) D

def adjust (i : Fin k) (p : Block J X) (M : Matrix J X (RingOf s X F)) (R : Forms s X F) : Forms s X F :=
  fun x => clear p M (outputs i R) x (x (some i))

theorem clear_entry (p : Block J X) (M : Matrix J X (RingOf s X F))
    (D : Matrix (Axis k → X) X (RingOf s X F)) (x : Axis k → X) (b : X) :
    clear p M D x b = (p.mat M).det * D x b -
      ∑ j, D x (p.v j) * ((p.mat M).adjugate * M.submatrix p.u id) j b := by
  rw [clear,Drop.cleared,Matrix.mul_assoc,Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply]
  rfl

theorem clear_local (p : Block J X) (M : Matrix J X (RingOf s X F))
    {R : Forms s X F} (hr : On (frozen s) R) {x y : Axis k → X}
    (h : ∀ j ∈ frozen s, j ≠ some i → x j = y j) (b : X) :
    clear p M (outputs i R) x b = clear p M (outputs i R) y b := by
  have e (c : X) : outputs i R x c = outputs i R y c := by
    apply hr
    intro j hj; by_cases n : j = some i
    · simp [n]
    · rw [Function.update_of_ne n,Function.update_of_ne n,h j hj n]
  simp only [clear_entry,e]

theorem adjust_on (hi : i ∉ s) (p : Block J X) (M : Matrix J X (RingOf s X F))
    {R : Forms s X F} (hr : On (frozen s) R) : On (frozen s) (adjust i p M R) := by
  intro x y h
  rw [adjust,adjust,h (some i) (by simp [frozen,slot,hi])]
  exact clear_local p M hr (fun j hj _ => h j hj) _

theorem read_const (R : Forms s X F) (c : F) :
    read s (fun x => C c * R x) = c • read s R := by
  have eq (t : List ↥s) (x : Axis k → X) (q : RingOf s X F) :
      (dirs s X F).mixed (t.map slot) x (C c * q) = C c * (dirs s X F).mixed (t.map slot) x q := by
    rw [translated,translated]
    induction t generalizing q with
    | nil => rfl
    | cons j t ih =>
      simp only [Directions.mixed,polynomialDirections,pderiv_C_mul]
      exact ih _
  ext; simp [read,roles,eq]

theorem read_sub (R V : Forms s X F) : read s (R - V) = read s R - read s V := by
  have eq : read s (R - V + V) = read s (R - V) + read s V := by
    ext; simp only [read,Pi.add_apply,Directions.mixed_add,map_add]
  rw [sub_add_cancel] at eq
  exact (eq_sub_iff_add_eq.mpr eq.symm)

theorem read_price (hi : i ∉ s) (p : Block J X) (M : Matrix J X (RingOf s X F))
    {R : Forms s X F} (hr : On (frozen s) R) (c : F) (hc : c * eval 0 (p.mat M).det = 1) :
    Cost (read s R - c • read s (adjust i p M R)) ((p.n+1) * 2^s.card) := by
  let d := dirs s X F
  let m := roles s
  let A := (p.mat M).adjugate * M.submatrix p.u id
  let f (j : Fin p.n) (x : Axis k → X) := outputs i R x (p.v j)
  let g (j : Fin p.n) (x : Axis k → X) := C c * A j (x (some i))
  let H := frozen s \ {some i}
  have hh : H.Nonempty := ⟨none,by simp [H,frozen,slot]⟩
  have hf (j) : On H (f j) := by
    intro x y e
    apply hr
    intro t ht
    by_cases h : t = some i
    · simp [h]
    · rw [Function.update_of_ne h,Function.update_of_ne h,e t ⟨ht,h⟩]
  have hg (j) : On {some i} (g j) := by intro x y e; simp only [g,e _ rfl]
  have fresh (t) (ht : t ∈ m) : t ∉ frozen s ∧ t ∉ ({some i} : Set (Axis k)) := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨fun h => h ⟨j,rfl⟩,fun e => hi (Option.some.inj e ▸ j.property)⟩
  have each (j) : Cost (read s (fun x => f j x * g j x)) (2^s.card) := by
    rw [← length_roles s]
    exact d.split (eval 0) m (nodup_roles s) hh (Set.singleton_nonempty _)
      (Set.disjoint_left.mpr fun _ a b => a.2 b)
      (fun t ht => ⟨fun e => (fresh t ht).1 e.1,(fresh t ht).2⟩) (hf j) (hg j)
  have sumcost (Y : Finset (Fin p.n)) : Cost (read s (fun x => ∑ j ∈ Y, f j x * g j x))
      (Y.card * 2^s.card) := by
    induction Y using Finset.induction_on with
    | empty =>
      unfold read
      simp only [sum_empty,Directions.mixed_zero,map_zero,card_empty,zero_mul]
      exact Cost.zero
    | insert j Y hj ih =>
      unfold read
      simp only [sum_insert hj,Directions.mixed_add,map_add,card_insert_of_notMem hj,add_mul,
        one_mul,Nat.add_comm (Y.card * _)]
      exact (each j).add ih
  let a := 1 - C c * (p.mat M).det
  have e : eval 0 a = 0 := by simp only [a,map_sub,map_one,map_mul,eval_C,hc,sub_self]
  have cost := d.correction (eval 0) m (nodup_roles s) (show (frozen s).Nonempty from
    ⟨none,by simp [frozen,slot]⟩) (fun t ht => (fresh t ht).1) hr a e
  have eq : R - (fun x => C c * adjust i p M R x) = fun x =>
      (∑ j, f j x * g j x) + a * R x := by
    ext x
    have z : outputs i R x (x (some i)) = R x := by simp [outputs]
    simp only [Pi.sub_apply,adjust,clear_entry,z,mul_sub,mul_sum,a,f,g,A]
    rw [show (∑ j, outputs i R x (p.v j) * (C c * ((p.mat M).adjugate * M.submatrix p.u id) j (x (some i)))) =
        ∑ j, C c * (outputs i R x (p.v j) * ((p.mat M).adjugate * M.submatrix p.u id) j (x (some i))) from
      sum_congr rfl fun _ _ => mul_left_comm _ _ _]
    rw [sub_mul,one_mul,mul_assoc]
    abel
  rw [← read_const,← read_sub,eq]
  unfold read
  simp only [Directions.mixed_add,map_add]
  refine ((sumcost univ).add cost).mono ?_
  simp only [m,length_roles,card_univ,Fintype.card_fin,add_mul,one_mul]
  exact Nat.add_le_add_left (Nat.sub_le _ _) _

end PartitionRank.Release
end
