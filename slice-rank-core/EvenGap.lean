module
public import EvenGapSplit
public import EvenGapSupport
import all JointGenericRank
import all JointPencil

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule EvenGap
variable {k X I J : Type} [Field k] [Fintype I] [Fintype X] [Fintype J]
local notation "E" => JointField k (J × J) Empty

omit [Fintype X] in
/-- An invariant pair for the generic samples is invariant for the original
operators after scalar extension. -/
private theorem sample_pair (A : J → Matrix X I k) (C : Matrix J J E)
    (onto : Function.Surjective C.mulVec) (U : Submodule E (I → E)) (B : Submodule E (X → E))
    (sub : ∀ j, U.map (evaluatePencil A (C.col j)).mulVecLin ≤ B) (j : J) :
    U.map ((A j).map (algebraMap k E)).mulVecLin ≤ B := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨a, ha⟩ := onto (fun l => if l = j then 1 else 0)
  have mem : (∑ i, a i • (evaluatePencil A (C.col i)).mulVecLin v) ∈ B :=
    B.sum_mem fun i _ => B.smul_mem _ (sub i ⟨v, hv, rfl⟩)
  convert mem using 1
  funext x
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, evaluatePencil, Matrix.of_apply,
    Matrix.col_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := J)) (t := Finset.univ (α := I))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  have step (l : J) : (∑ i, a i * (C l i * algebraMap k E (A l x t) * v t)) =
      (if l = j then 1 else 0) * algebraMap k E (A l x t) * v t := by
    rw [← show (∑ i, C l i * a i) = _ from congrFun ha l, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ac_rfl
  simp_rw [step]
  simp [ite_mul]

/-- Refined form of Theorem 31: the slack pays for both excess dimensions
after removing the common kernel and unused outputs. -/
theorem generic_rank_support_bound [Nonempty J] (A : J → Matrix X I k) :
    Fintype.card J * cost A + finrank k (⨆ j, (A j).mulVecLin.range : Submodule k (X → k)) +
      finrank k (I → k) ≤ 2 * Fintype.card J * genericRank A + cost A +
      finrank k (⨅ j, (A j).mulVecLin.ker : Submodule k (I → k)) := by
  let C : Matrix J J E := Matrix.of fun j i => jointX k (j,i)
  let T := fun i => (evaluatePencil A (C.col i)).mulVecLin
  let e := finrank k (I → k) - cost A
  let m := finiteOrder ((J × J) ⊕ Empty)
  have price : Price T e := basis_price A C variable_basis e (pencil_price m A e (ncRank_price _))
  obtain ⟨W,B,w,b,bound⟩ := support_bound T e price (fun i j => pencil_tangent A i (C.col j))
  have size : finrank E (I → E) = finrank k (I → k) := by simp
  have zero : initialSpace m (⊥ : Submodule E (X → E)) = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [finrank_initialSpace, finrank_bot])
  have full : initialSpace m (⊤ : Submodule E (I → E)) = ⊤ :=
    eq_top_of_finrank_eq (by rw [finrank_initialSpace, finrank_top, size])
  have small : initialSpace m W ≤ ⨅ j, (A j).mulVecLin.ker := by
    refine le_iInf fun j => ?_
    have h := initial_map m (A j) W ⊥ (sample_pair A C variable_basis W ⊥ w j)
    rw [zero, map_le_iff_le_comap] at h
    exact h
  have large : (⨆ j, (A j).mulVecLin.range) ≤ initialSpace m B := by
    refine iSup_le fun j => ?_
    have h := initial_map m (A j) ⊤ B (sample_pair A C variable_basis ⊤ B b j)
    rwa [full, Submodule.map_top] at h
  have wdim := finrank_mono small
  have bdim := finrank_mono large
  rw [finrank_initialSpace] at wdim bdim
  change finrank E W ≤ _ at wdim
  change _ ≤ finrank E B at bdim
  have upper : (∑ i, finrank E (LinearMap.range (T i))) ≤ Fintype.card J * genericRank A := by
    calc
      _ ≤ ∑ _i : J, genericRank A := Finset.sum_le_sum fun i _ => rank_evaluate_le A (C.col i)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have le : cost A ≤ finrank k (I → k) :=
    (ncRank_min _).2 ⟨⊥, ⊥, fun _ => by simp, by simp⟩
  have split := congrArg (Fintype.card J * ·) (show finrank k (I → k) = e + cost A from
    (Nat.sub_add_cancel le).symm)
  rw [Nat.mul_add] at split
  rw [size] at bound
  rw [Nat.mul_assoc 2]
  unfold e at *
  omega

/-- At equality the effective input and output dimensions both equal the
noncommutative rank, even before passing to a minimal tight block. -/
theorem generic_rank_equality_dimensions [Nonempty J] (A : J → Matrix X I k)
    (eq : (Fintype.card J + 1) * ncRank (fun j => (A j).mulVecLin) =
      2 * Fintype.card J * genericRank A) :
    finrank k (I → k) - finrank k (⨅ j, (A j).mulVecLin.ker : Submodule k (I → k)) =
      ncRank (fun j => (A j).mulVecLin) ∧
    finrank k (⨆ j, (A j).mulVecLin.range : Submodule k (X → k)) =
      ncRank (fun j => (A j).mulVecLin) := by
  let W := ⨅ j, (A j).mulVecLin.ker
  let B := ⨆ j, (A j).mulVecLin.range
  have h : cost A ≤ finrank k (I → k) - finrank k W + finrank k (⊥ : Submodule k (X → k)) :=
    (ncRank_min _).2 ⟨W,⊥,fun j => map_le_iff_le_comap.mpr (iInf_le _ j),rfl⟩
  have g : cost A ≤ finrank k (I → k) - finrank k (⊤ : Submodule k (I → k)) + finrank k B :=
    (ncRank_min _).2 ⟨⊤,B,fun j => by
      rw [Submodule.map_top]
      exact le_iSup (fun i => (A i).mulVecLin.range) j,rfl⟩
  rw [finrank_bot] at h
  rw [finrank_top] at g
  have bound := generic_rank_support_bound A
  change Fintype.card J * cost A + finrank k B + _ ≤ _ + _ + finrank k W at bound
  change (Fintype.card J + 1) * cost A = _ at eq
  rw [Nat.succ_mul] at eq
  change finrank k (I → k) - finrank k W = cost A ∧ finrank k B = cost A
  have := W.finrank_le
  omega

private theorem minimal_odd (A : J → Matrix X I k) (sharp : Sharp A) (pos : 0 < cost A)
    (minimal : ∀ D : J → Matrix X I k, Sharp D → 0 < cost D → cost A ≤ cost D) :
    Odd (Fintype.card J) := by
  let C : Matrix J J E := Matrix.of fun j i => jointX k (j,i)
  let T := fun i => (evaluatePencil A (C.col i)).mulVecLin
  let e := finrank k (I → k) - cost A
  have size : finrank E (I → E) = finrank k (I → k) := by simp
  have le : cost A ≤ finrank k (I → k) :=
    (ncRank_min _).2 ⟨⊥, ⊥, fun _ => by simp, by simp⟩
  have base (U : Submodule k (I → k)) (B : Submodule k (X → k))
      (sub : ∀ j, U.map (A j).mulVecLin ≤ B) :
      finrank k U ≤ finrank k B + e ∧
      (finrank k U = finrank k B + e → finrank k B = 0 ∨ finrank k U = finrank k (I → k)) := by
    refine ⟨ncRank_price _ U B sub, ?_⟩
    intro eq
    by_contra! bad
    have := U.finrank_le
    unfold e at eq
    obtain ⟨D,hD,pD,lt⟩ := smaller A sharp U B sub (by omega) (by omega) (by omega)
    exact lt.not_ge (minimal D hD pD)
  have rigid (U : Submodule E (I → E)) (B : Submodule E (X → E))
      (sub : ∀ j, U.map (T j) ≤ B) : finrank E U ≤ finrank E B + e ∧
      (finrank E U = finrank E B + e → finrank E B = 0 ∨ finrank E U = finrank E (I → E)) := by
    let m := finiteOrder ((J × J) ⊕ Empty)
    have h := base (initialSpace m U) (initialSpace m B) fun j =>
      initial_map m (A j) U B (sample_pair A C variable_basis U B sub j)
    rw [finrank_initialSpace, finrank_initialSpace] at h
    rw [size]
    exact h
  have tangent : ∀ i j, (T i).ker.map (T j) ≤ (T i).range := fun i j => pencil_tangent A i (C.col j)
  apply odd_samples T e (by rw [size]; unfold e; omega) rigid tangent
  apply le_antisymm (extra_sample T e (fun U B h => (rigid U B h).1) tangent)
  have upper : (∑ i, finrank E (LinearMap.range (T i))) ≤ Fintype.card J * genericRank A := by
    calc
      _ ≤ ∑ _i : J, genericRank A := Finset.sum_le_sum fun i _ => rank_evaluate_le A (C.col i)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [size, show finrank k (I → k) - e = cost A from Nat.sub_sub_self le, sharp, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ upper

/-- Equality in Theorem 31 with positive compression rank forces an odd number
of generators, without assuming independence or full support. -/
theorem generic_rank_equality_odd (A : J → Matrix X I k)
    (pos : 0 < ncRank (fun j => (A j).mulVecLin))
    (eq : (Fintype.card J + 1) * ncRank (fun j => (A j).mulVecLin) =
      2 * Fintype.card J * genericRank A) : Odd (Fintype.card J) := by
  let P (n : ℕ) := ∃ D : J → Matrix X I k, Sharp D ∧ 0 < cost D ∧ cost D = n
  have ex : ∃ n, P n := ⟨_,A,eq,pos,rfl⟩
  obtain ⟨D,h,p,d⟩ := Nat.find_spec ex
  exact minimal_odd D h p fun G g q => d.le.trans (Nat.find_min' ex ⟨G,g,q,rfl⟩)

/-- Theorem 31, even case. The all-zero family is the only equality case. -/
theorem generic_rank_ratio_even (A : J → Matrix X I k) (nz : A ≠ 0) (even : Even (Fintype.card J)) :
    (Fintype.card J + 1) * ncRank (fun j => (A j).mulVecLin) <
      2 * Fintype.card J * genericRank A := by
  have pos : 0 < ncRank (fun j => (A j).mulVecLin) := by
    obtain ⟨U,B,sub,val⟩ := (ncRank_min fun j => (A j).mulVecLin).1
    by_contra! h
    have := U.finrank_le
    have full : U = ⊤ := eq_top_of_finrank_eq (by omega)
    have bot : B = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    apply nz
    funext j
    apply Matrix.toLin'.injective
    change (A j).mulVecLin = Matrix.toLin' 0
    rw [map_zero, ← LinearMap.range_eq_bot]
    have s := sub j
    rw [full, bot, Submodule.map_top] at s
    exact le_bot_iff.mp s
  apply lt_of_le_of_ne (generic_rank_ratio A)
  intro eq
  obtain ⟨a,ha⟩ := even
  obtain ⟨b,hb⟩ := generic_rank_equality_odd A pos eq
  omega

#check generic_rank_support_bound
#print axioms generic_rank_support_bound
#check generic_rank_equality_dimensions
#print axioms generic_rank_equality_dimensions
#check generic_rank_equality_odd
#print axioms generic_rank_equality_odd
#check generic_rank_ratio_even
#print axioms generic_rank_ratio_even
end SliceCore.Block.JointKernel
