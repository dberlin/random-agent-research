module

public import CornerLocateHeight
public import JointAllSketch
public import JointTransport

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Locate
open Classical Finset Module MvPolynomial Block Block.Joint

variable {K D J : Type} [Field K] {m n : ℕ}

/-- Physical entry rows after a product change of basis. -/
def physical (T : D → Table (Fin m) (Fin n) K) :
    Matrix (Positions m n) D (MvPolynomial (Parameters m n) K) :=
  Matrix.of fun i d => ∑ j : Positions m n, (∏ a, X (a,i a,j a)) * C (T d j)

theorem physical_eval (T : D → Table (Fin m) (Fin n) K) (x : Parameters m n → K)
    (i : Positions m n) (d : D) : (physical T).map (eval x) i d = axisChange x (T d) i := by
  simp only [physical,Matrix.map_apply,Matrix.of_apply,map_sum,map_mul,map_prod,eval_X,eval_C]
  rfl

/-- Maximality is independent of the numbering of a finite list of rows. -/
theorem best_rows [Fintype D] {T : D → Table (Fin m) (Fin n) K}
    {x : Parameters m n → K} (best : MaximalTests (physical T) x)
    {L : Type} [Fintype L] (a : L → Positions m n) (y : Parameters m n → K) :
    (((physical T).map (eval y)).submatrix a id).rank ≤
      (((physical T).map (eval x)).submatrix a id).rank := by
  let s := univ.image a
  let u : L → ↥s := fun l => ⟨a l,mem_image_of_mem a (mem_univ _)⟩
  have onto (i : ↥s) : ∃ l, a l = i.val := by
    obtain ⟨l,_,h⟩ := mem_image.mp i.property
    exact ⟨l,h⟩
  choose v hv using onto
  have rank (M : Matrix (Positions m n) D K) :
      (M.submatrix a id).rank = (rowTest M s id).rank := by
    refine le_antisymm ((rowTest M s id).rank_submatrix_le u id) ?_
    have h : (M.submatrix a id).submatrix v id = rowTest M s id := by
      ext i d; simp [rowTest,hv]
    rw [← h]
    exact Matrix.rank_submatrix_le _ _ _
  rw [rank,rank]
  exact best s id y

/-- Mix only the indicated high rows of the physical product change. -/
private theorem mix {I : Finset (Fin m)} (B : Box I (Fin n)) (x : Parameters m n → K)
    (A : Changes B.side K) : ∃ y : Parameters m n → K,
      ∀ (T : Table (Fin m) (Fin n) K) (r : Rect B.side) (l : Row I (Fin n)),
        axisChange y T (B.point r l) =
          (act A).mulVec (fun s => axisChange x T (B.point s l)) r := by
  let row (i : {i // i ∉ I}) (k : Fin (B.side i)) (j : Fin n) :=
    ∑ s, A i k s * x (i.val,B.letter i s,j)
  let y : Parameters m n → K := fun p => if h : p.1 ∈ I then x p else
    Function.extend (B.letter ⟨p.1,h⟩) (row ⟨p.1,h⟩) (fun _ _ => 0) p.2.1 p.2.2
  refine ⟨y,fun T r l => ?_⟩
  have weight (j : Positions m n) :
      (∏ a, y (a,B.point r l a,j a)) =
      ∑ s, act A r s * ∏ a, x (a,B.point s l a,j a) := by
    let low := ∏ a : {a // a ∈ I}, x (a.val,l a,j a.val)
    have xeq (s : Rect B.side) : (∏ a, x (a,B.point s l a,j a)) =
        low * ∏ i : {i // i ∉ I}, x (i.val,B.letter i (s i),j i.val) := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun a => a ∈ I)]
      congr 1
      · exact prod_congr (by ext; simp) fun a _ => by simp [Box.point,combine,stitch,a.property]
      · exact prod_congr rfl fun a _ => by simp [Box.point,combine,stitch,a.property,Box.place]
    have yeq : (∏ a, y (a,B.point r l a,j a)) =
        low * ∏ i : {i // i ∉ I}, row i (r i) (j i.val) := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun a => a ∈ I)]
      congr 1
      · exact prod_congr (by ext; simp) fun a _ => by simp [y,Box.point,combine,stitch,a.property]
      · refine prod_congr rfl fun a _ => ?_
        simp only [y,dite_eq_right a.property]
        have h : B.point r l a.val = B.letter a (r a) := by
          simp [Box.point,combine,stitch,a.property,Box.place]
        rw [h,(B.letter a).injective.extend_apply]
    rw [yeq]
    simp only [row,Fintype.prod_sum,prod_mul_distrib,mul_sum,xeq,act,Matrix.of_apply]
    exact sum_congr rfl fun s _ => mul_left_comm _ _ _
  change (∑ j, (∏ a, y (a,B.point r l a,j a)) * T j) =
    ∑ s, act A r s * ∑ j, (∏ a, x (a,B.point s l a,j a)) * T j
  simp only [weight,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

/-- All rectangles at once from the ordinary maximal physical row tests.
No maximality condition involving the functional slice is needed. -/
theorem maxOff_of_maximal [Fintype D] {T : D → Table (Fin m) (Fin n) K}
    {x : Parameters m n → K} (best : MaximalTests (physical T) x)
    {I : Finset (Fin m)} (B : Box I (Fin n)) :
    MaxOff B.c (B.rows (fun d => axisChange x (T d))) := by
  intro A
  obtain ⟨y,h⟩ := mix B x A
  let a (p : {r : Rect B.side // r ≠ B.c} × ↥B.low) := B.point p.1.val p.2.val
  have eq (u : Parameters m n → K) : ((physical T).map (eval u)).submatrix a id =
      Matrix.of (fun p d => axisChange u (T d) (B.point p.1.val p.2.val)) := by
    ext p d
    exact physical_eval T u _ _
  have le := best_rows best a y
  rw [eq,eq] at le
  have off : offRows B.c (B.rows (fun d => axisChange x (T d))) A =
      Matrix.of (fun p d => axisChange y (T d) (B.point p.1.val p.2.val)) := by
    ext p d
    rw [offRows,Matrix.of_apply,Matrix.of_apply,h]
    unfold Matrix.mulVec dotProduct
    exact sum_congr (by ext; simp) fun _ _ => rfl
  rw [off]
  exact le

private theorem injective_of_delta {x : Parameters m n → K}
    (best : MaximalTests (physical (fun i : Positions m n => Pi.single i (1 : K))) x) :
    Function.Injective (axisChange x) := by
  let T (i : Positions m n) : Table (Fin m) (Fin n) K := Pi.single i 1
  let A (y : Parameters m n → K) := (physical T).map (eval y)
  let δ : Parameters m n → K := fun p => if p.2.1 = p.2.2 then 1 else 0
  have entry (y) (i j) : A y i j = ∏ a, y (a,i a,j a) := by
    rw [show A y i j = axisChange y (T j) i from physical_eval T y i j]
    simp [axisChange,T,Pi.single_apply]
  have identity : A δ = 1 := by
    ext i j
    rw [entry,Matrix.one_apply]
    by_cases h : i = j
    · subst j; simp [δ]
    obtain ⟨a,ha⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ a) (ite_eq_right ha)
  have le : (A δ).rank ≤ (A x).rank := best_rows best id δ
  rw [identity,Matrix.rank_one] at le
  have same : (A x).mulVecLin = axisChange x := by
    apply LinearMap.ext
    intro u
    funext i
    change (∑ j, A x i j * u j) = ∑ j, (∏ a, x (a,i a,j a)) * u j
    simp_rw [entry]
  rw [← same]
  apply LinearMap.injective_iff_surjective.mpr
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_pi]
  exact le_antisymm (Matrix.rank_le_card_width (A x)) le

/-- A single invertible change over the chosen subfield works for a finite
family, every proper set of low axes and every physical high rectangle. -/
theorem generic_boxes {A : Type} [Finite A] (F : Subfield K) [Infinite F]
    {D : A → Type} [∀ a, Fintype (D a)] (T : ∀ a, D a → Table (Fin m) (Fin n) K) :
    ∃ x : Parameters m n → K, (∀ p, x p ∈ F) ∧ Function.Injective (axisChange x) ∧
      ∀ a, MaximalTests (physical (T a)) x ∧ ∀ {I : Finset (Fin m)} (B : Box I (Fin n)),
        MaxOff B.c (B.rows (fun d => axisChange x (T a d))) := by
  let E : Option A → Type
    | none => Positions m n
    | some a => D a
  let _ : ∀ j, Fintype (E j) := fun j => by cases j <;> simp only [E] <;> infer_instance
  let U : ∀ j, E j → Table (Fin m) (Fin n) K
    | none => fun i => Pi.single i 1
    | some a => T a
  obtain ⟨z,h⟩ := maximal_tests F (D := E) (fun j => physical (U j))
  let x : Parameters m n → K := fun p => z p
  exact ⟨x,fun p => (z p).property,injective_of_delta (x := x) (h none),fun a =>
    ⟨h (some a),fun B => maxOff_of_maximal (T := T a) (x := x) (h (some a)) B⟩⟩

#check maxOff_of_maximal
#print axioms maxOff_of_maximal
#check generic_boxes
#print axioms generic_boxes
end SliceCore.Corner.Locate
