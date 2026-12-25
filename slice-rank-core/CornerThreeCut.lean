module

public import CornerThreeTest

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Locate.Three
open Classical Finset Module MvPolynomial Block Block.Joint Block.MultiAxis

variable {K : Type} [Field K] {n b r : ℕ} {I : Finset (Fin 4)}

abbrev Letters (I : Finset (Fin 4)) (n b : ℕ) := fun _ : ↥I => {x : Fin n // x.val + 1 < b}

def row (x : Point (Letters I n b)) : Row I (Fin n) := fun a => (x a).val

def words (z : Col I (Fin n)) (b : ℕ) : Point (Letters I n b) ≃ ↥(initialBox I z b).low where
  toFun x := ⟨row x,mem_filter.mpr ⟨mem_univ _,fun a => (x a).property⟩⟩
  invFun x a := ⟨x.val a,(mem_filter.mp x.property).2 a⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev project (K : Type) [Field K] (z : Col I (Fin n)) (b : ℕ) :=
  LinearEquiv.funCongrLeft K K (words z b)

/-- Pulling the test back to all low letters just pads each factor by zero. -/
private theorem eval_single {dec : DecidableEq (Row I (Fin n))} (z : Col I (Fin n))
    (p : Params (Letters I n b) r → K)
    (q : Row I (Fin n)) :
    eval p (test K (Letters I n b) r ((initialBox I z b).project (project K z b).toLinearMap
      (@Pi.single _ (fun _ => K) _ dec q 1))) =
    tucker (X := fun _ : ↥I => Fin n) (fun y => p (.inl y))
      (fun u => if h : u.2.2.val + 1 < b then p (.inr ⟨u.1,u.2.1,⟨u.2.2,h⟩⟩) else 0) q := by
  let : DecidableEq ↥I := fun _ _ => propDecidable _
  rw [eval_test]
  unfold MultiAxis.pair
  change (∑ x : Point (Letters I n b), _ * (@Pi.single _ (fun _ => K) _ dec q 1) (row x)) = _
  by_cases h : ∀ a, (q a).val + 1 < b
  · let x : Point (Letters I n b) := fun a => ⟨q a,h a⟩
    rw [sum_eq_single_of_mem x (mem_univ _)]
    · rw [show row x = q from rfl,Pi.single_eq_same,mul_one]
      unfold tucker entry
      refine sum_congr rfl fun y _ => congrArg (_ * ·) (prod_congr rfl fun a _ => ?_)
      simp [h a,x]
    intro y _ ne
    have no : row y ≠ q := fun eq => ne (funext fun a => Subtype.ext (congrFun eq a))
    rw [Pi.single_eq_of_ne no,mul_zero]
  obtain ⟨a,ha⟩ := not_forall.mp h
  trans (0 : K)
  · apply sum_eq_zero
    intro x _
    have no : row x ≠ q := fun eq => ha (eq ▸ (show (row x a).val + 1 < b from (x a).property))
    rw [Pi.single_eq_of_ne no,mul_zero]
  symm
  apply sum_eq_zero
  intro y _
  apply mul_eq_zero_of_right
  apply prod_eq_zero (mem_univ a)
  simp [ha]

/-- Of the two sides of a nontrivial cut of three axes, one is a singleton. -/
private theorem split_rank (card : I.card = 3) (D : Finset (Fin 4)) (split : Box.Splits I D)
    (T : Row I (Fin n) → K) (bound : ∀ a, (flatten (X := fun _ : ↥I => Fin n) T a).rank ≤ r) :
    (Matrix.of fun (x : Box.Fixed I D (Fin n)) (y : Box.Free I D (Fin n)) =>
      T (Box.join I D (x,y))).rank ≤ r := by
  obtain ⟨⟨i,hi,di⟩,⟨j,hj,dj⟩⟩ := split
  have count := card_sdiff_add_card_inter I D
  by_cases one : (I \ D).card ≤ 1
  · let a : ↥I := ⟨i,hi⟩
    have rest (k : {k : ↥I // k ≠ a}) : k.val.val ∈ D := by
      by_contra hk
      exact k.property (Subtype.ext (card_le_one_iff.mp one (mem_sdiff.mpr ⟨k.val.property,hk⟩)
        (mem_sdiff.mpr ⟨hi,di⟩)))
    let M := flatten (X := fun _ : ↥I => Fin n) T a
    refine le_trans (le_of_eq (congrArg Matrix.rank ?_)) ((M.rank_submatrix_le
      (fun x : Box.Fixed I D (Fin n) => x ⟨a,di⟩)
      (fun y : Box.Free I D (Fin n) => fun k => y ⟨k.val,rest k⟩)).trans (bound a))
    ext x y
    apply congrArg T
    apply (@Equiv.piSplitAt _ (fun _ _ => propDecidable _) a (fun _ => Fin n)).eq_symm_apply.mpr
    apply Prod.ext
    · change Box.join I D (x,y) a = _
      simp [Box.join,a,di]
    · funext k
      change Box.join I D (x,y) k.val = _
      simp [Box.join,rest k]
  · have two : (I ∩ D).card ≤ 1 := by omega
    let a : ↥I := ⟨j,hj⟩
    have rest (k : {k : ↥I // k ≠ a}) : k.val.val ∉ D := fun hk =>
      k.property (Subtype.ext (card_le_one_iff.mp two (mem_inter.mpr ⟨k.val.property,hk⟩)
        (mem_inter.mpr ⟨hj,dj⟩)))
    let M := flatten (X := fun _ : ↥I => Fin n) T a
    rw [← Matrix.rank_transpose]
    refine le_trans (le_of_eq (congrArg Matrix.rank ?_)) ((M.rank_submatrix_le
      (fun y : Box.Free I D (Fin n) => y ⟨a,dj⟩)
      (fun x : Box.Fixed I D (Fin n) => fun k => x ⟨k.val,rest k⟩)).trans (bound a))
    ext y x
    apply congrArg T
    apply (@Equiv.piSplitAt _ (fun _ _ => propDecidable _) a (fun _ => Fin n)).eq_symm_apply.mpr
    apply Prod.ext
    · change Box.join I D (x,y) a = _
      simp [Box.join,a,dj]
    · funext k
      change Box.join I D (x,y) k.val = _
      simp [Box.join,rest k]

theorem cut_rank (card : I.card = 3) (z : Col I (Fin n)) (D : Finset (Fin 4))
    (pos : 1 ≤ r) (p : Params (Letters I n b) r → K) :
    ((initialBox I z b).testCut (project K z b).toLinearMap (test K (Letters I n b) r) D p).rank ≤ r := by
  by_cases split : Box.Splits I D
  · let c : Cube ↥I r → K := fun y => p (.inl y)
    let U : Param (fun _ : ↥I => Fin n) (Fin r) → K := fun u =>
      if h : u.2.2.val + 1 < b then p (.inr ⟨u.1,u.2.1,⟨u.2.2,h⟩⟩) else 0
    have bound (a : ↥I) : (flatten (tucker c U) a).rank ≤ r := by
      convert tucker_rank c U a using 2
    refine le_trans (le_of_eq (congrArg Matrix.rank ?_))
      (split_rank card D split (tucker c U) bound)
    ext x y
    exact eval_single z p (Box.join I D (x,y))
  exact ((initialBox I z b).nonsplit _ _ D split p).trans pos

#check cut_rank
#print axioms cut_rank
end SliceCore.Corner.Locate.Three
