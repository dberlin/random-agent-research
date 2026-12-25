module
public import PairedArm
public import Mathlib.Data.Finset.Prod

@[expose] public section
namespace SliceCore.Corner.Cross
open Classical Finset Block
variable {m n : ℕ} {J : Finset (Fin m × Fin n)} {x : Fin m} {y : Fin n}

/-- Price of a cross through the initial rows and columns. All indices here
are zero-based. The first two strips cost `x + y + 1` cells together. -/
def width (j x y : ℕ) := Nat.sqrt (j - (x+y+1)) + 1

private theorem square (hit : (x,y) ∈ J) (down : IsLowerSet (J : Set (Fin m × Fin n)))
    {k : ℕ} (box : ∀ i j : ℕ, i < k → j < k → ∃ p ∈ J, p.1.val = i+1 ∧ p.2.val = j+1) :
    x.val + y.val + 1 + k^2 ≤ J.card := by
  let A := (range (x.val+1)).image fun i => (i,(0 : ℕ))
  let B := (range y.val).image fun j => ((0 : ℕ),j+1)
  let C := (range k ×ˢ range k).image fun p => (p.1+1,p.2+1)
  let f (p : Fin m × Fin n) := (p.1.val,p.2.val)
  have sub : A ∪ B ∪ C ⊆ J.image f := by
    have xm := x.isLt
    have yn := y.isLt
    intro p hp
    rcases mem_union.mp hp with hab | hc
    · rcases mem_union.mp hab with ha | hb
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
        have h := mem_range.mp hi
        refine mem_image.mpr ⟨(⟨i,by omega⟩,⟨0,by omega⟩),down ?_ hit,rfl⟩
        exact ⟨Nat.le_of_lt_succ h,Nat.zero_le _⟩
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
        have h := mem_range.mp hj
        refine mem_image.mpr ⟨(⟨0,by omega⟩,⟨j+1,by omega⟩),down ?_ hit,rfl⟩
        exact ⟨Nat.zero_le _,h⟩
    · obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hc
      obtain ⟨hi,hj⟩ := mem_product.mp h
      obtain ⟨p,hp,hx,hy⟩ := box i j (mem_range.mp hi) (mem_range.mp hj)
      exact mem_image.mpr ⟨p,hp,Prod.ext hx hy⟩
  have ab : Disjoint A B := by
    rw [disjoint_left]
    intro p ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    simp [B] at hb
  have abc : Disjoint (A ∪ B) C := by
    rw [disjoint_left]
    intro p h hc
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hc
    simp [A,B] at h
  have bound := (card_le_card sub).trans card_image_le
  rw [card_union_of_disjoint abc,card_union_of_disjoint ab] at bound
  have inj : Function.Injective (fun p : ℕ × ℕ => (p.1+1,p.2+1)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simpa using h
  unfold A B C at bound
  rw [card_image_of_injective _ (by simp [Function.Injective]),
    card_image_of_injective _ (by simp [Function.Injective]),card_image_of_injective _ inj,
    card_product,card_range,card_range,card_range] at bound
  rw [sq]; omega

theorem cover (hit : (x,y) ∈ J) (down : IsLowerSet (J : Set (Fin m × Fin n))) :
    x.val + y.val + 1 ≤ J.card ∧
    ∀ p ∈ J, p.1.val < width J.card x.val y.val ∨ p.2.val < width J.card x.val y.val := by
  constructor
  · simpa using square hit down (k := 0) (by intros; omega)
  intro p hp
  by_contra! bad
  let k := width J.card x.val y.val
  have hx : k ≤ p.1.val := bad.1
  have hy : k ≤ p.2.val := bad.2
  have h := square hit down (k := k) fun i j hi hj => by
    refine ⟨(⟨i+1,by omega⟩,⟨j+1,by omega⟩),down ?_ hp,rfl,rfl⟩
    exact ⟨Nat.le_trans hi hx,Nat.le_trans hj hy⟩
  have lt : J.card - (x.val+y.val+1) < k^2 := by
    rw [sq]; exact Nat.lt_succ_sqrt _
  omega

/-- Charge the cross width itself, not the rank of the normal functional.
Its square after losing just one line is paid by the interior. -/
theorem arm {q a b c d h g z X Y Z : ℕ}
    (hit : (x,y) ∈ J) (down : IsLowerSet (J : Set (Fin m × Fin n)))
    (sum : a+b+c+d+h+g ≤ q) (hx : X ≤ a+(x.val+1)) (hy : Y ≤ b+(y.val+1))
    (hz : Z ≤ c+z) (high : q < z) (rect : J.card*z ≤ d*z+h*J.card+g)
    (charge : z ≤ h*width J.card x.val y.val+g) :
    27*(X+Y+Z-(2*q+1))^2 ≤ 4*(q+1-X-Y)^3 ∧
    27*(Z-2*q)^2 ≤ 4*(q+1-a-b-c-(x.val+1)-(y.val+1))^3 := by
  have strips := (cover hit down).1
  let t := Nat.sqrt (J.card - (x.val+y.val+1))
  have ts : t^2 ≤ J.card - (x.val+y.val+1) := by rw [sq]; exact Nat.sqrt_le _
  change z ≤ h*(t+1)+g at charge
  apply Paired.paired_arm (D := (t+1)^2) sum (by omega) hx hy hz high rect _ charge
  · rw [Nat.cast_pow,Real.sqrt_sq (by positivity)]
    exact_mod_cast charge
  · exact Nat.one_le_pow _ _ (by omega)
  · nlinarith only [show t^2 + (x.val+y.val+1) ≤ J.card by omega]
  · have := Nat.pow_le_pow_left (show t+1-2 ≤ t by omega) 2
    omega

#check cover
#print axioms cover
#check arm
#print axioms arm
end SliceCore.Corner.Cross
