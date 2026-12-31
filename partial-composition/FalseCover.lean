module

public import FalseLift
public import LiftLinear

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.FalseSide
open Finset Secret
open scoped Classical

lemma color_width {I L W : Type} [Fintype L] (F : Family I L W) (b : Bool) :
    Width (F.colorOr b) (Fintype.card L) := by
  rintro x ⟨t,⟨used,hit⟩,col⟩
  refine ⟨univ.image (F.key t),card_image_le.trans (le_of_eq (card_univ)),?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact hit j
  · exact fun y h => ⟨t,⟨used,fun j => h _ (mem_image_of_mem _ (mem_univ j))⟩,col⟩

/-- For either total OR, a cover of just the false pairs needs at least
    `2^r` rectangles, even allowing overlap or repeated rectangles. -/
theorem color_cost {N : ℕ} (P : Printed N) (b : Bool) (pos : 0 < bdeg P.family.promise) :
    ∃ r : ℕ, bdeg P.family.promise ≤ r*P.width ∧ Costs (P.family.colorOr b) (2^r) := by
  have le : bdeg P.family.promise ≤ bdeg (total (P.family.colorOr b)) :=
    recode _ b (fun _ _ h => P.family.color_extends b h)
  obtain ⟨z,hz,_,bound⟩ := witness (color_width P.family b) (pos.trans_le le)
  exact ⟨(zeros z).card,le.trans bound,cover hz⟩

/-- Same printed list and the same binary lift for the small partial
    cover, the bounded-margin lower bounds and the false-cover obstruction
    for *both* totalizations. The exponent satisfies `N < 2^68 r w`. -/
theorem linear_covers {N : ℕ} (large : 16 ≤ Linear.depth N) :
    ∃ P : Printed N, P.width ≤ 2^((Linear.depth N+11)*(1+4*(Linear.depth N+1))) ∧
      N < 2^68 * bdeg P.family.promise ∧ Upper P.family.promise (2^(82*P.width)) ∧
      Lower P.family.promise ∧ ∀ b, Lower (total (P.family.colorOr b)) ∧
        ∃ r : ℕ, N < 2^68 * (r*P.width) ∧ Costs (P.family.colorOr b) (2^r) := by
  obtain ⟨P,w,d,u,l,ext⟩ := linear_separation large
  have pos : 0 < bdeg P.family.promise := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at d
  refine ⟨P,w,d,u,l,fun b => ?_⟩
  obtain ⟨r,bound,c⟩ := color_cost P b pos
  exact ⟨(ext b).2,r,d.trans_le (Nat.mul_le_mul_left _ bound),c⟩

end PartialComposition.Pattern.FalseSide
