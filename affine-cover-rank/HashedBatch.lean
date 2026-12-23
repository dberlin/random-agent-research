import AffineSampler
import Batch
import RestrictFlat
import JointHash

/-! Simultaneous linear restrictions followed by one deterministic batch.
The size of a bad list is charged per test, not per equation. -/
namespace AffineCoverRank.Flats
open Finset
noncomputable section
variable {d n M : ℕ} {I : Type} [Fintype I]

/-- The output is either a support bound, or a new label and affine map.
The image is an entire fiber, not just a subset. The normal rank in the
nonterminal case accounts for all losses to the simultaneous restrictions. -/
theorem hashed_batch (h : Cube d → ℝ) (T : I → Cube d → ℝ)
    (p m : I → ℕ) (U : ∀ i, Cube d →ₗ[ZMod 2] Cube (p i))
    (B : ∀ i, Finset (Cube (p i))) (group : Fin n → I) (v : Fin n → Cube d)
    (coordinates : ∀ i x, U i x = 0 ↔ ∀ j, group j = i → dot (v j) x = 0)
    (bad : ∀ i x, T i x ≠ 1 → U i x ∈ B i)
    (sizes : ∀ i, (B i).card ^ 2 ≤ 2 ^ m i) (price : ∀ i, sp (h*T i) ≤ M) :
    sp h ≤ 4^(∑ i, m i) * (2*n*M) ∨
      (2 ^ dim (Submodule.span (ZMod 2) (Set.range v)) < 2^(∑ i, m i) * (2 * sp h) ∧
       ∃ (g : Cube d → ℝ) (L : Cube d →ₗ[ZMod 2] Cube d) (c : Cube d),
         sp g ≤ sp h ∧ sp h ≤ 4^(∑ i, m i) * sp g ∧
         (∀ y, (∃ x, L x + c = y) ↔ ∀ i, U i y = U i c) ∧
         ∀ F : Cube d → ℝ, sp (g * (fun x => F (L x + c))) ≤
           sp (h*F) + sp F * (2*n*M)) := by
  classical
  obtain ⟨H,hsize,ann,inj⟩ := joint_hash p m U B (fun i => separate_answers (B i) (sizes i))
  obtain ⟨A,a,ran,fix,slice,keep⟩ := restrict_flat h H
  let R := fun x => A x + a
  let g := fun x => h (R x)
  let w := fun j => tr A (v j)
  have low : sp h ≤ 4^(∑ i, m i) * sp g := keep.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) hsize))
  have high : sp g ≤ sp h := sp_affine h A a
  have eq (j) (x y : Cube d) : dot (w j) x = dot (w j) y ↔
      dot (v j) (R x) = dot (v j) (R y) := by
    simp only [w,R,dot_tr,dot_add_right,add_left_inj]
  have chooseAnswer (j) : ∃ b, ∀ x, dot (w j) x ≠ b → T (group j) (R x) = 1 := by
    by_cases fail : ∃ y, T (group j) (R y) ≠ 1
    · obtain ⟨y,hy⟩ := fail
      refine ⟨dot (w j) y,fun x hx => ?_⟩
      by_contra hne
      have same := inj (group j) (R x) (R y) (plus_mem (slice x)
        (by rw [add_comm]; exact slice y)) (bad _ _ hne) (bad _ _ hy)
      have zero : U (group j) (R x + R y) = 0 := by rw [map_add,same,add_self_cube]
      have hz := (coordinates _ _).mp zero j rfl
      rw [dot_add_right] at hz
      exact hx ((eq j x y).mpr ((show ∀ a b : ZMod 2, a+b=0 → a=b by decide) _ _ hz))
    · exact ⟨0,fun x _ => Classical.byContradiction fun hx => fail ⟨x,hx⟩⟩
  choose b hb using chooseAnswer
  have pay (j) : sp (g * (fun x => T (group j) (R x))) ≤ M :=
    (sp_affine (h*T (group j)) A a).trans (price _)
  rcases batch g (fun j x => T (group j) (R x)) w b hb pay with stop|⟨narrow,P,z,sol,stable,cost⟩
  · exact Or.inl (low.trans (Nat.mul_le_mul_left _ stop))
  right
  constructor
  · have rank := restricted_rank v H A ran
    apply lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) rank)
    rw [pow_add,mul_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hsize))
      (Nat.mul_lt_mul_of_pos_left (narrow.trans_le (Nat.mul_le_mul_left _ high)) (by positivity))
  let Q := fun x => P (x+z)+z
  let c := R (Q 0)
  have comp (x) : (A.comp P) x + c = R (Q x) := by
    simp only [LinearMap.comp_apply,c,Q,R,map_add,map_zero,zero_add,add_assoc]
  have fiber (x y) : readings w x = readings w y ↔ ∀ i, U i (R x) = U i (R y) := by
    have iff0 (i) : U i (R x) = U i (R y) ↔ U i (R x + R y) = 0 := by
      rw [map_add (U i) (R x) (R y),add_eq_zero_iff_eq']
    have pair : ∀ a b : ZMod 2, a+b=0 ↔ a=b := by decide
    simp_rw [iff0,coordinates,dot_add_right _ (R x) (R y),pair]
    exact ⟨fun he _ j _ => (eq _ _ _).mp (congrFun he j),
      fun he => funext fun j => (eq _ _ _).mpr (he (group j) j rfl)⟩
  refine ⟨g,A.comp P,c,high,low,?_,fun F => ?_⟩
  · intro y
    constructor
    · rintro ⟨x,rfl⟩
      rw [comp]
      exact (fiber _ _).mp ((sol x).trans (sol 0).symm)
    · intro he
      have hy : y+c ∈ perp H := ann _ fun i => by rw [map_add,he,add_self_cube]
      have ry : R y = y := fix _ (plus_mem hy (slice (Q 0)))
      have sy : readings w y = b := ((fiber y (Q 0)).mpr (by rw [ry]; exact he)).trans (sol 0)
      exact ⟨y,by rw [comp,show Q y = y from stable _ sy,ry]⟩
  · simp_rw [comp]
    exact (cost (fun y => F (R y))).trans (Nat.add_le_add (sp_affine (h*F) A a)
      (Nat.mul_le_mul_right _ (sp_affine F A a)))

end
end AffineCoverRank.Flats
