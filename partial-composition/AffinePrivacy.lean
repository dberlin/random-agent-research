module
public import PathAccess

@[expose] public section
namespace PartialComposition.Secret.Linear.LocalRead

variable {n : ℕ} {J : Type} (E : (Fin n → Bool) → J → ℕ) (c : Fin n) (S : Set J)

def ColorMask : Prop :=
  ∃ u : Fin n → Bool, u c = true ∧
    ∀ x : Fin n → Bool, ∀ j ∈ S, E (fun i => x i ^^ u i) j = E x j

def AffineColorPredictor : Prop :=
  ∃ f : (S → ℕ) → Bool,
    (∀ x, f (fun j : S => E x j.val) = x c) ∧
    ∀ x y z, f (fun j : S => E x j.val ^^^ E y j.val ^^^ E z j.val) =
      (f (fun j : S => E x j.val) ^^ f (fun j : S => E y j.val) ^^
        f (fun j : S => E z j.val))

theorem colorMask_excludes_prediction (mask : ColorMask E c S)
    (f : (S → ℕ) → Bool) (predict : ∀ x, f (fun j : S => E x j.val) = x c) : False := by
  obtain ⟨u, hu, h⟩ := mask
  have eq := congrArg f (funext fun j : S => h (fun _ => false) j.val j.property)
  rw [predict, predict] at eq
  simp [hu] at eq

variable (affine : ∀ (x y z : Fin n → Bool) (j : J),
  E (fun i => x i ^^ y i ^^ z i) j = E x j ^^^ E y j ^^^ E z j)
include affine

/-- A single opposite-color collision yields a translation valid on every fiber. -/
theorem affine_color_dichotomy : ColorMask E c S ∨ AffineColorPredictor E c S := by
  classical
  by_cases collision : ∃ x y, (∀ j ∈ S, E x j = E y j) ∧ x c ≠ y c
  · obtain ⟨x, y, eq, ne⟩ := collision
    refine Or.inl ⟨fun i => x i ^^ y i, ?_, ?_⟩
    · cases hx : x c <;> cases hy : y c <;> simp_all only [Bool.false_xor, Bool.true_xor,
        Bool.not_false, ne_eq, not_true_eq_false]
    · intro z j hj
      have h := affine x y z j
      rw [eq j hj, Nat.xor_self, Nat.zero_xor] at h
      rw [show (fun i => z i ^^ (x i ^^ y i)) = (fun i => x i ^^ y i ^^ z i) from
        funext fun i => Bool.xor_comm _ _]
      exact h
  · let f : (S → ℕ) → Bool := fun p => decide (∃ y, (fun j : S => E y j.val) = p ∧ y c = true)
    have predict : ∀ x, f (fun j : S => E x j.val) = x c := by
      intro x
      cases hx : x c with
      | true => exact decide_eq_true ⟨x, rfl, hx⟩
      | false =>
        apply decide_eq_false
        rintro ⟨y, eq, hy⟩
        exact collision ⟨y, x, fun j hj => congrFun eq ⟨j, hj⟩, by simp [hy, hx]⟩
    refine Or.inr ⟨f, predict, ?_⟩
    intro x y z
    simp only [← affine x y z, predict]

/-- A correct adaptive reader needs only the sites on its all-false input path:
any record agreeing there follows the same path, hence has the same color. -/
theorem affine_zero_leaf_predictor
    (leaf : ∀ x, (∀ j ∈ S, E x j = E (fun _ => false) j) → x c = false) :
    AffineColorPredictor E c S := by
  rcases affine_color_dichotomy E c S affine with ⟨u, hu, h⟩ | p
  · have bad := leaf _ (h (fun _ => false))
    simp [hu] at bad
  · exact p

#check affine_color_dichotomy
#print axioms affine_color_dichotomy
#check colorMask_excludes_prediction
#print axioms colorMask_excludes_prediction
#check affine_zero_leaf_predictor
#print axioms affine_zero_leaf_predictor
end PartialComposition.Secret.Linear.LocalRead
