module

public import JointChart

@[expose] public section
noncomputable section
namespace SliceCore.Block.SlackInterior
open Classical Finset Module Submodule

/-- The two low directions and the remaining high directions in any order.
Letter maps allow restrictions of the three types of coordinates separately. -/
structure Layout (I V X Y Z : Type) (m : ℕ) where
  axis : (Bool ⊕ Fin m) ≃ I
  row : X → V
  col : Y → V
  high : Fin m → Z → V

variable {m t : ℕ} {I V X Y Z K : Type} [Field K] {A : Finset I}

namespace Layout
variable (B : Layout I V X Y Z m)

def point (x : X) (y : Y) (z : Fin m → Z) (i : I) : V :=
  match B.axis.symm i with
  | .inl false => B.row x
  | .inl true => B.col y
  | .inr a => B.high a (z a)

def fibre (T : Table I V K) (z : Fin m → Z) : X → Y → K :=
  fun x y => T (B.point x y z)

def free (D : Finset I) : Finset (Fin m) := univ.filter fun a => B.axis (.inr a) ∈ D

/-- Exactly the low fibres of terms with all high axes free, with their
permitted multipliers. In particular no nonlocal term is included. -/
def localPair (G : System A V K t) : Submodule K (X → Y → K) :=
  span K {M | ∃ j, (∀ a, a ∈ B.free (G.D j)) ∧ ∃ u, On (G.D j) u ∧
    ∃ z, B.fibre (G.g j * u) z = M}

omit [Field K] in
private theorem agree {D : Finset I} {u : Table I V K} (dep : On D u)
    {x x' : X} {y y' : Y} {z z' : Fin m → Z}
    (hx : B.axis (.inl false) ∈ D → x = x') (hy : B.axis (.inl true) ∈ D → y = y')
    (hz : ∀ a, B.axis (.inr a) ∈ D → z a = z' a) :
    B.fibre u z x y = B.fibre u z' x' y' := by
  apply dep
  intro i hi
  obtain ⟨(_ | a), rfl⟩ := B.axis.surjective i
  · rename_i b
    cases b
    · simp [point, hx hi]
    · simp [point, hy hi]
  · simp [point, hz a hi]

/-- After singleton elimination, every local generator fixes both low
directions. Thus its multiplier contributes only a scalar in each fibre. -/
theorem localPair_eq (G : System A V K t) (z₀ : Fin m → Z)
    (pair : ∀ j, (∀ a, a ∈ B.free (G.D j)) →
      B.axis (.inl false) ∉ G.D j ∧ B.axis (.inl true) ∉ G.D j) :
    B.localPair G = span K (Set.range fun j : {j // ∀ a, a ∈ B.free (G.D j)} =>
      B.fibre (G.g j) z₀) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro M ⟨j,hj,u,hu,z,rfl⟩
    cases isEmpty_or_nonempty X with
    | inl h => exact Subsingleton.elim (B.fibre (G.g j * u) z) 0 ▸ zero_mem _
    | inr hx =>
      cases isEmpty_or_nonempty Y with
      | inl h => exact Subsingleton.elim (B.fibre (G.g j * u) z) 0 ▸ zero_mem _
      | inr hy =>
        let c := B.fibre u z (choice hx) (choice hy)
        have eq : B.fibre (G.g j * u) z = c • B.fibre (G.g j) z₀ := by
          funext x y
          rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_comm c]
          change B.fibre (G.g j) z x y * B.fibre u z x y = _ * B.fibre u z (choice hx) (choice hy)
          refine congrArg₂ (· * ·) (B.agree (G.depends j) (fun _ => rfl) (fun _ => rfl)
            (fun i hi => ((mem_sdiff.mp hi).2 (mem_filter.mp (hj i)).2).elim)) ?_
          exact B.agree hu (fun hi => ((pair j hj).1 hi).elim)
            (fun hi => ((pair j hj).2 hi).elim) (fun _ _ => rfl)
        rw [eq]
        exact smul_mem _ c (subset_span ⟨⟨j,hj⟩,rfl⟩)
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact subset_span ⟨j.val,j.property,1,fun _ _ _ => rfl,z₀,by rw [mul_one]⟩

variable [Fintype X] [Fintype Y]

/-- Sum the weighted coordinate on the side to which it belongs and just
freeze it on the other side. Empty low axes give the zero contraction. -/
private def takeAxis (p : Prop) (a f : X → K) : K :=
  if p then ∑ x, a x * f x else if h : Nonempty X then f (Classical.choice h) else 0

private theorem split_axis (p : Prop) (a g u : X → K)
    (hg : p → ∀ x x', g x = g x') (hu : ¬p → ∀ x x', u x = u x') :
    (∑ x, a x * (g x * u x)) = takeAxis (¬p) a g * takeAxis p a u := by
  cases isEmpty_or_nonempty X with
  | inl h => by_cases hp : p <;> simp [takeAxis, hp, not_nonempty_iff.mpr h]
  | inr h =>
    by_cases hp : p
    · simp only [takeAxis, hp, not_true_eq_false, ↓reduceIte, dite_eq_left h, mul_sum]
      exact sum_congr rfl fun x _ => by rw [hg hp x (Classical.choice h), mul_left_comm]
    · simp only [takeAxis, hp, not_false_eq_true, ↓reduceIte, dite_eq_left h, sum_mul]
      exact sum_congr rfl fun x _ => by rw [hu hp x (Classical.choice h), mul_assoc]

private def piece (D : Finset I) (side : Prop → Prop) (a : X → K) (b : Y → K)
    (g : Table I V K) : Table (Fin m) Z K := fun z =>
  takeAxis (side (B.axis (.inl false) ∈ D)) a fun x =>
    takeAxis (side (B.axis (.inl true) ∈ D)) b (B.fibre g z x)

private theorem fixed_piece {D : Finset I} {g : Table I V K} (hg : On (A \ D) g)
    (a : X → K) (b : Y → K) : On (univ \ B.free D) (B.piece D Not a b g) := by
  intro z z' eq
  have same : B.fibre g z = B.fibre g z' := by
    funext x y
    refine B.agree hg (fun _ => rfl) (fun _ => rfl) fun i hi => eq i ?_
    simp [free, (mem_sdiff.mp hi).2]
  unfold piece
  rw [same]

private theorem free_piece {D : Finset I} {u : Table I V K} (hu : On D u)
    (a : X → K) (b : Y → K) : On (B.free D) (B.piece D id a b u) := by
  intro z z' eq
  have same : B.fibre u z = B.fibre u z' := by
    funext x y
    exact B.agree hu (fun _ => rfl) (fun _ => rfl) fun i hi => eq i (by simp [free, hi])
  unfold piece
  rw [same]

private theorem split_piece {D : Finset I} {g u : Table I V K} (hg : On (A \ D) g) (hu : On D u)
    (a : X → K) (b : Y → K) (z : Fin m → Z) :
    (∑ x, ∑ y, a x * b y * B.fibre (g * u) z x y) =
      B.piece D Not a b g z * B.piece D id a b u z := by
  let p := B.axis (.inl false) ∈ D
  let q := B.axis (.inl true) ∈ D
  have gx (h : p) (x x' : X) : B.fibre g z x = B.fibre g z x' := by
    funext y
    exact B.agree hg (fun i => ((mem_sdiff.mp i).2 h).elim) (fun _ => rfl) (fun _ _ => rfl)
  have ux (h : ¬p) (x x' : X) : B.fibre u z x = B.fibre u z x' := by
    funext y
    exact B.agree hu (fun i => (h i).elim) (fun _ => rfl) (fun _ _ => rfl)
  have gy (x : X) (h : q) (y y' : Y) : B.fibre g z x y = B.fibre g z x y' :=
    B.agree hg (fun _ => rfl) (fun i => ((mem_sdiff.mp i).2 h).elim) (fun _ _ => rfl)
  have uy (x : X) (h : ¬q) (y y' : Y) : B.fibre u z x y = B.fibre u z x y' :=
    B.agree hu (fun _ => rfl) (fun i => (h i).elim) (fun _ _ => rfl)
  refine Eq.trans ?_ (split_axis p a (fun x => takeAxis (¬q) b (B.fibre g z x))
    (fun x => takeAxis q b (B.fibre u z x))
    (fun h x x' => congrArg _ (gx h x x')) (fun h x x' => congrArg _ (ux h x x')))
  refine sum_congr rfl fun x _ => ?_
  rw [← split_axis q b _ _ (gy x) (uy x), mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- Each rank-one piece supplies one new high generator, fixed before the
multiplier is known, with exactly the original free high axes. -/
theorem contract_term {D : Finset I} {g : Table I V K} (hg : On (A \ D) g)
    (a : X → K) (b : Y → K) :
    ∃ f, On (univ \ B.free D) f ∧ ∀ u, On D u → ∃ v, On (B.free D) v ∧
      ∀ z, (∑ x, ∑ y, a x * b y * B.fibre (g * u) z x y) = f z * v z := by
  exact ⟨_, B.fixed_piece hg a b, fun _ hu => ⟨_, B.free_piece hu a b, B.split_piece hg hu a b⟩⟩

#check localPair_eq
#print axioms localPair_eq
#check contract_term
#print axioms contract_term
end Layout
end SliceCore.Block.SlackInterior
