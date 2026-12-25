module
public import UnboundedComposition
@[expose] public section
namespace PartialComposition.Unbounded
open scoped Classical
noncomputable section

private theorem udeg_pullback {K L X Y : Type} [Fintype L] [Fintype Y]
    {A : Bits K X} {B : Bits L Y} {f : Promise X} {g : Promise Y} (v : X → Y)
    (coord : ∀ s, Deg A.coord 1 (fun x => B.coord s (v x))) (value : ∀ x, g (v x) = f x) :
    udeg A f (1/3) ≤ udeg B g (1/3) := by
  obtain ⟨p,hp,ep⟩ := udeg_spec B g (by norm_num : (0:ℝ) ≤ 1/3)
  have d := hp.subst v coord
  rw [mul_one] at d
  exact udeg_le ⟨d,fun x w h => ep _ _ ((value x).trans h)⟩

/-- Each padded block reads only its own summand. Fixing the other summands
to false recovers the original inner problem without increasing degree. -/
theorem common_blocks {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i))) :
    ∃ h : I → Promise (Cube (Sigma J)),
      (∀ i, udeg (ordinary (Sigma J)) (h i) (1/3) = udeg (ordinary (J i)) (g i) (1/3)) ∧
      udeg (blocks fun _ : I => Sigma J) (composition f h) (1/3) ≤
        udeg (blocks J) (composition f g) (1/3) := by
  let proj (i : I) (x : Cube (Sigma J)) : Cube (J i) := fun j => x ⟨i,j⟩
  let h (i : I) (x : Cube (Sigma J)) := g i (proj i x)
  refine ⟨h,fun i => le_antisymm ?_ ?_,?_⟩
  · exact udeg_pullback (proj i)
      (fun j => Deg.var (x:=(ordinary (Sigma J)).coord) ⟨i,j⟩) (fun _ => rfl)
  · let pad (x : Cube (J i)) (s : Sigma J) :=
      if e : s.1 = i then x (cast (congrArg J e) s.2) else false
    apply udeg_pullback pad
    · rintro ⟨k,j⟩
      change Deg (ordinary (J i)).coord 1 (fun x => sgn (pad x ⟨k,j⟩))
      by_cases e : k = i
      · subst k
        simp only [pad,dite_eq_left rfl,cast_eq]
        exact Deg.var (x:=(ordinary (J i)).coord) j
      · simp only [pad,dite_eq_right e]
        exact Deg.constant _
    · intro x
      have sec : proj i (pad x) = x := by funext j; simp [proj,pad]
      exact congrArg (g i) sec
  · let diag (x : Blocks fun _ : I => Sigma J) : Blocks J := fun i => proj i (x i)
    exact udeg_pullback diag
      (fun s => Deg.var (x:=(blocks fun _ : I => Sigma J).coord) ⟨s.1,s⟩) (fun _ => rfl)

/-- If an output is missing, the opposite constant is exact on the promise. -/
theorem nonconstant_of_pos {B : Type} [Fintype B] {g : Promise (Cube B)}
    (pos : 0 < udeg (ordinary B) g (1/3)) : Nonconstant g := by
  intro b
  by_contra! miss
  apply pos.not_ge
  apply udeg_le
  refine ⟨Deg.const (sgn (!b)),fun x w hx => ?_⟩
  have ne : w ≠ b := fun e => miss x (e ▸ hx)
  have hw : w = !b := by cases w <;> cases b <;> first | rfl | exact absurd rfl ne
  rw [hw,sub_self,abs_zero]
  norm_num

/-- Choose a legal input of each output color independently in every block.
Every bit of the resulting restriction is affine in one outer bit. -/
theorem outer_common {I B : Type} [Fintype I] [Fintype B]
    (f : Promise (Cube I)) (g : I → Promise (Cube B))
    (pos : ∀ i, 0 < udeg (ordinary B) (g i) (1/3)) :
    udeg (ordinary I) f (1/3) ≤ udeg (blocks fun _ : I => B) (composition f g) (1/3) := by
  choose o ho using fun i b => nonconstant_of_pos (pos i) b
  let v (z : Cube I) (i : I) := o i (z i)
  apply udeg_pullback v
  · exact fun s => affine_bool (fun b => bit s.2 (o s.1 b)) s.1
  · exact fun z => Spectral.complete_value (g:=g) f (x:=v z) (z:=z) (fun i => ho i _)

#check common_blocks
#print axioms common_blocks
#check nonconstant_of_pos
#print axioms nonconstant_of_pos
#check outer_common
#print axioms outer_common

end
end PartialComposition.Unbounded
