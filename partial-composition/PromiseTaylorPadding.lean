module

public import PromiseTaylorCommon

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseTaylor
open Finset
open scoped Classical

variable {I : Type} [Fintype I] {J : I → Type} [∀ i,Fintype (J i)]

/-- Padding is needed at the *inner* weak error and the *outer* constant
error simultaneously. The direction used here suffices for both. -/
theorem pad (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i))) {δ : ℝ} (hd : 0 ≤ δ) :
    ∃ G : I → Promise (Cube (Sigma J)),
      (∀ i, udeg (ordinary (J i)) (g i) δ ≤ udeg (ordinary (Sigma J)) (G i) δ) ∧
      udeg (blocks fun _ : I => Sigma J) (composition f G) (1/3) ≤
        udeg (blocks J) (composition f g) (1/3) := by
  let pr (i : I) (x : Cube (Sigma J)) : Cube (J i) := fun j => x ⟨i,j⟩
  let G (i : I) (x : Cube (Sigma J)) := g i (pr i x)
  refine ⟨G,fun i => ?_,?_⟩
  · let put (x : Cube (J i)) (s : Sigma J) :=
      if e : s.1 = i then x (cast (congrArg J e) s.2) else false
    have coord : ∀ s, Deg (ordinary (J i)).coord 1 (fun x => (ordinary (Sigma J)).coord s (put x)) := by
      rintro ⟨k,j⟩
      change Deg _ 1 (fun x => sgn (put x ⟨k,j⟩))
      by_cases e : k = i
      · subst k
        simp only [put,dite_eq_left rfl,cast_eq]
        exact Deg.var (x:=(ordinary (J i)).coord) j
      · simp only [put,dite_eq_right e]
        exact Deg.constant _
    obtain ⟨p,deg,err⟩ := udeg_spec (ordinary (Sigma J)) (G i) hd
    have a := deg.subst put coord
    rw [mul_one] at a
    apply udeg_le (p:=fun x => p (put x))
    refine ⟨a,fun x w legal => err _ _ ?_⟩
    have sec : pr i (put x) = x := by funext j; simp [pr,put]
    exact (congrArg (g i) sec).trans legal
  · let diag (x : Blocks fun _ : I => Sigma J) : Blocks J := fun i => pr i (x i)
    obtain ⟨p,deg,err⟩ := udeg_spec (blocks J) (composition f g) (by norm_num : (0:ℝ) ≤ 1/3)
    have a := deg.subst diag (y:=(blocks fun _ : I => Sigma J).coord) (a:=1)
      (fun s => Deg.var (x:=(blocks fun _ : I => Sigma J).coord) ⟨s.1,s⟩)
    rw [mul_one] at a
    exact udeg_le ⟨a,fun x w legal => err _ _ legal⟩

theorem curve (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i))) {h : ℝ} (hp : 0 < h)
    {b : ℕ} (hb : 0 < b) (low : ∀ i, b ≤ udeg (ordinary (J i)) (g i) (1/(1+2*h))) :
    let D := udeg (blocks J) (composition f g) (1/3)
    (udeg (ordinary I) f (1/3):ℝ) ≤ 3 * (D:ℝ) / b + (60:ℝ) * D * Real.sqrt h := by
  obtain ⟨G,same,cap⟩ := pad f g (δ:=1/(1+2*h)) (by positivity)
  have high := (Nat.cast_le (α:=ℝ)).mpr cap
  apply (common f G hp hb (fun i => (low i).trans (same i))).trans
  exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left high (by norm_num))
    (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left high
      (by norm_num)) (Real.sqrt_nonneg _))

end PartialComposition.Unbounded.PromiseTaylor
