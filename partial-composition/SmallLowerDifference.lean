module
public import ExactComposition
public import UpperComposition

@[expose] public section
noncomputable section
namespace PartialComposition.SmallError
open Finset
open scoped Classical
namespace Face
open Function

variable {I : Type} {p q : Cube I → ℝ} {d : ℕ}

/-- The unnormalised sign-cube derivative, independent of the pinned bit. -/
def step (i : I) (p : Cube I → ℝ) (x : Cube I) :=
  p (update x i true) - p (update x i false)

private lemma pin (i : I) (v : Bool) (hp : Deg (ordinary I).coord d p) :
    Deg (ordinary I).coord d (fun x => p (update x i v)) := by
  have a := hp.subst (y:=(ordinary I).coord) (a:=1) (fun x => update x i v) (by
    intro j
    by_cases e : j = i
    · subst j
      change Deg _ 1 (fun (x : Cube I) => sgn (update x i v i))
      simp only [update_self]
      exact .constant _
    change Deg _ 1 (fun (x : Cube I) => sgn (update x i v j))
    simp only [update_of_ne e]
    exact .var j)
  rwa [mul_one] at a

theorem loss (i : I) (hp : Deg (ordinary I).coord d p) :
    ∀ k, d ≤ k+1 → Deg (ordinary I).coord k (step i p) := by
  let X := (ordinary I).coord
  have a : Deg X d p ∧ ∀ k, d ≤ k+1 → Deg X k (step i p) := by
    apply hp.by_var (fun m f => Deg X m f ∧ ∀ k, m ≤ k+1 → Deg X k (step i f))
    · exact fun c => ⟨.const c,fun _ _ => .constant (c-c)⟩
    · rintro m f g ⟨df,hf⟩ ⟨dg,hg⟩
      refine ⟨df.add dg,fun k e => ?_⟩
      convert (hf k e).add (hg k e) using 1
      funext x
      unfold step
      ring
    · rintro m f ⟨df,hf⟩ j
      refine ⟨df.mul (.var j),fun k e => ?_⟩
      by_cases eq : j = i
      · subst j
        convert ((pin i true df).add (pin i false df)).mono (show m ≤ k by omega) using 1
        funext x
        simp [step,Bits.coord,ordinary,bit,sgn]
      have he : step i (fun x => f x * X j x) = fun x => step i f x * X j x := by
        funext x
        change f (update x i true)*sgn (update x i true j) -
          f (update x i false)*sgn (update x i false j) = _
        rw [update_of_ne eq,update_of_ne eq]
        exact (sub_mul _ _ _).symm
      change Deg X k (step i (fun x => f x * X j x))
      rw [he]
      by_cases zero : m = 0
      · subst m
        obtain ⟨c,hc⟩ := Deg.zero_const df
        simp only [step,hc,sub_self,zero_mul]
        exact .constant _
      exact ((hf (m-1) (by omega)).mul (.var j)).mono (by omega)
    · rintro a b f ⟨hf,hs⟩ ab
      exact ⟨hf.mono ab,fun _ hb => hs _ (ab.trans hb)⟩
  exact a.2

end Face

end PartialComposition.SmallError
