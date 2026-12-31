module

public import SeedEntries
public import SeedAverage

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Seed
open Finset
open scoped Classical
variable {I J S : Type} {m : ℕ} [Fintype I] [Fintype J] [Fintype S]

/-- All auxiliary bits are set to constants. Boundedness still holds
    on every original string, including illegal strings. -/
lemma pin (F : J → Finset (I × Bool)) (select : S → Cube J)
    (code : S ↪ Cube (Fin m)) (color : S → Cube J) (s : S) :
    bdeg (colored (live F) (select s) (color s)) ≤ bdeg (expanded F select code color) := by
  obtain ⟨p,deg,bound,good⟩ := optimal (ordinary _) (expanded F select code color)
  let f (x : Cube I) := Sum.elim x (code s)
  refine minimum (p := fun x => p (f x)) ⟨?_,fun x => bound (f x),?_⟩
  · have d := deg.subst (a := 1) (y := (ordinary I).coord) f (fun j => by
      cases j with
      | inl i => exact Deg.var i
      | inr k => exact Deg.constant (sgn (code s k)))
    rwa [mul_one] at d
  · intro x b h
    unfold colored at h
    split at h
    · rename_i unique
      exact good _ _ ((fixed_color F select code color s x unique.choose_spec).trans h)
    · contradiction

abbrev Inputs (m : ℕ) (K : Type) := Fin m × (K × K) × Cube (Fin m)

variable {K : Type} [_root_.Field K] [Fintype K]

def selected (a : J ↪ K) (order : K ≃ Fin (2^m)) (s : Inputs m K) :=
  draws a (prefixSet order s.1) s.2.1

def colorsAt (A : J ↪ Finset (Fin m)) (s : Inputs m K) := paint A s.2.2

theorem seeded_transfer {w : ℕ} (F : J → Finset (I × Bool)) (hj : 0 < Fintype.card J)
    (hw : ∀ i, (F i).card ≤ w) (hm : m = levels (Fintype.card J))
    (a : J ↪ K) (order : K ≃ Fin (2^m)) (A : J ↪ Finset (Fin m))
    (code : Inputs m K ↪ Cube (Fin (4*m))) :
    ∃ p, Deg (ordinary I).coord (w+2*bdeg (expanded F (selected a order) code (colorsAt A))) p ∧
      ∀ x, |p x - (if ∃ j, ∀ t ∈ F j, x t.1 = t.2 then 1 else 0)| ≤ 1/2-1/(288*m) := by
  obtain ⟨p,d,e⟩ := restricted (live F) hj (literal_degree hw) a order A hm
    (fun j r σ => pin F (selected a order) code (colorsAt A) (j,r,σ))
  refine ⟨p,d,fun x => ?_⟩
  simpa only [live,filter_nonempty_iff,mem_univ,true_and] using e x

end PartialComposition.Isolation.Seed
