module

public import ToeplitzIsolation
public import SeedPinning

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Toeplitz
open Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {m w d : ℕ}

theorem transfer (T : Cube I → Finset J) (hj : 0 < Fintype.card J)
    (terms : ∀ i, Deg (ordinary I).coord w (mask T i))
    (a : J ↪ Word m) (A : J ↪ Finset (Fin m)) (hm : m = levels (Fintype.card J))
    (low : ∀ j r σ, bdeg (colored T (choose a j r) (Seed.paint A σ)) ≤ d) :
    ∃ p, Deg (ordinary I).coord (w+2*d) p ∧ ∀ x,
      |p x - (if (T x).Nonempty then 1 else 0)| ≤ 1/2 - 1/(288*m) := by
  choose q hq pos bound vanish gain using fun j r => Seed.masked terms A _ (low j r)
  let γ : ℝ := 1/(72*m)
  let u := fun x => average (fun j r => q j r x)
  have hn : 0 < m := hm.symm ▸ levels_pos hj
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast hn
  have room : γ ≤ 1 := by unfold γ; rw [div_le_one (by positivity)]; linarith
  have eq : (1:ℝ)/(288*m) = γ/4 := by unfold γ; ring
  have deg : Deg (ordinary I).coord (w+2*d) u :=
    (Deg.sum univ (fun j x => ∑ r, charge r*q j r x) (fun j _ =>
      Deg.sum univ (fun r x => charge r*q j r x) (fun r _ => (hq j r).smul _))).div _
  refine ⟨fun x => (1-γ/2+u x)/2,((Deg.constant _).add deg).div _,fun x => ?_⟩
  rw [eq,abs_le]
  by_cases t : (T x).Nonempty
  · rw [ite_eq_left t]
    have lo : γ ≤ u x := average_ge a hm (T x) t (fun j r => pos j r x) (fun j r => gain j r x)
    have hi : u x ≤ 1 := average_le hn (fun j r => bound j r x)
    constructor <;> linarith
  · rw [ite_eq_right t]
    have he : u x = 0 := by simp [u,average,fun j r => vanish j r x (not_nonempty_iff_eq_empty.mp t)]
    constructor <;> linarith

abbrev Input (m : ℕ) := Fin m × Random m × Cube (Fin m)

def pick (a : J ↪ Word m) (s : Input m) := choose a s.1 s.2.1

def tint (A : J ↪ Finset (Fin m)) (s : Input m) := Seed.paint A s.2.2

theorem encoded (F : J → Finset (I × Bool)) (hj : 0 < Fintype.card J)
    (hw : ∀ i, (F i).card ≤ w) (hm : m = levels (Fintype.card J))
    (a : J ↪ Word m) (A : J ↪ Finset (Fin m)) (code : Input m ↪ Cube (Fin d)) :
    ∃ p, Deg (ordinary I).coord (w+2*bdeg (Seed.expanded F (pick a) code (tint A))) p ∧
      ∀ x, |p x - (if ∃ i, ∀ t ∈ F i, x t.1 = t.2 then 1 else 0)| ≤ 1/2-1/(288*m) := by
  obtain ⟨p,deg,h⟩ := transfer (live F) hj (literal_degree hw) a A hm
    (fun j r σ => Seed.pin F (pick a) code (tint A) (j,r,σ))
  refine ⟨p,deg,fun x => ?_⟩
  simpa only [live,filter_nonempty_iff,mem_univ,true_and] using h x

end PartialComposition.Isolation.Toeplitz
