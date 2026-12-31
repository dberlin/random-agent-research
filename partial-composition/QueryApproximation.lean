module

public import QueryUnique
public import QueryAmplifier

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Amplifier
open Finset Samples
open scoped Classical
variable {I J K A : Type} [Fintype I] [Fintype J] [Fintype K]

omit [Fintype I] in
/-- Degree k suffices for the count, regardless of the number of events. -/
lemma count_degree (e : J → (K ↪ I)) (g : Cube K → A) (q : Bool × J → A) (b : Bool) :
    Deg (ordinary I).coord (Fintype.card K)
      (fun x => (count (fun p => g (x ∘ e p.2)) q b:ℝ)) := by
  let f (j : J) (z : Cube K) : ℝ := if q (b,j) = g z then 1 else 0
  have arg (j : J) : Deg (ordinary I).coord (Fintype.card K) (fun x => f j (x ∘ e j)) := by
    have h := (exactDegree (ordinary K) (f j)).subst (fun x : Cube I => x ∘ e j)
      (y:=(ordinary I).coord) (a:=1) (fun i => Deg.var (e j i))
    rwa [mul_one] at h
  simpa only [count,f,sum_boole] using Deg.sum univ (fun j x => f j (x ∘ e j)) (fun j _ => arg j)

variable {d a B : ℕ} {test : Cube I → Bool × J → A} {q : Bool × J → A}

lemma approximate (pos : 0 < B) (fit : B ≤ a^2)
    (cheap : ∀ b, Deg (ordinary I).coord d (fun x => (count (test x) q b:ℝ)))
    (small : ∀ x, #{j | q j = test x j} < B) : bdeg (result test q) ≤ a*d := by
  let f (b : Bool) (x : Cube I) := amp a B (count (test x) q b)
  have bnd (x : Cube I) (b : Bool) : 0 ≤ f b x ∧ f b x ≤ 1 :=
    bounded pos fit ((count_le _ _ b).trans (small x).le)
  refine minimum (p:=fun x => f true x - f false x)
    ⟨(degree (cheap true) a B).sub (degree (cheap false) a B),?_,?_⟩
  · intro x
    obtain ⟨a1,a2⟩ := bnd x true
    obtain ⟨b1,b2⟩ := bnd x false
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro x b hx
    have eq := count_legal (legal.mp hx)
    have lo := (on_range pos fit (z:=1) le_rfl (by exact_mod_cast pos)).1
    cases b <;> simpa [f,eq,sgn,at_zero] using lo

end PartialComposition.Quantum.Amplifier
