module

public import QueryFibers
public import QuerySpread
public import QuerySpoiled

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Comparison
open Finset Samples
open scoped Classical
variable {I K R J : Type} [Fintype I] [Fintype K] [Fintype R] [Fintype J]
  {H : K → R → Bool} {e : J → (K ↪ I)} {L t : ℕ}

def tests (H : K → R → Bool) (e : J → (K ↪ I)) (x : Cube I) (p : Bool × J) :=
  syndrome H (x ∘ e p.2)

def law (H : K → R → Bool) (e : J → (K ↪ I)) (q : Bool × J → Cube R) (b : Bool) (j : J) :=
  fiber H (e j) (q (b,j))

omit [Fintype J] in
private lemma weight_eq (q : Bool × J → Cube R) (i : Bool × J) (x : Cube I) :
    Samples.weight fair (tests H e) q i x = fiber H (e i.2) (q i) x := by
  by_cases h : q i = syndrome H (x ∘ e i.2) <;> simp [Samples.weight,tests,fiber,h]

omit [Fintype J] in
lemma normalized (dist : Distance H) (wide : 0 < Fintype.card K / 4)
    (q : Bool × J → Cube R) (i : Bool × J) :
    (∑ x, Samples.weight fair (tests H e) q i x) = 1 := by
  simp_rw [weight_eq]
  exact fiber_mass dist wide (e i.2) (q i)

variable [Nonempty J]

/-- Both colors may use the same supports. Separate independent labels in
    the sampling proof and the combined pair count handle either kind of
    collision. The row inputs and the comparison input all have type Cube I. -/
theorem event_price (dist : Distance H) (wide : 2*(t+1) < Fintype.card K / 4)
    (pos : 0 < L) (spread : Spread (fun j => univ.map (e j)) L t)
    {q : Bool × J → Cube R} (small : 80 * charge fair (tests H e) q ≤ Fintype.card (Bool × J)) :
    L ≤ 15 * (queries (result (tests H e) q) + 1) * 2 := by
  have sys (b : Bool) := radial pos spread (ρ:=law H e q b)
    (fun j x => fiber_nn ..) (fun j => fiber_mass dist (by omega) (e j) (q (b,j)))
    (fun j => fiber_orthogonal dist (e j) (q (b,j)) wide)
  have heavy (b) : Heavy (sys b).transfer (result (tests H e) q) b := by
    have h := good (μ:=fair) (fun x => by unfold fair; positivity)
      (normalized dist (by omega) q) small b
    change 39/40 ≤ ∑ p : J × Cube I, if result (tests H e) q p.2 = some b then joined (law H e q b) p else 0
    rw [Fintype.sum_prod_type]
    have pop : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
    rw [mul_comm (39/40:ℝ)] at h
    have m := (le_inv_mul_iff₀ pop).mpr h
    simpa only [mul_sum,mul_ite,mul_zero,joined,law,weight_eq] using m
  exact horizon pos (heavy true) (heavy false)

end PartialComposition.Quantum.Comparison
