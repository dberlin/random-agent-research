module

public import Patterns
public import Amalgam

@[expose] public section
noncomputable section
namespace SliceCore.Block
variable {I V : Type}

/-- Padding with a zero generator leaves every representation available and adds none. -/
private theorem System.pencil_zero {A : Finset I} {l : ℕ} {K : Type} [Field K]
    (G : System A V K l) (h : On A (0 : Table I V K)) :
    (G.pencil 0 h).space = G.space := by
  ext T
  constructor
  · intro ht
    obtain ⟨u, dep, rfl⟩ := ((G.pencil 0 h).mem _).mp ht
    refine (G.mem _).mpr ⟨fun j => u j.succ, fun j => by simpa [pencil] using dep j.succ, ?_⟩
    simp [Fin.sum_univ_succ, pencil]
  · intro ht
    simpa using G.pencil_mem 0 h (-T) (G.space.neg_mem ht)

/-- One extended, padded system reflects membership for every base-field table. -/
theorem transfer_failure {A : Finset I} {l t : ℕ} {E K : Type} [Field E] [Field K]
    (e : E →+* K) (hl : l ≤ t) (G : System A V E l) :
    ∃ H : System A V K t, ∀ T : Table I V E, (fun x => e (T x)) ∈ H.space ↔ T ∈ G.space := by
  induction hl with
  | refl =>
    let H : System A V K l := {
      D := G.D
      sub := G.sub
      g j x := e (G.g j x)
      depends j x y h := congrArg e (G.depends j x y h) }
    refine ⟨H, fun T => ?_⟩
    rw [H.mem, G.mem]
    constructor
    · rintro ⟨u, dep, eq⟩
      obtain ⟨r, hr, hm⟩ := retract_field e
      refine ⟨fun j x => r (u j x), fun j x y h => congrArg r (dep j x y h), ?_⟩
      funext x
      simpa only [H, Finset.sum_apply, Pi.mul_apply, map_sum, hm, hr] using
        congrArg r (congrFun eq x)
    · rintro ⟨u, dep, rfl⟩
      refine ⟨fun j x => e (u j x), fun j x y h => congrArg e (dep j x y h), ?_⟩
      funext x
      simp only [H, Finset.sum_apply, Pi.mul_apply, map_sum, map_mul]
  | step _ ih =>
    obtain ⟨H, hH⟩ := ih
    have h : On A (0 : Table I V K) := fun _ _ _ => rfl
    refine ⟨H.pencil 0 h, fun T => ?_⟩
    rw [H.pencil_zero h, hH T]

#print axioms transfer_failure
end SliceCore.Block
