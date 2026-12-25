module
public import PathTests

@[expose] public section
namespace PartialComposition.Secret.Linear.LocalRead

theorem Traces.seed {K : ℕ} {P : Tape → Prop} (s : SmallTest K P) : Traces K 0 P := by
  refine ⟨fun _ _ => P, fun _ _ => s, ?_, fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  exact fun _ => ⟨fun hp => ⟨Fin.elim0, fun _ => hp⟩, fun ⟨_, hp⟩ => hp 0⟩

theorem Traces.split {K h : ℕ} {P : Tape → Prop} {Q R : Bool → Tape → Prop}
    (prev : ∀ a, Traces K h (Q a)) (test : ∀ a, SmallTest K (R a))
    (eq : ∀ x : Tape, P x ↔ ∃ a, Q a x ∧ R a x)
    (unique : ∀ x a b, Q a x → Q b x → a = b) : Traces K (h+1) P := by
  unfold Traces at prev
  choose F small spec disjoint using prev
  let G (u : History (h+1)) : Fin (h+2) → Tape → Prop :=
    Fin.cases (R (u 0)) (fun j x => F (u 0) (fun i => u i.succ) j x)
  have sound (x : Tape) (u : History (h+1)) (hu : ∀ j, G u j x) : Q (u 0) x :=
    (spec _ _).mpr ⟨fun i => u i.succ, fun j => hu j.succ⟩
  refine ⟨G, ?_, ?_, ?_⟩
  · intro u j
    cases j using Fin.cases with
    | zero => exact test (u 0)
    | succ j => exact small (u 0) (fun i => u i.succ) j
  · intro x
    rw [eq]
    constructor
    · rintro ⟨a, ha, hr⟩
      obtain ⟨u, hu⟩ := (spec a x).mp ha
      refine ⟨Fin.cons a u, ?_⟩
      intro j
      cases j using Fin.cases with
      | zero => exact hr
      | succ j => simpa [G] using hu j
    · rintro ⟨u, hu⟩
      exact ⟨u 0, sound x u hu, hu 0⟩
  · intro x u v hu hv
    have head := unique _ _ _ (sound x u hu) (sound x v hv)
    have left : ∀ j, F (u 0) (fun i => u i.succ) j x := fun j => hu j.succ
    rw [head] at left
    have tails := disjoint (v 0) x (fun i => u i.succ) (fun i => v i.succ)
      left (fun j => hv j.succ)
    funext i
    cases i using Fin.cases with
    | zero => exact head
    | succ i => exact congrFun tails i

#check Traces.seed
#print axioms Traces.seed
#check Traces.split
#print axioms Traces.split
end PartialComposition.Secret.Linear.LocalRead
