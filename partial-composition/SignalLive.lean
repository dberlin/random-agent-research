module
public import SignalModel

@[expose] public section
namespace PartialComposition.Secret.Linear.Signal
open LocalRead Finset

/-- A live signal can be realized with all shared slots zero and arbitrary low fields. -/
theorem realize {N : ℕ} (v : Valid N) (l : List ℕ) (b : Bool) (f : Place N l → Bool)
    (h : Live v l b f) (a : Place N l → ℕ) :
    ∃ c : Choices N l, colorAt N l c = b ∧
      ∀ p, keyAt v l c p = node N l p (f p) 0 (a p) := by
  induction l with
  | nil =>
    refine ⟨b, rfl, fun p => ?_⟩
    exact congrArg Bool.toNat (h p).symm
  | cons t l ih =>
    obtain ⟨g, live, step⟩ := h
    simp only [Next] at step
    choose x r eq using step
    obtain ⟨c, color, keys⟩ := ih g live x
    let : NeZero (weight (bits N) l) := ⟨by rw [weight_dyadic]; positivity⟩
    let : NeZero (Fintype.card (Letter t) / 2) := ⟨by
      rw [Fintype.card_fin]
      exact (Nat.div_pos (Nat.le_self_pow (by omega) 2) (by decide)).ne'⟩
    let d (p : Place N l) : Fin (weight (bits N) l) × Digit N t :=
      (Fin.ofNat _ 0, Fin.ofNat _ (r p), fun j => Fin.ofNat _ (a (p,j)))
    refine ⟨(c, d), color, ?_⟩
    rintro ⟨p, j⟩
    refine (assemble_eq v j (keyAt v l c p) (d p)).symm.trans ?_
    rw [keys p, eq p j]
    simp only [d, node, assemble, finish, halfBit, Fin.ofNat_val_eq_self]

#check realize
#print axioms realize
end PartialComposition.Secret.Linear.Signal
