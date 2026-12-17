module
public import Lifting

@[expose] public section
noncomputable section
namespace CubeInteractions
open Finset
open scoped Classical

/-- Realizable ordered-pair budgets in dimension r+1, allowing any finite choice
    of names for the p input coordinates. -/
def Feasible (r p b : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (G : I → I → Prop) (F : Finset I → Vec r),
    Fintype.card I = p ∧ (∀ i j, G i j → G j i) ∧ (∀ i, ¬G i i) ∧
    Exposed F ∧ Respects F G ∧ arcs G univ ≤ b

/-- Exact threshold in the compression regime p > r+1 ≥ 3. -/
theorem threshold {r p : ℕ} (hr : 2 ≤ r) (hp : r+1 < p) (b : ℕ) :
    Feasible r p b ↔ 2*(p/r)*p ≤ b + r*(p/r)*(p/r+1) := by
  constructor
  · rintro ⟨I,fi,de,G,F,card,sym,irr,hf,h,cost⟩
    have e : (univ : Finset I).card = p := card_univ.trans card
    have q := counting hr hf h sym irr (p/r) univ (fun _ eq => by omega)
    rw [e] at q
    exact le_trans q (Nat.add_le_add_right cost _)
  · intro h
    have hm := Nat.mod_lt p (by omega : 0 < r)
    obtain ⟨s,card,cost⟩ := balanced (p/r) (p%r) hm.le
    have e : r*(p/r)+p%r = p := Nat.div_add_mod p r
    rw [e] at card cost
    let π : Bits s → Fin r := Sigma.fst
    refine ⟨Bits s,inferInstance,inferInstance,same π,lift π,card,
      fun _ _ h => ⟨h.1.symm,h.2.symm⟩,fun i e => e.1 rfl,lift_exposed π,lift_local π,?_⟩
    unfold π
    omega

#print axioms threshold
end CubeInteractions
