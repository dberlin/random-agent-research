module

public import LiftMessages
public import LiftTickets

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open Secret
open scoped Classical
variable {I : Type} [Fintype I] {f : Promise (Cube I)}

/-- A globally bounded lower bound and communication consequences.
    No assertion about unambiguous guesses for total extensions. -/
def Bounds (f : Promise (Cube I)) (D : ℝ) :=
  Lower f ∧ (∀ R : Matrix (Alice I (Fin 2)) (Bob I (Fin 2)) ℝ,
    Valid f (1/3) R → (bdeg f:ℝ)/26-3 ≤ Real.logb 2 (gamma₂ R)) ∧
    Price f D ∧ OneWay f (2*Fintype.card I)

lemma Lower.bounds (h : Lower f) {D : ℝ} (rate : D ≤ bdeg f) : Bounds f D :=
  ⟨h,fun _ v => h.log_bound v,h.price rate,(one_way f).2⟩

/-- Proposition `upcc` for either list construction. The two extra
    membership bits are separate from the guessed word. -/
theorem list_bounds {T : Type} [Fintype T] {w : ℕ} {D : ℝ}
    (F : T → Finset (I × Bool)) (color : T → Bool)
    (width : ∀ t, (F t).card ≤ w)
    (unique : ∀ z b, f z = some b → ∃ t, (∀ p ∈ F t, z p.1 = p.2) ∧ color t = b ∧
      ∀ u, (∀ p ∈ F u, z p.1 = p.2) → u = t)
    (pos : 0 < D) (rate : D ≤ bdeg f) :
    Upper f (Fintype.card T * 4^w) ∧ Checks f (Nat.clog 2 (Fintype.card T) + 2*w) ∧ Bounds f D := by
  obtain ⟨u,c⟩ := list_checks F color width unique
  have p : 0 < bdeg f := by exact_mod_cast pos.trans_le rate
  exact ⟨u,c,(lower_of_pos p).bounds rate⟩

/-- An unconditional family with explicit logarithmic guess lengths. -/
theorem constant_width_costs (ε : ℝ) (lo : 0 < ε) (hi : ε < 1) :
    ∃ h w c : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ N (a : Printed.threshold h ≤ N),
      let f := (Printed.emit h N a).family.promise
      Upper f (N^c * 4^w) ∧ Checks f (Nat.clog 2 N*c + 2*w) ∧ Bounds f (A*(N:ℝ)^(1-ε)) := by
  obtain ⟨h,w,c,A,hA,bounds⟩ := printed_separation ε lo hi
  refine ⟨h,w,c,A,hA,fun N a => ?_⟩
  obtain ⟨u,l,r⟩ := bounds N a
  refine ⟨u,u.checks ?_,l.bounds r⟩
  rw [pow_add,pow_mul,pow_mul 2 2,show (2:ℕ)^2 = 4 by decide]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

end PartialComposition.Pattern
