import SenderFunding
import SenderEnds

namespace DepthThree.Sender.Chronology.Funding.Layers
open Placement Pretest Hierarchy Output
noncomputable section

/-- One common width bound, with no hypothesis on an auxiliary released table.
The symmetric end uses the split layer directly, the other two include a pretest. -/
def End {V : Type*} {A : V → Type*} [∀ v, CommMonoid (A v)]
    (W m : ℕ) (out : (∀ v, A v) → Bool) : Prop :=
  (∃ C : Modular V W m A, out = C.out) ∨
  (∃ C : Modular V W m A, out = C.boolOut) ∨
  (∃ C : Symmetric V W A, out = C.out)

private theorem address {n : ℕ} (hn : 0 < n) :
    ∃ a : ℕ, 0 < a ∧ a^100 ≤ n^49 ∧ n^49 < (a+1)^100 := by
  have ex : ∃ j : ℕ, n^49 < (j+1)^100 :=
    ⟨n^49, (Nat.lt_succ_self _).trans_le (Nat.le_self_pow (by decide) _)⟩
  let a := Nat.find ex
  have upper : n^49 < (a+1)^100 := Nat.find_spec ex
  have pos : 0 < a := by
    by_contra! le
    rw [Nat.eq_zero_of_le_zero le, zero_add, one_pow] at upper
    exact (not_lt_of_ge (Nat.one_le_pow _ _ hn)) upper
  refine ⟨a, pos, ?_, upper⟩
  have low : ¬ n^49 < (a-1+1)^100 := Nat.find_min ex (show a-1 < a by omega)
  rwa [Nat.sub_add_cancel pos, not_lt] at low

/-- In the layered commutative state model the threshold is uniform in the
circuit, the nonconstant product predicate, and the choice of output end. -/
theorem obstruction {h m : ℕ} (hh : 4 ≤ h) (hm : 2 ≤ m) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {W : ℕ} {V : Type*} [DecidableEq V] [Fintype V]
      {A : V → Type*} [∀ v, CommMonoid (A v)] [∀ v, Fintype (A v)]
      {G₀ : Wiring V W} {site : Fin n ↪ V} {P : First G₀ site A} (T : Layers P),
      (∀ v, Fintype.card (A v) ≤ m) → ∀ out : (∀ v, A v) → Bool, End W m out →
      ∀ f : G → Bool, (∃ x y, f x ≠ f y) →
      (∀ z, out (T.eval z (h-1)) = f (List.ofFn z).prod) →
      rate h n / divisor (h+2) h * n < W := by
  obtain ⟨N,large⟩ := eventual_obstruction m
  let H := ceilingAt h (divisor (h+2) h *
    (minimum h (2*m) + cutoff (h+2) + 1000*h*h + allowance h))
  refine ⟨N + H + 1, ?_⟩
  intro n hn W V _ _ A _ _ G₀ site P T count out top f nonconst correct
  by_contra! wire
  obtain ⟨a,ha,fit,round⟩ := address (show 0 < n by omega)
  obtain ⟨g,u,hu,hg,hgu⟩ := crossing f nonconst
  have diff : f g ≠ f (g*u) := by rw [hg,hgu]; decide
  have small : rate h n ≤ n := by
    by_contra! gt
    exact (not_lt_of_ge ((ceiling_mono h).id_le n)) (rate_gt.mp gt)
  have cap := large n (by omega) a W round
    (wire.trans (Nat.mul_le_mul_right n ((Nat.div_le_self _ _).trans small)))
  obtain ⟨w,U,pack,F,D,eq,len,fund,outer,many,few,space⟩ :=
    T.prepare hh (le_refl (h+2)) (show H < n by omega) wire count
      (show 2*m < 2^(2*m) from Nat.lt_two_pow_self).le g ha fit
  have ready : D.Ready a := ⟨by omega,len,fund,outer,many,few,ha,space⟩
  rw [← eq] at correct
  apply (not_le_of_gt cap)
  have lift (le : 2^a ≤ 1+m*W) : 2^(2^a) ≤ m^(1+m*W) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) le).trans (Nat.pow_le_pow_left hm _)
  rcases top with ⟨C,rfl⟩ | ⟨C,rfl⟩ | ⟨C,rfl⟩
  · exact (D.funded_modular ready u hu f diff C hm count correct).1
  · exact lift (D.funded_boolean ready u hu f diff C count correct)
  · have bound := D.funded_symmetric ready u hu f diff C correct
    have := Nat.le_mul_of_pos_left W (by omega : 0 < m)
    exact lift (by omega)

end
end DepthThree.Sender.Chronology.Funding.Layers
