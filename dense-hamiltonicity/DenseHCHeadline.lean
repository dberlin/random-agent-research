module

public import DenseHCGraph
public import DenseHCRate
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

namespace DenseHC
open Filter

def graphOf {V : Type} (x : V × V → Bool) : DGraph V := fun i j => x (i,j) = true

def Legal {V : Type} (u : Bool) (G : DGraph V) : Prop :=
  (∀ i, ¬ G i i) ∧ (u = true → ∀ i j, G i j → G j i)

/-- Finite construction interface. The proof of the size bound must supply one
such reduction at each admissible order, not a reduction depending on the circuit. -/
structure SignedReduction (I B V : Type) [Fintype V] (u : Bool) where
  p : (I × B → Bool) → V × V → Bool
  signed : Signed p
  legal : ∀ x, Legal u (graphOf (p x))
  fixed : ∀ x, SameDegrees (graphOf (p x)) (graphOf (p (fun _ => false)))
  correct : ∀ x, Hamiltonian (graphOf (p x)) ↔ ¬ Distinct x

def OnDegrees {V : Type} [Fintype V] (u : Bool) (G : DGraph V) (s : ℕ) : Prop :=
  PromiseCircuit (fun x => Legal u (graphOf x) ∧ SameDegrees (graphOf x) G)
    (fun x => Hamiltonian (graphOf x)) s

/-- The same reference degree sequence works against all circuits at that order. -/
theorem SignedReduction.lower {I B V : Type} [Fintype V] {u : Bool}
    (r : SignedReduction I B V u) {s : ℕ}
    (h : OnDegrees u (graphOf (r.p (fun _ => false))) s) :
    HasCircuit (Distinct (I := I) (B := B)) (s+1) :=
  ed_of_hc (F := fun x => Hamiltonian (graphOf x))
    (Good := fun x => Legal u (graphOf x) ∧ SameDegrees (graphOf x)
      (graphOf (r.p (fun _ => false)))) r.signed (fun x => ⟨r.legal x, r.fixed x⟩) r.correct h

def SquareRootFamily (u : Bool) (K : ℕ) : Prop :=
  ∀ w n : ℕ, 1 ≤ w → K * bits w ≤ n ^ 2 →
    Nonempty (SignedReduction (Fin (2 ^ w)) (Fin (2*w)) (Fin n) u)

/-- For every sufficiently large order there is a single hard labeled degree
vector. The construction and the external ED inequality are separate premises. -/
theorem fixed_degree_bound {σ : ℝ} (hσ : 0 < σ) (ed : EDLower σ)
    {u : Bool} {K : ℕ} (hK : 1 ≤ K) (family : SquareRootFamily u K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ G : DGraph (Fin n), Legal u G ∧
      ∀ s : ℕ, OnDegrees u G s → c * (n : ℝ) ^ 2 * (Nat.log 2 n : ℝ) ^ σ ≤ s := by
  let cost := fun n s : ℕ => ∀ G : DGraph (Fin n), Legal u G → OnDegrees u G s
  have project : ∀ w n : ℕ, 1 ≤ w → K * bits w ≤ n ^ 2 → ∀ s, cost n s →
      HasCircuit (Distinct (I := Fin (2 ^ w)) (B := Fin (2*w))) (s+1) := by
    intro w n hw hn s allG
    obtain ⟨r⟩ := family w n hw hn
    exact r.lower (allG _ (r.legal _))
  obtain ⟨c, hc, bound⟩ := transfer_rate hσ ed hK project
  refine ⟨c, hc, ?_⟩
  filter_upwards [bound] with n hn
  let b := c * (n : ℝ) ^ 2 * (Nat.log 2 n : ℝ) ^ σ
  by_contra! fail
  have small : ∀ G : DGraph (Fin n), Legal u G → ∃ s, OnDegrees u G s ∧ s < b := fail
  have empty : Legal u (fun _ _ : Fin n => False) := ⟨fun _ h => h, fun _ _ _ h => h⟩
  obtain ⟨s₀, _, hs₀⟩ := small _ empty
  have positive : 0 < ⌈b⌉₊ := lt_of_le_of_lt (Nat.zero_le s₀) (Nat.lt_ceil.mpr hs₀)
  have allG : cost n (⌈b⌉₊ - 1) := by
    intro G hG
    obtain ⟨s, hs, lt⟩ := small G hG
    obtain ⟨m, hm, rest⟩ := hs
    have := Nat.lt_ceil.mpr lt
    exact ⟨m, by omega, rest⟩
  exact (Nat.not_le_of_gt (show ⌈b⌉₊ - 1 < ⌈b⌉₊ by omega)) (Nat.ceil_le.mpr (hn _ allG))

end DenseHC
