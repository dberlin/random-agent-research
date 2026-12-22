import Mathlib
import Layer

/-!
# Backward elimination on an adaptive tree (Lemma 4)

An adaptive installation tree: at each node a pool `U` of exactly `K + P - 1` variables is
offered, with `P = p ^ a` and `0 < K`, `P ∣ K`, and each child corresponds to filling a
`K`-subset `S` of `U` with ones.  The pool and the shape of every subtree may depend arbitrarily
on the choices made above it.  If a polynomial of total degree `≤ d` with `d < P` at every node
takes the value `b` at every leaf, then it takes the value `b` at the root (`eliminate`).

`forced_disagreement` is the contradiction of Section 4: with `D = G ^ (p - 1)`, the residue
decision `G ≠ 0` cannot be `false` on every leaf below the empty marker and `true` on every leaf
below every marker of weight `K₀`.
-/

namespace LwppOracle

open Finset MvPolynomial

/-- Adaptive installation trees.  A node offers the pool `U`; the child `S` is the subtree after
the `K`-subset `S` of `U` has been filled.  The parameter `a` records `P = p ^ a`. -/
inductive Tree (σ : Type*) where
  | leaf : Tree σ
  | node (U : Finset σ) (K a : ℕ) (child : Finset σ → Tree σ) : Tree σ

variable {σ : Type*} [DecidableEq σ]

/-- Well-formedness at the current point `c`: at every node the current point vanishes on the
pool, the pool has exactly `K + p ^ a - 1` elements, `p ^ a ∣ K`, `0 < K` and `d < p ^ a`. -/
inductive WF (p d : ℕ) : (σ → ZMod p) → Tree σ → Prop
  | leaf (c : σ → ZMod p) : WF p d c .leaf
  | node (c : σ → ZMod p) (U : Finset σ) (K a : ℕ) (ch : Finset σ → Tree σ)
      (hc : ∀ i ∈ U, c i = 0) (hU : U.card = K + p ^ a - 1) (hK : p ^ a ∣ K) (hKpos : 0 < K)
      (hd : d < p ^ a) (hch : ∀ S ∈ U.powersetCard K, WF p d (shift c S) (ch S)) :
      WF p d c (.node U K a ch)

/-- A property holds at the points of all leaves. -/
inductive AllLeaves {p : ℕ} (Q : (σ → ZMod p) → Prop) : (σ → ZMod p) → Tree σ → Prop
  | leaf (c : σ → ZMod p) (h : Q c) : AllLeaves Q c .leaf
  | node (c : σ → ZMod p) (U : Finset σ) (K a : ℕ) (ch : Finset σ → Tree σ)
      (h : ∀ S ∈ U.powersetCard K, AllLeaves Q (shift c S) (ch S)) :
      AllLeaves Q c (.node U K a ch)

theorem AllLeaves.mono {p : ℕ} {Q Q' : (σ → ZMod p) → Prop} (hQ : ∀ x, Q x → Q' x)
    {c : σ → ZMod p} {t : Tree σ} (h : AllLeaves Q c t) : AllLeaves Q' c t := by
  induction h with
  | leaf c h => exact .leaf c (hQ c h)
  | node c U K a ch _ ih => exact .node c U K a ch ih

/-- **Backward elimination.** -/
theorem eliminate (p : ℕ) [hp : Fact p.Prime] (d : ℕ) (F : MvPolynomial σ (ZMod p))
    (hF : F.totalDegree ≤ d) (b : ZMod p) {c : σ → ZMod p} {t : Tree σ}
    (hwf : WF p d c t) (hl : AllLeaves (fun x => eval x F = b) c t) : eval c F = b := by
  induction hwf with
  | leaf c => cases hl with | leaf _ h => exact h
  | node c U K a ch hc hU hK hKpos hd hch ih =>
    cases hl with
    | node _ _ _ _ _ h =>
      exact layer_constant p a K hK hKpos F (lt_of_le_of_lt hF hd) U hU c hc b
        (fun S hS => ih S hS (h S hS))

/-- The Fermat decision: `x ^ (p - 1)` is `0` at `0` and `1` elsewhere. -/
theorem fermat_decision (p : ℕ) [hp : Fact p.Prime] (x : ZMod p) :
    x ^ (p - 1) = if x = 0 then 0 else 1 := by
  split_ifs with h
  · subst h
    exact zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt)
  · exact ZMod.pow_card_sub_one_eq_one h

/-- **Forced disagreement.** Let `G` have total degree at most `q`, put `d = (p - 1) q`, and let
the marker pool `U₀` and every tree satisfy the hypotheses of `WF` for this `d`.  Then it is
impossible that `G` vanishes at every leaf of the tree below the empty marker while `G` is
nonzero at every leaf of every tree below a marker `S` of weight `K₀` in `U₀`. -/
theorem forced_disagreement (p : ℕ) [hp : Fact p.Prime] (G : MvPolynomial σ (ZMod p)) (q : ℕ)
    (hG : G.totalDegree ≤ q) (c₀ : σ → ZMod p) (U₀ : Finset σ) (K₀ a₀ : ℕ)
    (hc₀ : ∀ i ∈ U₀, c₀ i = 0) (hU₀ : U₀.card = K₀ + p ^ a₀ - 1) (hK₀ : p ^ a₀ ∣ K₀)
    (hK₀pos : 0 < K₀) (hd₀ : (p - 1) * q < p ^ a₀)
    (tEmpty : Tree σ) (hE : WF p ((p - 1) * q) c₀ tEmpty)
    (tMarked : Finset σ → Tree σ)
    (hM : ∀ S ∈ U₀.powersetCard K₀, WF p ((p - 1) * q) (shift c₀ S) (tMarked S)) :
    ¬ (AllLeaves (fun x => eval x G = 0) c₀ tEmpty ∧
        ∀ S ∈ U₀.powersetCard K₀, AllLeaves (fun x => eval x G ≠ 0) (shift c₀ S) (tMarked S)) := by
  rintro ⟨hNo, hYes⟩
  set D := G ^ (p - 1) with hD
  have hDdeg : D.totalDegree ≤ (p - 1) * q :=
    le_trans (totalDegree_pow G (p - 1)) (Nat.mul_le_mul_left _ hG)
  have hevalD : ∀ x, eval x D = if eval x G = 0 then 0 else 1 := by
    intro x
    rw [hD, map_pow, fermat_decision]
  -- the empty marker: `D = 0` at the root
  have h0 : eval c₀ D = 0 := by
    apply eliminate p _ D hDdeg 0 hE
    exact hNo.mono (fun x hx => by rw [hevalD, if_pos hx])
  -- every marker of weight `K₀`: `D = 1` at its root
  have h1 : ∀ S ∈ U₀.powersetCard K₀, eval (shift c₀ S) D = 1 := by
    intro S hS
    apply eliminate p _ D hDdeg 1 (hM S hS)
    exact (hYes S hS).mono (fun x hx => by rw [hevalD, if_neg hx])
  have h1' : eval c₀ D = 1 :=
    layer_constant p a₀ K₀ hK₀ hK₀pos D (lt_of_le_of_lt hDdeg hd₀) U₀ hU₀ c₀ hc₀ 1 h1
  rw [h0] at h1'
  exact zero_ne_one h1'

end LwppOracle

#print axioms LwppOracle.eliminate
#print axioms LwppOracle.fermat_decision
#print axioms LwppOracle.forced_disagreement
