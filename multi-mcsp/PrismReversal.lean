module

public import PrismFamilies
public import PrismMarks

@[expose] public section
noncomputable section
namespace Multi.Prism
open Finset Classical OrderReversal

/-- The structural and joint-cost part of Theorem 7. Marks, incident edges,
numbering and cycle are constructed here, before either budget is specified. -/
theorem connect {n : ℕ} (hn : 0 < n) {E : Finset (Finset (Fin n))}
    (simple : Graph E) (cubic : ∀ v, #{e ∈ E | v ∈ e} = 3) :
    let a := (n+3)/4
    let N := n + 8*a
    ∃ F : Finset (Finset (Fin N)), Graph F ∧ Connected F ∧
      (∀ v, #{e ∈ F | v ∈ e} = 3) ∧ F.card = E.card + 12*a ∧
      (∀ s, Fits (targets (code N) (aux N) F) s ↔ base F + coverPrice E simple + 5*a ≤ s) ∧
      (∀ k, Fits (targets (code N) (aux N) F) (base F + 5*a + k) ↔
        ∃ C, Cover E C ∧ C.card ≤ k) := by
  intro a N
  have marks := exists_marks simple cubic
  rw [Fintype.card_fin] at marks
  obtain ⟨mark,hit⟩ := marks
  let σ : Vertex (Fin n) (Fin a) ≃ Fin N := Fintype.equivFinOfCardEq (by
    simp only [Vertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, N]; omega)
  have hN : 2 ≤ N := by unfold N a; omega
  let m := arrange mark cubic
  let F := relabel σ (graph m E)
  obtain ⟨hs,hc,hd,he⟩ := arranged_structure mark cubic σ simple hit
  have price (s : ℕ) : Fits (targets (code N) (aux N) F) s ↔
      base F + coverPrice E simple + 5*a ≤ s := by
    simpa only [Fintype.card_fin] using joint m hN σ simple (coverPrice_spec simple) s
  refine ⟨F,hs,hc,hd,he,price,fun k => ?_⟩
  rw [price, coverPrice_spec simple]; omega

variable {t : ℕ} (σ : YesNumbering t) (ρ : NoNumbering t)

abbrev YesOrders := Listings (yes σ) (width t)
abbrev NoOrder := Fin (width t) ≃ ↥(targets (code (36*t)) (aux (36*t)) (no ρ))

theorem connected_lists : Nonempty (YesOrders σ) ∧ Nonempty (NoOrder ρ) := by
  refine ⟨listings _ (fun g => (yes_structure σ g).1) (yes_width σ),
    ⟨(Fintype.equivFinOfCardEq ?_).symm⟩⟩
  rw [Fintype.card_coe, count_targets (code_separates _) (no_structure ρ).1]
  exact no_width ρ

/-- Gate count below which an exponentially small exceptional fraction is allowed. -/
def cutoff (k N : ℕ) := N - (27*N + k - 1) / k

private theorem cutoff_gap {k : ℕ} (hk : 27 ≤ k) (N : ℕ) :
    k * cutoff k N + 27*N ≤ k*N := by
  have pos : 0 < k := by omega
  have h := Nat.mod_lt (27*N + k - 1) pos
  have eq := Nat.mod_add_div (27*N + k - 1) k
  have lb := Nat.mul_le_mul_right N hk
  unfold cutoff
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem input_bound {k : ℕ} (hk : 27 ≤ k) : 129*k + 913 ≤ 9*2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

/-- All three lower tails of Theorem 8 on the connected graphs. The reference
orders may depend on the graph. The same permutation acts on both lists. -/
theorem connected_tails {H : Type} [Fintype H] (tag : Fin (width t) ↪ Finset H)
    (L : YesOrders σ) (L₀ : NoOrder ρ) {k : ℕ} (hk : 27 ≤ k)
    (lo : 2^k ≤ 2*t) (hi : 2*t < 2^(k+1)) (bits : Fintype.card H ≤ k+16) :
    #{p : Orders (width t) | (2*t).factorial^9 <
      #{g | Fits {selector tag L (g,p)} (cutoff k (18*t+width t))} * 2^(2*t)} *
      2^(2*t) ≤ (width t).factorial ∧
    #{p : Orders (width t) | Fits {address tag (fun i => (L₀ (p i)).val)}
      (cutoff k (width t))} * 2^(2*t) ≤ (width t).factorial ∧
    #{g | ∃ p, Fits {selector tag L (g,p)} (cutoff k (18*t))} * 2^(2*t) ≤
      (2*t).factorial^9 := by
  rw [pow_succ] at hi
  have hp : 0 < 2^k := by positivity
  have ht : 2 ≤ 36*t := by omega
  have hw : 54*t ≤ width t ∧ width t ≤ 18486*t := by
    have := (aux_spec ht).2
    unfold width; omega
  have log : Nat.log 2 (36*t) < k+6 := Nat.log_lt_of_lt_pow (by omega) (by
    rw [pow_add]; omega)
  have inputs : Fintype.card (CodeBit (36*t) ⊕ H) + 1 ≤ 18*t := by
    have := input_bound hk
    simp only [CodeBit, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have cut (N r : ℕ) (low : 18*t ≤ N) (high : N ≤ 18504*t) (rate : r ≤ 4*t) :
      Cut (Fintype.card (CodeBit (36*t) ⊕ H) + 1) k N (cutoff k N) r :=
    dyadic (inputs.trans low) (by omega) (by omega) (Nat.sub_le _ _) (cutoff_gap hk N)
  have e : 9*(2*t) = 18*t := by omega
  exact selector_tails tag L (fun g => (yes_structure σ g).1) (yes_distinct σ) L₀ lo
    (by omega) _ _ _ (by rw [e]; apply cut <;> omega) (by apply cut <;> omega)
    (by rw [e]; apply cut <;> omega)

#check connect
#check connected_tails
#print axioms connect
#print axioms connected_lists
#print axioms connected_tails
end Multi.Prism
