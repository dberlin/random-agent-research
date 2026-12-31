module

public import DenseHCEligibilityGates
public import DenseHCDistance

@[expose] public section

namespace DenseHC.Factor.Circuit
open Approx Finset
open scoped Classical

variable {X V : Type} [Fintype V] {A G E : X → DGraph V} {S T : Env X} {m : ℕ}

theorem popular_wire (ready : Ready S) (h : Matrix S E) (θ : ℝ) (f : V → Fin m)
    (t : Fin m × Fin m) : ∃ U, Spent S U (24 * Fintype.card V ^ 2 + 14) ∧
      Wire U (fun x => popular θ f (E x) t) := by
  let P := fun x (e : V × V) => block f (E x) t e.1 e.2
  have wires : ∀ e, Wire S (fun x => P x e) := by
    intro e
    by_cases eq : (f e.1,f e.2) = t
    · exact (h e.1 e.2).eq (by simp [P,block,eq])
    · exact ready.2.eq (by simp [P,block,eq])
  obtain ⟨U,u,out⟩ := threshold_size ready P wires (θ * (Nat.card V : ℝ) ^ 2 / (4 * (m : ℝ) ^ 2))
  rw [Fintype.card_prod,← pow_two] at u
  exact ⟨U,u,out.eq (fun x => by rw [popular,entries_pair])⟩

noncomputable def flipCost (m : ℕ) := m ^ 2 * 38 + tableCost (Fin m × Fin m) + 2

theorem flip (ready : Ready S) (a : Matrix S A) (h : Matrix S E)
    (θ : ℝ) (f : V → Fin m) (hn : 1 ≤ Fintype.card V) :
    ∃ T, Spent S T (flipCost m * Fintype.card V ^ 2) ∧
      Matrix T (fun x => toggle (A x) (selected θ f (E x))) := by
  obtain ⟨T,t,pop⟩ := wires (S := S) (fun t x => popular θ f (E x) t)
    (24 * Fintype.card V ^ 2 + 14) (fun e i => popular_wire (ready.save e) (h.save e) θ f i)
  let vec := fun x t => decide (popular θ f (E x) t)
  obtain ⟨U,u,out⟩ := matrix (S := T) (fun x => toggle (A x) (selected θ f (E x)))
    (tableCost (Fin m × Fin m) + 2) (by
      intro W n e i j
      obtain ⟨B,b,use⟩ := table (ready.save (t.thenPay e)) vec
        (fun s => ((pop s).save e).eq (by simp [vec])) (fun v => pick v = some (f i,f j))
      obtain ⟨C,c,doFlip⟩ := conj ((h i j).save ((t.thenPay e).thenPay b)) use
      obtain ⟨D,k,w⟩ := gate (r := fun x => toggle (A x) (selected θ f (E x)) i j)
        ((a i j).save (((t.thenPay e).thenPay b).thenPay c)) doFlip (· ^^ ·)
        (by
          intro x
          change ((decide (A x i j)) ^^ decide (selected θ f (E x) i j)) = true ↔ _
          by_cases a' : A x i j <;> by_cases s' : selected θ f (E x) i j <;>
            simp [toggle,a',s'])
      exact ⟨D,(b.thenPay c).thenPay k,w⟩)
  rw [Fintype.card_prod,Fintype.card_fin,← pow_two] at t
  refine ⟨U,t.join u ?_,out⟩
  unfold flipCost
  have lb := Nat.pow_le_pow_left hn 2
  linarith only [Nat.mul_le_mul_left (m ^ 2) lb]

noncomputable def runCost (m t : ℕ) := t * (roundBins m + flipCost m)

theorem run_matrix (ready : Ready S) (g : Matrix S G) (θ : ℝ) (f : V → Fin m) (d t : ℕ)
    (hn : 1 ≤ Fintype.card V) :
    ∃ T, Spent S T (runCost m t * Fintype.card V ^ 2) ∧
      Matrix T (fun x => Approx.run θ f d (G x) t) := by
  induction t with
  | zero =>
    refine ⟨S,(Spent.same _).le (Nat.zero_le _),?_⟩
    intro i j; exact ready.2
  | succ t ih =>
    obtain ⟨T,e,h⟩ := ih
    obtain ⟨U,u,eligible⟩ := eligibility (ready.save e) h (g.save e) m d θ hn
    obtain ⟨W,w,out⟩ := flip (ready.save (e.thenPay u)) (h.save u) eligible θ f hn
    refine ⟨W,(e.thenPay u).join w (by unfold runCost; exact le_of_eq (by ring)),?_⟩
    simpa only [Approx.run,Approx.round] using out

/-- Lemma 7 as a uniform-in-order bound on actual binary steps. The hypothesis
is used only in the output correctness clause. No degree or witness wire is
available to the circuit. -/
theorem approximation {α χ : ℝ} (pos : 0 < χ) :
    ∃ C N : ℕ, ∀ n ≥ N, ∀ {X : Type} {S : Env X} {G : X → DGraph (Fin n)},
      Ready S → Matrix S G → ∃ T A, Spent S T (C * n ^ 2) ∧ Matrix T A ∧
        ∀ x, HasFactor α (G x) → Contains (G x) (A x) ∧
          ∃ R, Contains (G x) R ∧ Regular R (fixedDegree α n) ∧
            distance (A x) R ≤ χ * (n : ℝ) ^ 2 := by
  obtain ⟨m,t,hm,accurate⟩ := Approx.approximate pos
  refine ⟨runCost m t,m,?_⟩
  intro n hn X S G ready g
  have lower : 1 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨T,e,h⟩ := run_matrix ready g (tolerance χ) (bucket n hm) (fixedDegree α n) t lower
  rw [Fintype.card_fin] at e
  refine ⟨T,_,e,h,?_⟩
  intro x hp
  have feasible := hp.fixed
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at feasible
  exact accurate n hn _ _ feasible

end DenseHC.Factor.Circuit
