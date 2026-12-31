module

public import CoherentExact
public import LiftAsymptotic

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.Entangled.Coherent
open Secret Secret.Linear Filter
open scoped Classical

/-- Proposition 12 for any listed promise of the indicated width and
    degree. The exact protocol sends the actual row, including seed bits. -/
theorem listed {ε A : ℝ} (hi : ε < 1) (pos : 0 < A) (c w : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (J T : Type) [Fintype J] [Fintype T] (f : Promise (Cube J))
      (F : T → Finset (J × Bool)) (color : T → Bool),
      Fintype.card T ≤ n^c → (∀ t, (F t).card ≤ Nat.clog 2 n * w) →
      (∀ z b, f z = some b → ∃ t, (∀ p ∈ F t, z p.1 = p.2) ∧ color t = b ∧
        ∀ u, (∀ p ∈ F u, z p.1 = p.2) → u = t) → A*(n:ℝ)^(1-ε) ≤ bdeg f →
      Upper f (n^(c+4*w)) ∧ Checks f (Nat.clog 2 n * (c+2*w)) ∧ Lower f ∧
        Communication f (A*(n:ℝ)^(1-ε)/104) (2*Fintype.card J) := by
  filter_upwards [logarithmic_lists hi pos c w (by norm_num : (0:ℝ) < 2)] with n h
  intro J T _ _ f F color count width unique rate
  obtain ⟨u,g,b,p⟩ := h J T f F color count width unique rate
  exact ⟨u,g,b.1,of_calibrated p⟩

private lemma twice {N : ℕ} {f : Promise (Cube (Fin N))} {D : ℝ}
    (h : Calibrated f 2 (D/(52*2))) : Communication f (D/104) (2*N) := by
  simpa only [Fintype.card_fin] using of_calibrated h

/-- An explicit family with no supplied list or degree hypothesis. -/
theorem printed (ε : ℝ) (lo : 0 < ε) (hi : ε < 1) :
    ∃ h w c : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      ∃ hn : Printed.threshold h ≤ n,
        let f := (Printed.emit h n hn).family.promise
        Upper f (n^c * 4^w) ∧ Checks f (Nat.clog 2 n*c + 2*w) ∧ Lower f ∧
          Communication f (A*(n:ℝ)^(1-ε)/104) (2*n) := by
  obtain ⟨h,w,c,A,pos,bounds⟩ := explicit_prices ε lo hi
  refine ⟨h,w,c,A,pos,?_⟩
  filter_upwards [bounds 2 (by norm_num)] with n hn
  obtain ⟨a,u,g,b,p⟩ := hn
  exact ⟨a,u,g,b.1,twice p⟩

/-- The same numerical list supplies the small partial cover, the exact
    rank completion and the two monotone ports. The mixed communication
    estimates hold on all three lifts, not the small-cover claim. -/
theorem numerical : ∀ᶠ N : ℕ in atTop, ∃ (h : 16 ≤ depth N) (P : Printed N),
    P.width ≤ 2^((depth N+11)*(1+4*(depth N+1))) ∧
    (∃ (terms : Fin (termCount N (plan N)) ≃ Kept P.family)
       (places : Fin (groups N ^ (plan N).length) ≃ P.L),
      ∀ i, (emitTerm N h i).1 = P.family.color (terms i).val ∧
        ∀ j : Fin (groups N ^ (plan N).length),
          (emitTerm N h i).2.1[j.val] = (P.family.key (terms i).val (places j)).val) ∧
    Upper P.family.promise (2^(82*P.width)) ∧ Checks P.family.promise (82*P.width) ∧
    Lower P.family.promise ∧ Communication P.family.promise ((N:ℝ)/2^68/104) (2*N) ∧
    ∀ b, (∀ x, (numericalCircuit N).eval x b = true ↔ P.family.colorOr b x) ∧
      Monotone (P.family.colorOr b) ∧
      Lower (fun x => some ((numericalCircuit N).eval x b)) ∧
      Communication (fun x => some ((numericalCircuit N).eval x b)) ((N:ℝ)/2^68/104) (2*N) := by
  obtain ⟨family,spec,bounds⟩ := numerical_prices
  filter_upwards [bounds 2 (by norm_num)] with N hn
  obtain ⟨h,partialCost,totalCost⟩ := hn
  obtain ⟨w,terms,u,g,bound,total⟩ := spec N h
  exact ⟨h,family N h,w,terms,u,g,bound.1,twice partialCost,
    fun b => ⟨(total b).1,(total b).2.1,(total b).2.2.1,twice (totalCost b)⟩⟩

end PartialComposition.Pattern.Entangled.Coherent
