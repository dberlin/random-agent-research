module

public import DenseHCDecodeGates

@[expose] public section

namespace DenseHC.Factor.Circuit
open Approx Pool Sample Finset
open scoped Classical

/-- The number of classes is a branch parameter. No template, exceptional
mask, permutation or favorable input-dependent random draw enters the circuit. -/
theorem label_recovery {c ξ : ℝ} (cp : 0 < c) (c1 : c < 1) (xp : 0 < ξ) (K : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (I : Type) [Fintype I] [Nonempty I], Fintype.card I ≤ K →
      ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∀ {X : Type} {S : Env X} {B : X → DGraph (Fin n)},
        Ready S → Matrix S B → ∃ T, ∃ q : X → Labels (Fin n) I,
          Spent S T (C*n^2) ∧ Labeled T q ∧ ∀ x (p : Labels (Fin n) I), Sized p c →
            distance (B x) (Walk.agrees p) ≤ δ * (n : ℝ)^2 →
              ∃ π : Equiv.Perm I, changes (p.map π) (q x) ≤ ξ * n := by
  let a := min (c/10) (ξ/2)
  have ap : 0 < a := lt_min (by positivity) (by positivity)
  have ac : a ≤ c/10 := min_le_left _ _
  have ax : a ≤ ξ/2 := min_le_right _ _
  let ρ := a / 100
  have rp : 0 < ρ := by unfold ρ; positivity
  have ra : 100*ρ ≤ a := by unfold ρ; linarith
  have ro : ρ ≤ 1 / 100 := by linarith
  let η := ρ / 2 / (K+1)
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨m,mp,b,bp,chooseRows⟩ := row_sampler cp hp
  obtain ⟨r,pr,sample⟩ := half_sampler rp
  let z := min (c/4) (ρ/2 * a / m)
  have zp : 0 < z := lt_min (by positivity) (by positivity)
  have zc : z ≤ c/4 := min_le_left _ _
  have za : m * z ≤ ρ/2 * a := by
    rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let δ := z * min a b
  have dp : 0 < δ := mul_pos zp (lt_min ap bp)
  refine ⟨δ,dp,?_⟩
  intro L _ _ lk
  have few : (Nat.card L + (1 : ℝ)) * η ≤ ρ / 2 := by
    have e : η * (K+1) = ρ/2 := div_mul_cancel₀ _ (by positivity)
    have le : (Nat.card L : ℝ) ≤ K := by rw [Nat.card_eq_fintype_card]; exact_mod_cast lk
    linarith only [e,mul_le_mul_of_nonneg_right le hp.le]
  refine ⟨templateCost (Fin m) L + 3 * voteCost (Fin r) L + rowCost L,?_⟩
  intro N np Y D A ready g
  let _ : NeZero N := ⟨np.ne'⟩
  have hn : 1 ≤ Fintype.card (Fin N) := Fintype.card_pos
  have card : Nat.card (Fin N) = N := by simp
  obtain ⟨t,sam⟩ := chooseRows (Fin N)
  let Q := fun x i => (template (A x) (t i) c : Fin N → L)
  obtain ⟨T,u,tags⟩ := parallel (S := D) (P := fun W i => NamedLabels W (fun x => Q x i))
    (templateCost (Fin m) L * Fintype.card (Fin N)) (fun e h => h.save e)
    (fun e i => template_gate L (ready.save e) (g.save e) c hn (t i))
  obtain ⟨U,f,v,names,valid⟩ := collapse ap rp ra ro pr sample (ready.save u) Q tags np
  obtain ⟨W,w,out⟩ := row_gate (ready.save (u.thenPay v)) (g.save (u.thenPay v)) names c hn
  simp only [Fintype.card_fin] at u v w
  refine ⟨W,_,(u.thenPay v).join w (le_of_eq (by ring)),out,?_⟩
  intro x p large good
  have order : (N : ℝ) = Nat.card (Fin N) := by rw [card]
  rw [order] at good
  have mask := outliers zp (show δ ≤ z * b from mul_le_mul_of_nonneg_left (min_le_right _ _) zp.le) good
  obtain ⟨E,tiny,σ,ok⟩ := initial large cp sam mask zc rp few za zp
  have big : Large p.col a := by
    intro i
    refine le_trans ?_ (large.2 i)
    exact mul_le_mul_of_nonneg_right (by linarith only [ac,cp]) (Nat.cast_nonneg _)
  have stable : Stable p.col E ρ (Q x) := by
    rw [card] at ok; exact ⟨σ,ok⟩
  obtain ⟨π,col⟩ := valid x p.col E big tiny stable
  have fit : errors (f x) (π ∘ p.col) ≤ c / 4 * Nat.card (Fin N) :=
    col.trans (tiny.trans (mul_le_mul_of_nonneg_right (by linarith only [ac,cp]) (Nat.cast_nonneg _)))
  have enough : δ ≤ c / 4 * a := mul_le_mul zc (min_le_left _ _) (lt_min ap bp).le (by positivity)
  have rows := (decodeRows_ok cp large fit).trans (outliers (by positivity : 0 < c / 4) enough good)
  refine ⟨π,?_⟩
  rw [changes_symm]
  change errors (decodeRows (A x) (f x) c) (π ∘ p.row) + errors (f x) (π ∘ p.col) ≤ _
  rw [order]
  linarith only [rows,col,tiny,mul_le_mul_of_nonneg_right ax (Nat.cast_nonneg (Nat.card (Fin N)))]

end DenseHC.Factor.Circuit
