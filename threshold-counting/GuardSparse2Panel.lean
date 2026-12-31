module

public import GuardSparse2Main
public import GuardList

@[expose] public section

/-! Theorem 7, sparse differences. Compile one guarded panel for each key.
The same guard works for every rational product law, including all prefixes
used in recovery. No sparsity of the individual residual rows is required. -/

namespace ThresholdCounting.ProjectionGuard.Sparse2
open Finset ProductPanel GuardPanel
open scoped Classical
noncomputable section

variable {ι D K : Type} [DecidableEq D] [Fintype D] [DecidableEq ι] [Fintype ι]
    {L E : ι → D → ℝ} {θ : ι → ℚ} {e : ι → ℕ} {d : ℕ}

omit [Fintype D] in
private theorem pinned_law {μ : D → Bool → ℚ} (hw : ∀ j b, 0 ≤ μ j b)
    (total : ∀ j, ∑ b, μ j b = 1) (S : Finset D) (a : S → Bool) :
    (∀ j b, 0 ≤ pinQ μ S a j b) ∧ ∀ j, ∑ b, pinQ μ S a j b = 1 := by
  constructor
  · intro j b
    unfold pinQ
    split
    · split <;> simp
    · exact hw j b
  · intro j
    by_cases hj : j ∈ S
    · simp [pinQ, hj]
    · simpa only [pinQ, dite_eq_right hj] using total j

namespace SparseGuard

variable (G : SparseGuard L E (realVec θ) e (fun _ => true) d)
    (W : ι → D → ℚ) (β : K → ι → ℚ) (τ : K → ℚ)

/-- The pinned coordinates are parameters of the tables, not additional
free arguments. Only the scope of the difference is charged to each summand. -/
def panelTables (z : Term L) (a : G.pin z.1 → Bool) :
    ∀ k : Label z.1.val K, column D k → LocalScore (fun _ : D => Bool) (max 1 d)
  | .inl i => substitute W θ (fun j => {j}) (fun _ => by simp) id
      (fun j _ _ h => h j (mem_singleton_self j)) i.val
  | .inr l => substitute β τ (G.scope z.1) (fun i => (G.scope_card z.1 i).trans (le_max_right ..))
      (G.patchBits z a) (fun i x y h => by
        have eq : restrictBits (G.scope z.1 i) x = restrictBits (G.scope z.1 i) y :=
          funext fun j => h j j.property
        simp only [SparseGuard.patchBits, eq]) l

omit [DecidableEq D] in
theorem panel_bound (z : Term L) (a : G.pin z.1 → Bool) (x : D → Bool)
    (k : Label z.1.val K) :
    |scores (G.panelTables W β τ z a) x k| < half (panelBits W β τ θ z.1.val k) := by
  cases k with
  | inl i => exact cleared_bound W θ x i.val
  | inr l => exact cleared_bound β τ (G.patchBits z a x) l

omit [DecidableEq D] in
theorem panel_decode (hW : realRows W = L + E) (z : Term L) (a : G.pin z.1 → Bool)
    (x : D → Bool) :
    decode (answers (scores (G.panelTables W β τ z a) x)) = G.patchTest (test β τ) z a x := by
  apply Prod.ext
  · funext i
    have h := congrFun (cleared_test W θ x) i.val
    unfold test at h
    rw [hW] at h
    exact h
  · funext l
    exact congrFun (cleared_test β τ (G.patchBits z a x)) l

variable [Fintype K] [DecidableEq K] {δ : ℚ}

def panelLaw (μ : D → Bool → ℚ) (hδ : 0 < δ) (z : Term L) (a : G.pin z.1 → Bool) :=
  runLaw (pinQ μ (G.pin z.1) a) (panelBits W β τ θ z.1.val) hδ
    (G.panelTables W β τ z a) decode

theorem panel_error (hW : realRows W = L + E) (μ : D → Bool → ℚ)
    (hw : ∀ j b, 0 ≤ μ j b) (total : ∀ j, ∑ b, μ j b = 1) (hδ : 0 < δ)
    (z : Term L) (a : G.pin z.1 → Bool) (event : (z.1.val → Bool) × (K → Bool) → Bool) :
    |(∑ v, if event v then (G.panelLaw W β τ μ hδ z a v : ℝ) else 0) -
      ∑ x, if event (G.patchTest (test β τ) z a x) then
        bitLaw (pinBits (realRows μ) (G.pin z.1) a) x else 0| ≤ 3 * (δ : ℝ) / 4 := by
  obtain ⟨nn,mass⟩ := pinned_law hw total (G.pin z.1) a
  have h := runLaw_error _ nn mass _ hδ _ (G.panel_bound W β τ z a) decode event
  simp only [G.panel_decode W β τ hW, real_pinQ] at h
  exact h

def rationalLaw (μ : D → Bool → ℚ) (hδ : 0 < δ) :=
  SignedLaw.estimate
    (fun (z : Term L) (a : G.pin z.1 → Bool) => ∏ j : G.pin z.1, μ j (a j))
    (fun z _ => decide (G.wt z.1 z.2 = -1))
    (fun z a => SignedLaw.guarded (G.panelLaw W β τ μ hδ z a) id (G.patchOK z.1) Prod.snd)

theorem rationalLaw_cast (μ : D → Bool → ℚ) (hδ : 0 < δ) :
    realVec (G.rationalLaw W β τ μ hδ) = SignedLaw.estimate
      (fun (z : Term L) (a : G.pin z.1 → Bool) => keyMass (realRows μ) (G.pin z.1) a)
      (fun z _ => decide (G.wt z.1 z.2 = -1))
      (fun z a => SignedLaw.guarded (realVec (G.panelLaw W β τ μ hδ z a)) id
        (G.patchOK z.1) Prod.snd) := by
  funext o
  simp only [realVec, rationalLaw, SignedLaw.estimate, SignedLaw.repair, SignedLaw.mixture,
    SignedLaw.guarded, keyMass, realRows, Rat.cast_div, Rat.cast_max, Rat.cast_zero, Rat.cast_sum,
    Rat.cast_mul, Rat.cast_prod, apply_ite Rat.cast, Rat.cast_neg]

/-- Charge every invocation, even a zero-mass pinned key. This is the panel
operation count, not the cost of constructing the guard data. -/
theorem panel_cost (μ : D → Bool → ℚ) {ξ : ℚ} (hξ : 0 < ξ) (h1 : ξ ≤ 1) :
    let A := Fintype.card (Term L)
    let B := star L (bits W θ) (bits β τ)
    (∑ za : Σ z : Term L, (G.pin z.1 → Bool),
      (run (pinQ μ (G.pin za.1.1) za.2) (panelBits W β τ θ za.1.1.val)
        (perCall_pos L hξ) (G.panelTables W β τ za.1 za.2)).2) ≤
      A ^ (d + 1) * callCap (Fintype.card D) (max 1 d) B ⌈(A : ℚ) / ξ⌉₊ := by
  intro A B
  have ha : (1 : ℚ) ≤ A := by exact_mod_cast term_pos L
  have hδ : perCall L ξ ≤ 1 := (div_le_self hξ.le ha).trans h1
  have hinv : (perCall L ξ)⁻¹ = (A : ℚ) / ξ := inv_div _ _
  rw [← hinv]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (G.call_card_le.trans ?_))
  · rw [← card_univ, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun za _ =>
      run_cost _ _ _ hδ _ (size_le_star _ _ za.1.1)
  · rw [Nat.mul_comm d, pow_mul, pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (rank_le_terms L) d)

/-- One fixed guard gives the advertised probability and event guarantee
for every admissible precision and every input law. -/
theorem rationalLaw_spec (hW : realRows W = L + E) (μ : D → Bool → ℚ)
    (hw : ∀ j b, 0 ≤ μ j b) (total : ∀ j, ∑ b, μ j b = 1)
    {ξ : ℚ} (hξ : 0 < ξ) (h1 : ξ ≤ 1) :
    let v := G.rationalLaw W β τ μ (perCall_pos L hξ)
    (∀ o, 0 ≤ v o) ∧ (∑ o, v o = 1) ∧
      SignedLaw.Close v (GuardList.atom μ (fun x => test β τ (test W θ x))) (3 * ξ / 4) := by
  have nn (j b) : 0 ≤ realRows μ j b := Rat.cast_nonneg.mpr (hw j b)
  have mass (j) : ∑ b, realRows μ j b = 1 := by unfold realRows; exact_mod_cast total j
  have hp : (0 : ℝ) < Fintype.card (Term L) := Nat.cast_pos.mpr (term_pos L)
  have err : Fintype.card (Term L) * (3 * (perCall L ξ : ℝ) / 4) = 3 * (ξ : ℝ) / 4 := by
    rw [perCall, Rat.cast_div, Rat.cast_natCast]
    field_simp
  have h := G.joint nn mass (test β τ) (3 * (perCall L ξ : ℝ) / 4)
    (fun z a => realVec (G.panelLaw W β τ μ (perCall_pos L hξ) z a))
    (fun z a _ => G.panel_error W β τ hW μ hw total (perCall_pos L hξ) z a) (by
      rw [err]
      have h1' : (ξ : ℝ) ≤ 1 := by exact_mod_cast h1
      linarith)
  dsimp only at h
  rw [← rationalLaw_cast, ← hW, err] at h
  refine ⟨fun o => Rat.cast_nonneg (K := ℝ) |>.mp (h.1 o), ?_, fun s => ?_⟩
  · rw [← Rat.cast_inj (α := ℝ), Rat.cast_sum, Rat.cast_one]
    exact h.2.1
  · rw [← Rat.cast_le (K := ℝ), Rat.cast_abs, Rat.cast_sub]
    simp only [GuardList.atom, Rat.cast_sum, apply_ite Rat.cast, Rat.cast_zero, wordMass_cast,
      Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat]
    exact h.2.2 s

end SparseGuard

open GuardList
variable [Fintype K] [DecidableEq K] (L₀ E₀ : ι → D → ℚ) (θ₀ : ι → ℚ)
    (β : K → ι → ℚ) (τ : K → ℚ) (H : SparseDiff (realRows L₀) (realRows E₀) d)

include H in
theorem rational_estimate :
    ∃ G : SparseGuard (realRows L₀) (realRows E₀) (realVec θ₀)
        (fun i => (Fintype.equivFin ι i).val) (fun _ => true) d,
      ∀ (μ : D → Bool → ℚ), (∀ j b, 0 ≤ μ j b) → (∀ j, ∑ b, μ j b = 1) →
      ∀ (ξ : ℚ) (hξ : 0 < ξ), ξ ≤ 1 →
        let v := G.rationalLaw (L₀ + E₀) β τ μ (perCall_pos (realRows L₀) hξ)
        (∀ o, 0 ≤ v o) ∧ (∑ o, v o = 1) ∧
          SignedLaw.Close v (atom μ (answer L₀ E₀ θ₀ β τ)) (3 * ξ / 4) := by
  obtain ⟨G⟩ := exists_sparseGuard _ _ (realVec θ₀) (fun _ => true) H
    (Fin.val_injective.comp (Fintype.equivFin ι).injective)
  have eq : realRows (L₀ + E₀) = realRows L₀ + realRows E₀ := by
    funext i j
    simp [realRows]
  exact ⟨G, fun μ hw total _ hξ h1 => G.rationalLaw_spec _ β τ eq μ hw total hξ h1⟩

include H in
/-- A single supported list for all events, without assuming conditional
estimates, row sparsity, or a separate projection for each prefix. -/
theorem rational_list (μ : D → Bool → ℚ) (hw : ∀ j b, 0 ≤ μ j b)
    (total : ∀ j, ∑ b, μ j b = 1) {ε : ℚ} (he : 0 < ε) (h1 : ε ≤ 1) :
    0 < length (K → Bool) ε ∧
    ∃ xs : Fin (length (K → Bool) ε) → D → Bool,
      (∀ j, 0 < wordMass (A := fun _ : D => Bool) μ (xs j)) ∧
      ∀ event : (K → Bool) → Bool,
        let f := event ∘ answer L₀ E₀ θ₀ β τ
        eventFrequency (A := fun _ : D => Bool) xs f ∈ Set.Icc (0 : ℚ) 1 ∧
        |eventFrequency (A := fun _ : D => Bool) xs f -
          eventMass (A := fun _ : D => Bool) μ f| ≤ ε := by
  obtain ⟨G,hG⟩ := rational_estimate L₀ E₀ θ₀ β τ H
  have hξ := GuardList.accuracy_pos D (K → Bool) he
  let v := fun s x => G.rationalLaw (L₀ + E₀) β τ (fixed μ s x)
    (perCall_pos (realRows L₀) hξ)
  have h (s x) := hG (fixed μ s x) (pinned_law hw total s (restrictBits s x)).1
    (pinned_law hw total s (restrictBits s x)).2 _ hξ ((GuardList.accuracy_le _ _ he).trans h1)
  have good (s x o) : |v s x o - atom (fixed μ s x) (answer L₀ E₀ θ₀ β τ) o| ≤
      GuardList.accuracy D (K → Bool) ε := by
    have h' := (h s x).2.2 {o}
    rw [sum_singleton, sum_singleton] at h'
    exact h'.trans (by linarith only [hξ])
  have hn := GuardList.length_pos (K → Bool) he
  obtain ⟨supp,err⟩ := sample_spec (GuardList.labelTable K).val hw total hξ.le good (h ∅ (fun _ => false)).1
    (h ∅ (fun _ => false)).2.1 hn
  refine ⟨hn, GuardList.sample (GuardList.labelTable K).val μ v _ , supp, fun event => ?_⟩
  exact ⟨eventFrequency_mem hn _ _, (err event).trans (GuardList.error_budget D (K → Bool) he)⟩

end
end ThresholdCounting.ProjectionGuard.Sparse2
