module

public import GcostMainPatch

@[expose] public section

/-!
# Clipping, normalization and guarded histograms

The histogram reads a finite list of drawn outcomes. Repair traverses the
stored signed vector to clip it, then the clipped table twice for the
denominator and the normalized output. Each traversal charges a lookup.
-/

namespace ThresholdCounting.Gcost
open Finset Counted

section Clip

/-- Clip one coordinate at zero, charging the comparison that decides it. -/
noncomputable def cmax0 (x : ℚ) : Counted ℚ := do
  let b ← clt x 0
  pure (if b then 0 else x)

@[simp] theorem cmax0_val (x : ℚ) : (cmax0 x).val = max x 0 := by
  rw [cmax0]
  simp only [bind_val, clt_val, pure_val]
  by_cases h : x < 0
  · simp [h, max_eq_right h.le]
  · simp [h, max_eq_left (not_lt.mp h)]

theorem cmax0_cost {x : ℚ} {g : ℕ} (hx : Fits x g) : (cmax0 x).cost ≤ (4 * g + 5) ^ 2 := by
  rw [cmax0]
  simp only [Counted.bind_cost, clt_cost, Counted.pure_cost, Nat.add_zero]
  exact opCost_le' hx Fits.zero le_rfl le_rfl

theorem cmax0_fits {x : ℚ} {g : ℕ} (hx : Fits x g) : Fits (cmax0 x).val g := by
  rw [cmax0_val]
  rcases le_total x 0 with h | h
  · simpa [max_eq_right h] using (Fits.zero : Fits (0 : ℚ) g)
  · simpa [max_eq_left h] using hx

end Clip

section Repair
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- Reading a stored vector requires traversing its update chain and visiting
one coordinate of the outer enumeration. -/
def readVector (v : Ω → ℚ) (y : Ω) : Counted ℚ := do
  tick (Fintype.card Ω + 1)
  pure (v y)

/-- Clip every coordinate, add them up, and divide. -/
noncomputable def crepair (v : Ω → ℚ) : Counted (Ω → ℚ) := do
  let c ← ctotal 0 (fun y => do cmax0 (← readVector v y))
  let z ← csumFin (readVector c) univ
  ctotal 0 (fun y => do cdiv (← readVector c y) z)

theorem crepair_val (v : Ω → ℚ) : (crepair v).val = SignedLaw.repair v := by
  funext y
  rw [crepair, SignedLaw.repair]
  simp only [bind_val, ctotal_val, csumFin_val, cdiv_val, cmax0_val, pure_val, readVector]

theorem crepair_cost {v : Ω → ℚ} {g G : ℕ} (hv : ∀ y, Fits (v y) g)
    (hg : g ≤ G) (hs : (g + 1) * Fintype.card Ω ≤ G) :
    (crepair v).cost ≤ Fintype.card Ω * (Fintype.card Ω + 1 + (4 * G + 5) ^ 2 + 1)
      + (sumB (Fintype.card Ω) (Fintype.card Ω + 1) g +
        Fintype.card Ω * (Fintype.card Ω + 1 + (4 * G + 5) ^ 2 + 1)) := by
  have hcard : (univ : Finset Ω).card ≤ Fintype.card Ω := le_of_eq Finset.card_univ
  let c := fun y => (cmax0 (v y)).val
  have hc : ∀ y, Fits (c y) g := fun y => cmax0_fits (hv y)
  have hz : Fits (csumFin (readVector c) univ).val G :=
    (csumFin_fits (readVector c) univ (g := g) (fun y _ => hc y)).mono
      ((Nat.mul_le_mul_left _ hcard).trans hs)
  rw [crepair]
  refine bind_add_le _ _ (ctotal_cost (0 : ℚ) _ fun y => ?_) ?_
  · exact Nat.add_le_add (le_refl (Fintype.card Ω + 1)) (cmax0_cost ((hv y).mono hg))
  simp only [ctotal_val]
  refine bind_add_le _ _ ?_ ?_
  · exact csumFin_cost _ _ (c := Fintype.card Ω + 1) (g := g) (fun _ _ => le_rfl)
      (fun y _ => hc y) hcard
  · exact ctotal_cost (0 : ℚ) _ fun y => Nat.add_le_add (le_refl (Fintype.card Ω + 1))
      (opCost_le' ((hc y).mono hg) hz le_rfl le_rfl)

end Repair

section GuardedHistogram
variable {Ω Ω' : Type} [Fintype Ω] [DecidableEq Ω] [Fintype Ω'] [DecidableEq Ω']

omit [Fintype Ω] in
/-- The guarded mass of a histogram is a single pass over the drawn outcomes. -/
theorem guarded_hist {n : ℕ} (o : Fin n → Ω') (ok : Ω' → Bool) (out : Ω' → Ω) (y : Ω) :
    SignedLaw.guarded (fun w : Ω' => ∑ j, if o j = w then (n : ℚ)⁻¹ else 0) id ok out y
      = ∑ j, if ok (o j) ∧ out (o j) = y then (n : ℚ)⁻¹ else 0 := by
  rw [SignedLaw.guarded]
  simp only [id_eq]
  rw [Finset.sum_congr rfl fun w (_ : w ∈ univ) => show
      (if ok w ∧ out w = y then ∑ j, (if o j = w then (n : ℚ)⁻¹ else 0) else 0)
        = ∑ j, (if ok w ∧ out w = y then (if o j = w then (n : ℚ)⁻¹ else 0) else 0) from by
    split <;> simp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (o j) (fun w _ hw => by
      by_cases h : ok w ∧ out w = y
      · simp [h, Ne.symm hw]
      · simp [h]) (fun h => absurd (Finset.mem_univ (o j)) h)]
  simp

/-- The clocked guarded histogram: one division, then one charged test and one
addition per drawn outcome. -/
noncomputable def cguardHist {n : ℕ} (o : Fin n → Ω') (ok : Ω' → Bool) (out : Ω' → Ω)
    (y : Ω) : Counted ℚ := do
  let r ← cdiv 1 (n : ℚ)
  csumFin (fun j : Fin n => do
    tick 1
    if ok (o j) ∧ out (o j) = y then pure r else pure 0) univ

omit [Fintype Ω] in
theorem cguardHist_val {n : ℕ} (o : Fin n → Ω') (ok : Ω' → Bool) (out : Ω' → Ω) (y : Ω) :
    (cguardHist o ok out y).val =
      SignedLaw.guarded (fun w : Ω' => ∑ j, if o j = w then (n : ℚ)⁻¹ else 0) id ok out y := by
  rw [guarded_hist, cguardHist]
  simp only [bind_val, cdiv_val, csumFin_val, one_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : ok (o j) ∧ out (o j) = y <;> simp [h]

omit [Fintype Ω] [Fintype Ω'] [DecidableEq Ω'] in
theorem cguardHist_fits {n : ℕ} (o : Fin n → Ω') (ok : Ω' → Bool) (out : Ω' → Ω) (y : Ω)
    {g : ℕ} (hn : n ≤ 2 ^ g) : Fits (cguardHist o ok out y).val ((g + 2) * n) := by
  have hr : Fits ((1 : ℚ) / (n : ℚ)) (g + 1) :=
    (Fits.one.div (Fits.nat (k := n) (n := g) (by exact_mod_cast hn))).mono (by omega)
  rw [cguardHist]
  simp only [bind_val, cdiv_val]
  refine (csumFin_fits _ _ (g := g + 1) fun j _ => ?_).mono ?_
  · by_cases h : ok (o j) ∧ out (o j) = y
    · simpa [h] using hr
    · simpa [h] using (Fits.zero : Fits (0 : ℚ) (g + 1))
  · rw [Finset.card_univ, Fintype.card_fin]

omit [Fintype Ω] [Fintype Ω'] [DecidableEq Ω'] in
theorem cguardHist_cost {n : ℕ} (o : Fin n → Ω') (ok : Ω' → Bool) (out : Ω' → Ω) (y : Ω)
    {g : ℕ} (hn : n ≤ 2 ^ g) :
    (cguardHist o ok out y).cost ≤ (4 * (g + 1) + 5) ^ 2 + sumB n 1 (g + 1) := by
  have hr : Fits ((1 : ℚ) / (n : ℚ)) (g + 1) :=
    (Fits.one.div (Fits.nat (k := n) (n := g) (by exact_mod_cast hn))).mono (by omega)
  have hcard : (univ : Finset (Fin n)).card ≤ n := by
    rw [Finset.card_univ, Fintype.card_fin]
  rw [cguardHist]
  refine bind_add_le _ _ ?_ ?_
  · exact opCost_le' (Fits.one : Fits (1 : ℚ) 0)
      (Fits.nat (k := n) (n := g) (by exact_mod_cast hn)) (by omega) (by omega)
  · simp only [cdiv_val]
    refine csumFin_cost _ _ (c := 1) (g := g + 1)
      (fun j _ => by by_cases h : ok (o j) ∧ out (o j) = y <;> simp [h]) (fun j _ => ?_) hcard
    by_cases h : ok (o j) ∧ out (o j) = y
    · simpa [h] using hr
    · simpa [h] using (Fits.zero : Fits (0 : ℚ) (g + 1))

end GuardedHistogram

end ThresholdCounting.Gcost
