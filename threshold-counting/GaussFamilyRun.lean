module
public import GaussFamilyPrint

@[expose] public section
namespace ThresholdCounting.Normal.Family
open Counted Finset ProductPanel MeasureTheory
noncomputable section

variable {I F : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] [∀ i k, DecidableEq (J i k)]
  (io : Order I) (fo : Order F) (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k))
  (f : ∀ i k, J i k → Monomial I) (a : ∀ i, K i → ℚ) {ε : ℚ} (he : 0 < ε)

/-- The family solver works on the computed tables. Besides the one-time
    scan and write cost, charge an entire grid and bank traversal for each
    solver operation, covering all nested dictionary reads. The extra
    `n` visits build the common ordered alphabet of grid indices. -/
def tariff (h n mesh tables half solver output : ℕ) :=
  mesh + tables + half + n + (3*h + n + tables + 1)*(solver + 1) + output

/-- The measured grid, computed local tables, computed half precision and
    actual words returned by the finite solver drive subsequent steps. -/
def run : Counted (List (I → ℚ)) :=
  let p := shared io fo ko js f he
  let t := bank io fo ko js f p.val
  let u := cdiv ε 2
  let r := FamilyStored.run p.val.weights (fun _ => Roster.indices p.val.size_pos) io ko js fo
    t.val a (ε:=u.val) (by change 0 < ε/2; positivity)
  let z := publish io p.val r.val
  ⟨z.val,tariff fo.items.length (cells (radius (precision f ε))) p.cost t.cost u.cost r.cost z.cost⟩

/-- The ideal tables are substituted only after paying the compilation
    cost. This identifies the exact finite solver and the output charge. -/
lemma split_run :
    let g := commonGrid f he
    let r := FamilyStored.run g.weights (fun _ => Roster.indices g.size_pos) io ko js fo
      (tablesOn f g) a (ε:=ε/2) (by positivity)
    let z := publish io g r.val
    run io fo ko js f a he = ⟨z.val,tariff fo.items.length (cells (radius (precision f ε)))
      (shared io fo ko js f he).cost (bank io fo ko js f g).cost (opCost ε 2) r.cost z.cost⟩ := by
  simp only [run,bank_val,cdiv_val,cdiv_cost]
  rw [shared_val]
  rfl

lemma run_val : (run io fo ko js f a he).val = List.ofFn (points f a io ko js he) := by
  simp only [split_run,FamilyStored.run_val]
  exact publish_val io (commonGrid f he) (indices f a io ko js he (commonGrid f he))

/-- The Gaussian law is compared directly with the empirical distribution
    on the rational points in the output, in their actual stored order. -/
theorem run_spec [Nonempty F] (hr : ε ≤ 1) :
    let xs := (run io fo ko js f a he).val
    0 < xs.length ∧ xs.length = size K ε ∧
    (xs.length : ℚ) ≤ 65 * ((Families.patterns K : ℚ) + Nat.log 2 (Fintype.card F)) / ε^2 ∧
    ∀ i (event : (K i → Bool) → Bool),
      |(∫ x, Independent.query (f i) (a i) event x ∂Measure.pi (fun _ => standard)) -
        (eventFrequency xs.get (event ∘ comparisons (A:=fun _ : I => ℚ) eval (f i) (a i)) : ℝ)| ≤
          (ε : ℝ) := by
  rw [run_val]
  obtain ⟨pos,bound,acc⟩ := simultaneous f a io ko js he hr
  intro xs
  have len : xs.length = size K ε := List.length_ofFn
  refine ⟨pos.trans_eq len.symm,len,by rw [len]; exact bound,?_⟩
  intro i event
  have freq (p : (I → ℚ) → Bool) : eventFrequency xs.get p = eventFrequency (points f a io ko js he) p := by
    have h := FamilyStored.frequency_reverse (A:=fun _ : I => ℚ) (n:=xs.length)
      xs.get p
    rw [List.ofFn_get] at h
    exact h.symm.trans (FamilyStored.frequency_reverse (points f a io ko js he) p)
  rw [freq]
  exact acc i event

end
end ThresholdCounting.Normal.Family
