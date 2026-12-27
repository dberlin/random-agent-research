module

public import TransportPin
public import TransportLaw

@[expose] public section
noncomputable section
namespace TransportPin
open Finset JumpCharge SpectralThinning SignedPairing TransportLaw
open scoped BigOperators

variable {I : Type*} [DecidableEq I]

/-- First make sites live at rate `h`, then remove each live site at rate `p`.
The complement operation here is relative to the first live set. -/
theorem split_thin (H : Finset I) (h p : ℝ) (f : Finset I → ℝ) :
    splitAvg H h (fun G => splitAvg G p (fun B => f (G \ B))) =
      splitAvg H ((1-p)*h) f := by
  induction H using Finset.induction_on generalizing f with
  | empty => simp [splitAvg]
  | insert i H hi ih =>
    have he : splitAvg H h (fun G => splitAvg (insert i G) p (fun B => f (insert i G \ B))) =
        splitAvg H h (fun G => (1-p)*splitAvg G p (fun B => f (insert i (G \ B))) +
          p*splitAvg G p (fun B => f (G \ B))) := by
      apply sum_congr rfl
      intro G hG
      have hgi := notMem_mono (mem_powerset.mp hG) hi
      have he1 : splitAvg G p (fun B => f (insert i G \ B)) =
          splitAvg G p (fun B => f (insert i (G \ B))) := by
        apply sum_congr rfl
        intro B hB
        have hbi := notMem_mono (mem_powerset.mp hB) hgi
        simp only [show insert i G \ B = insert i (G \ B) by ext; simp; grind]
      have he2 (B : Finset I) : insert i G \ insert i B = G \ B := by ext; simp; grind
      simp only [split_insert hgi, he1, he2]
    rw [split_insert hi, split_insert hi, he, split_add, split_mul, split_mul, ih,
      ih (fun G => f (insert i G))]
    ring

variable [Fintype I]

private theorem fresh_signs (B : Finset I) (f : Cube I → ℝ) :
    (𝔼 z, 𝔼 w, f (overwrite z B w)) = 𝔼 z, f z := by
  let swap : Cube I × Cube I → Cube I × Cube I := fun p =>
    (overwrite p.1 B p.2, overwrite p.2 B p.1)
  have hs : Function.Involutive swap := by
    intro p
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ B <;> simp [swap, overwrite, hi]
  have he := Equiv.sum_comp hs.toPerm (fun p => f p.1)
  change (∑ p : Cube I × Cube I, f (overwrite p.1 B p.2)) = (∑ p : Cube I × Cube I, f p.1) at he
  simp only [Fintype.sum_prod_type] at he
  calc
    _ = 𝔼 z, 𝔼 _w : Cube I, f z := by
      simp only [expect_eq_sum_div_card, ← sum_div, he]
    _ = _ := by simp only [expect_const univ_nonempty]

omit [Fintype I] in
theorem pin_encode {G B : Finset I} (hB : B ⊆ G) (z w : Cube I) :
    pin (encode G z) B w = encode (G \ B) (overwrite z B w) := by
  funext i
  by_cases hi : i ∈ B
  · simp [pin, encode, overwrite, hi, hB hi]
  · simp [pin, encode, overwrite, hi]

theorem mean_split (a : ℝ) (f : Test I) :
    mean a f = splitAvg univ a (fun H => 𝔼 z, f (encode H z)) := by
  rw [congrFun (mean_eq f) a]
  simp only [ternaryMean, splitAvg, powerset_univ, card_univ]

/-- The two-stage experiment with independent fresh pins gives the original
ternary law at the reduced live rate for every statistic, not just scores. -/
theorem thinning (h p : ℝ) (f : Test I) :
    mean h (fun x => splitAvg (sites x) p (fun B => 𝔼 w, f (pin x B w))) =
      mean ((1-p)*h) f := by
  rw [mean_split, mean_split, ← split_thin]
  apply sum_congr rfl
  intro G _
  congr 1
  simp only [sites_encode, splitAvg, expect_sum_comm, ← mul_expect]
  apply sum_congr rfl
  intro B hB
  simp only [pin_encode (mem_powerset.mp hB), fresh_signs B (fun z => f (encode (G \ B) z))]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Full thinning identity on the conditional spectrum with the *fair* pin
law. This is independent of any fractional Fourier estimate. -/
theorem spectrum_thinning {P : Cube I → E} {d : ℕ} (hp : Poly univ d P) (h p : ℝ)
    (k : ℕ → ℝ) (φ : ℝ → ℝ) :
    mean h (fun x => splitAvg (sites x) p (fun B => 𝔼 w, φ (live univ (spectrum P x) k B w))) =
      mean ((1-p)*h) (fun x => φ (test P k x)) := by
  simpa only [test_pin hp] using thinning h p (fun x => φ (test P k x))

end TransportPin

#print axioms TransportPin.spectrum_thinning
