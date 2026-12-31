module

public import MixedPivotRead
public import MixedCertifiedSketch

@[expose] public section
namespace ThresholdCounting.Mixed.Pivot
open Sketch Sketch.Coordinates ProductPanel MixedInput Finset
variable {n d R : ℕ} {J : Type} [Fintype J]
    (P : MixedInput (Fin n) Unit (fun _ => J) d) (D U : Unit → ℕ)
    (O : MeanOracle (2*R)) (q : ℕ) {τ : ℚ} (ht : 0 < τ)

/-- The witness is the literal substitution into the original input, not a
lookup table with a row for each of the possible answer strings. -/
def ValidDecoder (R : ℕ) (B : List (Row n)) : Prop :=
  ∃ red : Reduced B,
    let Q := project P B red
    Q.ClearsAt D ∧ Q.RangeAt ordUnit D U ∧ Q.ReadAt ordUnit D U q R ∧
    (∀ j, (Q.tab () j).scope.card ≤ (P.tab () j).scope.card) ∧
    (Q.par ()).length = (P.par ()).length ∧
    ∀ x, Q.answer (Sketch.Coordinates.answers B x) = P.answer x

private theorem decoder_of_kernel (B : List (Row n)) (red : Reduced B)
    (hk : ∀ z, Ker B z ↔ ∀ x, fR P (sh x z) = fR P x)
    (hd : P.ClearsAt D) (hu : P.RangeAt ordUnit D U) (hr : P.ReadAt ordUnit D U q R) :
    ValidDecoder P D U q R B := by
  refine ⟨red,clears P B red D hd,range P B red ordUnit D U hd hu,
    read P B red ordUnit D U hr,fun j => scope_bound B red (P.tab () j).scope,
    by simp only [project,List.length_map],?_⟩
  intro x
  rw [answer]
  funext i
  cases i
  have h := decoder_answers B (fR P) red (fun z => (hk z).mp) x
  unfold decoder fR at h
  cases h₁ : P.answer (insertBits B (Sketch.Coordinates.answers B x)) () <;>
    cases h₂ : P.answer x () <;> first | rfl | norm_num [h₁,h₂] at h

/-- The original clearing multiplier and width still suffice on the
returned coordinates, including for a strict comparison. -/
theorem certified (jo : Order J) (hd : P.ClearsAt D) (hu : P.RangeAt ordUnit D U)
    (hr : P.ReadAt ordUnit D U q R) (X Y : Finset (Fin n → Bool)) (δ : ℝ) (r : ℕ)
    (promise : MPromise P τ X Y δ r) :
    ValidDecoder P D U q R (CertifiedDouble.run P D U O q jo ht).val := by
  obtain ⟨red,kernel,_⟩ := CertifiedDouble.recovery P D U O q jo ht hd hu hr X Y δ r promise
  exact decoder_of_kernel P D U q _ red kernel hd hu hr

/-- No certificates supplied: take the original canonical scores, not
new denominators or widths computed on the shortened input. -/
theorem canonical (hr : P.ReadBound ordUnit q R) (X Y : Finset (Fin n → Bool))
    (δ : ℝ) (r : ℕ) (promise : MPromise P τ X Y δ r) :
    ValidDecoder P P.den (P.bound ordUnit) q R (mSketch P O q τ ht) := by
  obtain ⟨red,kernel,_⟩ := mParity_sketch P O q hr τ ht X Y δ r promise
  have hd : P.ClearsAt P.den := by
    refine ⟨P.den_pos,?_,P.thr_dvd,fun i _ ht' => P.par_dvd i ht'⟩
    intro i j row
    have h : ((P.tab i j).entry row).den ∣ (P.tab i j).den :=
      dvd_prod_of_mem (fun s => ((P.tab i j).entry s).den) (mem_univ row)
    exact h.trans (P.tab_dvd i j)
  have hu : P.RangeAt ordUnit P.den (P.bound ordUnit) := by
    intro x i
    have eq : P.totalAt ordUnit P.den x i = P.S ordUnit x i := by
      apply Int.cast_injective (α := ℚ)
      exact (P.totalAt_cast ordUnit P.den hd x i).trans (P.S_cast ordUnit x i).symm
    rw [eq]
    exact P.S_natAbs ordUnit x i
  exact decoder_of_kernel P P.den (P.bound ordUnit) q _ red kernel hd hu hr

end ThresholdCounting.Mixed.Pivot
