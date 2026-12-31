module
public import MixedLabelRead
public import MixedPivotBasis

@[expose] public section
namespace ThresholdCounting.Mixed.LabelTape
open Counted Sketch ProductPanel MixedInput CertifiedDouble Finset

private lemma price {X n L : ℕ} (big : 2 ≤ X) (hn : n ≤ X) (hl : L ≤ X) :
    readCharge n L ≤ X^303 := by
  have scan : n*((n+1)*(2*n+4)+1) ≤ X^16 := by
    have : Fact (2 ≤ X) := ⟨big⟩
    have : Fact (1 ≤ 1) := ⟨le_rfl⟩
    have : Pw X 1 n 1 0 := ⟨by simpa using hn⟩
    exact Pw.bound1 X _ big (by decide)
  have setup := (root_poly big hn hl le_rfl le_rfl).1
  have read := (Nat.add_le_add (cansB_le big hl) (show 1 ≤ X^1 by rw [pow_one]; omega)).trans
    (pow_add_pow_le big (by decide) le_rfl)
  have work := (Nat.add_le_add setup read).trans (pow_add_pow_le big (by decide) (by decide))
  have total := (Nat.add_le_add scan work).trans (pow_add_pow_le big (by decide) (by decide))
  rw [show 16 + (256 + (30 + 1)) = 303 by decide] at total
  exact total

variable {n d R : ℕ} {J : Type} [Fintype J]
  (P : MixedInput (Fin n) Unit (fun _ => J) d) (D U : Unit → ℕ)
  (O : MeanOracle (2*R)) (q : ℕ) (jo : Order J) {τ : ℚ} (ht : 0 < τ)

/-- Neither the low-rank submatrix nor its parameters are inputs. -/
noncomputable def output : Counted (List Record) :=
  publish (CertifiedDouble.run P D U O q jo ht)

/-- Positive coverage is deduced from nonnegativity and the tolerance
inequality, not from the squared density alone. -/
theorem coverage {X Y : Finset (Fin n → Bool)} {δ : ℝ} {r : ℕ}
    (promise : MPromise P τ X Y δ r) (pos : 0 < τ) : 0 < δ ∧ 0 < r := by
  refine ⟨lt_of_le_of_ne promise.density ?_, promise.rank_pos pos⟩
  intro eq
  have h := promise.tolerance
  have hp : (0:ℝ) < τ := by exact_mod_cast pos
  rw [← eq] at h
  simp at h
  exact (not_le_of_gt hp) (by exact_mod_cast h)

private lemma correct_bit (rows : List (Row n)) (x : Fin n → Bool)
    (ok : fR P (place rows fun v => dotZ v x) = fR P x) :
    P.answer (place rows fun v => dotZ v x) () = P.answer x () := by
  unfold fR at ok
  cases a : P.answer (place rows fun v => dotZ v x) () <;> cases b : P.answer x () <;>
    first | rfl | norm_num [a,b] at ok

/-- Publication is charged once. Each later call is charged separately
and reads only the tape and the measured answer bits in addition to the
original comparison and its supplied certificates. -/
theorem optimal (hd : P.ClearsAt D) (hu : P.RangeAt ordUnit D U)
    (hr : P.ReadAt ordUnit D U q R) (X Y : Finset (Fin n → Bool)) (δ : ℝ) (r : ℕ)
    (promise : MPromise P τ X Y δ r) :
    let z := output P D U O q jo ht
    let H := base P D U q τ
    z.cost ≤ H^(2*mSketchExpo O d q + 16) ∧ z.val.length ≤ n ∧
    (∀ recd ∈ z.val, recd.1 < n ∧ recd.2.length = n) ∧
    (∀ x : Fin n → Bool, (decode P D U q jo z.val (replies z.val x)).val = P.answer x ()) ∧
    (∀ a, (decode P D U q jo z.val a).cost ≤ H^303) ∧
    (∀ (M : Type) [Fintype M] (Q : M → Fin n → Bool),
      (∀ x y, (∀ m, dotZ (Q m) x = dotZ (Q m) y) → fR P x = fR P y) →
      z.val.length ≤ Fintype.card M ∧ 2^z.val.length ≤
        (univ.image fun x : Fin n → Bool => fun m => dotZ (Q m) x).card) := by
  intro z H
  obtain ⟨red,_,_,pin,lower,_⟩ := recovery P D U O q jo ht hd hu hr X Y δ r promise
  obtain ⟨big,hn,hl,_⟩ := base_le P D U q τ
  have cost := run_cost P D U O q jo ht hd hu hr (promise.tau_le_one ht)
  have pos : 1 ≤ 2*mSketchExpo O d q := Nat.mul_pos (by decide)
    (Nat.mul_pos (by omega) Nat.one_le_two_pow)
  have printed : z.val = (CertifiedDouble.run P D U O q jo ht).val.map encode := publish_val _
  have len : z.val.length = (CertifiedDouble.run P D U O q jo ht).val.length := by
    rw [printed,List.length_map]
  have short := len.trans_le red.length_le
  refine ⟨publish_cost _ big hn red pos cost,short,?_,?_,?_,?_⟩
  · intro recd mem
    rw [printed] at mem
    obtain ⟨row,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨row.1.isLt,List.length_ofFn⟩
  · intro x
    rw [printed,decode_val P D U q jo hd]
    exact correct_bit P _ x (pin x)
  · intro a
    exact (decode_cost P D U q jo hu _ a short).trans (price big hn hl)
  · rw [len]
    exact lower

end ThresholdCounting.Mixed.LabelTape
