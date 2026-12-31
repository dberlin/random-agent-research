module

public import CoverApproximation
public import CoverOrdering

@[expose] public section
noncomputable section
namespace Multi.CoverScan
open Exec Finset Classical OrderReversal
attribute [local instance high] columnEq

lemma optimum {n : ℕ} (hn : 2 ≤ n) {E : Finset (Finset (Fin n))} (he : Graph E) (s : ℕ) :
    realizes (columns E) s ↔ base E + coverPrice E he ≤ s := by
  rw [(vertex_cover hn he).2.2.2.2.2.2 s]
  constructor
  · rintro ⟨C,hc,le⟩
    exact (Nat.add_le_add_left ((coverPrice_spec he C.card).mp ⟨C,hc,le_rfl⟩) _).trans le
  · intro h
    obtain ⟨C,hc,le⟩ := (coverPrice_spec he _).mpr (le_refl (coverPrice E he))
    exact ⟨C,hc,(Nat.add_le_add_left le _).trans h⟩

/-- The two optimization inequalities (constants 1030 and 1).
    The writer accepts *every* column and common row ordering, and the
    inequalities count gate occurrences, including duplicates. -/
theorem extraction_loss : ∃ w : Writer, TM.Prints (TM.emitted w) ∧ Charged w ∧
    ∀ {n : ℕ} (E : Finset (Finset (Fin n))) (he : Graph E), 2 ≤ n →
      (∀ v, #{e ∈ E | v ∈ e} = 3) →
      let J := base E + coverPrice E he
      (∀ s, realizes (columns E) s ↔ J ≤ s) ∧ J ≤ 1030 * coverPrice E he ∧
      ∀ l : List (Table (CodeBit n)), Program l →
        (∀ f ∈ targets (code n) (aux n) E, Has l.toFinset f) →
        let z := matrix (code n) (aux n) E l
        ∃ C : Finset (Fin n), Cover E C ∧ coverPrice E he ≤ C.card ∧
          J ≤ l.length ∧ C.card - coverPrice E he ≤ l.length - J ∧
          ∀ A B G R, TM.emitted w (z.reorder A B G R).tape =
            List.ofFn (fun i : Fin n => decide (i ∈ C)) := by
  obtain ⟨w,print⟩ := MatrixInput.writer
  refine ⟨w,TM.writer_simulation w,charged w,?_⟩
  intro n E he hn cubic J
  refine ⟨optimum hn he,cubic_bound hn he cubic,?_⟩
  intro l legal read z
  let C := recovered (code n) (aux n) E l
  have hc : Cover E C := covers (code_separates n) he (aux_spec hn).1 legal read
  have ht : coverPrice E he ≤ C.card := (coverPrice_spec he _).mp ⟨C,hc,le_rfl⟩
  have size : base E + C.card ≤ l.length := price (l:=l) (code_separates n) he (aux_spec hn).1 read
  refine ⟨C,hc,ht,by unfold J; omega,by unfold J; omega,?_⟩
  intro A B G R
  exact print_selected print (z.reorder A B G R) C fun i =>
    (z.reorder_selected A B G R i).trans (selected_iff (code n) (aux n) E l i)

end Multi.CoverScan
