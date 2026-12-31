module

public import GapPrinted

@[expose] public section
noncomputable section
namespace Multi.CoverScan.Gap
open Exec Finset Classical OrderReversal
attribute [local instance high] columnEq

/-- The machine receives only the vertex count, incidence block and gate
    word. It implements the semantic scan in every edge order, whether
    or not these gate columns would pass the verifier. -/
def ScansGraph (F : List Bool → List Bool) : Prop :=
  ∀ {n : ℕ} (E : Finset (Finset (Fin n))), 2 ≤ n → ∀ s (l : List (Bits (CodeBit n)))
    (M : Fin E.card ≃ ↥E), F (graphCertificate E s l M) = List.ofFn fun v : Fin n =>
      decide (v ∈ recovered (code n) (aux n) E (l.map readBits))

theorem graph_scanner : ∃ F, TM.Prints F ∧ ScansGraph F := by
  obtain ⟨f,hf,prepare⟩ := graph_to_packed
  obtain ⟨w,hw⟩ := MatrixInput.writer
  have input : TM.C List.length (fun x : List Bool => [x]) id :=
    TM.C.pick 0 (fun _ => rfl) (TM.Bound.input _)
  refine ⟨fun x => TM.emitted w (f x),TM.prints (Hard.compose (TM.writer_simulation w)
    (Hard.compose hf input)),?_⟩
  intro n E hn s l M
  let z := matrix (code n) (aux n) E (l.map readBits)
  let b := M.trans (enumerate E).symm
  let r := verifierRows (witness E s l)
  have tape := (prepare E hn s l M).trans (certificate_tape E s l (auxOrder n) b).symm
  refine (congrArg (TM.emitted w) tape).trans ?_
  exact print_selected hw (z.reorder (auxOrder n) b (Equiv.refl _) r) _ fun i =>
    (z.reorder_selected (auxOrder n) b (Equiv.refl _) r i).trans
      (selected_iff (code n) (aux n) E (l.map readBits) i)

/-- Use the number of whole gates actually accepted, not the allowed
    budget. The same recovered set works for every incidence order. -/
theorem accepted_cover {V F : List Bool → List Bool} (reader : ReadsWitness V) (scan : ScansGraph F)
    {n : ℕ} {E : Finset (Finset (Fin n))} (hn : 2 ≤ n) (he : Graph E) {s : ℕ} {c : List Bool}
    (ok : V (TM.pair (encode (coord n) (columns E) s) c) = [true]) :
    let g := c.length / rows (CodeBit n)
    c.length = g * rows (CodeBit n) ∧ g ≤ s ∧
      ∃ C : Finset (Fin n), Cover E C ∧ base E + C.card ≤ g ∧
        ∀ M, F (graphWord E c M) = List.ofFn fun v : Fin n => decide (v ∈ C) := by
  intro g
  have checked : ∃ l, c = (witness E s l).pack ∧ verify (columns E) s l = true :=
    (reader.2 (witness E s []) (vertex_cover hn he).1 c).mp ok
  obtain ⟨l,eq,test⟩ := checked
  have len : c.length = l.length * rows (CodeBit n) := by
    rw [eq,Check.Data.pack_length]
    exact congrArg (l.length * ·) (row_count (witness E s l)).symm
  have count : g = l.length := by
    unfold g
    rw [len,Nat.mul_div_cancel _ (show 0 < rows (CodeBit n) from Fintype.card_pos)]
  obtain ⟨cap,legal,read⟩ := witness_program test
  have charge := price (l:=l.map readBits) (code_separates n) he (aux_spec hn).1 read
  rw [List.length_map] at charge
  rw [count]
  refine ⟨len,cap,_,covers (code_separates n) he (aux_spec hn).1 legal read,charge,?_⟩
  intro M
  rw [eq]
  exact scan E hn s l M

/-- Theorem 4 on the actual printed instance. All simple graphs are
    allowed, including the empty edge set. Only the conversion from
    additive to relative error in the cubic corollary needs regularity. -/
theorem simple_extraction : ∃ W V F, TM.Prints W ∧ Reduces W ∧ TM.Prints V ∧ ReadsWitness V ∧
    TM.Prints F ∧ Correct W V ∧
    ∀ {n : ℕ} (E : Finset (Finset (Fin n))) (he : Graph E), 2 ≤ n →
      ∀ k (L : Fin E.card ≃ ↥E) (c : List Bool), V (TM.pair (W (request E k L)) c) = [true] →
      let g := c.length / rows (CodeBit n)
      let J := base E + coverPrice E he
      c.length = g * rows (CodeBit n) ∧ J ≤ g ∧ g ≤ base E+k ∧
      ∃ C : Finset (Fin n), Cover E C ∧ C.card ≤ k ∧ base E + C.card ≤ g ∧
        C.card - coverPrice E he ≤ g - J ∧
        (∀ M, F (graphWord E c M) = List.ofFn fun v : Fin n => decide (v ∈ C)) ∧
        ∀ ε : ℝ, (g : ℝ) ≤ (1+ε)*J → (C.card : ℝ) ≤ coverPrice E he + ε*J := by
  obtain ⟨W,tw,write⟩ := instance_printer
  obtain ⟨V,tv,read⟩ := certificate_reader
  obtain ⟨F,tf,scan⟩ := graph_scanner
  refine ⟨W,V,F,tw,write,tv,read,tf,correct write read,?_⟩
  intro n E he hn k L c ok g J
  have canonical := (same_word write read hn he k L c).mp ok
  obtain ⟨len,cap,C,cover,pay,out⟩ := accepted_cover read scan hn he canonical
  have minimum := (coverPrice_spec he C.card).mp ⟨C,cover,le_rfl⟩
  have low : J ≤ g := (Nat.add_le_add_left minimum (base E)).trans pay
  refine ⟨len,low,cap,C,cover,Nat.le_of_add_le_add_left (pay.trans cap),pay,?_,out,?_⟩
  · change base E + C.card ≤ g at pay
    unfold J
    omega
  intro ε close
  have cost : (base E : ℝ) + C.card ≤ g := by exact_mod_cast pay
  have eq : (J : ℝ) = base E + (coverPrice E he : ℝ) := Nat.cast_add ..
  linarith only [close,cost,eq]

end Multi.CoverScan.Gap
