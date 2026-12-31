module

public import CoverAcceptance
public import CoverGraph

@[expose] public section
noncomputable section
namespace Multi.CoverScan
open Exec Finset Classical OrderReversal

/-- The size restriction in the one-tape NP theorem never discards an
    accepted witness, even when presented with no a priori size bound. -/
lemma accepted_size {V : List Bool → List Bool} (read : ReadsWitness V)
    (v : Check.Data) (ne : v.out ≠ []) (c : List Bool)
    (ok : V (TM.pair (encode v.idx v.out v.s) c) = [true]) :
    c.length ≤ (encode v.idx v.out v.s).length ^ 2 := by
  obtain ⟨l,rfl,test⟩ := (read.2 v ne c).mp ok
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at test
  have len : l.length ≤ v.s := test.1.1
  have hh := Nat.le_mul_of_pos_left (rows v.D) (List.length_pos_iff.mpr ne)
  rw [Check.Data.pack_length,encode_length,sq]
  change l.length * v.height ≤ inputSize v.out v.s * inputSize v.out v.s
  rw [← row_count v]
  unfold inputSize
  exact Nat.mul_le_mul (by omega) (by omega)

/-- Completeness and soundness for the same deterministic reader that
    supplies the extraction guarantee, not just an arbitrary NP verifier. -/
lemma reader_correct {V : List Bool → List Bool} (read : ReadsWitness V)
    (v : Check.Data) (ne : v.out ≠ []) :
    realizes v.out v.s ↔ ∃ c : List Bool, c.length ≤ (encode v.idx v.out v.s).length ^ 2 ∧
      V (TM.pair (encode v.idx v.out v.s) c) = [true] := by
  rw [verify_iff]
  constructor
  · rintro ⟨l,_,test⟩
    have ok := (read.2 v ne ({v with l := l} : Check.Data).pack).mpr ⟨l,rfl,test⟩
    exact ⟨_,accepted_size read v ne _ ok,ok⟩
  rintro ⟨c,_,ok⟩
  obtain ⟨l,_,test⟩ := (read.2 v ne c).mp ok
  refine ⟨l,?_,test⟩
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at test
  exact test.1.1

/-- On *all* instance words this is precisely the published language.
    Every accepting certificate already satisfies the quadratic cutoff. -/
theorem word_correct {V : List Bool → List Bool} (read : ReadsWitness V) (t : List Bool) :
    (YesTape t ↔ ∃ c : List Bool, V (TM.pair t c) = [true]) ∧
      ∀ c : List Bool, V (TM.pair t c) = [true] → c.length ≤ t.length ^ 2 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨D,inst,b,idx,out,s,ne,rfl,h⟩
    let v : Check.Data := ⟨D,inst,b,idx,out,s,[]⟩
    obtain ⟨c,_,ok⟩ := (reader_correct read v ne).mp h
    exact ⟨c,ok⟩
  · rintro ⟨c,ok⟩
    obtain ⟨D,inst,b,idx,out,s,ne,eq⟩ := read.1 t c ok
    subst t
    let v : Check.Data := ⟨D,inst,b,idx,out,s,[]⟩
    exact ⟨D,inst,b,idx,out,s,ne,rfl,(reader_correct read v ne).mpr
      ⟨c,accepted_size read v ne c ok,ok⟩⟩
  intro c ok
  obtain ⟨D,inst,b,idx,out,s,ne,eq⟩ := read.1 t c ok
  subst t
  exact accepted_size read ⟨D,inst,b,idx,out,s,[]⟩ ne c ok

/-- No cube dimensions, budget, gate count or target tables accompany the
    gates. The incidence block is edge-major with vertex varying first. -/
def graphWord {n : ℕ} (E : Finset (Finset (Fin n))) (c : List Bool) (L : Fin E.card ≃ ↥E) :=
  TM.pair (TM.unary n) (TM.pair (block fun t v => v ∈ (L t).val) c)

/-- A single reader and a single extractor. The *same* arbitrary bit string
    `c` is used in both machines. The loss is in terms of the actual number
    of whole gates checked, not a possibly slack verifier budget. -/
theorem packed_extraction : ∃ V F, TM.Prints V ∧ ReadsWitness V ∧ TM.Prints F ∧
    ∀ {n : ℕ} (E : Finset (Finset (Fin n))) (he : Graph E), 2 ≤ n →
      (∀ v, #{e ∈ E | v ∈ e} = 3) → ∀ s (c : List Bool),
      V (TM.pair (encode (coord n) (columns E) s) c) = [true] →
      let g := c.length / rows (CodeBit n)
      let J := base E + coverPrice E he
      c.length = g * rows (CodeBit n) ∧ g ≤ s ∧
      ∃ C : Finset (Fin n), Cover E C ∧ base E + C.card ≤ g ∧
        J ≤ 1030 * coverPrice E he ∧ C.card - coverPrice E he ≤ g - J ∧
        (∀ L, F (graphWord E c L) = List.ofFn fun v : Fin n => decide (v ∈ C)) ∧
        ∀ ε : ℝ, 0 ≤ ε → (g : ℝ) ≤ (1+ε)*J →
          (C.card : ℝ) ≤ coverPrice E he + ε*J ∧
          (C.card : ℝ) ≤ (1+1030*ε)*coverPrice E he := by
  obtain ⟨V,clock,read⟩ := certificate_reader
  obtain ⟨F,time,extract⟩ := graph_extraction
  refine ⟨V,F,clock,read,time,?_⟩
  intro n E he hn cubic s c accept g J
  have checked : ∃ l, c = (witness E s l).pack ∧ verify (columns E) s l = true :=
    (read.2 (witness E s []) (vertex_cover hn he).1 c).mp accept
  obtain ⟨l,eq,ok⟩ := checked
  obtain ⟨C,cover,price,le,factor,loss,out,approx⟩ := extract E he hn cubic s l ok
  have size : c.length = l.length * rows (CodeBit n) := by
    rw [eq,Check.Data.pack_length]
    exact congrArg (l.length * ·) (row_count (witness E s l)).symm
  have pos : 0 < rows (CodeBit n) := Fintype.card_pos
  have count : g = l.length := by unfold g; rw [size,Nat.mul_div_cancel _ pos]
  rw [count]
  refine ⟨size,le,C,cover,price,factor,loss,?_,approx⟩
  intro L
  rw [eq]
  exact out L

end Multi.CoverScan
