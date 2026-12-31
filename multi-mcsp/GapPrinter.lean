module

public import GapBlocks
public import CoverPacked

@[expose] public section
noncomputable section
namespace Multi.CoverScan.Gap
open Exec Classical Source

/-- A source word is a unary vertex count, then the edge-major incidence
    matrix, then a unary cover budget. No labels or target columns are read. -/
def request {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ) (L : Fin E.card ≃ ↥E) :=
  graphWord E (TM.unary k) L

lemma request_length {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ) (L : Fin E.card ≃ ↥E) :
    (request E k L).length = 2*n + 2*(E.card*n) + k + 2 := by
  simp only [request,graphWord,TM.pair,List.length_append,TM.unary_length,List.length_cons,block_length]
  omega

/-- Since `k` is paid for in unary, the threshold may be printed exactly
    even when `k>n`. This also allows calls at any inflated threshold. -/
def Reduces (W : List Bool → List Bool) : Prop := ∀ {n : ℕ} (E : Finset (Finset (Fin n))),
  2 ≤ n → ∀ k (L : Fin E.card ≃ ↥E),
    W (request E k L) = encode (coord n) (outputs E L) (base E+k)

private lemma size : Number (fun z => base z.E) := of_number (auxiliaries.add Source.edges)

private lemma budget : Number (fun z => base z.E + z.payload.length) := by
  obtain ⟨b,hb,e⟩ := size
  exact ⟨_,hb.op split_data.2.2.length .add,fun z =>
    congrArg₂ Nat.add (e z) (congrArg List.length (split_exact z).2.2)⟩

lemma serialized : Produces (fun z =>
    encode (coord z.n) (outputs z.E (SourceData.edges z)) (base z.E+z.payload.length)) := by
  have left := materialize (c:=fun z => (aux z.n).card) (fun z => z.layout.auxAt) auxiliaries aux_array
  have right := materialize (c:=fun z => z.E.card) (fun z => z.layout.edgeAt) Source.edges edge_array
  have dim : Number (fun z => z.data.b) := of_number (Exec.width vertices)
  obtain ⟨W,time,emit⟩ := dim.put (size.put (budget.put (left.append right)))
  exact ⟨W,time,fun z => (emit z).trans (SourceData.encode_tables z _)⟩

/-- One deterministic one-tape printer. The full machine specification
    includes the blank suffix on every run. Correctness is required on the
    stated source format, for every edge order, including no edges. -/
theorem instance_printer : ∃ W, TM.Prints W ∧ Reduces W := by
  obtain ⟨W,time,emit⟩ := serialized
  refine ⟨W,TM.prints time,?_⟩
  intro n E hn k L
  let z : Source := ⟨n,hn,E,L.trans (enumerate E).symm,TM.unary k⟩
  have order : SourceData.edges z = L := by
    apply Equiv.ext
    exact fun i => (enumerate E).apply_symm_apply (L i)
  have raw : z.raw = request E k L := Source.raw_order E L hn (TM.unary k)
  have run : W z.raw = encode (coord n) (outputs E (SourceData.edges z)) (base E+(TM.unary k).length) := emit z
  rw [raw,order,TM.unary_length] at run
  exact run

end Multi.CoverScan.Gap
