module

public import LiteralTrees
public import QuerySwitch

@[expose] public section
noncomputable section
namespace Multi.Literal
open Multi.ParityEdges Multi.QueryTail Finset Classical

variable {b M p : ℕ}

/-- The output functions need not come packaged in an ordered forest.
    Select and pad one tree per position, retaining the order of the bits. -/
lemma ordered_words (Y : Cube b → Fin M → Bool)
    (rows : ∀ i, Computes b p (fun x => Y x i)) :
    ∃ ts : List (QueryTree b p), ts.length = M ∧ ∀ x, strings ts x = List.ofFn (Y x) := by
  choose t ht using fun i => (rows i).tree
  refine ⟨List.ofFn t,List.length_ofFn,fun x => ?_⟩
  rw [strings,output_compileTree,List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => ht i x)

/-- Theorem 12, finite inequality for any collection of binary words,
    with at most p arbitrary literal ORs, including early stopping. -/
theorem word_bias (hb : 0 < b) (hp : 1 ≤ p) (pb : p ≤ b) (hm : 1 ≤ M)
    (Y : Cube b → Fin M → Bool) (rows : ∀ i, Computes b p (fun x => Y x i))
    (S : Finset (Fin M → Bool)) (hs : S.Nonempty) :
    let A := univ.filter fun x => Y x ∈ S
    |prob false A - prob true A| ≤
      (16*p*Real.logb 2 (2*S.card*b/p)+9*p+8*Real.logb 2 M)/b := by
  intro A
  obtain ⟨ts,ht,words⟩ := ordered_words Y rows
  have ne : ts ≠ [] := List.ne_nil_of_length_pos (by omega)
  let K := S.image (fun y => List.ofFn y)
  have card : K.card = S.card := card_image_of_injective _ List.ofFn_injective
  have event : accepted (ts.map compileTree) K = A := by
    ext x
    have e : output (ts.map compileTree) x = List.ofFn (Y x) := words x
    simp only [accepted,A,e,mem_filter,mem_univ,true_and]
    constructor
    · intro hx
      obtain ⟨y,hy,eq⟩ := mem_image.mp hx
      exact List.ofFn_injective eq ▸ hy
    · exact fun hy => mem_image_of_mem _ hy
  have bias := adaptive_query_bias hb p hp pb ts ne K (hs.image _)
  dsimp only at bias
  rwa [event,card,ht] at bias

end Multi.Literal

namespace Multi.OracleReplay
open Multi.ParityEdges Multi.TwistedLadder Multi.QueryTail Classical Finset
open Multi.AdjacentReversal (colour edgeOr label ValidCells Grid)
open Multi.AdjacentReversal.Histogram (probeExp)

variable {P : Params} (e : Vertex P ≃ Named P.n)

theorem concrete_injective (colors : ∀ w, colour (e w) = color P w)
    {cell : Named P.n → Grid (probeExp P.n)} (valid : ValidCells cell) :
    Function.Injective (concrete e) := by
  intro x y equal
  funext i
  obtain ⟨R,read⟩ := switch_pair e colors valid i
  apply Bool.eq_iff_iff.mpr
  rw [← read x,← read y,equal]

/-- Simultaneous two-sided sharpness on the same concrete labelled graphs.
    The upper count is on the full image, not only on the accepted side. -/
theorem graph_blocks (colors : ∀ w, colour (e w) = color P w)
    {cell : Named P.n → Grid (probeExp P.n)} (valid : ValidCells cell) {p : ℕ} (hp : 1 ≤ p) :
    ∃ ts : List (EdgeORTree P p), ts.length = (P.b-1)/p+1 ∧
      let word := fun x => ts.map fun t => evalEdgeORTree P t x
      (∀ x y, word x = word y → parity x = parity y) ∧
        (univ.image word).card ≤ 2^((P.b-1)/p+1) := by
  obtain ⟨trees,length,_,single,sep,card⟩ := block_parities P.b_pos hp
  have convert (qs : List (QueryTree P.b p)) (hs : ∀ q ∈ qs, Singles q) :
      ∃ ts : List (EdgeORTree P p), ts.length = qs.length ∧
        ∀ x, (ts.map fun t => evalEdgeORTree P t x) = qs.map fun q => evalTree q x := by
    induction qs with
    | nil => exact ⟨[],rfl,fun _ => rfl⟩
    | cons q qs ih =>
      obtain ⟨t,ht⟩ := single_realized e colors valid (hs q List.mem_cons_self)
      obtain ⟨ts,len,eq⟩ := ih (fun r hr => hs r (List.mem_cons_of_mem q hr))
      exact ⟨t::ts,by simp only [List.length_cons,len],
        fun x => by rw [List.map_cons,List.map_cons,ht,eq]⟩
  obtain ⟨ts,len,eq⟩ := convert trees single
  have he : (fun x => ts.map fun r => evalEdgeORTree P r x) = strings trees := by
    funext x
    rw [strings,output_compileTree,eq]
  refine ⟨ts,len.trans length,?_⟩
  intro word
  change word = strings trees at he
  rw [he]
  exact ⟨sep,card⟩

end Multi.OracleReplay
