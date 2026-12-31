module

public import CoverArrays
public import CoverDecode

@[expose] public section
noncomputable section
namespace Multi.CoverScan.Source
open Exec Multi.TM Multi.Hard.Path Classical

private lemma flag (p : Prop) : (if p then 1 else 0 : ℕ) = 1 ↔ p := by
  by_cases h : p <;> simp [h]

/-- Serialize a complete block by running the per-address expression
    under the same two derived tape ports, including inside the loop. -/
lemma materialize {c : Source → ℕ} (M : ∀ z : Source, Fin (c z) → Fin z.layout.h → Prop)
    (hc : N ports c) (p : serial M) : Produces (fun z => block (M z)) := by
  obtain ⟨n,hn,len⟩ := of_number (hc.mul height)
  obtain ⟨e,he⟩ := p
  let value := fun (x : List Bool) (i : ℕ) =>
    decide (e.eval (push (fun _ => i) (tapeEnv (sizeTape x) (graphTape x))) = 1)
  have paid : C List.length store (fun x => (List.range (n x)).map (value x) ++ []) := by
    refine prefixBits hn C.nil value ?_
    intro Y d Δ r i _ lift idx
    have port := tape_ports (lift split_data.1) (lift split_data.2.1)
    exact Bit.eq (eval_term (port.pushConst idx) e) (U.const 1)
  refine ⟨_,paid,fun z => ?_⟩
  rw [List.append_nil,len z]
  unfold block
  apply List.ext_getElem
  · rw [List.length_map,List.length_range,List.length_ofFn]
  intro i _ hi
  rw [List.length_ofFn] at hi
  have atCell := he ⟨z,⟨i,hi⟩⟩
  change e.eval (push (fun _ => i) z.ports) = _ at atCell
  rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  unfold value
  rw [(split_exact z).1,atCell]
  apply decide_eq_decide.mpr
  exact flag _

def packed (z : Source) := graphPrefix z.E (z.payload.length / z.layout.h) (auxOrder z.n) z.order ++ z.payload

theorem preparation : Produces packed := by
  have incid : Produces incidence := ⟨_,split_data.2.1,fun z => (split_exact z).2.1⟩
  have gates : Produces payload := ⟨_,split_data.2.2,fun z => (split_exact z).2.2⟩
  have left := materialize (c:=fun z => z.E.card) (fun z => z.layout.edgeAt) edges edge_array
  have right := materialize (c:=fun z => (aux z.n).card) (fun z => z.layout.auxAt) auxiliaries aux_array
  exact (header.append (incid.append (left.append right))).append gates

end Multi.CoverScan.Source
