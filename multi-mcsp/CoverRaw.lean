module

public import CoverMaterialize

@[expose] public section
noncomputable section
namespace Multi.CoverScan
open Exec Classical Finset
variable {n : ℕ} (E : Finset (Finset (Fin n))) (s : ℕ) (l : List (Bits (CodeBit n)))
    (L : Fin E.card ≃ ↥E)

/-- Input: unary vertex count, one bit per incident edge-vertex position,
    and the exact verifier certificate. No auxiliary or edge truth table,
    graph labels, budget, gate count or dimensions of the cube are given. -/
def graphCertificate := TM.pair (TM.unary n)
  (TM.pair (block fun t v => v ∈ (L t).val) (witness E s l).pack)

lemma certificate_length : (graphCertificate E s l L).length =
    2*n + 2*(E.card*n) + l.length * rows (CodeBit n) + 2 := by
  have h : (witness E s l).pack.length = l.length * rows (CodeBit n) := by
    rw [Check.Data.pack_length]
    exact congrArg (l.length * ·) (row_count (witness E s l)).symm
  simp only [graphCertificate,TM.pair,List.length_append,List.length_cons,TM.unary_length,
    block_length,h]
  omega

lemma certificate_bound (hn : 2 ≤ n) (he : Graph E) (cubic : ∀ v, #{e ∈ E | v ∈ e} = 3) :
    (graphCertificate E s l L).length ≤ 2*n + 4*n*n + l.length * (2*(2*n)^128) + 2 := by
  rw [certificate_length,← mul_assoc 2 E.card]
  have count := Clone.cubic_size he cubic
  have incidence := Nat.mul_le_mul_right n (show 2*E.card ≤ 4*n by omega)
  have gates := Nat.mul_le_mul_left l.length (code_rows_le hn)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl incidence) gates) le_rfl

/-- Eliminate the internal numbering before relating the physical tape
    to the input edge order. Both the reduction and scanner use this map. -/
lemma Source.raw_order (hn : 2 ≤ n) (data : List Bool) :
    (⟨n,hn,E,L.trans (enumerate E).symm,data⟩ : Source).raw =
      TM.pair (TM.unary n) (TM.pair (block fun t v => v ∈ (L t).val) data) := by
  have agree : (fun (t : Fin E.card) (v : Fin n) =>
      v ∈ (enumerate E ((enumerate E).symm (L t))).val) =
      (fun t v => v ∈ (L t).val) := by
    funext t v
    exact congrArg (fun e : ↥E => v ∈ e.val) ((enumerate E).apply_symm_apply (L t))
  exact congrArg (fun a : Fin E.card → Fin n → Prop =>
    TM.pair (TM.unary n) (TM.pair (block a) data)) agree

private lemma payload_count (z : Source) (g : ℕ)
    (hg : z.payload.length = g * rows (CodeBit z.n)) :
    z.payload.length / z.layout.h = g := by
  have he : z.layout.h = rows (CodeBit z.n) := rfl
  rw [he,hg,Nat.mul_div_cancel _ (show 0 < rows (CodeBit z.n) from Fintype.card_pos)]

private lemma packed_count (z : Source) (g : ℕ) (hg : z.payload.length / z.layout.h = g) :
    z.packed = graphPrefix z.E g (auxOrder z.n) z.order ++ z.payload := by
  unfold Source.packed
  rw [hg]

private lemma raw_flow (F : List Bool → List Bool) (run : ∀ z : Source, F z.raw = z.packed)
    (hn : 2 ≤ n) (data : List Bool) (g : ℕ) (hlen : data.length = g * rows (CodeBit n)) :
    F (TM.pair (TM.unary n) (TM.pair (block fun t v => v ∈ (L t).val) data)) =
      graphPrefix E g (auxOrder n) (L.trans (enumerate E).symm) ++ data := by
  let z : Source := ⟨n,hn,E,L.trans (enumerate E).symm,data⟩
  have len := payload_count z g (by dsimp only [z]; exact hlen)
  have eq := (run z).trans (packed_count z g len)
  dsimp only [z] at eq
  rw [Source.raw_order E L hn data] at eq
  exact eq

/-- The same preparer works for all edge orders. It copies the witness
    unchanged and regenerates both groups of requested truth columns. -/
theorem graph_to_packed : ∃ F, TM.Prints F ∧ ∀ {m : ℕ} (G : Finset (Finset (Fin m))), 2 ≤ m →
    ∀ (k : ℕ) (v : List (Bits (CodeBit m))) (order : Fin G.card ≃ ↥G),
      F (graphCertificate G k v order) =
        graphPrefix G v.length (auxOrder m) (order.trans (enumerate G).symm) ++ (witness G k v).pack := by
  obtain ⟨F,clock,run⟩ := Source.preparation
  refine ⟨F,TM.prints clock,?_⟩
  intro m G hm k v order
  have len : (witness G k v).pack.length = v.length * rows (CodeBit m) := by
    rw [Check.Data.pack_length]
    exact congrArg (v.length * ·) (row_count (witness G k v)).symm
  unfold graphCertificate
  exact raw_flow G order F run hm _ v.length len

end Multi.CoverScan
