module

public import PromiseEndpointAngle

@[expose] public section
noncomputable section
namespace PartialComposition.Endpoint
open Finset Spectral
open scoped Classical
variable {I Ω : Type} [Fintype Ω] {B : Bits I Ω} {g : Promise Ω} {r i : ℕ} {α β : V Ω}

lemma dot_ext {p q : V Ω} (e : ∀ u, dot p u = dot q u) : p = q :=
  dot_separate (S:=⊤) (Submodule.mem_top) (Submodule.mem_top) (fun u _ => e u)

lemma piece_cut (B : Bits I Ω) (μ : V Ω) (p : V Ω) (ir : i ≤ r) :
    piece B μ r i ((cut B μ r (r+1)).op p) = piece B μ r i p := by
  apply dot_ext
  intro u
  have mem : piece B μ r i u ∈ low B μ r (r+1) :=
    grows _ _ _ (Nat.succ_le_succ ir) (layer_mem ..)
  unfold piece
  rw [layer_adj,(cut ..).adj,(cut ..).fix _ mem,layer_adj]

lemma piece_taper (B : Bits I Ω) (μ : V Ω) (p : V Ω) (ir : i ≤ r) (a : ℕ → ℝ) :
    piece B μ r i (taper B μ r a p) = a i • piece B μ r i p := by
  apply dot_ext
  intro u
  have e : dot (a i • piece B μ r i p) u = a i * dot (piece B μ r i p) u := by
    simp only [dot,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]
  rw [e,show dot (piece B μ r i (taper B μ r a p)) u = dot (taper B μ r a p) (piece B μ r i u)
      from layer_adj ..,taper_dot_piece _ _ _ _ _ _ ir]
  exact congrArg (fun x => a i * x) (component B.coord (amp μ) (r+1) (Nat.le_succ_of_le ir) p u).symm

lemma forward_piece (law : Oriented B g r α β) (T : Transport B α β r) (p : V Ω) (ir : i ≤ r) :
    Matched B α β i (piece B α r i p) (piece B β r i (T.forward p)) := by
  have e := matched_piece law (T.left p) ir
  rwa [piece_cut _ _ _ ir] at e

lemma backward_piece (law : Oriented B g r α β) (T : Transport B α β r) (q : V Ω) (ir : i ≤ r) :
    Matched B α β i (piece B α r i (T.backward q)) (piece B β r i q) := by
  have e := matched_piece law (T.right q) ir
  rwa [piece_cut _ _ _ ir] at e

lemma backward_forward (law : Oriented B g r α β) (T : Transport B α β r)
    {p : V Ω} (h : p ∈ low B α r (r+1)) : T.backward (T.forward p) = p := by
  have e := T.left p
  rw [(cut ..).fix _ h] at e
  exact (on_match law T e).2

lemma graph_pair (T : Transport B α β r) (p : V Ω) (a : ℕ → ℝ) :
    Matched B α β r (taper B α r a p) (graphMap T a p) := by
  have e := T.left (taper B α r a p)
  rw [(cut ..).fix _ (taper_range ..)] at e
  exact e

lemma graph_piece (law : Oriented B g r α β) (T : Transport B α β r) (p : V Ω)
    (ir : i ≤ r) (a : ℕ → ℝ) :
    piece B β r i (graphMap T a p) = a i • piece B β r i (T.forward p) := by
  have e := matched_piece law (graph_pair T p a) ir
  exact (match_unique law ir e ((forward_piece law T p ir).smul (a i))).mp
    (piece_taper B α p ir a)

lemma reverse_radical (law : Oriented B g r α β) (T : Transport B α β r) (a : ℕ → ℝ)
    {p q : V Ω} (eq : ∀ w, dot p w + dot q (graphMap T a w) = 0) :
    p = -taper B α r a (T.backward q) := by
  apply dot_ext
  intro w
  have h := eq w
  rw [sym q,graphMap,LinearMap.comp_apply,transport_adjoint law T,taper_adj,
    sym w] at h
  rw [show ∀ z : V Ω, dot (-z) w = -dot z w by
    intro z; simp only [dot,Pi.neg_apply,neg_mul,sum_neg_distrib]]
  linarith only [h]

end PartialComposition.Endpoint
