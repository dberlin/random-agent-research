module

public import PromiseEndpointTransport

@[expose] public section
noncomputable section
namespace PartialComposition.Endpoint
open Finset Spectral
open scoped Classical
variable {I Ω : Type} [Fintype Ω] {B : Bits I Ω} {g : Promise Ω} {r i j : ℕ}
    {α β p q u v : V Ω}

lemma dot_separate {S : Submodule ℝ (V Ω)} (a : p ∈ S) (b : q ∈ S)
    (eq : ∀ x ∈ S, dot p x = dot q x) : p = q := by
  have hs := eq (p-q) (S.sub_mem a b)
  apply sub_eq_zero.mp
  apply (dot_zero_iff _).mp
  calc
    _ = dot p (p-q) - dot q (p-q) := by
      unfold dot
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun x _ => sub_mul (p x) (q x) ((p-q) x)
    _ = 0 := sub_eq_zero.mpr hs

lemma matched_cut (law : Oriented B g r α β) (h : Matched B α β r p q) (le : i ≤ r) :
    Matched B α β i ((cut B α r (i+1)).op p) ((cut B β r (i+1)).op q) := by
  let A := cut B α r (i+1)
  let C := cut B β r (i+1)
  obtain ⟨s,ds,e⟩ := (mem_low le).mp (A.mem p)
  have paired : Matched B α β i (A.op p) (encode β s) := ⟨s,ds,e,rfl⟩
  refine ⟨s,ds,e,?_⟩
  apply dot_separate (paired.low le).2 (C.mem q)
  intro x hx
  obtain ⟨t,dt,et⟩ := (mem_low le).mp hx
  have test : Matched B α β i (encode α t) x := ⟨t,dt,rfl,et⟩
  rw [← matched_dot law paired test (by omega),A.adj,A.fix _ (test.low le).1,
    matched_dot law h test (by omega),C.adj,C.fix _ hx]

abbrev piece (B : Bits I Ω) (μ : V Ω) (r j : ℕ) := layer B.coord (amp μ) (r+1) j

lemma cut_zero (B : Bits I Ω) (μ : V Ω) (r : ℕ) (p : V Ω) : (cut B μ r 0).op p = 0 := by
  have h := (cut B μ r 0).mem p
  simpa [filtration] using h

lemma matched_piece (law : Oriented B g r α β) (h : Matched B α β r p q) (le : i ≤ r) :
    Matched B α β i (piece B α r i p) (piece B β r i q) := by
  have prev : Matched B α β i ((cut B α r i).op p) ((cut B β r i).op q) := by
    cases i with
    | zero =>
      rw [cut_zero,cut_zero]
      exact ⟨_,Deg.const 0,funext fun _ => mul_zero _,funext fun _ => mul_zero _⟩
    | succ a => exact (matched_cut law h (i:=a) (by omega)).mono (Nat.le_succ a)
  exact (matched_cut law h le).sub prev

/-- Matrix elements agree exactly on every coordinate link with a moving
endpoint. The case i=j=r is fixed and need not agree. -/
theorem moving_link (law : Oriented B g r α β) (h : Matched B α β r p q)
    (a : Matched B α β r u v) (ir : i ≤ r) (jr : j ≤ r) (move : i < r ∨ j < r) (b : I) :
    (∑ x, piece B α r i p x * piece B α r j u x * B.coord b x) =
      ∑ x, piece B β r i q x * piece B β r j v x * B.coord b x :=
  cross_link law (matched_piece law h ir) (matched_piece law a jr) (Deg.var b) (by omega)

/-- The terminal layer contains the entire residual space, including
all null coordinates. The bandwidth statement also holds there. -/
theorem far_link (B : Bits I Ω) (μ : V Ω) (ir : i ≤ r+1) (jr : j ≤ r+1)
    (far : i+1 < j ∨ j+1 < i) (b : I) (p q : V Ω) :
    (∑ x, piece B μ r i p x * piece B μ r j q x * B.coord b x) = 0 :=
  band B.coord (amp μ) (r+1) ir jr (Deg.var b) far p q

end PartialComposition.Endpoint
