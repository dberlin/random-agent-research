module

public import CoverFields
public import Ports

@[expose] public section
noncomputable section
namespace Multi.CoverScan.MatrixInput
open Exec Classical
variable {X : Type} {f : X → MatrixInput} {ρ : X → Env} {k : ℕ}

/-- The input word remains accessible under every bounded quantifier. -/
lemma below (h : Under ρ input f k) (r : X → ℕ) :
    Under (ext ρ r) input (fun y => f y.1) (k+1) := by
  intro y j
  rw [Nat.add_right_comm]
  exact h y.1 j

lemma bit (h : Under ρ input f k) {r : X → ℕ} (hr : N ρ r) :
    P ρ (fun x => bitAt (f x).tape (r x) = 1) := by
  have atIndex : N ρ (fun x => bitAt (f x).tape (r x)) :=
    (N.read (k+1) hr).congr fun x => congrFun (h x 1) (r x)
  exact atIndex.eq (N.const 1)

lemma base (h : Under ρ input f k) : N ρ (fun x => (f x).start) := by
  obtain ⟨hn,ha,he,hg,hh⟩ := dimensions
  exact h.lift (((((hn.add ha).add he).add hg).add hh).add (N.const 5))

lemma read_incidence (h : Under ρ input f k) {t : ∀ x, Fin (f x).e} {v : ∀ x, Fin (f x).n}
    (ht : N ρ (fun x => (t x).val)) (hv : N ρ (fun x => (v x).val)) :
    P ρ (fun x => (f x).incidence (t x) (v x)) :=
  (bit h ((base h).add (hv.add ((h.lift dimensions.1).mul ht)))).congr
    fun x => incidence_bit (f x) (t x) (v x)

lemma edges (h : Under ρ input f k) : N ρ (fun x => (f x).start+(f x).e*(f x).n) :=
  (base h).add ((h.lift dimensions.2.2.1).mul (h.lift dimensions.1))

lemma read_edge (h : Under ρ input f k) {t : ∀ x, Fin (f x).e} {r : ∀ x, Fin (f x).h}
    (ht : N ρ (fun x => (t x).val)) (hr : N ρ (fun x => (r x).val)) :
    P ρ (fun x => (f x).edgeAt (t x) (r x)) :=
  (bit h ((edges h).add (hr.add ((h.lift dimensions.2.2.2.2).mul ht)))).congr
    fun x => edge_bit (f x) (t x) (r x)

lemma auxes (h : Under ρ input f k) :
    N ρ (fun x => (f x).start+(f x).e*(f x).n+(f x).e*(f x).h) :=
  (edges h).add ((h.lift dimensions.2.2.1).mul (h.lift dimensions.2.2.2.2))

lemma read_aux (h : Under ρ input f k) {t : ∀ x, Fin (f x).a} {r : ∀ x, Fin (f x).h}
    (ht : N ρ (fun x => (t x).val)) (hr : N ρ (fun x => (r x).val)) :
    P ρ (fun x => (f x).auxAt (t x) (r x)) :=
  (bit h ((auxes h).add (hr.add ((h.lift dimensions.2.2.2.2).mul ht)))).congr
    fun x => aux_bit (f x) (t x) (r x)

lemma read_gate (h : Under ρ input f k) {i : ∀ x, Fin (f x).g} {r : ∀ x, Fin (f x).h}
    (hi : N ρ (fun x => (i x).val)) (hr : N ρ (fun x => (r x).val)) :
    P ρ (fun x => (f x).gateAt (i x) (r x)) := by
  have hh := h.lift dimensions.2.2.2.2
  have offset := (auxes h).add ((h.lift dimensions.2.1).mul hh)
  exact (bit h (offset.add (hr.add (hh.mul hi)))).congr fun x => gate_bit (f x) (i x) (r x)

end Multi.CoverScan.MatrixInput
