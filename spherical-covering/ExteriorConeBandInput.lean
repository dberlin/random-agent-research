module

public import ExteriorConeBands

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab
open Laurent

abbrev Row := List Block

def Row.valid (r : Row) : Bool := decide (r.length ≤ 10) && r.all Block.valid

def Row.band (r : Row) : Band := fun i => (r[i]?.map Block.plane).getD 0

abbrev Table := List Row

def Table.valid (b : Table) : Bool := decide (b.length ≤ 32) && b.all Row.valid

def Table.band (b : Table) (i : ℕ) : Band := (b[i]?.getD []).band

variable {u v : ℂ}

private lemma supported {α : Type} {l : List α} {n : ℕ} {valid : α → Bool}
    (h : (decide (l.length ≤ n) && l.all valid) = true) (P : Option α → ℂ → Prop)
    (hz : P none 0) (hp : ∀ a, valid a = true → ∃ z, P (some a) z) :
    ∃ z : ℕ → ℂ, (∀ i, P l[i]? (z i)) ∧ ∀ i ≥ n, z i = 0 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have step (i : ℕ) : ∃ z, P l[i]? z ∧ (n ≤ i → z = 0) := by
    cases hi : l[i]? with
    | none => exact ⟨0,hz,fun _ => rfl⟩
    | some a =>
      obtain ⟨z,he⟩ := hp a (h.2 a (List.mem_of_getElem? hi))
      refine ⟨z,he,fun hni => ?_⟩
      rw [List.getElem?_eq_none (h.1.trans hni)] at hi
      contradiction
  choose z he hs using step
  exact ⟨z,he,hs⟩

theorem Row.realizes {r : Row} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (X : ℝ) (hr : r.valid = true) :
    ∃ z, Realizes u v X 9 r.band z := by
  obtain ⟨c,hc,hs⟩ := supported (l := r) (n := 10) (valid := Block.valid) hr
    (fun t z => Eval u v ((t.map Block.plane).getD 0) z)
    (eval_zero u v) (fun _ => Block.realizes hu hv)
  exact ⟨Outer.eval 9 X c,c,hc,hs,rfl⟩

theorem Table.realizes {b : Table} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (X : ℝ) (hb : b.valid = true) :
    ∃ z : ℕ → ℂ, (∀ i, Realizes u v X 9 (b.band i) (z i)) ∧ ∀ i ≥ 32, z i = 0 :=
  supported (l := b) (n := 32) (valid := Row.valid) hb
    (fun t z => Realizes u v X 9 (t.getD []).band z)
    (Realizes.zero u v X 9) (fun _ => Row.realizes hu hv X)

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab
