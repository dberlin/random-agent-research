module

public import AtomPorts

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Exec Schedule
variable {X : Type} {Γ : X → Env} {s : X → ℕ} {v : ∀ x, Slot (s x)} {z : ∀ x, Point (s x)}

lemma Site.up (g : Site (s:=s) Γ v) (u : X → ℕ) :
    Site (s:=fun y => s y.1) (ext Γ u) (fun y => v y.1) :=
  ⟨g.stage.up u,g.row.up u,g.side.up u,g.atom.up u⟩

lemma enabled_code (h : Size Γ s) (g : Site (s:=s) Γ v) :
    P Γ (fun x => enabled (s x) (v x)) := by
  let d := fun x => dim (s x)
  let r := fun x => count (s x)
  have e := h.test (r:=fun x => (v x).2.1) (i:=fun x => (v x).2.2.2) g.row g.atom
  have pos := h.width.ex (fun x j => j.val ≤ (v x).1.val ∧ j ∈ address (s x) (v x).2.1)
    (((N.idx Γ d).le (g.stage.up d)).and ((h.up d).mark (X:=Σ x, Fin (d x))
      (r:=fun y => (v y.1).2.1) (i:=fun y => y.2) (g.row.up d) (N.idx Γ d)))
  have someRow := h.rows.ex (fun x a => a.val ≤ (v x).2.1.val ∧ tests (s x) a (v x).2.2.2)
    (((N.idx Γ r).le (g.row.up r)).and ((h.up r).test (X:=Σ x, Fin (r x))
      (r:=fun y => y.2) (i:=fun y => (v y.1).2.2.2) (N.idx Γ r) (g.atom.up r)))
  exact ((g.stage.lt h.width).and (e.and pos)).or
    (((g.stage.eq h.width).and someRow).or (g.stage.eq (h.width.add (N.const 1))))

lemma term_code (h : Size Γ s) {r : ∀ x, R (s x)} {k : X → ℕ}
    (hr : N Γ (fun x => (r x).val)) (hk : N Γ k) (hz : N Γ (fun x => (z x).2.2.val)) :
    P Γ (fun x => term (s x) (r x) (k x) (decide ((z x).1.val = 1)) (unpack (s x) (z x))) := by
  let d := fun x => dim (s x)
  have j := N.idx Γ d
  have mark := (h.up d).mark (X:=Σ x, Fin (d x)) (r:=fun y => r y.1) (i:=fun y => y.2) (hr.up d) j
  refine h.width.all (fun x i => i.val < k x → i ∈ address (s x) (r x) → i.succ ∈ unpack (s x) (z x)) ?_
  exact (j.lt (hk.up d)).imp (mark.imp (((digit_code (hz.up d) j).eq (N.const 1)).congr fun y =>
    Bool.toNat_eq_one.trans (succ (z y.1) y.2).symm))

lemma union_code (h : Size Γ s) {i : ∀ x, A (s x)} {k : X → ℕ}
    (hi : N Γ (fun x => (i x).val)) (hk : N Γ k) (hz : N Γ (fun x => (z x).2.2.val)) :
    P Γ (fun x => union (s x) (i x) (k x) (decide ((z x).1.val = 1)) (unpack (s x) (z x))) := by
  let u := fun x => count (s x)
  have j := N.idx Γ u
  have good := (h.up u).test (X:=Σ x, Fin (u x)) (r:=fun y => y.2) (i:=fun y => i y.1) j (hi.up u)
  have bit := term_code (X:=Σ x, Fin (u x)) (s:=fun y => s y.1) (z:=fun y => z y.1)
    (r:=fun y => y.2) (h.up u) j (h.width.up u) (hz.up u)
  exact h.rows.ex (fun x a => a.val < k x ∧ tests (s x) a (i x) ∧
    term (s x) a (dim (s x)) (decide ((z x).1.val = 1)) (unpack (s x) (z x)))
    ((j.lt (hk.up u)).and (good.and bit))

lemma guard_code {b : X → Bit} (hb : N Γ (fun x => (b x).val)) (input : Input (s:=s) Γ z) :
    P Γ (fun x => guardBit (s x) (b x) (decide ((z x).1.val = 1)) (unpack (s x) (z x))) := by
  have g := (input.top.eq (N.const 1)).congr (q:=fun x => decide ((z x).1.val = 1) = true)
    (fun _ => decide_eq_true_iff.symm)
  exact ((hb.eq (N.const 0)).and g).or
    ((hb.eq (N.const 1)).and ((input.low.eq (N.const 1)).congr (fun x => (zero (z x)).symm)))

end Multi.UnorderedGap.Atoms
