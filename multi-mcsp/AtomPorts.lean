module

public import AtomKeep

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Exec Schedule Lookup

structure Size {X : Type} (Γ : X → Env) (s : X → ℕ) : Prop where
  code : N Γ s
  large : ∀ x, 32 ≤ window (s x)

variable {X : Type} {Γ : X → Env} {s : X → ℕ}

namespace Size

lemma up (h : Size Γ s) (u : X → ℕ) : Size (ext Γ u) (fun y => s y.1) :=
  ⟨h.code.up u,fun y => h.large y.1⟩

lemma rows (h : Size Γ s) : N Γ (fun y => count (s y)) :=
  rows_code h.code (arity_code h.code h.large) (masks_code h.code h.code h.large (fun _ => le_rfl))
lemma width (h : Size Γ s) : N Γ (fun y => dim (s y)) := middle_code h.rows
lemma masks (h : Size Γ s) : N Γ (fun y => 2^dim (s y)) := addresses_code h.rows
lemma num (h : Size Γ s) : N Γ (fun y => atoms (s y)) := atoms_code h.code
lemma volume (h : Size Γ s) : N Γ (fun y => cube (s y)) := (N.const 2).mul ((N.const 2).mul h.masks)
lemma total (h : Size Γ s) : N Γ (fun y => slots (s y)) :=
  (h.width.add (N.const 2)).mul (h.rows.mul ((N.const 2).mul h.num))

lemma test (h : Size Γ s) {r : ∀ x, R (s x)} {i : ∀ x, A (s x)}
    (hr : N Γ (fun y => (r y).val)) (hi : N Γ (fun y => (i y).val)) :
    P Γ (fun y => tests (s y) (r y) (i y)) :=
  accepts_code (x:=fun y => (i y).castLE (fits (s y))) (r:=r) h.code (arity_code h.code h.large)
    (masks_code h.code h.code h.large (fun _ => le_rfl)) hi hr

lemma mark (h : Size Γ s) {r : ∀ x, R (s x)} {i : ∀ x, D (s x)}
    (hr : N Γ (fun y => (r y).val)) (hi : N Γ (fun y => (i y).val)) :
    P Γ (fun y => i y ∈ address (s y) (r y)) := by
  have d := h.width.div (N.const 2)
  have key := select_code (i:=fun y => (r y).castLE (room_for (s y))) h.width d d h.masks hr
  exact ((digit_code key hi).eq (N.const 1)).congr fun y => by simp [address,binaryCode]

end Size

structure Site {X : Type} (Γ : X → Env) {s : X → ℕ} (v : ∀ y, Slot (s y)) : Prop where
  stage : N Γ (fun y => (v y).1.val)
  row : N Γ (fun y => (v y).2.1.val)
  side : N Γ (fun y => (v y).2.2.1.val)
  atom : N Γ (fun y => (v y).2.2.2.val)

structure Input {X : Type} (Γ : X → Env) {s : X → ℕ} (p : ∀ y, Point (s y)) : Prop where
  top : N Γ (fun y => (p y).1.val)
  low : N Γ (fun y => (p y).2.1.val)
  mask : N Γ (fun y => (p y).2.2.val)

lemma location (h : Size Γ s) {j : ∀ y, Fin (slots (s y))} (hj : N Γ (fun y => (j y).val)) :
    Site (s:=s) Γ (fun y => (numbering (s y)).symm (j y)) := by
  have a := (N.const 2).mul h.num
  have b := h.rows.mul a
  have p := hj.mod b
  have q := p.mod a
  exact ⟨hj.div b,p.div a,q.div h.num,q.mod h.num⟩

lemma point (h : Size Γ s) {j : ∀ y, Fin (cube (s y))} (hj : N Γ (fun y => (j y).val)) :
    Input (s:=s) Γ (fun y => (coordinates (s y)).symm (j y)) := by
  have b := (N.const 2).mul h.masks
  exact ⟨hj.div b,(hj.mod b).div h.masks,(hj.mod b).mod h.masks⟩

end Multi.UnorderedGap.Atoms
