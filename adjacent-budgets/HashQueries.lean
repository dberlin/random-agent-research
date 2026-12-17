module
public import Composition

@[expose] public section
namespace Adjacent.Hash
open Finset Filter Layout Protocol Product Adjacent.Uniform
open scoped Classical
noncomputable section

variable {s m n : ℕ}

def split (m n : ℕ) : Word (m+n) ≃ Word m × Word n :=
  (finSumFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

def castWord {a b : ℕ} (e : a = b) : Word a ≃ Word b := (finCongr e).arrowCongr (Equiv.refl Bool)

def blocks (m n : ℕ) : Word (m*n) ≃ Batch m n :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

def bits (x : Word n) := (List.ofFn x).foldl (fun a b => 2*a+b.toNat) 0

def choose (x : Word n) (k : ℕ) := bits x % k

def hashBit (a x : Word n) := decide ((∑ i, (a i && x i).toNat) % 2 = 1)

def prefixWidth (s : ℕ) := 2 * Nat.clog 2 s + Nat.clog 2 (height s + 1)
def fieldWidth (s : ℕ) := prefixWidth s + (height s*s + height s*s)
def seedWidth (s : ℕ) := fieldWidth s + s
abbrev Field (s : ℕ) := Word (fieldWidth s)
abbrev Seed (s : ℕ) := Word (seedWidth s)
abbrev Matrix (s : ℕ) := Batch (height s) s

def queryParts (s : ℕ) : Query s ≃ Field s × Word (height s) :=
  (castWord (by unfold header fieldWidth prefixWidth; ring :
    header s = fieldWidth s + height s)).trans (split _ _)

def witnessParts (s : ℕ) : Witness s ≃ Word s × Word s :=
  (castWord (two_mul s)).trans (split _ _)

def params (s : ℕ) : Field s ≃
    (Word (Nat.clog 2 s) × Word (Nat.clog 2 s)) × Word (Nat.clog 2 (height s+1)) ×
      Matrix s × Matrix s :=
  let h := Nat.clog 2 s
  let k := Nat.clog 2 (height s + 1)
  let a := height s*s
  let convert : Word (2*h) ≃ Word h × Word h := (castWord (two_mul h)).trans (split _ _)
  let matrices := (split a a).trans ((blocks (height s) s).prodCongr (blocks (height s) s))
  let e := (split (prefixWidth s) (a+a)).trans
    (((split (2*h) k).trans (convert.prodCongr (Equiv.refl _))).prodCongr matrices)
  e.trans (Equiv.prodAssoc _ _ _)

abbrev Simulator := ∀ s : ℕ, ℕ → ℕ → Word s → Word s
abbrev Accept := ∀ s : ℕ, Word s → Word s → Prop

variable (sim : Simulator) (sat : Accept)

def run (H : Field s) (x : Word s) : Word s :=
  let p := (params s H).1
  sim s (choose p.1 s + 1) (choose p.2 s + 1) x

def level (H : Field s) := choose (params s H).2.1 (height s+1)

def target (H : Field s) (x : Word s) : Word (height s) :=
  let A := (params s H).2.2.1
  let B := (params s H).2.2.2
  fun j => if j.val < level H then hashBit (A j) x
    else hashBit (B ⟨j.val-level H,by have := j.isLt; omega⟩) (run sim H x)

def questions : Verifiers := fun s tag y w =>
  let H := (queryParts s y).1
  let u := (witnessParts s w).1
  let v := (witnessParts s w).2
  target sim H u = (queryParts s y).2 ∧
    if tag = 1 then v = (fun _ => false) else sat s (run sim H u) v

def generate (s : ℕ) (z : Seed s) : Query s :=
  let p := split (fieldWidth s) s z
  (queryParts s).symm (p.1,target sim p.1 p.2)

def pad (z : Seed s) : Witness s :=
  (witnessParts s).symm ((split (fieldWidth s) s z).2,fun _ => false)

def inverse (s : ℕ) (y : Query s) (z : Seed s) := generate sim s z = y

theorem inverse_witness (y : Query s) (z : Seed s) (h : inverse sim s y z) :
    questions sim sat s 1 y (pad z) := by
  unfold inverse at h
  subst y
  simp only [questions,generate,pad,Equiv.apply_symm_apply,ite_true,and_self]

theorem header_map (y : Query s) :
    (∃ w, questions sim sat s 1 y w) ↔ ∃ z, inverse sim s y z := by
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨(split (fieldWidth s) s).symm ((queryParts s y).1,(witnessParts s w).1),?_⟩
    unfold inverse generate
    simp only [Equiv.apply_symm_apply]
    rw [hw.1]
    exact (queryParts s).symm_apply_apply y
  · rintro ⟨z,hz⟩
    exact ⟨pad z,inverse_witness sim sat _ z hz⟩

theorem generated_size (s : ℕ) : Fintype.card (Seed s) ≤ Fintype.card (Query s) := by
  have le : seedWidth s ≤ header s := by
    have eq : header s = fieldWidth s + height s := by unfold header fieldWidth prefixWidth; ring
    rw [eq,seedWidth]
    exact Nat.add_le_add_left (Nat.le_add_right ..) _
  simp only [Seed,Query,Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  exact Nat.pow_le_pow_right (by decide) le

def productMap (s : ℕ) (z : Word (s^9 * seedWidth s)) : Word (s^9 * header s) :=
  (blocks (s^9) (header s)).symm (generate sim s ∘ blocks (s^9) (seedWidth s) z)

#print axioms header_map
#print axioms generated_size
end
end Adjacent.Hash
