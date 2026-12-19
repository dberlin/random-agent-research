module

public import MachineLang
public import MaskProg
public import LabelProg
public import Reduction

@[expose] public section
namespace Multi.Exec
noncomputable section
open Finset
open scoped Classical

abbrev Mask (n : ℕ) := Finset (CodeBit n)
abbrev rankMask (n : ℕ) := maskEquiv (coord n)

variable {X : Type} {Γ : X → Env} {n : X → ℕ}

private abbrev bitsN (n : X → ℕ) (x : X) := 128 * (Nat.log 2 (n x) + 1)

private abbrev atCoord (n : X → ℕ) (y : Σ x, Fin (bitsN n x)) := (coord (n y.1)).symm y.2

private theorem coordIndex (Γ : X → Env) (n : X → ℕ) :
    N (ext Γ (bitsN n)) (fun y => index (atCoord n y)) := by
  refine (N.idx Γ (bitsN n)).congr fun y => ?_
  rw [← coord_val, atCoord, Equiv.apply_symm_apply]

private theorem readMask (hn : N Γ n) (h2 : ∀ x, 2 ≤ n x) (a : ∀ x, Mask (n x))
    (ha : N Γ (fun x => (rankMask (n x) (a x)).val)) :
    P (ext Γ (bitsN n)) (fun y => atCoord n y ∈ a y.1) := by
  refine maskBit (Γ := ext Γ (bitsN n)) (D := fun y => CodeBit (n y.1))
    (b := fun y => bitsN n y.1) (fun y => coord (n y.1)) (fun y => a y.1)
    (atCoord n) (ha.up (bitsN n)) ?_ ((masks hn h2).up (bitsN n))
  exact (coordIndex Γ n).congr fun y => (coord_val (atCoord n y)).symm

private theorem readLabel (hn : N Γ n) (h2 : ∀ x, 2 ≤ n x) (a : ∀ x, Fin (n x))
    (ha : N Γ (fun x => (a x).val)) :
    P (ext Γ (bitsN n)) (fun y => atCoord n y ∈ code (n y.1) (a y.1)) :=
  labelBit (hn.up (bitsN n)) (fun y => h2 y.1) (fun y => a y.1) (ha.up (bitsN n))
    (atCoord n) (coordIndex Γ n)

private theorem allCoords (hn : N Γ n) (p : ∀ x, CodeBit (n x) → Prop)
    (hp : P (ext Γ (bitsN n)) (fun y => p y.1 (atCoord n y))) :
    P Γ (fun x => ∀ c, p x c) := by
  exact ((width hn).all (fun x i => p x ((coord (n x)).symm i)) hp).congr fun x =>
    (coord (n x)).symm.surjective.forall.symm

private theorem subsetTest (hn : N Γ n) (a r : ∀ x, Mask (n x))
    (ha : P (ext Γ (bitsN n)) (fun y => atCoord n y ∈ a y.1))
    (hr : P (ext Γ (bitsN n)) (fun y => atCoord n y ∈ r y.1)) :
    P Γ (fun x => a x ⊆ r x) := by
  refine (allCoords hn (fun x c => c ∈ a x → c ∈ r x) (ha.imp hr)).congr fun _ => ?_
  exact ⟨fun h _ hc => h _ hc, fun h _ hc => h hc⟩

theorem plainBit (hn : N Γ n) (h2 : ∀ x, 2 ≤ n x) (a r : ∀ x, Mask (n x))
    (ha : N Γ (fun x => (rankMask (n x) (a x)).val))
    (hr : N Γ (fun x => (rankMask (n x) (r x)).val)) : P Γ (fun x => a x ⊆ r x) :=
  subsetTest hn a r (readMask hn h2 a ha) (readMask hn h2 r hr)

theorem labelSubset (hn : N Γ n) (h2 : ∀ x, 2 ≤ n x) (a : ∀ x, Fin (n x))
    (r : ∀ x, Mask (n x)) (ha : N Γ (fun x => (a x).val))
    (hr : N Γ (fun x => (rankMask (n x) (r x)).val)) :
    P Γ (fun x => code (n x) (a x) ⊆ r x) :=
  subsetTest hn (fun x => code (n x) (a x)) r (readLabel hn h2 a ha) (readMask hn h2 r hr)

private theorem maskCard (hn : N Γ n) (h2 : ∀ x, 2 ≤ n x) (a : ∀ x, Mask (n x))
    (ha : N Γ (fun x => (rankMask (n x) (a x)).val)) : N Γ (fun x => (a x).card) := by
  refine ((width hn).count (fun x i => (coord (n x)).symm i ∈ a x)
    (readMask hn h2 a ha)).congr fun x => ?_
  rw [← card_map (coord (n x)).symm.toEmbedding]
  congr 1
  ext c
  simp

private abbrev blockNo {m : ℕ} (c : CodeBit m) := index c / Nat.log 2 m

private theorem blockNoN (hn : N Γ n) :
    N (ext Γ (bitsN n)) (fun y => blockNo (atCoord n y)) :=
  (coordIndex Γ n).div (((N.const 2).log hn).up (bitsN n))

private theorem inBlock (hn : N Γ n) (h2 : ∀ x, 2 ≤ n x) (a : ∀ x, Mask (n x))
    (ha : N Γ (fun x => (rankMask (n x) (a x)).val)) {j : X → ℕ} (hj : N Γ j) :
    P Γ (fun x => a x ⊆ Blocks.block blockNo (j x)) := by
  apply subsetTest hn a _ (readMask hn h2 a ha)
  refine ((blockNoN hn).eq (hj.up (bitsN n))).congr fun _ => ?_
  simp [Blocks.block]

private theorem isPrefix (hn : N Γ n) (h2 : ∀ x, 2 ≤ n x) (a : ∀ x, Mask (n x))
    (ha : N Γ (fun x => (rankMask (n x) (a x)).val)) {j : X → ℕ} (hj : N Γ j)
    (v : ∀ x, Fin (n x)) (hv : N Γ (fun x => (v x).val)) :
    P Γ (fun x => Blocks.through blockNo (code (n x) (v x)) (j x) = a x) := by
  refine (allCoords hn (fun x c => c ∈ code (n x) (v x) ∧ blockNo c ≤ j x ↔ c ∈ a x)
    (((readLabel hn h2 v hv).and ((blockNoN hn).le (hj.up (bitsN n)))).iff
      (readMask hn h2 a ha))).congr fun _ => ?_
  rw [Finset.ext_iff]
  simp only [Blocks.through, mem_filter]

private theorem inPool (hn : N Γ n) (h2 : ∀ x, 2 ≤ n x) (a : ∀ x, Mask (n x))
    (ha : N Γ (fun x => (rankMask (n x) (a x)).val)) :
    P Γ (fun x => a x ∈ Blocks.pool (code (n x)) blockNo (2 * 128)) := by
  let u : X → ℕ := fun _ => 2 * 128
  have hu : N Γ u := N.const _
  have hj := N.idx Γ u
  have hb := inBlock (hn.up u) (fun y => h2 y.1) (fun y => a y.1) (ha.up u) hj
  let m := fun y : Σ x, Fin (u x) => n y.1
  have hp := (hn.up u).ex (fun y v => Blocks.through blockNo (code (n y.1) v) y.2.val = a y.1)
    (isPrefix ((hn.up u).up m) (fun z => h2 z.1.1) (fun z => a z.1.1) ((ha.up u).up m)
      (hj.up m) (fun z => z.2) (N.idx (ext Γ u) m))
  refine (hu.ex (fun x j => a x ⊆ Blocks.block blockNo j.val ∨
    ∃ v, Blocks.through blockNo (code (n x) v) j.val = a x) (hb.or hp)).congr fun x => ?_
  simp only [Blocks.pool, mem_biUnion, mem_range, mem_union, mem_powerset, mem_image,
    mem_univ, true_and, Fin.exists_iff, exists_prop, u]

theorem auxMem (hn : N Γ n) (h2 : ∀ x, 2 ≤ n x) (a : ∀ x, Mask (n x))
    (ha : N Γ (fun x => (rankMask (n x) (a x)).val)) : P Γ (fun x => a x ∈ aux (n x)) := by
  have hs := hn.ex (fun x v => a x ⊆ code (n x) v)
    (subsetTest (hn.up n) (fun y => a y.1) (fun y => code (n y.1) y.2)
      (readMask (hn.up n) (fun y => h2 y.1) (fun y => a y.1) (ha.up n))
      (readLabel (hn.up n) (fun y => h2 y.1) (fun y => y.2) (N.idx Γ n)))
  refine ((inPool hn h2 a ha).and (((N.const 2).le (maskCard hn h2 a ha)).and hs)).congr fun _ => ?_
  simp only [aux, dictionaryOf, Fintype.card_fin, Blocks.family, mem_filter]

end
end Multi.Exec
