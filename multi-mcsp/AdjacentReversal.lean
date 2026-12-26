module

public import Model
public import Dictionary
public import Codes
public import Synthesis
public import Capacity
public import PrismConnect
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace Multi.AdjacentReversal
noncomputable section
open Finset Classical

local instance tableEq {D : Type} : DecidableEq (Table D) := inferInstance

/-! ## Section 1: XOR-Grid Labels, 2-per-Colour Separation, Recovery, and Joint Cost -/

/-- Vertices for `n = 4*r + 6*η`: `r` ordinary 4-blocks plus an optional 6-vertex part. -/
abbrev Vertex (r : ℕ) (η : Bool) := (Fin r × Fin 4) ⊕ Fin (if η then 6 else 0)

theorem card_vertex (r : ℕ) (η : Bool) :
    Fintype.card (Vertex r η) = 4 * r + if η then 6 else 0 := by
  simp only [Vertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The 4-colouring of `Vertex r η`: ordinary blocks have colours `0,1,2,3`,
    and the optional 6-vertex part has colours `0,1,2,1,2,3` (A,B,C,B,C,D). -/
def colour {r : ℕ} {η : Bool} : Vertex r η → Fin 4
  | .inl (_, c) => c
  | .inr k =>
    match k.val with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 1
    | 4 => 2
    | _ => 3

/-- A properly 4-coloured graph on `Vertex r η`. -/
def Proper {r : ℕ} {η : Bool} (E : Finset (Finset (Vertex r η))) : Prop :=
  ∀ e ∈ E, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → colour u ≠ colour v

/-- Grid coordinates on a `4^m × 4^m` grid. -/
abbrev Grid (m : ℕ) := Fin (4 ^ m) × Fin (4 ^ m)

/-- Data bits for 12 disjoint copies of `CodeBit (4^m)`: 4 colours × 3 coordinates. -/
abbrev GridBit (m : ℕ) := Fin 4 × Fin 3 × CodeBit (4 ^ m)

theorem card_gridBit (m : ℕ) :
    Fintype.card (GridBit m) = 1536 * (2 * m + 1) := by
  have hlog : Nat.log 2 (4 ^ m) = 2 * m := by
    rw [show (4 : ℕ) ^ m = 2 ^ (2 * m) by rw [pow_mul]; norm_num,
      Nat.log_pow (by norm_num : 1 < 2)]
  simp only [GridBit, CodeBit, Fintype.card_prod, Fintype.card_fin, hlog]
  ring

theorem four_pow_eq_two_pow (m : ℕ) : 4 ^ m = 2 ^ (2 * m) := by
  rw [pow_mul]; norm_num

/-- Bitwise XOR on `Fin (4^m)`. -/
def xorFin {m : ℕ} (a b : Fin (4 ^ m)) : Fin (4 ^ m) :=
  ⟨a.val ^^^ b.val, by
    calc a.val ^^^ b.val < 2 ^ (2 * m) :=
          Nat.xor_lt_two_pow (a.isLt.trans_eq (four_pow_eq_two_pow m))
            (b.isLt.trans_eq (four_pow_eq_two_pow m))
      _ = 4 ^ m := (four_pow_eq_two_pow m).symm⟩

@[simp] theorem xorFin_val {m : ℕ} (a b : Fin (4 ^ m)) :
    (xorFin a b).val = a.val ^^^ b.val := rfl

theorem xorFin_comm {m : ℕ} (a b : Fin (4 ^ m)) : xorFin a b = xorFin b a :=
  Fin.ext (Nat.xor_comm a.val b.val)

theorem xorFin_assoc {m : ℕ} (a b c : Fin (4 ^ m)) :
    xorFin (xorFin a b) c = xorFin a (xorFin b c) :=
  Fin.ext (Nat.xor_assoc a.val b.val c.val)

theorem xorFin_self {m : ℕ} (a : Fin (4 ^ m)) : (xorFin a a).val = 0 :=
  Nat.xor_self a.val

theorem xorFin_cancel_left {m : ℕ} {a b₁ b₂ : Fin (4 ^ m)}
    (h : xorFin a b₁ = xorFin a b₂) : b₁ = b₂ := by
  have hv := congrArg Fin.val h
  simp only [xorFin_val] at hv
  have h2 : a.val ^^^ (a.val ^^^ b₁.val) = a.val ^^^ (a.val ^^^ b₂.val) :=
    congrArg (a.val ^^^ ·) hv
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor,
      ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h2
  exact Fin.ext h2

theorem xorFin_cancel_right {m : ℕ} {a₁ a₂ b : Fin (4 ^ m)}
    (h : xorFin a₁ b = xorFin a₂ b) : a₁ = a₂ := by
  rw [xorFin_comm a₁ b, xorFin_comm a₂ b] at h
  exact xorFin_cancel_left h

/-- One of the 12 inner dictionary labels. -/
def innerLabel (m : ℕ) (c : Fin 4) (t : Fin 3) (x : Fin (4 ^ m)) : Finset (GridBit m) :=
  (code (4 ^ m) x).image fun b => (c, t, b)

/-- A valid cell assignment is injective on each colour class. -/
def ValidCells {r : ℕ} {η : Bool} {m : ℕ} (cell : Vertex r η → Grid m) : Prop :=
  ∀ u v, colour u = colour v → cell u = cell v → u = v

/-- The positive conjunction label `U_v = P_c(a) Q_c(b) W_c(a ⊕ b)`. -/
def label {r : ℕ} {η : Bool} {m : ℕ} (cell : Vertex r η → Grid m)
    (v : Vertex r η) : Finset (GridBit m) :=
  innerLabel m (colour v) 0 (cell v).1 ∪
  innerLabel m (colour v) 1 (cell v).2 ∪
  innerLabel m (colour v) 2 (xorFin (cell v).1 (cell v).2)

/-- The intermediate product `P_c(a) Q_c(b)`. -/
def pqLabel {r : ℕ} {η : Bool} {m : ℕ} (cell : Vertex r η → Grid m)
    (v : Vertex r η) : Finset (GridBit m) :=
  innerLabel m (colour v) 0 (cell v).1 ∪ innerLabel m (colour v) 1 (cell v).2

/-- The 2-per-colour separation property. -/
def Sep2 {r : ℕ} {η : Bool} {D : Type} (S : Vertex r η → Finset D) : Prop :=
  ∀ (v : Vertex r η) (B : Finset (Vertex r η)),
    (∀ c : Fin 4, (B.filter fun u => colour u = c).card ≤ 2) →
    v ∉ B → ¬ S v ⊆ B.biUnion S

def gridCoord {r : ℕ} {η : Bool} {m : ℕ} (cell : Vertex r η → Grid m)
    (t : Fin 3) (u : Vertex r η) : Fin (4 ^ m) :=
  if t = 0 then (cell u).1 else if t = 1 then (cell u).2 else xorFin (cell u).1 (cell u).2

private theorem innerLabel_subset_label_biUnion {r : ℕ} {η : Bool} {m : ℕ}
    {cell : Vertex r η → Grid m} {c : Fin 4} {t : Fin 3} {x : Fin (4 ^ m)}
    {B : Finset (Vertex r η)}
    (h : ∀ z ∈ innerLabel m c t x, ∃ u ∈ B, z ∈ label cell u) :
    ∀ b ∈ code (4 ^ m) x,
      ∃ y ∈ (B.filter fun u => colour u = c).image (gridCoord cell t), b ∈ code (4 ^ m) y := by
  intro b hb
  obtain ⟨u, huB, hu⟩ := h (c, t, b) (mem_image_of_mem _ hb)
  simp only [label, mem_union, innerLabel, mem_image, Prod.mk.injEq] at hu
  rcases hu with (⟨b', hb', hc, ht, rfl⟩ | ⟨b', hb', hc, ht, rfl⟩) | ⟨b', hb', hc, ht, rfl⟩
  · refine ⟨(cell u).1, mem_image.mpr ⟨u, mem_filter.mpr ⟨huB, hc⟩, ?_⟩, hb'⟩
    simp [gridCoord, ← ht]
  · refine ⟨(cell u).2, mem_image.mpr ⟨u, mem_filter.mpr ⟨huB, hc⟩, ?_⟩, hb'⟩
    simp [gridCoord, ← ht]
  · refine ⟨xorFin (cell u).1 (cell u).2,
      mem_image.mpr ⟨u, mem_filter.mpr ⟨huB, hc⟩, ?_⟩, hb'⟩
    simp [gridCoord, ← ht]

/-- No vertex label is covered by a union of labels with at most 2 vertices per colour. -/
theorem label_sep2 {r : ℕ} {η : Bool} {m : ℕ} {cell : Vertex r η → Grid m}
    (hv : ValidCells cell) : Sep2 (label cell) := by
  have hsep := code_separates (4 ^ m)
  intro v B hB hvB hsub
  let Bc := B.filter fun u => colour u = colour v
  have hBc_card : Bc.card ≤ 2 := hB (colour v)
  have hit_coord : ∀ t : Fin 3, ∃ u ∈ Bc, gridCoord cell t u = gridCoord cell t v := by
    intro t
    have hinner : ∀ z ∈ innerLabel m (colour v) t (gridCoord cell t v),
        ∃ u ∈ B, z ∈ label cell u := by
      intro z hz
      have hzv : z ∈ label cell v := by
        fin_cases t <;> simp only [gridCoord, label, mem_union] at hz ⊢
        · exact .inl (.inl hz)
        · exact .inl (.inr hz)
        · exact .inr hz
      have hmem := hsub hzv
      let _ : DecidableEq (GridBit m) := fun a b => Classical.propDecidable (a = b)
      exact mem_biUnion.mp hmem
    have hcode : ∀ b ∈ code (4 ^ m) (gridCoord cell t v),
        ∃ y ∈ Bc.image (gridCoord cell t), b ∈ code (4 ^ m) y :=
      innerLabel_subset_label_biUnion hinner
    have hcard : (Bc.image (gridCoord cell t)).card ≤ 4 :=
      (card_image_le.trans hBc_card).trans (by norm_num)
    by_contra hno
    push Not at hno
    have hnotmem : gridCoord cell t v ∉ Bc.image (gridCoord cell t) := by
      intro hm'
      rcases mem_image.mp hm' with ⟨u, hu, heq⟩
      exact hno u hu heq
    refine hsep (gridCoord cell t v) (Bc.image (gridCoord cell t)) hcard hnotmem ?_
    intro b hb
    let _ : DecidableEq (CodeBit (4 ^ m)) := fun a b => Classical.propDecidable (a = b)
    exact mem_biUnion.mpr (hcode b hb)
  obtain ⟨u₀, hu₀, h0⟩ := hit_coord 0
  obtain ⟨u₁, hu₁, h1⟩ := hit_coord 1
  obtain ⟨u₂, hu₂, h2⟩ := hit_coord 2
  simp only [gridCoord, ↓reduceIte, Fin.isValue, one_ne_zero, Fin.reduceEq] at h0 h1 h2
  have eq_v : ∀ u ∈ Bc,
      ((cell u).1 = (cell v).1 ∧ (cell u).2 = (cell v).2) ∨
      ((cell u).1 = (cell v).1 ∧ xorFin (cell u).1 (cell u).2 = xorFin (cell v).1 (cell v).2) ∨
      ((cell u).2 = (cell v).2 ∧ xorFin (cell u).1 (cell u).2 = xorFin (cell v).1 (cell v).2) →
      False := by
    intro u hu hpair
    have hcol : colour u = colour v := (mem_filter.mp hu).2
    have hcell : cell u = cell v := by
      rcases hpair with ⟨ha, hb⟩ | ⟨ha, hx⟩ | ⟨hb, hx⟩
      · exact Prod.ext ha hb
      · rw [ha] at hx
        exact Prod.ext ha (xorFin_cancel_left hx)
      · rw [hb] at hx
        exact Prod.ext (xorFin_cancel_right hx) hb
    have huv := hv u v hcol hcell
    subst huv
    exact hvB (mem_filter.mp hu).1
  by_cases h01 : u₀ = u₁
  · subst h01; exact eq_v u₀ hu₀ (.inl ⟨h0, h1⟩)
  · by_cases h02 : u₀ = u₂
    · subst h02; exact eq_v u₀ hu₀ (.inr (.inl ⟨h0, h2⟩))
    · by_cases h12 : u₁ = u₂
      · subst h12; exact eq_v u₁ hu₁ (.inr (.inr ⟨h1, h2⟩))
      · have h3 : ({u₀, u₁, u₂} : Finset (Vertex r η)).card ≤ Bc.card := by
          apply card_le_card
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hc3 : ({u₀, u₁, u₂} : Finset (Vertex r η)).card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [h12]
          · simp [h01, h02]
        omega

/-- Inner dictionary for a single `(c, t)` copy, embedded into `GridBit m`. -/
def innerDict (m : ℕ) (c : Fin 4) (t : Fin 3) : Finset (Finset (GridBit m)) :=
  (dictionary (code (4 ^ m)) 128).image fun s => s.image fun b => (c, t, b)

/-- The auxiliary AND-dictionary for the XOR-grid labels: the 12 inner dictionaries
    (restricted to subsets of actual vertex labels), plus `pqLabel` and `label` for all vertices. -/
def auxGrid {r : ℕ} {η : Bool} {m : ℕ} (cell : Vertex r η → Grid m) :
    Finset (Finset (GridBit m)) :=
  (((univ : Finset (Fin 4 × Fin 3)).biUnion fun ct => innerDict m ct.1 ct.2).filter
    fun a => ∃ v, a ⊆ label cell v) ∪
  univ.image (pqLabel cell) ∪
  univ.image (label cell)

private theorem code_card_ge {n : ℕ} (x : Fin n) : 4 ≤ (code n x).card := by
  let w := Greedy.build (Nat.log 2 n + 1) n (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hsub : (univ : Finset (Fin (4 * (Nat.log 2 n + 1)))).image (fun i => (i, w x i)) ⊆
      code n x := by
    intro p hp
    rcases mem_image.mp hp with ⟨i, _, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, rfl⟩
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ (fun _ _ h => by injection h), card_univ, Fintype.card_fin] at hcard
  omega

private theorem innerLabel_card_ge {m : ℕ} (c : Fin 4) (t : Fin 3) (x : Fin (4 ^ m)) :
    4 ≤ (innerLabel m c t x).card := by
  rw [innerLabel, card_image_of_injective _ (fun _ _ h => by injection h with _ h'; injection h')]
  exact code_card_ge x

private theorem innerLabel_disjoint {m : ℕ} {c : Fin 4} {t₁ t₂ : Fin 3} (ht : t₁ ≠ t₂)
    (x₁ x₂ : Fin (4 ^ m)) : Disjoint (innerLabel m c t₁ x₁) (innerLabel m c t₂ x₂) := by
  refine disjoint_left.mpr fun b hb₁ hb₂ => ?_
  rcases mem_image.mp hb₁ with ⟨_, _, rfl⟩
  rcases mem_image.mp hb₂ with ⟨_, _, h⟩
  injection h with _ h'
  injection h' with ht' _
  exact ht ht'.symm

private theorem innerDict_spec {m : ℕ} (hm : 1 ≤ m) :
    Dictionary (code (4 ^ m)) (dictionary (code (4 ^ m)) 128) ∧
      (dictionary (code (4 ^ m)) 128).card ≤ 512 * 4 ^ m := by
  have hq : 2 ≤ 4 ^ m := by
    calc 2 ≤ 4 ^ 1 := by norm_num
      _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hspec := dictionaryOf_spec (code (4 ^ m)) 128
    (fun x => (Fintype.equivFin (CodeBit (4 ^ m)) x).val)
    (by simpa using hq)
    (fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h))
    (fun x => by
      have hlt := (Fintype.equivFin (CodeBit (4 ^ m)) x).isLt
      simp only [CodeBit, Fintype.card_prod, Fintype.card_fin] at hlt ⊢
      omega)
  refine ⟨hspec.1, ?_⟩
  have h2 := hspec.2
  rw [Fintype.card_fin] at h2
  simpa only [dictionary] using (h2.trans (le_of_eq (by ring)))

theorem auxGrid_card_le {r : ℕ} {η : Bool} {m : ℕ} (hm : 1 ≤ m)
    (cell : Vertex r η → Grid m) :
    (auxGrid cell).card ≤ 2 * Fintype.card (Vertex r η) + 6144 * 4 ^ m := by
  have hdict := (innerDict_spec hm).2
  have hinner : ((univ : Finset (Fin 4 × Fin 3)).biUnion fun ct => innerDict m ct.1 ct.2).card ≤
      6144 * 4 ^ m := by
    calc _ ≤ (univ : Finset (Fin 4 × Fin 3)).card * (512 * 4 ^ m) := by
          refine card_biUnion_le_card_mul _ _ _ fun ct _ => ?_
          exact card_image_le.trans hdict
      _ = 6144 * 4 ^ m := by simp; ring
  calc (auxGrid cell).card
      ≤ (((univ : Finset (Fin 4 × Fin 3)).biUnion fun ct => innerDict m ct.1 ct.2).filter
          fun a => ∃ v, a ⊆ label cell v).card +
        (univ.image (pqLabel cell)).card + (univ.image (label cell)).card := by
        exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ 6144 * 4 ^ m + Fintype.card (Vertex r η) + Fintype.card (Vertex r η) := by
        exact Nat.add_le_add (Nat.add_le_add ((card_filter_le _ _).trans hinner)
          (card_image_le.trans (by simp))) (card_image_le.trans (by simp))
    _ = 2 * Fintype.card (Vertex r η) + 6144 * 4 ^ m := by ring

theorem auxGrid_dictionary {r : ℕ} {η : Bool} {m : ℕ} (hm : 1 ≤ m)
    (cell : Vertex r η → Grid m) :
    Dictionary (label cell) (auxGrid cell) := by
  have hD := (innerDict_spec hm).1
  have emb_inj (c : Fin 4) (t : Fin 3) :
      Function.Injective (fun b : CodeBit (4 ^ m) => ((c, t, b) : GridBit m)) := by
    intro _ _ h; injection h with _ h'; injection h'
  have inner_mem (v : Vertex r η) (t : Fin 3) :
      innerLabel m (colour v) t (gridCoord cell t v) ∈ auxGrid cell := by
    have hcomp := hD.complete (gridCoord cell t v)
    have hge := code_card_ge (gridCoord cell t v)
    have hmem : code (4 ^ m) (gridCoord cell t v) ∈ dictionary (code (4 ^ m)) 128 := by
      rcases hcomp with h1 | h2
      · omega
      · exact h2
    refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨?_, v, ?_⟩))
    · exact mem_biUnion.mpr ⟨(colour v, t), mem_univ _, mem_image_of_mem _ hmem⟩
    · fin_cases t <;> simp only [gridCoord, label]
      · exact subset_union_left.trans subset_union_left
      · exact subset_union_right.trans subset_union_left
      · exact subset_union_right
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [auxGrid, mem_union, mem_filter, mem_biUnion, mem_univ, true_and,
      innerDict, mem_image] at ha
    rcases ha with (⟨⟨⟨c, t⟩, s, hs, rfl⟩, _⟩ | ⟨v, rfl⟩) | ⟨v, rfl⟩
    · rw [card_image_of_injective _ (emb_inj c t)]
      exact hD.small s hs
    · exact (by omega : 2 ≤ 4).trans ((innerLabel_card_ge _ 0 _).trans
        (card_le_card subset_union_left))
    · exact (by omega : 2 ≤ 4).trans ((innerLabel_card_ge _ 2 _).trans
        (card_le_card subset_union_right))
  · intro a ha
    simp only [auxGrid, mem_union, mem_filter, mem_image, mem_univ, true_and] at ha
    rcases ha with (⟨_, hv⟩ | ⟨v, rfl⟩) | ⟨v, rfl⟩
    · exact hv
    · exact ⟨v, subset_union_left⟩
    · exact ⟨v, Subset.rfl⟩
  · intro v
    exact .inr (mem_union_right _ (mem_image_of_mem _ (mem_univ v)))
  · intro a ha
    simp only [auxGrid, mem_union, mem_filter, mem_biUnion, mem_univ, true_and,
      innerDict, mem_image] at ha
    rcases ha with (⟨⟨⟨c, t⟩, s, hs, rfl⟩, ⟨v, hv⟩⟩ | ⟨v, rfl⟩) | ⟨v, rfl⟩
    · obtain ⟨b, d, hbd, hb, hd, hbm, hdm⟩ := hD.split s hs
      let emb := fun x : CodeBit (4 ^ m) => ((c, t, x) : GridBit m)
      have hmem_s : ∀ x, x ∈ s ↔ x ∈ b ∨ x ∈ d := fun x => by
        rw [← hbd]
        let _ : DecidableEq (CodeBit (4 ^ m)) := fun a b => Classical.propDecidable (a = b)
        exact mem_union
      refine ⟨b.image emb, d.image emb, ?_, ?_, ?_, ?_, ?_⟩
      · ext z
        simp only [mem_union, mem_image, emb]
        constructor
        · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
          · exact ⟨x, (hmem_s x).mpr (.inl hx), rfl⟩
          · exact ⟨x, (hmem_s x).mpr (.inr hx), rfl⟩
        · rintro ⟨x, hx, rfl⟩
          rcases (hmem_s x).mp hx with hxb | hxd
          · exact .inl ⟨x, hxb, rfl⟩
          · exact .inr ⟨x, hxd, rfl⟩
      · rw [card_image_of_injective _ (emb_inj c t), card_image_of_injective _ (emb_inj c t)]
        exact hb
      · rw [card_image_of_injective _ (emb_inj c t), card_image_of_injective _ (emb_inj c t)]
        exact hd
      · rcases hbm with h1 | h2
        · left; rw [card_image_of_injective _ (emb_inj c t)]; exact h1
        · right
          refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨?_, v, ?_⟩))
          · exact mem_biUnion.mpr ⟨(c, t), mem_univ _, mem_image_of_mem _ h2⟩
          · intro z hz
            rcases mem_image.mp hz with ⟨x, hx, rfl⟩
            exact hv (mem_image.mpr ⟨x, (hmem_s x).mpr (.inl hx), rfl⟩)
      · rcases hdm with h1 | h2
        · left; rw [card_image_of_injective _ (emb_inj c t)]; exact h1
        · right
          refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨?_, v, ?_⟩))
          · exact mem_biUnion.mpr ⟨(c, t), mem_univ _, mem_image_of_mem _ h2⟩
          · intro z hz
            rcases mem_image.mp hz with ⟨x, hx, rfl⟩
            exact hv (mem_image.mpr ⟨x, (hmem_s x).mpr (.inr hx), rfl⟩)
    · have hdisj := innerLabel_disjoint (c := colour v) (by decide : (0 : Fin 3) ≠ 1)
        (cell v).1 (cell v).2
      have h0 := innerLabel_card_ge (colour v) 0 (cell v).1
      have h1 := innerLabel_card_ge (colour v) 1 (cell v).2
      refine ⟨innerLabel m (colour v) 0 (cell v).1, innerLabel m (colour v) 1 (cell v).2,
        by ext z; simp [pqLabel], ?_, ?_, .inr (by simpa [gridCoord] using inner_mem v 0),
        .inr (by simpa [gridCoord] using inner_mem v 1)⟩
      · rw [pqLabel, card_union_of_disjoint hdisj]; omega
      · rw [pqLabel, card_union_of_disjoint hdisj]; omega
    · have hdisj : Disjoint (pqLabel cell v)
          (innerLabel m (colour v) 2 (xorFin (cell v).1 (cell v).2)) := by
        rw [pqLabel, disjoint_union_left]
        exact ⟨innerLabel_disjoint (by decide : (0 : Fin 3) ≠ 2) _ _,
          innerLabel_disjoint (by decide : (1 : Fin 3) ≠ 2) _ _⟩
      have hpq : 4 ≤ (pqLabel cell v).card :=
        (innerLabel_card_ge _ 0 _).trans (card_le_card subset_union_left)
      have h2 := innerLabel_card_ge (colour v) 2 (xorFin (cell v).1 (cell v).2)
      have hlab_eq : label cell v = pqLabel cell v ∪
          innerLabel m (colour v) 2 (xorFin (cell v).1 (cell v).2) := rfl
      refine ⟨pqLabel cell v, innerLabel m (colour v) 2 (xorFin (cell v).1 (cell v).2),
        by ext z; simp [label, pqLabel, or_assoc], ?_, ?_,
        .inr (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ v)))),
        .inr (by simpa [gridCoord] using inner_mem v 2)⟩
      · rw [hlab_eq, card_union_of_disjoint hdisj]; omega
      · rw [hlab_eq, card_union_of_disjoint hdisj]; omega

/-! ### Edge OR `F_G`, Masked Edge OR `F_G^*`, Recovery, and Cofactors -/

/-- `F_G(x, X) = x ∧ ⋁_{e ∈ E} U_e(X)`. -/
def edgeOr {V D : Type} (S : V → Finset D) (E : Finset (Finset V)) : Table D :=
  fun b r => b = true ∧ ∃ e ∈ E, e.biUnion S ⊆ r

/-- Coordinatewise masking operator `f*(x, X, Y) = f(x, X ∧ Y)`. -/
def maskTable {D : Type} [Fintype D] (f : Table D) : Table (D ⊕ D) :=
  fun b r => f b (univ.filter fun i => Sum.inl i ∈ r ∧ Sum.inr i ∈ r)

/-- `F_G^*(x, X, Y) = F_G(x, X ∧ Y)`. -/
def maskedEdgeOr {V D : Type} [Fintype D] (S : V → Finset D) (E : Finset (Finset V)) :
    Table (D ⊕ D) :=
  maskTable (edgeOr S E)

private theorem proper_union_card_le {r : ℕ} {η : Bool} {B₁ B₂ : Finset (Vertex r η)}
    (h1 : ∀ c, (B₁.filter fun u => colour u = c).card ≤ 1)
    (h2 : ∀ c, (B₂.filter fun u => colour u = c).card ≤ 1) :
    ∀ c, ((B₁ ∪ B₂).filter fun u => colour u = c).card ≤ 2 := by
  intro c
  rw [filter_union]
  exact (card_union_le _ _).trans (Nat.add_le_add (h1 c) (h2 c))

private theorem proper_edge_colour_le {r : ℕ} {η : Bool} {E : Finset (Finset (Vertex r η))}
    (hp : Proper E) {e : Finset (Vertex r η)} (he : e ∈ E) (c : Fin 4) :
    (e.filter fun u => colour u = c).card ≤ 1 := by
  refine card_le_one.mpr fun u hu v hv => ?_
  by_contra hne
  exact hp e he u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 hne
    ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)

private theorem edge_subset_sep2 {r : ℕ} {η : Bool} {D : Type} {S : Vertex r η → Finset D}
    (hs : Sep2 S) {e t : Finset (Vertex r η)}
    (ht : ∀ c, (t.filter fun u => colour u = c).card ≤ 2)
    (h : e.biUnion S ⊆ t.biUnion S) : e ⊆ t := by
  intro v hv
  by_contra hvt
  exact hs v t ht hvt ((subset_biUnion_of_mem S hv).trans h)

/-- Pair test: evaluating `F_G(true, U_u ∪ U_v)` recovers whether `{u, v} ∈ E`. -/
theorem edgeOr_pair_test {r : ℕ} {η : Bool} {D : Type} {S : Vertex r η → Finset D}
    (hs : Sep2 S) {E : Finset (Finset (Vertex r η))} (hg : Graph E)
    {u v : Vertex r η} (huv : colour u ≠ colour v) :
    edgeOr S E true (S u ∪ S v) ↔ {u, v} ∈ E := by
  constructor
  · rintro ⟨_, e, he, hsub⟩
    have hpair : S u ∪ S v = ({u, v} : Finset (Vertex r η)).biUnion S := by simp
    rw [hpair] at hsub
    have hcol : ∀ c, (({u, v} : Finset (Vertex r η)).filter fun w => colour w = c).card ≤ 2 := by
      intro c
      exact (card_filter_le _ _).trans card_le_two
    have hesub : e ⊆ {u, v} := edge_subset_sep2 hs hcol hsub
    have hne : u ≠ v := fun h => huv (congrArg colour h)
    have heq : e = {u, v} := eq_of_subset_of_card_le hesub
      (by rw [card_pair hne, hg e he])
    rwa [← heq]
  · intro hmem
    exact ⟨rfl, {u, v}, hmem, by simp⟩

/-- `F_G` uniquely determines the properly coloured simple graph `G`. -/
theorem edgeOr_injective {r : ℕ} {η : Bool} {D : Type} {S : Vertex r η → Finset D}
    (hs : Sep2 S) {E₁ E₂ : Finset (Finset (Vertex r η))}
    (hg₁ : Graph E₁) (hp₁ : Proper E₁) (hg₂ : Graph E₂) (hp₂ : Proper E₂)
    (heq : edgeOr S E₁ = edgeOr S E₂) : E₁ = E₂ := by
  ext e
  constructor <;> intro he
  · obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (hg₁ e he)
    have hcol : colour u ≠ colour v := hp₁ _ he u (by simp) v (by simp) huv
    rw [← edgeOr_pair_test hs hg₂ hcol, ← heq, edgeOr_pair_test hs hg₁ hcol]
    exact he
  · obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (hg₂ e he)
    have hcol : colour u ≠ colour v := hp₂ _ he u (by simp) v (by simp) huv
    rw [← edgeOr_pair_test hs hg₁ hcol, heq, edgeOr_pair_test hs hg₂ hcol]
    exact he

/-- Setting `Y` to all ones in `F_G^*` recovers `F_G`. -/
theorem maskedEdgeOr_allOnes {V D : Type} [Fintype D] (S : V → Finset D)
    (E : Finset (Finset V)) (b : Bool) (X : Finset D) :
    maskedEdgeOr S E b (X.image (Sum.inl (β := D)) ∪ univ.image (Sum.inr (α := D))) ↔
      edgeOr S E b X := by
  have hfilt : (univ.filter fun i : D =>
      (Sum.inl i : D ⊕ D) ∈ X.image Sum.inl ∪ univ.image Sum.inr ∧
      (Sum.inr i : D ⊕ D) ∈ X.image Sum.inl ∪ univ.image Sum.inr) = X := by
    ext i; simp
  simp only [maskedEdgeOr, maskTable, hfilt]

/-- `F_G^*` also uniquely determines the properly coloured simple graph `G`. -/
theorem maskedEdgeOr_injective {r : ℕ} {η : Bool} {D : Type} [Fintype D]
    {S : Vertex r η → Finset D} (hs : Sep2 S)
    {E₁ E₂ : Finset (Finset (Vertex r η))}
    (hg₁ : Graph E₁) (hp₁ : Proper E₁) (hg₂ : Graph E₂) (hp₂ : Proper E₂)
    (heq : maskedEdgeOr S E₁ = maskedEdgeOr S E₂) : E₁ = E₂ := by
  apply edgeOr_injective hs hg₁ hp₁ hg₂ hp₂
  funext b X
  exact propext ((maskedEdgeOr_allOnes S E₁ b X).symm.trans
    ((Iff.of_eq (congrFun (congrFun heq b) _)).trans (maskedEdgeOr_allOnes S E₂ b X)))

/-- Fixing `Y` to `e.biUnion S` in `F_G^*` yields the single edge column `edge S e`. -/
theorem maskedEdgeOr_cofactor {r : ℕ} {η : Bool} {D : Type} [Fintype D]
    {S : Vertex r η → Finset D} (hs : Sep2 S)
    {E : Finset (Finset (Vertex r η))} (hg : Graph E) (hp : Proper E)
    {e : Finset (Vertex r η)} (he : e ∈ E) (b : Bool) (X : Finset D) :
    maskedEdgeOr S E b (X.image (Sum.inl (β := D)) ∪ (e.biUnion S).image (Sum.inr (α := D))) ↔
      edge S e b X := by
  have hfilt : (univ.filter fun i : D =>
      (Sum.inl i : D ⊕ D) ∈ X.image Sum.inl ∪ (e.biUnion S).image Sum.inr ∧
      (Sum.inr i : D ⊕ D) ∈ X.image Sum.inl ∪ (e.biUnion S).image Sum.inr) = X ∩ e.biUnion S := by
    ext i; simp
  simp only [maskedEdgeOr, maskTable, edgeOr, edge, both, guard, mono, hfilt]
  constructor
  · rintro ⟨rfl, t, ht, hsub⟩
    have hte : t ⊆ e := edge_subset_sep2 hs
      (fun c => (proper_edge_colour_le hp he c).trans (by norm_num))
      (hsub.trans inter_subset_right)
    have heq : t = e := eq_of_subset_of_card_le hte (by rw [hg t ht, hg e he])
    subst heq
    exact ⟨rfl, hsub.trans inter_subset_left⟩
  · rintro ⟨rfl, hsub⟩
    exact ⟨rfl, e, he, subset_inter hsub Subset.rfl⟩

/-! ### Joint Cost Identity `J = m + τ(G)` under `Sep2` + `Proper` -/

private def Above2 {V D : Type} (S : V → Finset D) (q : Table D) (e : Finset V) : Prop :=
  ∀ b r, edge S e b r → q b r

private def Owns2 {V D : Type} (S : V → Finset D) (q : Table D) (e : Finset V) : Prop :=
  (q true (e.biUnion S) ∧ ∀ b r, q b r → edge S e b r) ∨ q = neg (edge S e)

private def Common2 {V D : Type} (S : V → Finset D) (E : Finset (Finset V))
    (q : Table D) (v : V) : Prop :=
  ∀ t ∈ E, Above2 S q t ∨ Owns2 S q t → v ∈ t

private def Paid2 {V D : Type} (S : V → Finset D) (A : Finset (Finset D))
    (E : Finset (Finset V)) (W : Finset (Table D)) (e : Finset V) : Prop :=
  ∃ q ∈ W \ targets S A E, (Above2 S q e ∨ Owns2 S q e) ∧ ∃ v, Common2 S E q v

private def Avoids2 {r : ℕ} {η : Bool} {D : Type} (S : Vertex r η → Finset D)
    (q : Table D) (v : Vertex r η) : Prop :=
  ∃ B : Finset (Vertex r η), (∀ c, (B.filter fun u => colour u = c).card ≤ 1) ∧
    v ∉ B ∧ ∀ r, B.biUnion S ⊆ r → q true r

theorem count_targets_sep2 {r : ℕ} {η : Bool} {D : Type} {S : Vertex r η → Finset D}
    (hs : Sep2 S) {E : Finset (Finset (Vertex r η))} (hg : Graph E) (hp : Proper E)
    (A : Finset (Finset D)) : (targets S A E).card = A.card + E.card := by
  have hm : Function.Injective (mono (D := D)) := by
    intro a b h
    exact Subset.antisymm (by change mono a true b; rw [h]; exact Subset.rfl)
      (by change mono b true a; rw [← h]; exact Subset.rfl)
  have hi : Set.InjOn (edge S) E := by
    intro e he t ht h
    have hsub : edge S e true (t.biUnion S) := by rw [h]; exact ⟨rfl, Subset.rfl⟩
    exact eq_of_subset_of_card_le
      (edge_subset_sep2 hs (fun c => (proper_edge_colour_le hp ht c).trans (by norm_num)) hsub.2)
      (by rw [hg t ht, hg e he])
  have hd : Disjoint (A.image mono) (E.image (edge S)) := by
    refine disjoint_left.mpr fun f hf hf' => ?_
    obtain ⟨a, _, rfl⟩ := mem_image.mp hf
    obtain ⟨t, _, ht⟩ := mem_image.mp hf'
    have h : edge S t false a := by rw [ht]; exact Subset.rfl
    exact Bool.false_ne_true h.1
  rw [targets, card_union_of_disjoint hd, card_image_of_injective _ hm, card_image_iff.mpr hi]

/-- Lower bound `A.card + E.card + τ(G) ≤ W.card` for properly coloured graphs under `Sep2`. -/
theorem charge_sep2 {r : ℕ} {η : Bool} {D : Type} {S : Vertex r η → Finset D}
    {A : Finset (Finset D)} {E : Finset (Finset (Vertex r η))} {W : Finset (Table D)}
    (hs : Sep2 S) (hg : Graph E) (hp : Proper E) (ha : Dictionary S A)
    (steps : ∀ f ∈ W, Step (W.erase f) f) (hout : targets S A E ⊆ W) :
    ∃ C : Finset (Vertex r η), Cover E C ∧ A.card + E.card + C.card ≤ W.card := by
  have edge_eq : ∀ {e t}, e ∈ E → t ∈ E → edge S e true (t.biUnion S) → e = t := by
    intro e t he ht h
    exact eq_of_subset_of_card_le
      (edge_subset_sep2 hs (fun c => (proper_edge_colour_le hp ht c).trans (by norm_num)) h.2)
      (by rw [hg t ht, hg e he])
  have owns_unique : ∀ {e t q}, e ∈ E → Owns2 S q e → t ∈ E →
      (Above2 S q t ∨ Owns2 S q t) → e = t := by
    intro e t q he ho ht h
    rcases ho with ⟨_, hq⟩ | rfl
    · rcases h with hA | ⟨htq, _⟩ | hneg
      · exact edge_eq he ht (hq _ _ (hA _ _ ⟨rfl, Subset.rfl⟩))
      · exact edge_eq he ht (hq _ _ htq)
      · have hf : q false ∅ := by rw [hneg]; exact fun hf => Bool.false_ne_true hf.1
        exact (Bool.false_ne_true (hq _ _ hf).1).elim
    · rcases h with hA | ⟨_, hq⟩ | hneg
      · exact (hA true (t.biUnion S ∪ e.biUnion S) ⟨rfl, subset_union_left⟩
          ⟨rfl, subset_union_right⟩).elim
      · exact (Bool.false_ne_true (hq false ∅ (fun hf => Bool.false_ne_true hf.1)).1).elim
      · apply edge_eq he ht
        by_contra hn
        change neg (edge S e) true (t.biUnion S) at hn
        rw [hneg] at hn
        exact hn ⟨rfl, Subset.rfl⟩
  have parent_cases : ∀ {e q}, Has (W.erase (edge S e)) q →
      q ∈ W \ targets S A E ∨ (∃ t ∈ E, t ≠ e ∧ q = edge S t) ∨ q = guard D ∨
        ((q true (e.biUnion S) ↔ q false (e.biUnion S)) ∧
          (q true (e.biUnion S) → ∃ w, ∀ rr, S w ⊆ rr → q true rr)) := by
    intro e q hq
    rcases hq with hfree | hw
    · right; right
      rcases hfree with rfl | ⟨i, rfl⟩
      · exact .inl rfl
      · refine .inr ⟨Iff.rfl, fun h => ?_⟩
        obtain ⟨w, _, hw⟩ := mem_biUnion.mp (singleton_subset_iff.mp h)
        exact ⟨w, fun _ hr => singleton_subset_iff.mpr (hr hw)⟩
    · obtain ⟨hne, hw⟩ := mem_erase.mp hw
      by_cases ht : q ∈ targets S A E
      · right
        rcases mem_union.mp ht with h | h
        · obtain ⟨a, haA, rfl⟩ := mem_image.mp h
          obtain ⟨w, hw⟩ := ha.localize a haA
          exact .inr (.inr ⟨Iff.rfl, fun _ => ⟨w, fun _ hr => hw.trans hr⟩⟩)
        · obtain ⟨t, htE, rfl⟩ := mem_image.mp h
          exact .inl ⟨t, htE, fun h => hne (congrArg (edge S) h), rfl⟩
      · exact .inl (mem_sdiff.mpr ⟨hw, ht⟩)
  have paid_owner : ∀ {e q}, e ∈ E → Has (W.erase (edge S e)) q →
      Owns2 S q e → Paid2 S A E W e := by
    intro e q he hqp ho
    obtain ⟨v, hv⟩ := card_pos.mp (by rw [hg e he]; decide : 0 < e.card)
    rcases parent_cases hqp with h | ⟨t, ht, hne, rfl⟩ | rfl | ⟨hd, _⟩
    · refine ⟨q, h, .inr ho, v, fun t ht hq => ?_⟩
      rwa [← owns_unique he ho ht hq]
    · exact (hne (owns_unique he ho ht (.inl fun _ _ h => h)).symm).elim
    · exfalso
      rcases ho with ⟨_, hq⟩ | hneg
      · have h := edge_subset_sep2 hs (t := ∅) (by simp) (hq true _ rfl).2 hv
        exact notMem_empty v h
      · have h : guard D true (e.biUnion S) := rfl
        rw [hneg] at h
        exact h ⟨rfl, Subset.rfl⟩
    · exfalso
      rcases ho with ⟨ht, hq⟩ | rfl
      · exact Bool.false_ne_true (hq _ _ (hd.mp ht)).1
      · exact (hd.mpr (fun h => Bool.false_ne_true h.1)) ⟨rfl, Subset.rfl⟩
  have and_parent : ∀ {e q}, e ∈ E → ¬ Paid2 S A E W e → Has (W.erase (edge S e)) q →
      Above2 S q e → (∃ v ∈ e, Avoids2 S q v) ∧
        (q false (e.biUnion S) ∨ ∀ v ∈ e, Avoids2 S q v) := by
    intro e q he hn hqp hu
    suffices (∀ v ∈ e, Avoids2 S q v) ∨ (q false (e.biUnion S) ∧ ∃ v ∈ e, Avoids2 S q v) by
      rcases this with h | ⟨hf, h⟩
      · obtain ⟨v, hv⟩ := card_pos.mp (by rw [hg e he]; decide : 0 < e.card)
        exact ⟨⟨v, hv, h v hv⟩, .inr h⟩
      · exact ⟨h, .inl hf⟩
    rcases parent_cases hqp with h | ⟨t, ht, hne, rfl⟩ | rfl | ⟨hd, hl⟩
    · left
      intro v hv
      by_contra hbad
      apply hn
      refine ⟨q, h, .inl hu, v, fun t ht hq => ?_⟩
      rcases hq with hq | ho
      · by_contra hvt
        exact hbad ⟨t, proper_edge_colour_le hp ht, hvt, fun rr hrr => hq true rr ⟨rfl, hrr⟩⟩
      · rwa [owns_unique ht ho he (.inl hu)]
    · exact (hne (edge_eq ht he (hu _ _ ⟨rfl, Subset.rfl⟩))).elim
    · exact .inl fun v _ => ⟨∅, by simp, notMem_empty v, fun _ _ => rfl⟩
    · have h := hu _ _ ⟨rfl, Subset.rfl⟩
      obtain ⟨w, hw⟩ := hl h
      obtain ⟨v, hv, hvw⟩ := exists_mem_ne (s := e) (by rw [hg e he]; decide) w
      refine .inr ⟨hd.mp h, v, hv, {w}, fun c => (card_filter_le _ _).trans (by simp),
        by simpa using hvw, ?_⟩
      simpa only [singleton_biUnion] using hw
  have paid_step_aux : ∀ {e f}, e ∈ E → Step (W.erase (edge S e)) f → f = edge S e →
      Paid2 S A E W e := by
    intro e f he hstep hf
    cases hstep with
    | @conj p q hpp hqp =>
      by_contra hn
      have hr : ∀ b rr, p b rr ∧ q b rr ↔ edge S e b rr := fun b rr =>
        Iff.of_eq (congrFun (congrFun hf b) rr)
      obtain ⟨hp1, hp2⟩ := and_parent he hn hpp (fun b rr h => ((hr b rr).mpr h).1)
      obtain ⟨hq1, hq2⟩ := and_parent he hn hqp (fun b rr h => ((hr b rr).mpr h).2)
      have hav : ∃ v ∈ e, Avoids2 S p v ∧ Avoids2 S q v := by
        rcases hp2 with hp' | hp'
        · rcases hq2 with hq' | hq'
          · exact (Bool.false_ne_true ((hr _ _).mp ⟨hp', hq'⟩).1).elim
          · obtain ⟨v, hv, h⟩ := hp1
            exact ⟨v, hv, h, hq' v hv⟩
        · obtain ⟨v, hv, h⟩ := hq1
          exact ⟨v, hv, hp' v hv, h⟩
      obtain ⟨v, hv, ⟨B, hB, hvB, hpB⟩, ⟨C, hC, hvC, hqC⟩⟩ := hav
      apply notMem_union.mpr ⟨hvB, hvC⟩
      refine edge_subset_sep2 hs (proper_union_card_le hB hC)
        ((hr _ _).mp ⟨hpB _ (biUnion_subset_biUnion_of_subset_left S subset_union_left),
          hqC _ (biUnion_subset_biUnion_of_subset_left S subset_union_right)⟩).2 hv
    | @disj p q hpp hqp =>
      have hr : ∀ b rr, p b rr ∨ q b rr ↔ edge S e b rr := fun b rr =>
        Iff.of_eq (congrFun (congrFun hf b) rr)
      rcases (hr _ _).mpr ⟨rfl, Subset.rfl⟩ with h | h
      · exact paid_owner he hpp (.inl ⟨h, fun b rr h' => (hr b rr).mp (.inl h')⟩)
      · exact paid_owner he hqp (.inl ⟨h, fun b rr h' => (hr b rr).mp (.inr h')⟩)
    | @inv p hpp =>
      apply paid_owner he hpp
      right; rw [← hf]; funext b rr; exact propext not_not.symm
  have paid_step : ∀ {e}, e ∈ E → Paid2 S A E W e := fun he =>
    paid_step_aux he (steps _ (hout (mem_union_right _ (mem_image_of_mem (edge S) he)))) rfl
  let U := (W \ targets S A E).filter fun q => ∃ v, Common2 S E q v
  have choices (q : ↥U) : ∃ v, Common2 S E q.val v := (mem_filter.mp q.property).2
  let pick (q : ↥U) := Classical.choose (choices q)
  refine ⟨U.attach.image pick, ?_, ?_⟩
  · intro e he
    obtain ⟨q, hq, huse, hc⟩ := paid_step he
    let x : ↥U := ⟨q, mem_filter.mpr ⟨hq, hc⟩⟩
    exact ⟨pick x, Classical.choose_spec (choices x) e he huse,
      mem_image_of_mem pick (mem_attach U x)⟩
  · have hcard : (U.attach.image pick).card ≤ (W \ targets S A E).card :=
      card_image_le.trans ((card_attach).le.trans (card_filter_le _ _))
    have hcount := card_sdiff_add_card_eq_card hout
    rw [count_targets_sep2 hs hg hp] at hcount
    omega

/-- Upper bound `Fits (targets S A E) (A.card + E.card + C.card)` when `Sep2 S`. -/
theorem synthesize_sep2 {r : ℕ} {η : Bool} {D : Type} {S : Vertex r η → Finset D}
    {A : Finset (Finset D)} {E : Finset (Finset (Vertex r η))} {C : Finset (Vertex r η)}
    (hs : Sep2 S) (hg : Graph E) (ha : Dictionary S A) (hc : Cover E C) :
    Fits (targets S A E) (A.card + E.card + C.card) := by
  have hne : ∀ v, S v ≠ ∅ := by
    intro v h
    apply hs v ∅ (by simp) (by simp)
    rw [h]; exact empty_subset _
  have tiny : ∀ {s : Finset D}, s ≠ ∅ → s.card ≤ 1 → Free (mono s) := by
    intro s he h1
    obtain ⟨i, hi⟩ := card_eq_one.mp (le_antisymm h1 (card_pos.mpr (nonempty_iff_ne_empty.mpr he)))
    exact .inr ⟨i, by rw [hi]⟩
  have mono_union : ∀ a b : Finset D, mono (a ∪ b) = both (mono a) (mono b) := by
    intro a b; funext x rr; exact propext union_subset_iff
  have sched : ∀ B : Finset (Finset D),
      (∀ a ∈ B, ∃ b c : Finset D, b ∪ c = a ∧ b.card < a.card ∧ c.card < a.card ∧
        (b.card ≤ 1 ∨ b ∈ B) ∧ (c.card ≤ 1 ∨ c ∈ B)) →
      ∃ l : List (Table D), Program l ∧ l.length = B.card ∧ ∀ a ∈ B, mono a ∈ l.toFinset := by
    intro B
    induction B using Finset.strongInductionOn with
    | _ B ih =>
      intro h
      rcases B.eq_empty_or_nonempty with rfl | hn
      · exact ⟨[], .nil, by simp⟩
      obtain ⟨a, haB, hm⟩ := exists_max_image B Finset.card hn
      have keep {s : Finset D} (hsa : s.card < a.card) (hb : s.card ≤ 1 ∨ s ∈ B) :
          s.card ≤ 1 ∨ s ∈ B.erase a :=
        hb.imp_right fun hh => mem_erase.mpr ⟨ne_of_apply_ne Finset.card hsa.ne, hh⟩
      obtain ⟨l, hl, len, haveB⟩ := ih (B.erase a) (erase_ssubset haB) (by
        intro t ht
        obtain ⟨b, c, he, hb, hc', mb, mc⟩ := h t (mem_erase.mp ht).2
        exact ⟨b, c, he, hb, hc', keep (hb.trans_le (hm t (mem_erase.mp ht).2)) mb,
          keep (hc'.trans_le (hm t (mem_erase.mp ht).2)) mc⟩)
      have avail {s : Finset D} (ne : s ≠ ∅) (hh : s.card ≤ 1 ∨ s ∈ B.erase a) :
          Has l.toFinset (mono s) := hh.imp (tiny ne) (haveB s)
      refine ⟨mono a :: l, .cons hl ?_, ?_, ?_⟩
      · obtain ⟨b, c, he, hb, hc', mb, mc⟩ := h a haB
        have nb : b ≠ ∅ := fun hz => by rw [hz, empty_union] at he; exact hc'.ne (congrArg card he)
        have nc : c ≠ ∅ := fun hz => by rw [hz, union_empty] at he; exact hb.ne (congrArg card he)
        rw [← he, mono_union]
        exact .conj (avail nb (keep hb mb)) (avail nc (keep hc' mc))
      · rw [List.length_cons, len, card_erase_add_one haB]
      · intro s hsm
        rw [List.toFinset_cons, mem_insert]
        by_cases eq : s = a
        · exact .inl (by rw [eq])
        · exact .inr (haveB _ (mem_erase.mpr ⟨eq, hsm⟩))
  have batch : ∀ {I : Type} (B : Finset I) (t : I → Table D) {l : List (Table D)},
      Program l → (∀ i ∈ B, Step l.toFinset (t i)) →
      ∃ p : List (Table D), Program p ∧ p.length = l.length + B.card ∧
        l.toFinset ⊆ p.toFinset ∧ ∀ i ∈ B, t i ∈ p.toFinset := by
    intro I B t l hl h
    induction B using Finset.induction_on with
    | empty => exact ⟨l, hl, by simp⟩
    | @insert i B hi ih =>
      obtain ⟨p, hp, lp, sub, prev⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
      refine ⟨t i :: p, .cons hp ((h i (mem_insert_self ..)).mono sub), ?_, ?_, ?_⟩
      · simp [lp, hi, add_assoc]
      · exact sub.trans (by simp)
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · simp
        · rw [List.toFinset_cons]; exact mem_insert_of_mem (prev j hj)
  obtain ⟨l, hl, len, aux⟩ := sched A ha.split
  have data (v : Vertex r η) : Has l.toFinset (mono (S v)) :=
    (ha.complete v).imp (tiny (hne v)) (aux _)
  obtain ⟨p, hp, lp, sub, stars⟩ := batch C (star S) hl fun v _ =>
    Step.conj (.inl (.inl rfl)) (data v)
  have mk (e) (he : e ∈ E) : Step p.toFinset (edge S e) := by
    obtain ⟨v, hv, cv⟩ := hc e he
    obtain ⟨w, hw⟩ := card_eq_one.mp (show (e.erase v).card = 1 by
      rw [card_erase_of_mem hv, hg e he])
    have eq : edge S e = both (star S v) (mono (S w)) := by
      have huu : e.biUnion S = S v ∪ S w := by
        conv => lhs; arg 1; rw [← insert_erase hv, hw]
        simp
      unfold edge star
      rw [huu, mono_union]
      funext b rr; exact propext and_assoc.symm
    rw [eq]
    exact .conj (.inr (stars v cv)) ((data w).mono sub)
  obtain ⟨q, hq, lq, sub2, edges⟩ := batch E (edge S) hp mk
  refine ⟨q, hq, by omega, fun f hf => ?_⟩
  rcases mem_union.mp hf with hA | hE
  · obtain ⟨a, haA, rfl⟩ := mem_image.mp hA
    exact .inr (sub2 (sub (aux a haA)))
  · obtain ⟨e, heE, rfl⟩ := mem_image.mp hE
    exact .inr (edges e heE)

/-- Joint cost identity `J = m + τ(G)` for properly coloured simple graphs under `Sep2`. -/
theorem joint_cost_sep2 {r : ℕ} {η : Bool} {D : Type} {S : Vertex r η → Finset D}
    {A : Finset (Finset D)} {E : Finset (Finset (Vertex r η))}
    (hs : Sep2 S) (hg : Graph E) (hp : Proper E) (ha : Dictionary S A) (s : ℕ) :
    Fits (targets S A E) s ↔ ∃ C, Cover E C ∧ A.card + E.card + C.card ≤ s := by
  constructor
  · rintro ⟨l, prog, len, has⟩
    have hout : targets S A E ⊆ l.toFinset := by
      intro f hf
      rcases has f hf with hfree | hmem
      · exfalso
        rcases mem_union.mp hf with hA | hE
        · obtain ⟨a, haA, rfl⟩ := mem_image.mp hA
          rcases hfree with h | ⟨i, h⟩
          · have : mono a false a := Subset.rfl
            rw [h] at this; exact Bool.false_ne_true this
          · have h1 : a = {i} := Subset.antisymm
              (by change mono a true {i}; rw [h]; exact Subset.rfl)
              (by change mono {i} true a; rw [← h]; exact Subset.rfl)
            have := ha.small a haA
            rw [h1, card_singleton] at this; omega
        · obtain ⟨e, heE, rfl⟩ := mem_image.mp hE
          rcases hfree with h | ⟨i, h⟩
          · obtain ⟨v, hv⟩ := card_pos.mp (by rw [hg e heE]; decide : 0 < e.card)
            have : edge S e true ∅ := by rw [h]; rfl
            exact hs v ∅ (by simp) (by simp) ((subset_biUnion_of_mem S hv).trans this.2)
          · have : edge S e false {i} := by rw [h]; exact Subset.rfl
            exact Bool.false_ne_true this.1
      · exact hmem
    obtain ⟨C, hC, hle⟩ := charge_sep2 hs hg hp ha prog.parents hout
    exact ⟨C, hC, hle.trans ((List.toFinset_card_le l).trans len)⟩
  · rintro ⟨C, hC, hle⟩
    obtain ⟨l, prog, len, has⟩ := synthesize_sep2 hs hg ha hC
    exact ⟨l, prog, len.trans hle, has⟩

/-! ### Single-Output Upper Bounds: `C(F_G) ≤ J` and `C(F_G^*) ≤ J + O(log n)` -/

private theorem disj_finset {D : Type} {I : Type} (B : Finset I) (hB : B.Nonempty)
    (t : I → Table D) {l : List (Table D)} (hl : Program l)
    (ht : ∀ i ∈ B, Has l.toFinset (t i)) :
    ∃ p : List (Table D), Program p ∧ p.length ≤ l.length + (B.card - 1) ∧
      l.toFinset ⊆ p.toFinset ∧
      Has p.toFinset (fun b r => ∃ i ∈ B, t i b r) := by
  induction B using Finset.induction_on with
  | empty => exact (not_nonempty_empty hB).elim
  | @insert i B hi ih =>
    rcases B.eq_empty_or_nonempty with rfl | hne
    · refine ⟨l, hl, by simp, Subset.rfl, ?_⟩
      simpa using ht i (mem_insert_self i ∅)
    · obtain ⟨p, hp, lp, sub, hdisj⟩ := ih hne (fun j hj => ht j (mem_insert_of_mem hj))
      let res : Table D := fun b r => ∃ j ∈ insert i B, t j b r
      have heq : res = either (t i) (fun b r => ∃ j ∈ B, t j b r) := by
        funext b r; simp [res, either]
      refine ⟨res :: p, .cons hp (heq ▸ .disj ((ht i (mem_insert_self ..)).mono sub) hdisj),
        ?_, sub.trans (by simp), .inr (by simp [res])⟩
      rw [List.length_cons, card_insert_of_notMem hi]
      have := card_pos.mpr hne
      omega

/-- Single-output upper bound `C(F_G) ≤ A.card + E.card + C.card` for any vertex cover `C`. -/
theorem edgeOr_fits_joint {r : ℕ} {η : Bool} {D : Type} {S : Vertex r η → Finset D}
    {A : Finset (Finset D)} {E : Finset (Finset (Vertex r η))} {C : Finset (Vertex r η)}
    (hs : Sep2 S) (hg : Graph E) (ha : Dictionary S A) (hc : Cover E C)
    (hA2 : E = ∅ → 2 ≤ A.card) :
    Fits {edgeOr S E} (A.card + E.card + C.card) := by
  rcases E.eq_empty_or_nonempty with rfl | hEne
  · have h2 := hA2 rfl
    have heq : edgeOr S (∅ : Finset (Finset (Vertex r η))) =
        both (guard D) (neg (guard D)) := by
      funext b rr; simp [edgeOr, both, guard, neg]
    refine ⟨[both (guard D) (neg (guard D)), neg (guard D)],
      .cons (.cons .nil (.inv (.inl (.inl rfl)))) (.conj (.inl (.inl rfl)) (.inr (by simp))),
      by simp; omega, ?_⟩
    intro f hf
    rw [mem_singleton.mp hf, heq]
    exact .inr (by simp)
  have hne : ∀ v, S v ≠ ∅ := fun v h =>
    hs v ∅ (by simp) (by simp) (by rw [h]; exact empty_subset _)
  have tiny : ∀ {s : Finset D}, s ≠ ∅ → s.card ≤ 1 → Free (mono s) := by
    intro s he h1
    obtain ⟨i, hi⟩ := card_eq_one.mp (le_antisymm h1 (card_pos.mpr (nonempty_iff_ne_empty.mpr he)))
    exact .inr ⟨i, by rw [hi]⟩
  have mono_union : ∀ a b : Finset D, mono (a ∪ b) = both (mono a) (mono b) := by
    intro a b; funext x rr; exact propext union_subset_iff
  have sched : ∀ B : Finset (Finset D),
      (∀ a ∈ B, ∃ b c : Finset D, b ∪ c = a ∧ b.card < a.card ∧ c.card < a.card ∧
        (b.card ≤ 1 ∨ b ∈ B) ∧ (c.card ≤ 1 ∨ c ∈ B)) →
      ∃ l : List (Table D), Program l ∧ l.length = B.card ∧ ∀ a ∈ B, mono a ∈ l.toFinset := by
    intro B
    induction B using Finset.strongInductionOn with
    | _ B ih =>
      intro h
      rcases B.eq_empty_or_nonempty with rfl | hn
      · exact ⟨[], .nil, by simp⟩
      obtain ⟨a, haB, hm⟩ := exists_max_image B Finset.card hn
      have keep {s : Finset D} (hsa : s.card < a.card) (hb : s.card ≤ 1 ∨ s ∈ B) :
          s.card ≤ 1 ∨ s ∈ B.erase a :=
        hb.imp_right fun hh => mem_erase.mpr ⟨ne_of_apply_ne Finset.card hsa.ne, hh⟩
      obtain ⟨l, hl, len, haveB⟩ := ih (B.erase a) (erase_ssubset haB) (by
        intro t ht
        obtain ⟨b, c, he, hb, hc', mb, mc⟩ := h t (mem_erase.mp ht).2
        exact ⟨b, c, he, hb, hc', keep (hb.trans_le (hm t (mem_erase.mp ht).2)) mb,
          keep (hc'.trans_le (hm t (mem_erase.mp ht).2)) mc⟩)
      have avail {s : Finset D} (ne : s ≠ ∅) (hh : s.card ≤ 1 ∨ s ∈ B.erase a) :
          Has l.toFinset (mono s) := hh.imp (tiny ne) (haveB s)
      refine ⟨mono a :: l, .cons hl ?_, ?_, ?_⟩
      · obtain ⟨b, c, he, hb, hc', mb, mc⟩ := h a haB
        have nb : b ≠ ∅ := fun hz => by rw [hz, empty_union] at he; exact hc'.ne (congrArg card he)
        have nc : c ≠ ∅ := fun hz => by rw [hz, union_empty] at he; exact hb.ne (congrArg card he)
        rw [← he, mono_union]
        exact .conj (avail nb (keep hb mb)) (avail nc (keep hc' mc))
      · rw [List.length_cons, len, card_erase_add_one haB]
      · intro s hsm
        rw [List.toFinset_cons, mem_insert]
        by_cases eq : s = a
        · exact .inl (by rw [eq])
        · exact .inr (haveB _ (mem_erase.mpr ⟨eq, hsm⟩))
  obtain ⟨l₀, hl₀, len₀, aux₀⟩ := sched A ha.split
  have data (v : Vertex r η) : Has l₀.toFinset (mono (S v)) :=
    (ha.complete v).imp (tiny (hne v)) (aux₀ _)
  let e₀ := Classical.choose hEne
  have he₀ : e₀ ∈ E := Classical.choose_spec hEne
  have hv₀ : e₀.Nonempty := card_pos.mp (by rw [hg e₀ he₀]; decide)
  let head (e : Finset (Vertex r η)) : Vertex r η :=
    if h : e ∈ E then Classical.choose (hc e h) else Classical.choose hv₀
  have head_mem : ∀ e (he : e ∈ E), head e ∈ e ∧ head e ∈ C := fun e he => by
    simp only [head, dite_eq_left he]
    exact Classical.choose_spec (hc e he)
  let bucket (v : Vertex r η) : Finset (Finset (Vertex r η)) :=
    E.filter fun e => head e = v
  let active : Finset (Vertex r η) := C.filter fun v => (bucket v).Nonempty
  have hact_ne : active.Nonempty := by
    obtain ⟨e, he⟩ := hEne
    exact ⟨head e, mem_filter.mpr ⟨(head_mem e he).2, ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩⟩⟩
  have hsum_buckets : ∑ v ∈ active, (bucket v).card = E.card := by
    rw [← card_biUnion]
    · congr 1; ext e
      simp only [mem_biUnion, active, bucket, mem_filter]
      constructor
      · rintro ⟨_, _, he, _⟩; exact he
      · intro he
        exact ⟨head e, ⟨(head_mem e he).2, ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩⟩, he, rfl⟩
    · intro u _ v _ huv
      refine disjoint_left.mpr fun e hu hv => huv ?_
      exact (mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2
  let bucketTable (v : Vertex r η) : Table D :=
    fun _ r => ∃ e ∈ bucket v, e.biUnion S ⊆ r
  have build_buckets : ∀ T : Finset (Vertex r η), T ⊆ active →
      ∃ p : List (Table D), Program p ∧
        p.length ≤ l₀.length + ∑ v ∈ T, (bucket v).card ∧
        l₀.toFinset ⊆ p.toFinset ∧
        ∀ v ∈ T, Has p.toFinset (bucketTable v) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; exact ⟨l₀, hl₀, by simp, Subset.rfl, by simp⟩
    | @insert v T hvT ih =>
      intro hsub
      obtain ⟨p, hp, lp, subp, hprev⟩ := ih (Subset.trans (subset_insert _ _) hsub)
      have hv_act : v ∈ active := hsub (mem_insert_self _ _)
      have hbv_ne : (bucket v).Nonempty := (mem_filter.mp hv_act).2
      let other (e : Finset (Vertex r η)) : Vertex r η :=
        if h : (e.erase v).Nonempty then h.choose else v
      have h_other : ∀ e ∈ bucket v, e.biUnion S = S v ∪ S (other e) := by
        intro e he
        have heE : e ∈ E := (mem_filter.mp he).1
        have hve : v ∈ e := by rw [← (mem_filter.mp he).2]; exact (head_mem e heE).1
        have hcard1 : (e.erase v).card = 1 := by rw [card_erase_of_mem hve, hg e heE]
        have hne_er : (e.erase v).Nonempty := card_pos.mp (by omega)
        have her : e.erase v = {other e} := by
          obtain ⟨w, hw⟩ := card_eq_one.mp hcard1
          have hchoose : hne_er.choose = w := mem_singleton.mp (hw ▸ hne_er.choose_spec)
          have hoth : other e = w := by simp only [other, dite_eq_left hne_er, hchoose]
          rw [hoth, hw]
        conv => lhs; arg 1; rw [← insert_erase hve, her]
        simp
      obtain ⟨p₁, hp₁, lp₁, sub₁, hdisj⟩ := disj_finset (bucket v) hbv_ne
        (fun e => mono (S (other e))) hp (fun e _ => (data (other e)).mono subp)
      have hbt_eq : bucketTable v =
          both (mono (S v)) (fun b rr => ∃ e ∈ bucket v, mono (S (other e)) b rr) := by
        funext b rr
        apply propext
        simp only [bucketTable, both, mono]
        constructor
        · rintro ⟨e, he, hsub'⟩
          rw [h_other e he, union_subset_iff] at hsub'
          exact ⟨hsub'.1, e, he, hsub'.2⟩
        · rintro ⟨hv', e, he, ho'⟩
          exact ⟨e, he, by rw [h_other e he, union_subset_iff]; exact ⟨hv', ho'⟩⟩
      refine ⟨bucketTable v :: p₁,
        .cons hp₁ (hbt_eq ▸ .conj ((data v).mono (subp.trans sub₁)) hdisj), ?_,
        subp.trans (sub₁.trans (by simp)), ?_⟩
      · rw [List.length_cons, sum_insert hvT]
        have := card_pos.mpr hbv_ne
        omega
      · intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact .inr (by simp)
        · exact (hprev w hw).mono (sub₁.trans (by simp))
  obtain ⟨p, hp, lp, _, hbuckets⟩ := build_buckets active Subset.rfl
  obtain ⟨q, hq, lq, _, hall⟩ := disj_finset active hact_ne bucketTable hp hbuckets
  have hfinal : edgeOr S E = both (guard D) (fun b rr => ∃ v ∈ active, bucketTable v b rr) := by
    funext b rr
    apply propext
    simp only [edgeOr, both, guard, bucketTable]
    constructor
    · rintro ⟨rfl, e, he, hsub'⟩
      refine ⟨rfl, head e, ?_, e, mem_filter.mpr ⟨he, rfl⟩, hsub'⟩
      exact mem_filter.mpr ⟨(head_mem e he).2, ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩⟩
    · rintro ⟨rfl, v, _, e, he, hsub'⟩
      exact ⟨rfl, e, (mem_filter.mp he).1, hsub'⟩
  refine ⟨edgeOr S E :: q, .cons hq (hfinal ▸ .conj (.inl (.inl rfl)) hall), ?_, ?_⟩
  · rw [List.length_cons]
    have hact_le : active.card ≤ C.card := card_filter_le _ _
    have hact_pos : 1 ≤ active.card := card_pos.mpr hact_ne
    omega
  · intro f hf
    rw [mem_singleton.mp hf]
    exact .inr (by simp)

private theorem maskTable_both {D : Type} [Fintype D] (f₁ f₂ : Table D) :
    maskTable (both f₁ f₂) = both (maskTable f₁) (maskTable f₂) := rfl

private theorem maskTable_either {D : Type} [Fintype D] (f₁ f₂ : Table D) :
    maskTable (either f₁ f₂) = either (maskTable f₁) (maskTable f₂) := rfl

private theorem maskTable_neg {D : Type} [Fintype D] (f₁ : Table D) :
    maskTable (neg f₁) = neg (maskTable f₁) := rfl

private theorem maskTable_step {D : Type} [Fintype D] {U : Finset (Table D)}
    {W : Finset (Table (D ⊕ D))} {g : Table D}
    (hstep : Step U g) (hU : ∀ u, Has U u → Has W (maskTable u)) :
    Step W (maskTable g) := by
  cases hstep with
  | conj a b => rw [maskTable_both]; exact .conj (hU _ a) (hU _ b)
  | disj a b => rw [maskTable_either]; exact .disj (hU _ a) (hU _ b)
  | inv a => rw [maskTable_neg]; exact .inv (hU _ a)

/-- Masking any single-output circuit `f` on `D` adds at most `Fintype.card D` AND gates. -/
theorem maskTable_fits {D : Type} [Fintype D] {f : Table D} {s : ℕ}
    (hf : Fits {f} s) : Fits {maskTable f} (s + Fintype.card D) := by
  obtain ⟨l, prog, len, has⟩ := hf
  let maskBit (i : D) : Table (D ⊕ D) := both (mono {Sum.inl i}) (mono {Sum.inr i})
  have hmaskBit : ∀ i : D, maskBit i = maskTable (mono {i}) := by
    intro i; funext b rr; simp [maskBit, maskTable, both, mono]
  have hbatch : ∀ B : Finset D,
      ∃ p : List (Table (D ⊕ D)), Program p ∧ p.length = B.card ∧
        ∀ i ∈ B, maskBit i ∈ p.toFinset := by
    intro B
    induction B using Finset.induction_on with
    | empty => exact ⟨[], .nil, by simp⟩
    | @insert i B hi ih =>
      obtain ⟨p, hp, lp, hmem⟩ := ih
      refine ⟨maskBit i :: p,
        .cons hp (.conj (.inl (.inr ⟨Sum.inl i, rfl⟩)) (.inl (.inr ⟨Sum.inr i, rfl⟩))),
        by simp [lp, hi], ?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp
      · rw [List.toFinset_cons]; exact mem_insert_of_mem (hmem j hj)
  obtain ⟨p₀, hp₀, lp₀, hmem₀⟩ := hbatch univ
  have replay : ∀ l' : List (Table D), Program l' →
      ∃ q : List (Table (D ⊕ D)), Program q ∧ q.length = l'.length + p₀.length ∧
        p₀.toFinset ⊆ q.toFinset ∧ ∀ g ∈ l'.toFinset, maskTable g ∈ q.toFinset := by
    intro l' hprog
    induction hprog with
    | nil => exact ⟨p₀, hp₀, by simp, Subset.rfl, by simp⟩
    | @cons l' g _ hstep ih =>
      obtain ⟨q, hq, lq, subq, hprev⟩ := ih
      have has_mask : ∀ u, Has l'.toFinset u → Has q.toFinset (maskTable u) := by
        intro u hu
        rcases hu with (rfl | ⟨i, rfl⟩) | hm
        · exact .inl (.inl rfl)
        · exact .inr (subq (by rw [← hmaskBit i]; exact hmem₀ i (mem_univ i)))
        · exact .inr (hprev u hm)
      refine ⟨maskTable g :: q, .cons hq (maskTable_step hstep has_mask),
        by simp [lq, Nat.succ_add], subq.trans (by simp), ?_⟩
      intro u hu
      rw [List.toFinset_cons, mem_insert] at hu ⊢
      rcases hu with rfl | hu
      · exact .inl rfl
      · exact .inr (hprev u hu)
  obtain ⟨q, hq, lq, subq, hprev⟩ := replay l prog
  refine ⟨q, hq, by rw [lq, lp₀, card_univ]; omega, ?_⟩
  intro g hg
  rw [mem_singleton.mp hg]
  rcases has f (mem_singleton_self f) with (rfl | ⟨i, rfl⟩) | hm
  · exact .inl (.inl rfl)
  · exact .inr (subq (by rw [← hmaskBit i]; exact hmem₀ i (mem_univ i)))
  · exact .inr (hprev f hm)

/-! ## Section 2: Exact-Level Connected Properly-4-Coloured Simple Cubic Graphs -/

/-- General graph from a Hamiltonian cycle `pos : Fin n ≃ Vertex r η` and a matching
    involution `σ : Equiv.Perm (Fin n)`. -/
def cycleEdge {r : ℕ} {η : Bool} {n : ℕ} (pos : Fin n ≃ Vertex r η) (i : Fin n) :
    Finset (Vertex r η) :=
  {pos i, pos ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩}

def matchEdge {r : ℕ} {η : Bool} {n : ℕ} (pos : Fin n ≃ Vertex r η)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Vertex r η) :=
  {pos i, pos (σ i)}

def cycleMatchingGraph {r : ℕ} {η : Bool} {n : ℕ} (pos : Fin n ≃ Vertex r η)
    (σ : Equiv.Perm (Fin n)) : Finset (Finset (Vertex r η)) :=
  univ.image (cycleEdge pos) ∪ univ.image (matchEdge pos σ)

/-- Conditions for `σ` to give a simple, cubic, properly 4-coloured graph with `pos`. -/
structure ValidMatching {r : ℕ} {η : Bool} {n : ℕ} (pos : Fin n ≃ Vertex r η)
    (σ : Equiv.Perm (Fin n)) : Prop where
  involution : ∀ i, σ (σ i) = i
  no_fix : ∀ i, σ i ≠ i
  no_next : ∀ i, (σ i).val ≠ (i.val + 1) % n
  no_prev : ∀ i, ((σ i).val + 1) % n ≠ i.val
  proper_match : ∀ i, colour (pos i) ≠ colour (pos (σ i))

theorem cycleMatchingGraph_props {r : ℕ} {η : Bool} {n : ℕ} (hn : 3 ≤ n)
    (pos : Fin n ≃ Vertex r η) (σ : Equiv.Perm (Fin n))
    (hcyc_proper : ∀ i : Fin n,
      colour (pos i) ≠ colour (pos ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (hvm : ValidMatching pos σ) :
    let E := cycleMatchingGraph pos σ
    Graph E ∧ Prism.Connected E ∧ Proper E ∧ (∀ v, #{e ∈ E | v ∈ e} = 3) := by
  intro E
  have hpos : 0 < n := by omega
  let next (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hpos⟩
  let prev (i : Fin n) : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ hpos⟩
  have hnext_ne : ∀ i : Fin n, next i ≠ i := by
    intro i h
    have hv := congrArg Fin.val h
    simp only [next] at hv
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hi : i.val + 1 = n := by omega
      rw [hi, Nat.mod_self] at hv; omega
  have hnext_prev : ∀ i : Fin n, next (prev i) = i := by
    intro i; ext; simp only [next, prev]
    by_cases hi : i.val = 0
    · rw [hi, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
        Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
    · rw [show i.val + n - 1 = n + (i.val - 1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : i.val - 1 < n),
        Nat.sub_add_cancel (by omega : 1 ≤ i.val), Nat.mod_eq_of_lt i.isLt]
  have hprev_next : ∀ i : Fin n, prev (next i) = i := by
    intro i; ext; simp only [next, prev]
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + n - 1 = n + i.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
    · have hi : i.val + 1 = n := by omega
      rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
  have hnext_ne_prev : ∀ i : Fin n, next i ≠ prev i := by
    intro i h
    have hv := congrArg Fin.val h
    simp only [next, prev] at hv
    by_cases hi0 : i.val = 0
    · rw [hi0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hv; omega
    · by_cases hi1 : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hi1, show i.val + n - 1 = n + (i.val - 1) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.val - 1 < n)] at hv; omega
      · have hi : i.val + 1 = n := by omega
        rw [hi, Nat.mod_self, show i.val + n - 1 = n + (i.val - 1) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.val - 1 < n)] at hv; omega
  have hgraph : Graph E := by
    intro e he
    rcases mem_union.mp he with hc | hm
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hc
      exact card_pair (fun h => hnext_ne i (pos.injective h).symm)
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hm
      exact card_pair (fun h => hvm.no_fix i (pos.injective h).symm)
  have hconn : Prism.Connected E := by
    have hstep : ∀ i : Fin n, Prism.Reach E (pos i) (pos (next i)) := fun i =>
      Prism.reach_of_eq_or_edge (.inr (mem_union_left _ (mem_image_of_mem _ (mem_univ i))))
    have hreach0 : ∀ k (hk : k < n), Prism.Reach E (pos ⟨0, hpos⟩) (pos ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => intro _; exact .refl
      | succ k ih =>
        intro hk
        have hstepk := hstep ⟨k, by omega⟩
        have hnxt : next ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
          ext; exact Nat.mod_eq_of_lt hk
        rw [hnxt] at hstepk
        exact (ih (by omega)).trans hstepk
    intro x y
    have hx := hreach0 (pos.symm x).val (pos.symm x).isLt
    have hy := hreach0 (pos.symm y).val (pos.symm y).isLt
    simp only [Fin.eta, Equiv.apply_symm_apply] at hx hy
    exact (Prism.reach_symm hx).trans hy
  have hprop : Proper E := by
    intro e he u hu v hv huv
    rcases mem_union.mp he with hc | hm
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hc
      simp only [cycleEdge, mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · exact hcyc_proper i
      · exact (hcyc_proper i).symm
      · exact (huv rfl).elim
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hm
      simp only [matchEdge, mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · exact hvm.proper_match i
      · exact (hvm.proper_match i).symm
      · exact (huv rfl).elim
  have hcubic : ∀ v, #{e ∈ E | v ∈ e} = 3 := by
    intro v
    obtain ⟨i, rfl⟩ := pos.surjective v
    have hinc : {e ∈ E | pos i ∈ e} =
        {cycleEdge pos i, cycleEdge pos (prev i), matchEdge pos σ i} := by
      ext e
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨he, hi⟩
        rcases mem_union.mp he with hc | hm
        · obtain ⟨j, _, rfl⟩ := mem_image.mp hc
          simp only [cycleEdge, mem_insert, mem_singleton] at hi
          rcases hi with h | h
          · left; rw [pos.injective h]
          · right; left
            have hj : next j = i := pos.injective h.symm
            rw [← hj, hprev_next]
        · obtain ⟨j, _, rfl⟩ := mem_image.mp hm
          simp only [matchEdge, mem_insert, mem_singleton] at hi
          rcases hi with h | h
          · right; right; rw [pos.injective h]
          · right; right
            have hj : σ j = i := pos.injective h.symm
            rw [← hj, matchEdge, matchEdge, hvm.involution, pair_comm]
      · rintro (rfl | rfl | rfl)
        · exact ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ i)), by simp [cycleEdge]⟩
        · refine ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ (prev i))), ?_⟩
          simp only [cycleEdge, mem_insert, mem_singleton]
          right; exact congrArg pos (hnext_prev i).symm
        · exact ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ i)), by simp [matchEdge]⟩
    rw [hinc]
    have h12 : cycleEdge pos i ≠ cycleEdge pos (prev i) := by
      intro h
      have hmem : pos (next i) ∈ cycleEdge pos (prev i) := by
        rw [← h]; simp [cycleEdge, next]
      simp only [cycleEdge, mem_insert, mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact hnext_ne_prev i (pos.injective h1)
      · exact hnext_ne i (pos.injective h2 |>.trans (hnext_prev i))
    have h13 : cycleEdge pos i ≠ matchEdge pos σ i := by
      intro h
      have hmem : pos (σ i) ∈ cycleEdge pos i := by rw [h]; simp [matchEdge]
      simp only [cycleEdge, mem_insert, mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact hvm.no_fix i (pos.injective h1)
      · exact hvm.no_next i (congrArg Fin.val (pos.injective h2))
    have h23 : cycleEdge pos (prev i) ≠ matchEdge pos σ i := by
      intro h
      have hmem : pos (σ i) ∈ cycleEdge pos (prev i) := by rw [h]; simp [matchEdge]
      simp only [cycleEdge, mem_insert, mem_singleton] at hmem
      rcases hmem with h1 | h2
      · have heq : σ i = prev i := pos.injective h1
        have := congrArg (fun x => (next x).val) heq
        simp only [hnext_prev] at this
        exact hvm.no_prev i this
      · exact hvm.no_fix i ((pos.injective h2).trans (hnext_prev i))
    rw [card_insert_of_notMem (by simp [h12, h13]),
      card_insert_of_notMem (by simp [h23]), card_singleton]
  exact ⟨hgraph, hconn, hprop, hcubic⟩

/-- Canonical Hamiltonian cycle ordering `Fin n ≃ Vertex r η`:
    optional 6-vertex part first, then `r` blocks of `0, 1, 2, 3`. -/
def canonPos (r : ℕ) (η : Bool) : Fin (4 * r + if η then 6 else 0) ≃ Vertex r η where
  toFun i :=
    if h : i.val < (if η then 6 else 0) then .inr ⟨i.val, h⟩
    else .inl (⟨(i.val - if η then 6 else 0) / 4, by omega⟩,
               ⟨(i.val - if η then 6 else 0) % 4, Nat.mod_lt _ (by omega)⟩)
  invFun
    | .inr k => ⟨k.val, by omega⟩
    | .inl (j, c) => ⟨(if η then 6 else 0) + 4 * j.val + c.val, by omega⟩
  left_inv i := by
    ext
    by_cases h : i.val < (if η then 6 else 0)
    · simp [h]
    · simp only [dite_eq_right h]
      have := Nat.div_add_mod (i.val - if η then 6 else 0) 4
      omega
  right_inv v := by
    rcases v with ⟨j, c⟩ | k
    · have h : ¬ (if η then 6 else 0) + 4 * j.val + c.val < (if η then 6 else 0) := by omega
      simp only [dite_eq_right h, Sum.inl.injEq, Prod.mk.injEq]
      refine ⟨Fin.ext ?_, Fin.ext ?_⟩
      · change ((if η then 6 else 0) + 4 * j.val + c.val - (if η then 6 else 0)) / 4 = j.val
        omega
      · change ((if η then 6 else 0) + 4 * j.val + c.val - (if η then 6 else 0)) % 4 = c.val
        omega
    · simp [k.isLt]

theorem canonPos_colour {r : ℕ} {η : Bool} (i : Fin (4 * r + if η then 6 else 0)) :
    (colour (canonPos r η i)).val =
      if i.val < (if η then 6 else 0) then
        match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | _ => 3
      else (i.val - if η then 6 else 0) % 4 := by
  by_cases h : i.val < (if η then 6 else 0)
  · simp only [canonPos, Equiv.coe_fn_mk, dite_eq_left h, ite_eq_left h, colour]
    have h6 : i.val < 6 := by cases η <;> simp at h; omega
    interval_cases i.val <;> rfl
  · simp [canonPos, dite_eq_right h, ite_eq_right h, colour]

theorem canonPos_cycle_proper {r : ℕ} {η : Bool} (hr : 1 ≤ r)
    (i : Fin (4 * r + if η then 6 else 0)) :
    colour (canonPos r η i) ≠
      colour (canonPos r η ⟨(i.val + 1) % (4 * r + if η then 6 else 0),
        Nat.mod_lt _ (by omega)⟩) := by
  cases η
  · intro h
    have hv := congrArg Fin.val h
    rw [canonPos_colour, canonPos_colour] at hv
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.not_lt_zero, Nat.sub_zero] at hv
    have hi := i.isLt
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hi
    by_cases hlt : i.val + 1 < 4 * r
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hlast : i.val + 1 = 4 * r := by omega
      rw [hlast, Nat.mod_self] at hv; omega
  · intro h
    have hv := congrArg Fin.val h
    have hc1 := canonPos_colour i
    have hc2 := canonPos_colour (r := r) (η := true)
      ⟨(i.val + 1) % (4 * r + if true then 6 else 0), Nat.mod_lt _ (by omega)⟩
    rw [hc1, hc2] at hv
    clear hc1 hc2 h
    have hv' : (if i.val < 6 then
        match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | _ => 3
      else (i.val - 6) % 4) =
      (if (i.val + 1) % (4 * r + 6) < 6 then
        match (i.val + 1) % (4 * r + 6) with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | _ => 3
      else ((i.val + 1) % (4 * r + 6) - 6) % 4) := hv
    have hi : i.val < 4 * r + 6 := i.isLt
    by_cases h6 : i.val < 6
    · have hlt : i.val + 1 < 4 * r + 6 := by omega
      rw [Nat.mod_eq_of_lt hlt] at hv'
      interval_cases i.val <;> simp at hv'
    · by_cases hlt : i.val + 1 < 4 * r + 6
      · rw [Nat.mod_eq_of_lt hlt, ite_eq_right h6, ite_eq_right (by omega : ¬ i.val + 1 < 6)] at hv'
        omega
      · have hlast : i.val + 1 = 4 * r + 6 := by omega
        have hmod : (i.val + 1) % (4 * r + 6) = 0 := by rw [hlast, Nat.mod_self]
        rw [hmod, ite_eq_right h6, ite_eq_left (by omega : 0 < 6)] at hv'
        norm_num at hv'; omega

/-- Parameters `(e, t, h, s)` for the exact-level construction at cover size `n/2 + D`. -/
def exactParams (r : ℕ) (η : Bool) (D : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let e := min (if η then 1 else 0) D
  let D₀ := D - e
  let t₀ := D₀ / 2
  let h₀ := D₀ % 2
  let s₀ := r - 3 * t₀ - 2 * h₀
  if s₀ = 1 then (e, t₀ - 1, h₀ + 2, 0) else (e, t₀, h₀, s₀)

theorem exactParams_spec {r : ℕ} {η : Bool} {D : ℕ} (hr : 4 ≤ r)
    (hD : D ≤ (4 * r + if η then 6 else 0) / 6) :
    let (e, t, h, s) := exactParams r η D
    e ≤ (if η then 1 else 0) ∧ e ≤ D ∧
    3 * t + 2 * h + s = r ∧ 2 * t + h = D - e ∧ (s = 0 ∨ 2 ≤ s) := by
  unfold exactParams
  dsimp only
  set e := min (if η then 1 else 0) D with he_def
  set D₀ := D - e with hD0_def
  set t₀ := D₀ / 2
  set h₀ := D₀ % 2
  set s₀ := r - 3 * t₀ - 2 * h₀
  have he1 : e ≤ (if η then 1 else 0) := Nat.min_le_left _ _
  have he2 : e ≤ D := Nat.min_le_right _ _
  have hD0 : 3 * D₀ ≤ 2 * r := by
    cases η
    · simp only [Bool.false_eq_true, ↓reduceIte] at hD he_def
      have : e = 0 := by omega
      omega
    · simp only [↓reduceIte] at hD he_def
      by_cases h0 : D = 0
      · omega
      · have : e = 1 := by omega
        omega
  have h3t2h : 3 * t₀ + 2 * h₀ ≤ r := by omega
  by_cases hs1 : s₀ = 1
  · simp only [ite_eq_left hs1]
    have ht0 : 1 ≤ t₀ := by omega
    exact ⟨he1, he2, by omega, by omega, .inl trivial⟩
  · simp only [ite_eq_right hs1]
    exact ⟨he1, he2, by omega, by omega, by omega⟩

/-- The exact-level matching involution on `Fin (4*r + 6*η)` as a natural-number function. -/
def exactMatchFun (r : ℕ) (η : Bool) (D : ℕ) (i : ℕ) : ℕ :=
  let (e, t, h, s) := exactParams r η D
  let b := if η then 6 else 0
  if i < b then
    if e = 0 then
      match i with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | _ => 2
    else
      match i with | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | _ => 3
  else
    let j := i - b
    if j < 12 * t then
      let g := j / 12
      let k := j % 12
      b + 12 * g +
        match k with
        | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | 5 => 3
        | 6 => 8 | 7 => 10 | 8 => 6 | 9 => 11 | 10 => 7 | _ => 9
    else if j < 12 * t + 8 * h then
      let k := (j - 12 * t) % 4
      let blk := (j - 12 * t) / 4
      b + 12 * t + 4 * blk + (if k < 2 then k + 2 else k - 2)
    else
      let rem := j - 12 * t - 8 * h
      let blk := rem / 4
      let c := rem % 4
      if c = 0 then b + 12 * t + 8 * h + 4 * ((blk + 1) % s) + 1
      else if c = 1 then b + 12 * t + 8 * h + 4 * ((blk + s - 1) % s) + 0
      else if c = 2 then b + 12 * t + 8 * h + 4 * ((blk + 1) % s) + 3
      else b + 12 * t + 8 * h + 4 * ((blk + s - 1) % s) + 2

/-- Independent set predicate. -/
def Indep {V : Type} (E : Finset (Finset V)) (I : Finset V) : Prop :=
  ∀ e ∈ E, ¬ e ⊆ I

theorem indep_iff_cover_compl {V : Type} [Fintype V] {E : Finset (Finset V)} (I : Finset V) :
    Indep E I ↔ Cover E Iᶜ := by
  constructor
  · intro h e he
    by_contra hno
    push Not at hno
    refine h e he fun v hv => ?_
    have := hno v hv
    simpa [mem_compl] using this
  · intro h e he hsub
    obtain ⟨v, hv, hvc⟩ := h e he
    exact (mem_compl.mp hvc) (hsub hv)

theorem exactMatchFun_lt {r : ℕ} {η : Bool} {D : ℕ} (hr : 4 ≤ r)
    (hD : D ≤ (4 * r + if η then 6 else 0) / 6) {i : ℕ}
    (hi : i < 4 * r + if η then 6 else 0) :
    exactMatchFun r η D i < 4 * r + if η then 6 else 0 := by
  have hp := exactParams_spec hr hD
  unfold exactMatchFun
  rcases hpar : exactParams r η D with ⟨e, t, h, s⟩
  rw [hpar] at hp
  dsimp only at hp ⊢
  obtain ⟨_, _, hsum, _, hs⟩ := hp
  set b := if η then 6 else 0
  have hb6 : b = 0 ∨ b = 6 := by cases η <;> simp [b]
  change i < 4 * r + b at hi
  change _ < 4 * r + b
  by_cases h1 : i < b
  · rw [ite_eq_left h1]
    have hi6 : i < 6 := by omega
    by_cases he : e = 0
    · rw [ite_eq_left he]; interval_cases i <;> simp <;> omega
    · rw [ite_eq_right he]; interval_cases i <;> simp <;> omega
  · rw [ite_eq_right h1]
    by_cases h2 : i - b < 12 * t
    · rw [ite_eq_left h2]
      have hk : (i - b) % 12 < 12 := Nat.mod_lt _ (by omega)
      have hg : 12 * ((i - b) / 12) + (i - b) % 12 = i - b := Nat.div_add_mod _ _
      interval_cases ((i - b) % 12) <;> simp <;> omega
    · rw [ite_eq_right h2]
      by_cases h3 : i - b < 12 * t + 8 * h
      · rw [ite_eq_left h3]
        have hk : (i - b - 12 * t) % 4 < 4 := Nat.mod_lt _ (by omega)
        have hblk : 4 * ((i - b - 12 * t) / 4) + (i - b - 12 * t) % 4 = i - b - 12 * t :=
          Nat.div_add_mod _ _
        by_cases hk2 : (i - b - 12 * t) % 4 < 2
        · rw [ite_eq_left hk2]; omega
        · rw [ite_eq_right hk2]; omega
      · rw [ite_eq_right h3]
        have hspos : 0 < s := by omega
        have hmod1 := Nat.mod_lt ((i - b - 12 * t - 8 * h) / 4 + 1) hspos
        have hmod2 := Nat.mod_lt ((i - b - 12 * t - 8 * h) / 4 + s - 1) hspos
        split_ifs <;> omega

theorem exactMatchFun_inv {r : ℕ} {η : Bool} {D : ℕ} (hr : 4 ≤ r)
    (hD : D ≤ (4 * r + if η then 6 else 0) / 6) {i : ℕ}
    (hi : i < 4 * r + if η then 6 else 0) :
    exactMatchFun r η D (exactMatchFun r η D i) = i := by
  have hp := exactParams_spec hr hD
  rcases hpar : exactParams r η D with ⟨e, t, h, s⟩
  rw [hpar] at hp
  obtain ⟨_, _, hsum, _, hs⟩ := hp
  set b := if η then 6 else 0
  have hb6 : b = 0 ∨ b = 6 := by cases η <;> simp [b]
  change i < 4 * r + b at hi
  have eval_lt_b : ∀ x, x < b → exactMatchFun r η D x =
      if e = 0 then
        match x with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | _ => 2
      else
        match x with | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | _ => 3 := fun x hx => by
    simp only [exactMatchFun, hpar]; rw [ite_eq_left (by exact hx)]
  have eval_tri : ∀ x, ¬ x < b → x - b < 12 * t → exactMatchFun r η D x =
      b + 12 * ((x - b) / 12) +
        match (x - b) % 12 with
        | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | 5 => 3
        | 6 => 8 | 7 => 10 | 8 => 6 | 9 => 11 | 10 => 7 | _ => 9 := fun x hx1 hx2 => by
    simp only [exactMatchFun, hpar]; rw [ite_eq_right (by exact hx1), ite_eq_left (by exact hx2)]
  have eval_dia : ∀ x, ¬ x < b → ¬ x - b < 12 * t → x - b < 12 * t + 8 * h →
      exactMatchFun r η D x =
      b + 12 * t + 4 * ((x - b - 12 * t) / 4) +
        (if (x - b - 12 * t) % 4 < 2 then (x - b - 12 * t) % 4 + 2 else (x - b - 12 * t) % 4 - 2) :=
    fun x hx1 hx2 hx3 => by
      simp only [exactMatchFun, hpar]
      rw [ite_eq_right (by exact hx1), ite_eq_right (by exact hx2), ite_eq_left (by exact hx3)]
  have eval_suf : ∀ x, ¬ x < b → ¬ x - b < 12 * t → ¬ x - b < 12 * t + 8 * h →
      exactMatchFun r η D x =
      let rem := x - b - 12 * t - 8 * h
      let blk := rem / 4
      let c := rem % 4
      if c = 0 then b + 12 * t + 8 * h + 4 * ((blk + 1) % s) + 1
      else if c = 1 then b + 12 * t + 8 * h + 4 * ((blk + s - 1) % s) + 0
      else if c = 2 then b + 12 * t + 8 * h + 4 * ((blk + 1) % s) + 3
      else b + 12 * t + 8 * h + 4 * ((blk + s - 1) % s) + 2 :=
    fun x hx1 hx2 hx3 => by
      simp only [exactMatchFun, hpar]
      rw [ite_eq_right (by exact hx1), ite_eq_right (by exact hx2), ite_eq_right (by exact hx3)]
  by_cases h1 : i < b
  · have hi6 : i < 6 := by omega
    rw [eval_lt_b i h1]
    by_cases he : e = 0
    · rw [ite_eq_left he]
      interval_cases i <;>
        (simp only []; rw [eval_lt_b _ (by omega), ite_eq_left he]; rfl)
    · rw [ite_eq_right he]
      interval_cases i <;>
        (simp only []; rw [eval_lt_b _ (by omega), ite_eq_right he]; rfl)
  · set j := i - b
    by_cases h2 : j < 12 * t
    · rw [eval_tri i h1 h2]
      set g := j / 12
      set k := j % 12
      have hgk : 12 * g + k = j := Nat.div_add_mod j 12
      have hk : k < 12 := Nat.mod_lt j (by omega)
      have hdiv : ∀ c < 12, (b + 12 * g + c - b) / 12 = g ∧ (b + 12 * g + c - b) % 12 = c :=
        fun c hc => ⟨by omega, by omega⟩
      interval_cases k <;>
        · simp only []
          rw [eval_tri _ (by omega) (by omega), (hdiv _ (by omega)).1, (hdiv _ (by omega)).2]
          simp only []; omega
    · by_cases h3 : j < 12 * t + 8 * h
      · rw [eval_dia i h1 h2 h3]
        set blk := (j - 12 * t) / 4
        set k := (j - 12 * t) % 4
        have hbk : 4 * blk + k = j - 12 * t := Nat.div_add_mod _ 4
        have hk : k < 4 := Nat.mod_lt _ (by omega)
        have hdiv4 : ∀ c < 4,
            (b + 12 * t + 4 * blk + c - b - 12 * t) / 4 = blk ∧
            (b + 12 * t + 4 * blk + c - b - 12 * t) % 4 = c := fun c hc => ⟨by omega, by omega⟩
        interval_cases k <;>
          · simp only [show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
              show ¬ (2 : ℕ) < 2 by decide, show ¬ (3 : ℕ) < 2 by decide, ↓reduceIte]
            rw [eval_dia _ (by omega) (by omega) (by omega),
              (hdiv4 _ (by omega)).1, (hdiv4 _ (by omega)).2]
            norm_num; omega
      · rw [eval_suf i h1 h2 h3]
        have hs2 : 2 ≤ s := by omega
        set rem := j - 12 * t - 8 * h
        set blk := rem / 4
        set c := rem % 4
        have hbc : 4 * blk + c = rem := Nat.div_add_mod _ 4
        have hblks : blk < s := by omega
        have hc : c < 4 := Nat.mod_lt _ (by omega)
        have hstep1 : ((blk + 1) % s + s - 1) % s = blk := by
          by_cases hlt : blk + 1 < s
          · rw [Nat.mod_eq_of_lt hlt, show blk + 1 + s - 1 = s + blk by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt hblks]
          · have hlast : blk + 1 = s := by omega
            rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : s - 1 < s)]; omega
        have hstep2 : ((blk + s - 1) % s + 1) % s = blk := by
          by_cases h0 : blk = 0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : s - 1 < s),
              Nat.sub_add_cancel (by omega : 1 ≤ s), Nat.mod_self]
          · rw [show blk + s - 1 = s + (blk - 1) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega : blk - 1 < s),
              Nat.sub_add_cancel (by omega : 1 ≤ blk), Nat.mod_eq_of_lt hblks]
        have hm1 : (blk + 1) % s < s := Nat.mod_lt _ (by omega)
        have hm2 : (blk + s - 1) % s < s := Nat.mod_lt _ (by omega)
        dsimp only
        interval_cases hcv : c
        · rw [show rem % 4 = 0 from hcv, ite_eq_left rfl,
            eval_suf _ (by omega) (by omega) (by omega)]
          have hrem : b + 12 * t + 8 * h + 4 * ((blk + 1) % s) + 1 - b - 12 * t - 8 * h =
              4 * ((blk + 1) % s) + 1 := by omega
          have hd : (4 * ((blk + 1) % s) + 1) / 4 = (blk + 1) % s := by omega
          have hm : (4 * ((blk + 1) % s) + 1) % 4 = 1 := by omega
          dsimp only; rw [hrem, hd, hm, ite_eq_right (by decide), ite_eq_left rfl, hstep1]; omega
        · rw [show rem % 4 = 1 from hcv, ite_eq_right (by decide), ite_eq_left rfl,
            eval_suf _ (by omega) (by omega) (by omega)]
          have hrem : b + 12 * t + 8 * h + 4 * ((blk + s - 1) % s) + 0 - b - 12 * t - 8 * h =
              4 * ((blk + s - 1) % s) := by omega
          have hd : (4 * ((blk + s - 1) % s)) / 4 = (blk + s - 1) % s := by omega
          have hm : (4 * ((blk + s - 1) % s)) % 4 = 0 := by omega
          dsimp only; rw [hrem, hd, hm, ite_eq_left rfl, hstep2]; omega
        · rw [show rem % 4 = 2 from hcv, ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_left rfl, eval_suf _ (by omega) (by omega) (by omega)]
          have hrem : b + 12 * t + 8 * h + 4 * ((blk + 1) % s) + 3 - b - 12 * t - 8 * h =
              4 * ((blk + 1) % s) + 3 := by omega
          have hd : (4 * ((blk + 1) % s) + 3) / 4 = (blk + 1) % s := by omega
          have hm : (4 * ((blk + 1) % s) + 3) % 4 = 3 := by omega
          dsimp only; rw [hrem, hd, hm, ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_right (by decide), hstep1]; omega
        · rw [show rem % 4 = 3 from hcv, ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_right (by decide), eval_suf _ (by omega) (by omega) (by omega)]
          have hrem : b + 12 * t + 8 * h + 4 * ((blk + s - 1) % s) + 2 - b - 12 * t - 8 * h =
              4 * ((blk + s - 1) % s) + 2 := by omega
          have hd : (4 * ((blk + s - 1) % s) + 2) / 4 = (blk + s - 1) % s := by omega
          have hm : (4 * ((blk + s - 1) % s) + 2) % 4 = 2 := by omega
          dsimp only; rw [hrem, hd, hm, ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_left rfl, hstep2]; omega

/-- The exact-level matching as a permutation of `Fin n`. -/
def exactMatching {r : ℕ} {η : Bool} {D : ℕ} (hr : 4 ≤ r)
    (hD : D ≤ (4 * r + if η then 6 else 0) / 6) :
    Equiv.Perm (Fin (4 * r + if η then 6 else 0)) where
  toFun i := ⟨exactMatchFun r η D i.val, exactMatchFun_lt hr hD i.isLt⟩
  invFun i := ⟨exactMatchFun r η D i.val, exactMatchFun_lt hr hD i.isLt⟩
  left_inv i := Fin.ext (exactMatchFun_inv hr hD i.isLt)
  right_inv i := Fin.ext (exactMatchFun_inv hr hD i.isLt)

/-- The exact-level graph `G_exact(r, η, D)` with cover size `n/2 + D`. -/
def exactGraph {r : ℕ} {η : Bool} {D : ℕ} (hr : 4 ≤ r)
    (hD : D ≤ (4 * r + if η then 6 else 0) / 6) :
    Finset (Finset (Vertex r η)) :=
  cycleMatchingGraph (canonPos r η) (exactMatching hr hD)

theorem exactMatching_valid {r : ℕ} {η : Bool} {D : ℕ} (hr : 4 ≤ r)
    (hD : D ≤ (4 * r + if η then 6 else 0) / 6) :
    ValidMatching (canonPos r η) (exactMatching hr hD) := by
  have hp := exactParams_spec hr hD
  rcases hpar : exactParams r η D with ⟨e, t, h, s⟩
  rw [hpar] at hp
  obtain ⟨_, _, hsum, _, hs⟩ := hp
  set b := if η then 6 else 0
  set n := 4 * r + b
  have hn : 16 ≤ n := by omega
  have hinv : ∀ i : Fin n, exactMatching hr hD (exactMatching hr hD i) = i := fun i =>
    Fin.ext (exactMatchFun_inv hr hD i.isLt)
  -- Helper: check `σ(i) ≠ i`, `σ(i) ≠ (i+1)%n`, and `colour(i) ≠ colour(σ(i))` for all i.
  have hcore : ∀ i : Fin n,
      (exactMatching hr hD i).val ≠ i.val ∧
      (exactMatching hr hD i).val ≠ (i.val + 1) % n ∧
      colour (canonPos r η i) ≠ colour (canonPos r η (exactMatching hr hD i)) := by
    intro i
    have hb6 : b = 0 ∨ b = 6 := by cases η <;> simp [b]
    have hi_lt : i.val < n := i.isLt
    have h123 : ∀ y : ℕ, (exactMatching hr hD i).val = y →
        y ≠ i.val → y ≠ (i.val + 1) % n →
        (if i.val < b then match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | _ => 3
         else (i.val - b) % 4) ≠
        (if y < b then match y with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | _ => 3
         else (y - b) % 4) →
        (exactMatching hr hD i).val ≠ i.val ∧
        (exactMatching hr hD i).val ≠ (i.val + 1) % n ∧
        colour (canonPos r η i) ≠ colour (canonPos r η (exactMatching hr hD i)) := by
      intro y hy hne1 hne2 hcol'
      refine ⟨hy.symm ▸ hne1, hy.symm ▸ hne2, fun heq => hcol' ?_⟩
      have hv := congrArg Fin.val heq
      rw [canonPos_colour, canonPos_colour, hy] at hv
      exact hv
    have hval : (exactMatching hr hD i).val = exactMatchFun r η D i.val := rfl
    have hb_rw : (if η = true then 6 else 0) = b := rfl
    have hnext_ne : ∀ y : ℕ, y ≠ i.val + 1 → (i.val + 1 = n → y ≠ 0) → y ≠ (i.val + 1) % n := by
      intro y h1 h2
      by_cases hlt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt]; exact h1
      · have hlast : i.val + 1 = n := by omega
        rw [hlast, Nat.mod_self]; exact h2 hlast
    by_cases h1 : i.val < b
    · have hb : b = 6 := by omega
      have hi6 : i.val < 6 := by omega
      by_cases he : e = 0
      · have hy : (exactMatching hr hD i).val =
            match i.val with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | _ => 2 := by
          rw [hval]; simp only [exactMatchFun, hpar, hb_rw, ite_eq_left h1, ite_eq_left he]
        refine h123 _ hy ?_ (hnext_ne _ ?_ (fun _ => by omega)) ?_ <;>
          (interval_cases i.val <;> simp only [hb] <;> decide)
      · have hy : (exactMatching hr hD i).val =
            match i.val with | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | _ => 3 := by
          rw [hval]; simp only [exactMatchFun, hpar, hb_rw, ite_eq_left h1, ite_eq_right he]
        refine h123 _ hy ?_ (hnext_ne _ ?_ (fun _ => by omega)) ?_ <;>
          (interval_cases i.val <;> simp only [hb] <;> decide)
    · set j := i.val - b
      by_cases h2 : j < 12 * t
      · set g := j / 12
        set k := j % 12
        have hy : (exactMatching hr hD i).val = b + 12 * g +
            match k with
            | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | 5 => 3
            | 6 => 8 | 7 => 10 | 8 => 6 | 9 => 11 | 10 => 7 | _ => 9 := by
          rw [hval]
          simp only [exactMatchFun, hpar, hb_rw, ite_eq_right h1]
          rw [ite_eq_left (by exact h2)]
        have hgk : 12 * g + k = j := Nat.div_add_mod j 12
        have hk : k < 12 := Nat.mod_lt j (by omega)
        refine h123 _ hy ?_ (hnext_ne _ ?_ ?_) ?_
        · interval_cases k <;> norm_num <;> omega
        · interval_cases k <;> norm_num <;> omega
        · intro _; interval_cases k <;> (first | (norm_num; done) | (norm_num; omega))
        · rw [ite_eq_right h1, ite_eq_right (by omega : ¬ _ < b)]
          interval_cases k <;> norm_num <;> omega
      · by_cases h3 : j < 12 * t + 8 * h
        · set blk := (j - 12 * t) / 4
          set k := (j - 12 * t) % 4
          have hbk : 4 * blk + k = j - 12 * t := Nat.div_add_mod _ 4
          have hk : k < 4 := Nat.mod_lt _ (by omega)
          have hy : (exactMatching hr hD i).val =
              b + 12 * t + 4 * blk + (if k < 2 then k + 2 else k - 2) := by
            rw [hval]
            simp only [exactMatchFun, hpar, hb_rw, ite_eq_right h1]
            rw [ite_eq_right (by exact h2), ite_eq_left (by exact h3)]
          refine h123 _ hy ?_ (hnext_ne _ ?_ ?_) ?_
          · interval_cases k <;> norm_num <;> omega
          · interval_cases k <;> norm_num <;> omega
          · intro _; interval_cases k <;> (first | (norm_num; done) | (norm_num; omega))
          · rw [ite_eq_right h1, ite_eq_right (by omega : ¬ _ < b)]
            interval_cases k <;> norm_num <;> omega
        · have hs2 : 2 ≤ s := by omega
          set rem := j - 12 * t - 8 * h
          set blk := rem / 4
          set c := rem % 4
          have hbc : 4 * blk + c = rem := Nat.div_add_mod _ 4
          have hblks : blk < s := by omega
          have hc : c < 4 := Nat.mod_lt _ (by omega)
          have hm1 : (blk + 1) % s < s := Nat.mod_lt _ (by omega)
          have hm2 : (blk + s - 1) % s < s := Nat.mod_lt _ (by omega)
          have hne1 : (blk + 1) % s ≠ blk := by
            by_cases hlt : blk + 1 < s
            · rw [Nat.mod_eq_of_lt hlt]; omega
            · have hlast : blk + 1 = s := by omega
              rw [hlast, Nat.mod_self]; omega
          have hne2 : (blk + s - 1) % s ≠ blk := by
            by_cases h0 : blk = 0
            · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : s - 1 < s)]; omega
            · rw [show blk + s - 1 = s + (blk - 1) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega : blk - 1 < s)]; omega
          have hy : (exactMatching hr hD i).val =
              if c = 0 then b + 12 * t + 8 * h + 4 * ((blk + 1) % s) + 1
              else if c = 1 then b + 12 * t + 8 * h + 4 * ((blk + s - 1) % s) + 0
              else if c = 2 then b + 12 * t + 8 * h + 4 * ((blk + 1) % s) + 3
              else b + 12 * t + 8 * h + 4 * ((blk + s - 1) % s) + 2 := by
            rw [hval]
            simp only [exactMatchFun, hpar, hb_rw, ite_eq_right h1]
            rw [ite_eq_right (by exact h2), ite_eq_right (by exact h3)]
          refine h123 _ hy ?_ (hnext_ne _ ?_ ?_) ?_
          · interval_cases c <;> norm_num <;> omega
          · interval_cases c <;> norm_num <;> omega
          · intro _; interval_cases c <;> (first | (norm_num; done) | (norm_num; omega))
          · rw [ite_eq_right h1]
            interval_cases c <;> norm_num <;> rw [ite_eq_right (by omega : ¬ _ < b)] <;> omega
  refine ⟨hinv, fun i => fun heq => (hcore i).1 (congrArg Fin.val heq),
    fun i => (hcore i).2.1, ?_, fun i => (hcore i).2.2⟩
  intro i hprev
  have := (hcore (exactMatching hr hD i)).2.1
  rw [hinv] at this
  exact this hprev.symm

theorem exactGraph_props {r : ℕ} {η : Bool} {D : ℕ} (hr : 4 ≤ r)
    (hD : D ≤ (4 * r + if η then 6 else 0) / 6) :
    let E := exactGraph hr hD
    Graph E ∧ Prism.Connected E ∧ Proper E ∧ (∀ v, #{e ∈ E | v ∈ e} = 3) :=
  cycleMatchingGraph_props (by omega) (canonPos r η) (exactMatching hr hD)
    (canonPos_cycle_proper (by omega)) (exactMatching_valid hr hD)

set_option maxHeartbeats 400000 in
/-- Exact independence number / minimum cover size of `exactGraph hr hD`:
    `τ(G) = 2*r + 3*η + D = n/2 + D`. -/
theorem exactGraph_cover {r : ℕ} {η : Bool} {D : ℕ} (hr : 4 ≤ r)
    (hD : D ≤ (4 * r + if η then 6 else 0) / 6) :
    let E := exactGraph hr hD
    let k := 2 * r + (if η then 3 else 0) + D
    (∃ C, Cover E C ∧ C.card = k) ∧ (∀ C, Cover E C → k ≤ C.card) := by
  intro E k
  have hp := exactParams_spec hr hD
  rcases hpar : exactParams r η D with ⟨e, t, h, s⟩
  rw [hpar] at hp
  obtain ⟨he1, he2, hsum, hD0, hs⟩ := hp
  let b := if η then 6 else 0
  have hb6 : b = 0 ∨ b = 6 := by cases η <;> simp [b]
  let n := 4 * r + b
  let α := 2 * r + (if η then 3 else 0) - D
  have hα_eq : α = (if η then 3 else 0) - e + 4 * t + 3 * h + 2 * s := by
    cases η <;> simp [α] at * <;> omega
  have hαk : α + k = n := by cases η <;> simp [α, k, n, b] at * <;> omega
  -- Helper: adjacent cycle positions cannot both be in an independent set I.
  have no_cyc : ∀ {I : Finset (Vertex r η)}, Indep E I → ∀ i : Fin n,
      ¬ (canonPos r η i ∈ I ∧ canonPos r η ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∈ I) := by
    rintro I hI i ⟨h1, h2⟩
    refine hI (cycleEdge (canonPos r η) i) (mem_union_left _ (mem_image_of_mem _ (mem_univ i))) ?_
    intro v hv
    simp only [cycleEdge, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have no_mat : ∀ {I : Finset (Vertex r η)}, Indep E I → ∀ i : Fin n,
      ¬ (canonPos r η i ∈ I ∧ canonPos r η (exactMatching hr hD i) ∈ I) := by
    rintro I hI i ⟨h1, h2⟩
    refine hI {canonPos r η i, canonPos r η (exactMatching hr hD i)}
      (mem_union_right _ (mem_image.mpr ⟨i, mem_univ i, rfl⟩)) ?_
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact h1
    · exact h2
  -- Helper for 2-element cycle edge bound on `I`.
  have edge_bound : ∀ {I : Finset (Vertex r η)}, Indep E I → ∀ a : ℕ, (ha : a + 1 < n) →
      (I.filter fun v => (canonPos r η).symm v = ⟨a, by omega⟩ ∨
        (canonPos r η).symm v = ⟨a + 1, ha⟩).card ≤ 1 := by
    intro I hI a ha
    refine card_le_one.mpr fun u hu v hv => ?_
    by_contra hne
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    have h1 := (mem_filter.mp hu).1
    have h2 := (mem_filter.mp hv).1
    have hmod : (a + 1) % n = a + 1 := Nat.mod_eq_of_lt ha
    rcases hu' with hu1 | hu2 <;> rcases hv' with hv1 | hv2
    · exact hne ((canonPos r η).symm.injective (hu1.trans hv1.symm))
    · apply no_cyc hI ⟨a, by omega⟩
      refine ⟨?_, ?_⟩
      · simpa [← hu1] using h1
      · have heq : canonPos r η ⟨(a + 1) % n, Nat.mod_lt _ (by omega)⟩ = v :=
          ((canonPos r η).eq_symm_apply).mp (by rw [hv2]; ext; exact hmod)
        rwa [heq]
    · apply no_cyc hI ⟨a, by omega⟩
      refine ⟨?_, ?_⟩
      · simpa [← hv1] using h2
      · have heq : canonPos r η ⟨(a + 1) % n, Nat.mod_lt _ (by omega)⟩ = u :=
          ((canonPos r η).eq_symm_apply).mp (by rw [hu2]; ext; exact hmod)
        rwa [heq]
    · exact hne ((canonPos r η).symm.injective (hu2.trans hv2.symm))
  -- Helper for triangle `{a, a+1, a+2}` where `σ(a) = a+2`.
  have tri_bound : ∀ {I : Finset (Vertex r η)}, Indep E I → ∀ a : ℕ, (ha : a + 2 < n) →
      exactMatchFun r η D a = a + 2 →
      ({v ∈ I | a ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < a + 3}).card ≤ 1 := by
    intro I hI a ha hsig
    refine card_le_one.mpr fun u hu v hv => ?_
    by_contra hne
    obtain ⟨huI, hu1, hu2⟩ := mem_filter.mp hu
    obtain ⟨hvI, hv1, hv2⟩ := mem_filter.mp hv
    set iu := ((canonPos r η).symm u).val
    set iv := ((canonPos r η).symm v).val
    have hiune : iu ≠ iv := fun heq => hne ((canonPos r η).symm.injective (Fin.ext heq))
    have hadj : ∀ x y : ℕ, (hx : x < n) → (hy : y < n) →
        canonPos r η ⟨x, hx⟩ ∈ I → canonPos r η ⟨y, hy⟩ ∈ I →
        x = a ∨ x = a + 1 ∨ x = a + 2 → y = a ∨ y = a + 1 ∨ y = a + 2 → x = y := by
      intro x y hx hy hxI hyI hxa hya
      have hcyc' : ∀ z, (hz : z + 1 < n) → canonPos r η ⟨z, by omega⟩ ∈ I →
          canonPos r η ⟨z + 1, hz⟩ ∈ I → False := fun z hz h1 h2 =>
        no_cyc hI ⟨z, by omega⟩ ⟨h1, by simpa [Nat.mod_eq_of_lt hz] using h2⟩
      have hmat' : canonPos r η ⟨a, by omega⟩ ∈ I → canonPos r η ⟨a + 2, ha⟩ ∈ I → False :=
        fun h1 h2 => no_mat hI ⟨a, by omega⟩ ⟨h1, by simpa [exactMatching, hsig] using h2⟩
      rcases hxa with hxa | hxa | hxa <;> rcases hya with hya | hya | hya
      · omega
      · exact (hcyc' a (by omega) (by convert hxI; omega) (by convert hyI; omega)).elim
      · exact (hmat' (by convert hxI; omega) (by convert hyI; omega)).elim
      · exact (hcyc' a (by omega) (by convert hyI; omega) (by convert hxI; omega)).elim
      · omega
      · exact (hcyc' (a + 1) ha (by convert hxI; omega) (by convert hyI; omega)).elim
      · exact (hmat' (by convert hyI; omega) (by convert hxI; omega)).elim
      · exact (hcyc' (a + 1) ha (by convert hyI; omega) (by convert hxI; omega)).elim
      · omega
    have hu_eq : canonPos r η ⟨iu, ((canonPos r η).symm u).isLt⟩ = u := by simp [iu]
    have hv_eq : canonPos r η ⟨iv, ((canonPos r η).symm v).isLt⟩ = v := by simp [iv]
    exact hiune (hadj iu iv _ _ (hu_eq ▸ huI) (hv_eq ▸ hvI) (by omega) (by omega))
  -- Upper bound on `I.card` for any independent set `I`.
  have indep_le : ∀ I : Finset (Vertex r η), Indep E I → I.card ≤ α := by
    intro I hI
    let cnt (lo hi : ℕ) : ℕ :=
      ({v ∈ I | lo ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < hi}).card
    have cnt_add : ∀ a c d, a ≤ c → c ≤ d → cnt a d = cnt a c + cnt c d := by
      intro a c d hac hcd
      dsimp only [cnt]
      rw [← card_union_of_disjoint]
      · congr 1; ext v; simp only [mem_union, mem_filter]; constructor
        · rintro ⟨hv, h1, h2⟩
          by_cases hvc : ((canonPos r η).symm v).val < c
          · exact .inl ⟨hv, h1, hvc⟩
          · exact .inr ⟨hv, by omega, h2⟩
        · rintro (⟨hv, h1, h2⟩ | ⟨hv, h1, h2⟩) <;> exact ⟨hv, by omega, by omega⟩
      · refine disjoint_left.mpr fun v hv1 hv2 => ?_
        have := (mem_filter.mp hv1).2.2
        have := (mem_filter.mp hv2).2.1
        omega
    have cnt_full : cnt 0 n = I.card := by
      dsimp only [cnt]
      congr 1; ext v; simp; exact fun _ => ((canonPos r η).symm v).isLt
    have cnt_2 : ∀ a, a + 1 < n → cnt a (a + 2) ≤ 1 := by
      intro a ha
      refine (le_of_eq ?_).trans (edge_bound hI a ha)
      dsimp only [cnt]
      congr 1; ext v; simp only [mem_filter, Fin.ext_iff]
      constructor <;> rintro ⟨hv, h⟩ <;> exact ⟨hv, by omega⟩
    -- 1. Optional 6-vertex part: `cnt 0 b ≤ (if η then 3 else 0) - e`.
    have hpart6 : cnt 0 b ≤ (if η then 3 else 0) - e := by
      cases η
      · simp [b, cnt]
      · have hb : b = 6 := rfl
        rw [hb]; simp only [↓reduceIte]
        by_cases he : e = 0
        · rw [he, Nat.sub_zero]
          have h06 : cnt 0 6 = cnt 0 2 + cnt 2 4 + cnt 4 6 := by
            rw [cnt_add 0 4 6 (by omega) (by omega), cnt_add 0 2 4 (by omega) (by omega)]
          have c1 : cnt 0 2 ≤ 1 := cnt_2 0 (by omega)
          have c2 : cnt 2 4 ≤ 1 := cnt_2 2 (by omega)
          have c3 : cnt 4 6 ≤ 1 := cnt_2 4 (by omega)
          omega
        · have he' : e = 1 := by simp only [↓reduceIte] at he1; omega
          rw [he']
          have h06 : cnt 0 6 = cnt 0 3 + cnt 3 6 := cnt_add 0 3 6 (by omega) (by omega)
          have t1 : cnt 0 3 ≤ 1 := tri_bound hI 0 (by omega) (by
            simp [exactMatchFun, hpar, he])
          have t2 : cnt 3 6 ≤ 1 := tri_bound hI 3 (by omega) (by
            simp [exactMatchFun, hpar, he])
          omega
    -- 2. `t` triangle groups: `cnt b (b + 12*t) ≤ 4*t`.
    have hpart_t : ∀ m, m ≤ t → cnt b (b + 12 * m) ≤ 4 * m := by
      intro m
      induction m with
      | zero => intro _; simp [cnt]
      | succ m ih =>
        intro hm
        rw [show b + 12 * (m + 1) = (b + 12 * m) + 12 by ring,
          cnt_add b (b + 12 * m) (b + 12 * m + 12) (by omega) (by omega)]
        set a := b + 12 * m
        have h12 : cnt a (a + 12) = cnt a (a + 3) + cnt (a + 3) (a + 6) +
            cnt (a + 6) (a + 9) + cnt (a + 9) (a + 12) := by
          rw [cnt_add a (a + 9) (a + 12) (by omega) (by omega),
              cnt_add a (a + 6) (a + 9) (by omega) (by omega),
              cnt_add a (a + 3) (a + 6) (by omega) (by omega)]
        have mk_tri : ∀ off ∈ ({0, 3, 6, 9} : Finset ℕ),
            exactMatchFun r η D (a + off) = a + off + 2 := by
          intro off hoff
          simp only [mem_insert, mem_singleton] at hoff
          have hoff12 : off < 12 := by rcases hoff with rfl | rfl | rfl | rfl <;> decide
          have hd : (a + off - b) / 12 = m := by omega
          have hmod : (a + off - b) % 12 = off := by omega
          simp only [exactMatchFun, hpar]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          change b + 12 * ((a + off - b) / 12) + _ = _
          rw [hd, hmod]
          rcases hoff with rfl | rfl | rfl | rfl <;> (norm_num; omega)
        have c0 : cnt a (a + 3) ≤ 1 := by
          simpa using tri_bound hI (a + 0) (by omega) (mk_tri 0 (by simp))
        have c3 : cnt (a + 3) (a + 6) ≤ 1 := by
          simpa [show a + 3 + 3 = a + 6 by ring] using
            tri_bound hI (a + 3) (by omega) (mk_tri 3 (by simp))
        have c6 : cnt (a + 6) (a + 9) ≤ 1 := by
          simpa [show a + 6 + 3 = a + 9 by ring] using
            tri_bound hI (a + 6) (by omega) (mk_tri 6 (by simp))
        have c9 : cnt (a + 9) (a + 12) ≤ 1 := by
          simpa [show a + 9 + 3 = a + 12 by ring] using
            tri_bound hI (a + 9) (by omega) (mk_tri 9 (by simp))
        have := ih (by omega)
        omega
    -- 3. `h` diamond pairs: `cnt (b + 12*t) (b + 12*t + 8*h) ≤ 3*h`.
    have hpart_h : ∀ m, m ≤ h → cnt (b + 12 * t) (b + 12 * t + 8 * m) ≤ 3 * m := by
      intro m
      induction m with
      | zero => intro _; simp [cnt]
      | succ m ih =>
        intro hm
        rw [show b + 12 * t + 8 * (m + 1) = (b + 12 * t + 8 * m) + 8 by ring,
          cnt_add (b + 12 * t) (b + 12 * t + 8 * m) _ (by omega) (by omega)]
        set a := b + 12 * t + 8 * m
        have block_le : ∀ off, off = 0 ∨ off = 4 → cnt (a + off) (a + off + 4) ≤ 2 := by
          intro off hoff
          rw [cnt_add (a + off) (a + off + 2) (a + off + 4) (by omega) (by omega)]
          have hc1 : cnt (a + off) (a + off + 2) ≤ 1 := cnt_2 (a + off) (by omega)
          have hc2 : cnt (a + off + 2) (a + off + 4) ≤ 1 := by
            simpa [show a + off + 2 + 2 = a + off + 4 by ring] using cnt_2 (a + off + 2) (by omega)
          omega
        have block_force : ∀ off, (hoff : off = 0 ∨ off = 4) → cnt (a + off) (a + off + 4) = 2 →
            canonPos r η ⟨a + off, by omega⟩ ∈ I ∧ canonPos r η ⟨a + off + 3, by omega⟩ ∈ I := by
          intro off hoff hcnt2
          have hsig0 : exactMatchFun r η D (a + off) = a + off + 2 := by
            have hm4 : (a + off - b - 12 * t) % 4 = 0 := by rcases hoff with rfl | rfl <;> omega
            have hd4 : (a + off - b - 12 * t) / 4 = 2 * m + off / 4 := by
              rcases hoff with rfl | rfl <;> omega
            have h1 : ¬ a + off < b := by omega
            have h2 : ¬ a + off - b < 12 * t := by omega
            have h3 : a + off - b < 12 * t + 8 * h := by rcases hoff with rfl | rfl <;> omega
            simp only [exactMatchFun, hpar]
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
            change b + 12 * t + 4 * ((a + off - b - 12 * t) / 4) +
              (if (a + off - b - 12 * t) % 4 < 2 then (a + off - b - 12 * t) % 4 + 2
               else (a + off - b - 12 * t) % 4 - 2) = _
            rw [hm4, hd4]; rcases hoff with rfl | rfl <;> (norm_num; omega)
          have hsig1 : exactMatchFun r η D (a + off + 1) = a + off + 3 := by
            have hm4 : (a + off + 1 - b - 12 * t) % 4 = 1 := by rcases hoff with rfl | rfl <;> omega
            have hd4 : (a + off + 1 - b - 12 * t) / 4 = 2 * m + off / 4 := by
              rcases hoff with rfl | rfl <;> omega
            have h1 : ¬ a + off + 1 < b := by omega
            have h2 : ¬ a + off + 1 - b < 12 * t := by omega
            have h3 : a + off + 1 - b < 12 * t + 8 * h := by rcases hoff with rfl | rfl <;> omega
            simp only [exactMatchFun, hpar]
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
            change b + 12 * t + 4 * ((a + off + 1 - b - 12 * t) / 4) +
              (if (a + off + 1 - b - 12 * t) % 4 < 2 then (a + off + 1 - b - 12 * t) % 4 + 2
               else (a + off + 1 - b - 12 * t) % 4 - 2) = _
            rw [hm4, hd4]; rcases hoff with rfl | rfl <;> (norm_num; omega)
          have htri : cnt (a + off) (a + off + 3) ≤ 1 := tri_bound hI (a + off) (by omega) hsig0
          have hsplit := cnt_add (a + off) (a + off + 3) (a + off + 4) (by omega) (by omega)
          have hlast_le : cnt (a + off + 3) (a + off + 4) ≤ 1 := by
            refine card_le_one.mpr fun u hu v hv => ?_
            have := (mem_filter.mp hu).2; have := (mem_filter.mp hv).2
            exact (canonPos r η).symm.injective (Fin.ext (by omega))
          have hlast1 : cnt (a + off + 3) (a + off + 4) = 1 := by omega
          obtain ⟨v₃, hv₃⟩ := card_pos.mp (by omega : 0 < cnt (a + off + 3) (a + off + 4))
          have hv₃_eq : v₃ = canonPos r η ⟨a + off + 3, by omega⟩ := by
            have hidx : (canonPos r η).symm v₃ = ⟨a + off + 3, by omega⟩ :=
              Fin.ext (by have := (mem_filter.mp hv₃).2; dsimp only; omega)
            rw [← hidx, Equiv.apply_symm_apply]
          have h3I : canonPos r η ⟨a + off + 3, by omega⟩ ∈ I := hv₃_eq ▸ (mem_filter.mp hv₃).1
          -- Now `a+off+1 ∉ I` (matching edge with `a+off+3`) and `a+off+2 ∉ I` (cycle edge with `a+off+3`).
          have h1not : canonPos r η ⟨a + off + 1, by omega⟩ ∉ I := fun h1I =>
            no_mat hI ⟨a + off + 1, by omega⟩ ⟨h1I, by simpa [exactMatching, hsig1] using h3I⟩
          have h2not : canonPos r η ⟨a + off + 2, by omega⟩ ∉ I := fun h2I =>
            no_cyc hI ⟨a + off + 2, by omega⟩
              ⟨h2I, by simpa [Nat.mod_eq_of_lt (by omega : a + off + 3 < n)] using h3I⟩
          have h0pos : 0 < cnt (a + off) (a + off + 3) := by omega
          obtain ⟨v₀, hv₀⟩ := card_pos.mp h0pos
          have hv₀_eq : v₀ = canonPos r η ⟨a + off, by omega⟩ := by
            obtain ⟨hv₀I, hlo, hhi⟩ := mem_filter.mp hv₀
            have hval : ((canonPos r η).symm v₀).val = a + off := by
              by_contra hne
              have hcases : ((canonPos r η).symm v₀).val = a + off + 1 ∨
                  ((canonPos r η).symm v₀).val = a + off + 2 := by omega
              rcases hcases with h1 | h2
              · apply h1not
                have heq : canonPos r η ⟨a + off + 1, by omega⟩ = v₀ :=
                  ((canonPos r η).eq_symm_apply).mp (Fin.ext h1.symm)
                rwa [heq]
              · apply h2not
                have heq : canonPos r η ⟨a + off + 2, by omega⟩ = v₀ :=
                  ((canonPos r η).eq_symm_apply).mp (Fin.ext h2.symm)
                rwa [heq]
            exact ((canonPos r η).symm_apply_eq).mp (Fin.ext hval)
          exact ⟨hv₀_eq ▸ (mem_filter.mp hv₀).1, h3I⟩
        have h8 : cnt a (a + 8) = cnt a (a + 4) + cnt (a + 4) (a + 8) :=
          cnt_add a (a + 4) (a + 8) (by omega) (by omega)
        have hb1 : cnt a (a + 4) ≤ 2 := by simpa using block_le 0 (.inl rfl)
        have hb2 : cnt (a + 4) (a + 8) ≤ 2 := by
          simpa [show a + 4 + 4 = a + 8 by ring] using block_le 4 (.inr rfl)
        have hlt4 : cnt a (a + 8) ≤ 3 := by
          by_contra hge4
          have h1 : cnt (a + 0) (a + 0 + 4) = 2 := by simp; omega
          have h2 : cnt (a + 4) (a + 4 + 4) = 2 := by
            rw [show a + 4 + 4 = a + 8 by ring]; omega
          have h3I := (block_force 0 (.inl rfl) h1).2
          have h4I := (block_force 4 (.inr rfl) h2).1
          exact no_cyc hI ⟨a + 3, by omega⟩
            ⟨h3I, by simpa [Nat.mod_eq_of_lt (by omega : a + 4 < n)] using h4I⟩
        have := ih (by omega)
        omega
    -- 4. `s` suffix blocks: `cnt (b + 12*t + 8*h) n ≤ 2*s`.
    have hpart_s : ∀ m, m ≤ s → cnt (b + 12 * t + 8 * h) (b + 12 * t + 8 * h + 4 * m) ≤ 2 * m := by
      intro m
      induction m with
      | zero => intro _; simp [cnt]
      | succ m ih =>
        intro hm
        set a := b + 12 * t + 8 * h + 4 * m
        rw [show b + 12 * t + 8 * h + 4 * (m + 1) = a + 4 by omega,
          cnt_add (b + 12 * t + 8 * h) a (a + 4) (by omega) (by omega),
          cnt_add a (a + 2) (a + 4) (by omega) (by omega)]
        have hc1 : cnt a (a + 2) ≤ 1 := cnt_2 a (by omega)
        have hc2 : cnt (a + 2) (a + 4) ≤ 1 := by
          simpa [show a + 2 + 2 = a + 4 by ring] using cnt_2 (a + 2) (by omega)
        have := ih (by omega)
        omega
    have htotal : cnt 0 n = cnt 0 b + cnt b (b + 12 * t) +
        cnt (b + 12 * t) (b + 12 * t + 8 * h) + cnt (b + 12 * t + 8 * h) n := by
      have hn_eq : n = b + 12 * t + 8 * h + 4 * s := by omega
      rw [cnt_add 0 (b + 12 * t + 8 * h) n (by omega) (by omega),
          cnt_add 0 (b + 12 * t) (b + 12 * t + 8 * h) (by omega) (by omega),
          cnt_add 0 b (b + 12 * t) (by omega) (by omega)]
    have ht' := hpart_t t le_rfl
    have hh' := hpart_h h le_rfl
    have hs' := hpart_s s le_rfl
    have hn_eq : b + 12 * t + 8 * h + 4 * s = n := by omega
    rw [hn_eq] at hs'
    omega
  -- Explicit attaining independent set `I₀` of size `α`.
  let inIndep (i : ℕ) : Prop :=
    if i < b then
      if e = 0 then i = 0 ∨ i = 2 ∨ i = 4 else i = 0 ∨ i = 3
    else if i - b < 12 * t then (i - b) % 3 = 0
    else if i - b < 12 * t + 8 * h then
      (i - b - 12 * t) % 8 = 0 ∨ (i - b - 12 * t) % 8 = 3 ∨ (i - b - 12 * t) % 8 = 5
    else (i - b - 12 * t - 8 * h) % 2 = 0
  let I₀ : Finset (Vertex r η) := (univ.filter fun i : Fin n => inIndep i.val).image (canonPos r η)
  have hI₀_mem : ∀ i : Fin n, canonPos r η i ∈ I₀ ↔ inIndep i.val := by
    intro i
    simp only [I₀, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, heq⟩
      rw [(canonPos r η).injective heq] at hj; exact hj
    · intro hi; exact ⟨i, hi, rfl⟩
  have hI₀_indep : Indep E I₀ := by
    have hn_eq : n = b + 12 * t + 8 * h + 4 * s := by omega
    intro ed hed hsub
    rcases mem_union.mp hed with hc | hm
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hc
      have hi_lt : i.val < n := i.isLt
      have h1 : inIndep i.val := (hI₀_mem i).mp (hsub (by simp [cycleEdge]))
      have h2 : inIndep ((i.val + 1) % n) :=
        (hI₀_mem ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).mp
          (hsub (by simp [cycleEdge, n, b]))
      by_cases hlt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at h2
        dsimp only [inIndep] at h1 h2
        by_cases h1b : i.val < b
        · have hb : b = 6 := by cases η <;> simp [b] at h1b ⊢
          rw [ite_eq_left h1b] at h1
          by_cases h2b : i.val + 1 < b
          · rw [ite_eq_left h2b] at h2
            by_cases he : e = 0
            · rw [ite_eq_left he] at h1 h2
              rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> omega
            · rw [ite_eq_right he] at h1 h2
              rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
          · by_cases he : e = 0
            · rw [ite_eq_left he] at h1
              rcases h1 with h1 | h1 | h1 <;> omega
            · rw [ite_eq_right he] at h1
              rcases h1 with h1 | h1 <;> omega
        · rw [ite_eq_right h1b] at h1
          rw [ite_eq_right (by omega : ¬ i.val + 1 < b)] at h2
          by_cases h1t : i.val - b < 12 * t
          · rw [ite_eq_left h1t] at h1
            by_cases h2t : i.val + 1 - b < 12 * t
            · rw [ite_eq_left h2t] at h2; omega
            · omega
          · rw [ite_eq_right h1t] at h1
            rw [ite_eq_right (by omega : ¬ i.val + 1 - b < 12 * t)] at h2
            by_cases h1h : i.val - b < 12 * t + 8 * h
            · rw [ite_eq_left h1h] at h1
              by_cases h2h : i.val + 1 - b < 12 * t + 8 * h
              · rw [ite_eq_left h2h] at h2; omega
              · omega
            · rw [ite_eq_right h1h] at h1
              rw [ite_eq_right (by omega : ¬ i.val + 1 - b < 12 * t + 8 * h)] at h2
              omega
      · have hi_last : i.val + 1 = n := by omega
        dsimp only [inIndep] at h1
        rw [ite_eq_right (by omega : ¬ i.val < b)] at h1
        by_cases h1t : i.val - b < 12 * t
        · rw [ite_eq_left h1t] at h1; omega
        · rw [ite_eq_right h1t] at h1
          by_cases h1h : i.val - b < 12 * t + 8 * h
          · rw [ite_eq_left h1h] at h1; omega
          · rw [ite_eq_right h1h] at h1; omega
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hm
      have h1 : inIndep i.val := (hI₀_mem i).mp (hsub (by simp [matchEdge]))
      have h2 : inIndep (exactMatchFun r η D i.val) :=
        (hI₀_mem (exactMatching hr hD i)).mp (hsub (by simp [matchEdge]))
      simp only [exactMatchFun, hpar] at h2
      by_cases h1b : i.val < b
      · have hb : b = 6 := by cases η <;> simp [b] at h1b ⊢
        simp only [inIndep, ite_eq_left h1b] at h1
        rw [ite_eq_left h1b] at h2
        by_cases he : e = 0
        · rw [ite_eq_left he] at h1 h2
          have hi6 : i.val < 6 := by omega
          interval_cases i.val <;> simp [inIndep, hb, he] at h1 h2
        · rw [ite_eq_right he] at h1 h2
          have hi6 : i.val < 6 := by omega
          interval_cases i.val <;> simp [inIndep, hb, he] at h1 h2
      · rw [ite_eq_right h1b] at h2
        dsimp only [inIndep] at h1
        rw [ite_eq_right h1b] at h1
        set j := i.val - b
        by_cases h2t : j < 12 * t
        · rw [ite_eq_left h2t] at h1 h2
          have hk : j % 12 < 12 := Nat.mod_lt j (by omega)
          have hgk : 12 * (j / 12) + j % 12 = j := Nat.div_add_mod j 12
          change inIndep (b + 12 * (j / 12) + _) at h2
          interval_cases (j % 12) <;>
            · simp only [] at h2
              dsimp only [inIndep] at h2
              rw [ite_eq_right (by omega : ¬ _ < b),
                ite_eq_left (by omega : _ - b < 12 * t)] at h2
              omega
        · rw [ite_eq_right h2t] at h1 h2
          by_cases h3h : j < 12 * t + 8 * h
          · rw [ite_eq_left h3h] at h1 h2
            have hu : (j - 12 * t) % 8 < 8 := Nat.mod_lt _ (by omega)
            have hq : 8 * ((j - 12 * t) / 8) + (j - 12 * t) % 8 = j - 12 * t :=
              Nat.div_add_mod _ 8
            have hm4 : (j - 12 * t) % 4 = ((j - 12 * t) % 8) % 4 := by omega
            have hd4 : (j - 12 * t) / 4 = 2 * ((j - 12 * t) / 8) + ((j - 12 * t) % 8) / 4 := by omega
            change inIndep (b + 12 * t + 4 * ((j - 12 * t) / 4) +
              (if (j - 12 * t) % 4 < 2 then (j - 12 * t) % 4 + 2 else (j - 12 * t) % 4 - 2)) at h2
            rw [hm4, hd4] at h2
            interval_cases ((j - 12 * t) % 8) <;>
              · norm_num at h2
                dsimp only [inIndep] at h2
                rw [ite_eq_right (by omega : ¬ _ < b),
                  ite_eq_right (by omega : ¬ _ - b < 12 * t),
                  ite_eq_left (by omega : _ - b < 12 * t + 8 * h)] at h2
                omega
          · rw [ite_eq_right h3h] at h1 h2
            have hs2 : 2 ≤ s := by omega
            have hm1 : ((j - 12 * t - 8 * h) / 4 + 1) % s < s := Nat.mod_lt _ (by omega)
            have hm2 : ((j - 12 * t - 8 * h) / 4 + s - 1) % s < s := Nat.mod_lt _ (by omega)
            have hc : (j - 12 * t - 8 * h) % 4 < 4 := Nat.mod_lt _ (by omega)
            have hb_rw : (if η = true then 6 else 0) = b := rfl
            rw [hb_rw] at h2
            change (j - 12 * t - 8 * h) % 2 = 0 at h1
            interval_cases hcv : (j - 12 * t - 8 * h) % 4 <;>
              · simp only [↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
                  show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
                  show (3 : ℕ) ≠ 2 by decide] at h2
                dsimp only [inIndep] at h2
                rw [ite_eq_right (by omega : ¬ _ < b),
                  ite_eq_right (by omega : ¬ _ - b < 12 * t),
                  ite_eq_right (by omega : ¬ _ - b < 12 * t + 8 * h)] at h2
                have hsub : ∀ x y, b + 12 * t + 8 * h + x + y - b - 12 * t - 8 * h = x + y :=
                  fun x y => by omega
                rw [hsub] at h2
                omega
  -- Count `I₀.card = α`.
  have hI₀_card : I₀.card = α := by
    rw [card_image_of_injective _ (canonPos r η).injective]
    let rngCnt (lo hi : ℕ) : ℕ := ((Ico lo hi).filter inIndep).card
    have heq_rng : (univ.filter fun i : Fin n => inIndep i.val).card = rngCnt 0 n := by
      refine card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; simp only [mem_filter, mem_Ico, mem_univ, true_and] at hi ⊢
        exact ⟨⟨Nat.zero_le _, i.isLt⟩, hi⟩
      · intro _ _ _ _ h; exact Fin.ext h
      · intro x hx
        simp only [mem_filter, mem_Ico] at hx
        exact ⟨⟨x, hx.1.2⟩, mem_filter.mpr ⟨mem_univ _, hx.2⟩, rfl⟩
    have rng_add : ∀ a c d, a ≤ c → c ≤ d → rngCnt a d = rngCnt a c + rngCnt c d := by
      intro a c d hac hcd
      rw [← card_union_of_disjoint]
      · rw [← filter_union, Ico_union_Ico_eq_Ico hac hcd]
      · exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive a c d)
    have h6 : rngCnt 0 b = (if η then 3 else 0) - e := by
      cases η
      · simp [b, rngCnt]
      · have hb : b = 6 := rfl
        rw [hb]; simp only [↓reduceIte]
        by_cases he : e = 0
        · rw [he, Nat.sub_zero]
          have hset : (Ico 0 6).filter inIndep = {0, 2, 4} := by
            ext x; simp only [mem_filter, mem_Ico, mem_insert, mem_singleton, inIndep, hb, he]
            constructor
            · rintro ⟨⟨_, hx⟩, h⟩; rw [ite_eq_left hx] at h; simpa using h
            · rintro (rfl | rfl | rfl) <;> simp
          unfold rngCnt; rw [hset]; decide
        · have he' : e = 1 := by simp only [↓reduceIte] at he1; omega
          rw [he']
          have hset : (Ico 0 6).filter inIndep = {0, 3} := by
            ext x; simp only [mem_filter, mem_Ico, mem_insert, mem_singleton, inIndep, hb, he']
            constructor
            · rintro ⟨⟨_, hx⟩, h⟩; rw [ite_eq_left hx] at h; simpa using h
            · rintro (rfl | rfl) <;> simp
          unfold rngCnt; rw [hset]; decide
    have ht_cnt : ∀ m, m ≤ t → rngCnt b (b + 12 * m) = 4 * m := by
      intro m; induction m with
      | zero => intro _; simp [rngCnt]
      | succ m ih =>
        intro hm
        rw [show b + 12 * (m + 1) = (b + 12 * m) + 12 by ring,
          rng_add b (b + 12 * m) _ (by omega) (by omega), ih (by omega)]
        set a := b + 12 * m
        have : (Ico a (a + 12)).filter inIndep = {a, a + 3, a + 6, a + 9} := by
          ext x; simp only [mem_filter, mem_Ico, mem_insert, mem_singleton, inIndep]
          constructor
          · rintro ⟨⟨h1, h2⟩, h⟩
            rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h; omega
          · rintro (rfl | rfl | rfl | rfl) <;>
              exact ⟨⟨by omega, by omega⟩, by rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega⟩
        have h4 : ({a, a + 3, a + 6, a + 9} : Finset ℕ).card = 4 := by
          rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
            card_insert_of_notMem (by simp), card_singleton]
        rw [show rngCnt a (a + 12) = 4 by unfold rngCnt; rw [this, h4]]; ring
    have hh_cnt : ∀ m, m ≤ h → rngCnt (b + 12 * t) (b + 12 * t + 8 * m) = 3 * m := by
      intro m; induction m with
      | zero => intro _; simp [rngCnt]
      | succ m ih =>
        intro hm
        rw [show b + 12 * t + 8 * (m + 1) = (b + 12 * t + 8 * m) + 8 by ring,
          rng_add (b + 12 * t) (b + 12 * t + 8 * m) _ (by omega) (by omega), ih (by omega)]
        set a := b + 12 * t + 8 * m
        have : (Ico a (a + 8)).filter inIndep = {a, a + 3, a + 5} := by
          ext x; simp only [mem_filter, mem_Ico, mem_insert, mem_singleton, inIndep]
          constructor
          · rintro ⟨⟨h1, h2⟩, h⟩
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)] at h; omega
          · rintro (rfl | rfl | rfl) <;>
              exact ⟨⟨by omega, by omega⟩,
                by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega⟩
        have h3 : ({a, a + 3, a + 5} : Finset ℕ).card = 3 := by
          rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
            card_singleton]
        rw [show rngCnt a (a + 8) = 3 by unfold rngCnt; rw [this, h3]]; ring
    have hs_cnt : ∀ m, m ≤ s → rngCnt (b + 12 * t + 8 * h) (b + 12 * t + 8 * h + 4 * m) = 2 * m := by
      intro m; induction m with
      | zero => intro _; simp [rngCnt]
      | succ m ih =>
        intro hm
        rw [show b + 12 * t + 8 * h + 4 * (m + 1) = (b + 12 * t + 8 * h + 4 * m) + 4 by ring,
          rng_add (b + 12 * t + 8 * h) (b + 12 * t + 8 * h + 4 * m) _ (by omega) (by omega),
          ih (by omega)]
        set a := b + 12 * t + 8 * h + 4 * m
        have : (Ico a (a + 4)).filter inIndep = {a, a + 2} := by
          ext x; simp only [mem_filter, mem_Ico, mem_insert, mem_singleton, inIndep]
          constructor
          · rintro ⟨⟨h1, h2⟩, h⟩
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at h; omega
          · rintro (rfl | rfl) <;>
              exact ⟨⟨by omega, by omega⟩,
                by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega⟩
        have h2 : ({a, a + 2} : Finset ℕ).card = 2 := by
          rw [card_insert_of_notMem (by simp), card_singleton]
        rw [show rngCnt a (a + 4) = 2 by unfold rngCnt; rw [this, h2]]; ring
    rw [heq_rng, rng_add 0 (b + 12 * t + 8 * h) n (by omega) (by omega),
      rng_add 0 (b + 12 * t) (b + 12 * t + 8 * h) (by omega) (by omega),
      rng_add 0 b (b + 12 * t) (by omega) (by omega), h6, ht_cnt t le_rfl, hh_cnt h le_rfl]
    have hn_eq : n = b + 12 * t + 8 * h + 4 * s := by omega
    rw [hn_eq, hs_cnt s le_rfl, hα_eq]
  -- Convert independence bounds to cover bounds via complement.
  refine ⟨⟨univ \ I₀, ?_, ?_⟩, ?_⟩
  · intro ed hed
    by_contra hno
    push Not at hno
    refine hI₀_indep ed hed fun v hv => ?_
    have := hno v hv
    simpa [mem_sdiff] using this
  · rw [card_sdiff_of_subset (subset_univ I₀), card_univ, card_vertex, hI₀_card]; omega
  · intro C hC
    have hI : Indep E (univ \ C) := by
      intro ed hed hsub
      obtain ⟨v, hv, hvC⟩ := hC ed hed
      exact (mem_sdiff.mp (hsub hv)).2 hvC
    have hle := indep_le (univ \ C) hI
    rw [card_sdiff_of_subset (subset_univ C), card_univ, card_vertex] at hle
    have hC_le : C.card ≤ n := by
      calc C.card ≤ Fintype.card (Vertex r η) := card_le_univ C
        _ = n := card_vertex r η
    omega

/-! ## Section 3: Switching Construction, Family `𝒴`, and Lower Tail -/

/-! ### 3.1 Derangement fraction `≥ 1/3` -/

/-- The finset of derangements (fixed-point-free permutations) of `Fin R`. -/
def derangements (R : ℕ) : Finset (Equiv.Perm (Fin R)) :=
  univ.filter fun π => ∀ i, π i ≠ i

/-- Permutations of `Fin R` fixing every element of `s` biject with `Equiv.Perm (Fin (R - s.card))`. -/
private theorem card_perm_fix_subset {R : ℕ} (s : Finset (Fin R)) :
    #{π : Equiv.Perm (Fin R) | ∀ i ∈ s, π i = i} = (R - s.card).factorial := by
  let S := univ.filter fun π : Equiv.Perm (Fin R) => ∀ i ∈ s, π i = i
  change S.card = (R - s.card).factorial
  let e : ↥S ≃ Equiv.Perm {i : Fin R // i ∉ s} :=
    { toFun := fun ⟨π, hπ⟩ =>
        { toFun := fun ⟨i, hi⟩ => ⟨π i, fun hmem => hi (by
            have hfix := (mem_filter.mp hπ).2 (π i) hmem
            exact π.injective hfix ▸ hmem)⟩
          invFun := fun ⟨i, hi⟩ => ⟨π.symm i, fun hmem => hi (by
            have hfix := (mem_filter.mp hπ).2 (π.symm i) hmem
            rw [Equiv.apply_symm_apply] at hfix
            exact hfix ▸ hmem)⟩
          left_inv := fun ⟨i, _⟩ => Subtype.ext (π.symm_apply_apply i)
          right_inv := fun ⟨i, _⟩ => Subtype.ext (π.apply_symm_apply i) }
      invFun := fun τ =>
        ⟨{ toFun := fun i => if h : i ∈ s then i else (τ ⟨i, h⟩).val
           invFun := fun i => if h : i ∈ s then i else (τ.symm ⟨i, h⟩).val
           left_inv := fun i => by
             by_cases h : i ∈ s
             · simp [h]
             · have h2 : (τ ⟨i, h⟩).val ∉ s := (τ ⟨i, h⟩).property
               simp [h, h2]
           right_inv := fun i => by
             by_cases h : i ∈ s
             · simp [h]
             · have h2 : (τ.symm ⟨i, h⟩).val ∉ s := (τ.symm ⟨i, h⟩).property
               simp [h, h2] },
          mem_filter.mpr ⟨mem_univ _, fun i hi => by simp [hi]⟩⟩
      left_inv := fun ⟨π, hπ⟩ => by
        apply Subtype.ext; ext i
        by_cases h : i ∈ s
        · simp [h, (mem_filter.mp hπ).2 i h]
        · simp [h]
      right_inv := fun τ => by
        ext ⟨i, hi⟩; simp [hi] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_perm]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

/-- Inclusion-exclusion (3rd-order Bonferroni): at least `1/3` of all permutations of `Fin R`
    are derangements for `R ≥ 2`. -/
theorem derangement_card_ge {R : ℕ} (hR : 2 ≤ R) :
    R.factorial ≤ 3 * (derangements R).card := by
  by_cases hR2 : R = 2
  · subst hR2
    have hmem : Equiv.swap (0 : Fin 2) 1 ∈ derangements 2 := by
      refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
      fin_cases i <;> decide
    have hpos : 1 ≤ (derangements 2).card := card_pos.mpr ⟨_, hmem⟩
    norm_num; omega
  have hR3 : 3 ≤ R := by omega
  let fixSet (π : Equiv.Perm (Fin R)) : Finset (Fin R) := univ.filter fun i => π i = i
  -- Pointwise 3rd-order Bonferroni inequality on `m = (fixSet π).card`:
  have bonf : ∀ m : ℕ,
      (6 : ℤ) - 6 * m + 3 * (2 * (m.choose 2 : ℤ)) - (6 * (m.choose 3 : ℤ)) ≤
        if m = 0 then 6 else 0 := by
    intro m
    rcases m with _ | _ | _ | _ | m
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      have h2 : 2 * (m + 4).choose 2 = (m + 4) * (m + 3) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 4)).two_dvd
      have h3 : 6 * (m + 4).choose 3 = (m + 4) * (m + 3) * (m + 2) := by
        have := Nat.descFactorial_eq_factorial_mul_choose (m + 4) 3
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at this
        have h1 : m + 4 - 2 = m + 2 := by omega
        have h2' : m + 4 - 1 = m + 3 := by omega
        have h0 : m + 4 - 0 = m + 4 := by omega
        rw [h1, h2', h0] at this
        linarith
      have h2z : (2 * ((m + 4).choose 2 : ℤ)) = (m + 4 : ℤ) * (m + 3) := by exact_mod_cast h2
      have h3z : (6 * ((m + 4).choose 3 : ℤ)) = (m + 4 : ℤ) * (m + 3) * (m + 2) := by
        exact_mod_cast h3
      rw [h2z, h3z]
      push_cast
      nlinarith
  have hsum := sum_le_sum (s := (univ : Finset (Equiv.Perm (Fin R)))) fun π _ =>
    bonf (fixSet π).card
  -- Evaluate each of the 5 sums.
  have s0 : ∑ _π : Equiv.Perm (Fin R), (6 : ℤ) = 6 * (R.factorial : ℤ) := by
    simp [Fintype.card_perm, Fintype.card_fin, mul_comm]
  have s1 : ∑ π : Equiv.Perm (Fin R), ((fixSet π).card : ℤ) = (R.factorial : ℤ) := by
    have hnat : ∑ π : Equiv.Perm (Fin R), (fixSet π).card = R.factorial := by
      simp only [fixSet, card_filter]
      rw [sum_comm]
      have hinner : ∀ i : Fin R, (∑ π : Equiv.Perm (Fin R), if π i = i then 1 else 0) =
          (R - 1).factorial := fun i => by
        have h := card_perm_fix_subset ({i} : Finset (Fin R))
        simp only [card_singleton, mem_singleton, forall_eq] at h
        rw [← card_filter]; exact h
      simp only [hinner, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      exact Nat.mul_factorial_pred (by omega : R ≠ 0)
    exact_mod_cast hnat
  have s_choose : ∀ k : ℕ, k ≤ R →
      ∑ π : Equiv.Perm (Fin R), ((fixSet π).card.choose k : ℕ) =
        R.choose k * (R - k).factorial := by
    intro k hk
    have h1 : ∀ π : Equiv.Perm (Fin R), (fixSet π).card.choose k =
        ∑ s ∈ (univ : Finset (Fin R)).powersetCard k, if s ⊆ fixSet π then 1 else 0 := by
      intro π
      rw [← card_powersetCard, ← card_filter]
      congr 1; ext s
      simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
      exact ⟨fun ⟨hsub, hc⟩ => ⟨hc, hsub⟩, fun ⟨hc, hsub⟩ => ⟨hsub, hc⟩⟩
    simp_rw [h1]
    rw [sum_comm]
    have hinner : ∀ s ∈ (univ : Finset (Fin R)).powersetCard k,
        (∑ π : Equiv.Perm (Fin R), if s ⊆ fixSet π then 1 else 0) = (R - k).factorial := by
      intro s hs
      have hsc : s.card = k := (mem_powersetCard.mp hs).2
      rw [← hsc, ← card_perm_fix_subset s, ← card_filter]
      congr 1; ext π
      simp [fixSet, subset_iff]
    rw [sum_congr rfl hinner, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
      smul_eq_mul]
  have s2 : 2 * (∑ π : Equiv.Perm (Fin R), ((fixSet π).card.choose 2 : ℤ)) = (R.factorial : ℤ) := by
    have h := s_choose 2 (by omega)
    have hnat : 2 * (R.choose 2 * (R - 2).factorial) = R.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show 2 ≤ R by omega)
      simp only [Nat.factorial] at this
      linarith
    exact_mod_cast (by rw [h]; exact hnat)
  have s3 : 6 * (∑ π : Equiv.Perm (Fin R), ((fixSet π).card.choose 3 : ℤ)) = (R.factorial : ℤ) := by
    have h := s_choose 3 hR3
    have hnat : 6 * (R.choose 3 * (R - 3).factorial) = R.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial hR3
      simp only [Nat.factorial] at this
      linarith
    exact_mod_cast (by rw [h]; exact hnat)
  have srhs : ∑ π : Equiv.Perm (Fin R), (if (fixSet π).card = 0 then (6 : ℤ) else 0) =
      6 * ((derangements R).card : ℤ) := by
    have hnat : ∑ π : Equiv.Perm (Fin R), (if (fixSet π).card = 0 then 6 else 0) =
        6 * (derangements R).card := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_filter]
      congr 1; ext π
      simp only [derangements, fixSet, mem_filter, mem_univ, true_and, card_eq_zero,
        filter_eq_empty_iff]
      exact ⟨fun h i => h trivial, fun h i _ => h i⟩
    exact_mod_cast hnat
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at hsum
  rw [s0, s1, s2, s3, srhs] at hsum
  omega

/-! ### 3.2 Cycle Independent Set Count and Avoiding Bijection Count -/

/-- Independent set on the cyclic `4*R`-graph `Fin (4*R)`. -/
def CycleIndep (R : ℕ) (I : Finset (Fin (4 * R))) : Prop :=
  ∀ i : Fin (4 * R), ¬ (i ∈ I ∧ ⟨(i.val + 1) % (4 * R), Nat.mod_lt _ (Fin.pos i)⟩ ∈ I)

/-- Helper: independent sets of size `m` on the path `0..N-1` inject into `powersetCard m (range (N + 1 - m))`. -/
private theorem path_indep_card_le (N m : ℕ) :
    #{I : Finset (Fin N) | I.card = m ∧ ∀ i j : Fin N, i ∈ I → j ∈ I → i.val + 1 ≠ j.val} ≤
      (N + 1 - m).choose m := by
  by_cases hm : N + 1 < m
  · have hempty : (univ.filter fun I : Finset (Fin N) => I.card = m ∧
        ∀ i j : Fin N, i ∈ I → j ∈ I → i.val + 1 ≠ j.val) = ∅ := by
      ext I; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨hc, _⟩
      have := card_le_univ I; rw [Fintype.card_fin] at this; omega
    change (univ.filter fun I : Finset (Fin N) => I.card = m ∧
        ∀ i j : Fin N, i ∈ I → j ∈ I → i.val + 1 ≠ j.val).card ≤ _
    rw [hempty, card_empty]; exact Nat.zero_le _
  let compress (I : Finset (Fin N)) : Finset ℕ :=
    I.image fun x => x.val - (I.filter fun y => y.val < x.val).card
  rw [← card_range (N + 1 - m), ← card_powersetCard]
  refine card_le_card_of_injOn compress ?_ ?_
  · intro I hI
    obtain ⟨hcard, hgap⟩ := (mem_filter.mp hI).2
    have hlt_lt : ∀ x ∈ I, ∀ y ∈ I, x.val < y.val →
        x.val - (I.filter fun z => z.val < x.val).card <
        y.val - (I.filter fun z => z.val < y.val).card := by
      intro x hx y hy hxy
      have hne : x.val + 1 ≠ y.val := hgap x y hx hy
      have hsub : insert x (I.filter fun z => z.val < x.val) ⊆ I.filter fun z => z.val < y.val := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_filter.mpr ⟨hx, hxy⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp hz').1, (mem_filter.mp hz').2.trans hxy⟩
      have hnot : x ∉ I.filter fun z => z.val < x.val := by simp
      have hcard_lt : (I.filter fun z => z.val < x.val).card + 1 ≤
          (I.filter fun z => z.val < y.val).card := by
        rw [← card_insert_of_notMem hnot]; exact card_le_card hsub
      -- Wait: we also need `y.val - rank(y) > x.val - rank(x)`, i.e., `rank(y) - rank(x) < y.val - x.val`.
      -- Every element `z ∈ I` with `x.val ≤ z.val < y.val` has `z.val ∈ [x.val, y.val - 1]` and
      -- `x.val + 1` is NOT in `I` (and `x.val + 1 < y.val` since `x.val + 1 ≠ y.val`),
      -- so there are at most `(y.val - x.val) - 1` elements of `I` in `[x.val, y.val)`!
      have hdiff : ((I.filter fun z => z.val < y.val) \ (I.filter fun z => z.val < x.val)).card <
          y.val - x.val := by
        have hsub2 : ((I.filter fun z => z.val < y.val) \ (I.filter fun z => z.val < x.val)).image
            Fin.val ⊆ (Ico x.val y.val).erase (x.val + 1) := by
          intro v hv
          rcases mem_image.mp hv with ⟨z, hz, rfl⟩
          rw [mem_sdiff, mem_filter, mem_filter] at hz
          refine mem_erase.mpr ⟨fun heq => hgap x z hx hz.1.1 heq.symm, mem_Ico.mpr ⟨?_, hz.1.2⟩⟩
          by_contra hlt'; exact hz.2 ⟨hz.1.1, by omega⟩
        have hcard2 := card_le_card hsub2
        rw [card_image_of_injective _ Fin.val_injective,
          card_erase_of_mem (mem_Ico.mpr ⟨by omega, by omega⟩), Nat.card_Ico] at hcard2
        omega
      have hsub3 : I.filter (fun z => z.val < x.val) ⊆ I.filter (fun z => z.val < y.val) :=
        fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans hxy⟩
      have hsdiff := card_sdiff_of_subset hsub3
      have hle_x : (I.filter fun z => z.val < x.val).card ≤ x.val := by
        have hsub4 : (I.filter fun z => z.val < x.val).image Fin.val ⊆ range x.val := by
          intro v hv; rcases mem_image.mp hv with ⟨z, hz, rfl⟩
          exact mem_range.mpr (mem_filter.mp hz).2
        have := card_le_card hsub4
        rwa [card_image_of_injective _ Fin.val_injective, card_range] at this
      omega
    have hinj : Set.InjOn (fun x : Fin N => x.val - (I.filter fun y => y.val < x.val).card) I := by
      intro x hx y hy heq
      rcases lt_trichotomy x.val y.val with h | h | h
      · exact ((hlt_lt x hx y hy h).ne heq).elim
      · exact Fin.ext h
      · exact ((hlt_lt y hy x hx h).ne heq.symm).elim
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro v hv
      rcases mem_image.mp hv with ⟨x, hx, rfl⟩
      refine mem_range.mpr ?_
      -- Elements of `I` with `z.val ≥ x.val` are in `[x.val, N-1]` and none can be adjacent,
      -- Wait: even simpler: `(I.filter (z.val > x.val)).card ≤ (N - 1 - x.val)` and actually
      -- `x.val - #{z ∈ I | z < x} + #{z ∈ I | z ≥ x} ≤ N`:
      -- Wait: `#{z ∈ I | z > x}` elements lie in `[x+2, N-1]` (since `x+1 ∉ I`!)...
      -- Let's prove `x.val + #{z ∈ I | z > x} ≤ N - 1` when `#{z ∈ I | z > x} ≥ 1`,
      -- OR directly: `I.card = #{z < x} + 1 + #{z > x}`, and `#{z > x} ≤ N - 1 - x.val`?
      -- Wait: if `x = N - 1`, `#{z > x} = 0`, so `x - #{z < x} = N - 1 - (m - 1) = N - m < N + 1 - m`!
      -- And if `#{z > x} > 0`, let `y` be the max of `I`: by `hlt_lt`, `compress x < compress y ≤ N - m`!
      by_cases hmax : ∀ y ∈ I, y.val ≤ x.val
      · have heq_f : I.filter (fun z => z.val < x.val) = I.erase x := by
          ext z; simp only [mem_filter, mem_erase]
          constructor
          · rintro ⟨hz, hlt⟩; exact ⟨fun h => by subst h; exact lt_irrefl _ hlt, hz⟩
          · rintro ⟨hne, hz⟩; have := hmax z hz
            exact ⟨hz, lt_of_le_of_ne this fun h => hne (Fin.ext h)⟩
        rw [heq_f, card_erase_of_mem hx, hcard]
        have hxlt : x.val < N := x.isLt
        have hmpos : 1 ≤ m := by rw [← hcard]; exact card_pos.mpr ⟨x, hx⟩
        have hle_x : (I.erase x).card ≤ x.val := by
          rw [← heq_f]
          have hsub4 : (I.filter fun z => z.val < x.val).image Fin.val ⊆ range x.val := by
            intro u hu; rcases mem_image.mp hu with ⟨z, hz, rfl⟩
            exact mem_range.mpr (mem_filter.mp hz).2
          have := card_le_card hsub4
          rwa [card_image_of_injective _ Fin.val_injective, card_range] at this
        rw [card_erase_of_mem hx, hcard] at hle_x
        omega
      · push Not at hmax
        obtain ⟨y₀, hy₀, hxy₀⟩ := hmax
        obtain ⟨y, hyI, hymax⟩ := exists_max_image I Fin.val ⟨y₀, hy₀⟩
        have hxy : x.val < y.val := lt_of_lt_of_le hxy₀ (hymax y₀ hy₀)
        have hlt_xy := hlt_lt x hx y hyI hxy
        have heq_f : I.filter (fun z => z.val < y.val) = I.erase y := by
          ext z; simp only [mem_filter, mem_erase]
          constructor
          · rintro ⟨hz, hlt⟩; exact ⟨fun h => by subst h; exact lt_irrefl _ hlt, hz⟩
          · rintro ⟨hne, hz⟩; have := hymax z hz
            exact ⟨hz, lt_of_le_of_ne this fun h => hne (Fin.ext h)⟩
        rw [heq_f, card_erase_of_mem hyI, hcard] at hlt_xy
        have hylt : y.val < N := y.isLt
        have hmpos : 1 ≤ m := by rw [← hcard]; exact card_pos.mpr ⟨x, hx⟩
        omega
    · rw [card_image_of_injOn hinj, hcard]
  · -- Injectivity of `compress`: given `compress I`, `x ∈ I` has `x.val = c + rank(c)` where `rank` is the same!
    intro I₁ hI₁ I₂ hI₂ heq
    have recover : ∀ (I : Finset (Fin N)),
        (∀ i j : Fin N, i ∈ I → j ∈ I → i.val + 1 ≠ j.val) →
        I.image Fin.val = (compress I).image fun c => c + ((compress I).filter (· < c)).card := by
      intro I hgap
      have hlt_lt : ∀ x ∈ I, ∀ y ∈ I, x.val < y.val →
          x.val - (I.filter fun z => z.val < x.val).card <
          y.val - (I.filter fun z => z.val < y.val).card := by
        intro x hx y hy hxy
        have hdiff : ((I.filter fun z => z.val < y.val) \ (I.filter fun z => z.val < x.val)).card <
            y.val - x.val := by
          have hsub2 : ((I.filter fun z => z.val < y.val) \ (I.filter fun z => z.val < x.val)).image
              Fin.val ⊆ (Ico x.val y.val).erase (x.val + 1) := by
            intro v hv
            rcases mem_image.mp hv with ⟨z, hz, rfl⟩
            rw [mem_sdiff, mem_filter, mem_filter] at hz
            refine mem_erase.mpr ⟨fun h => hgap x z hx hz.1.1 h.symm, mem_Ico.mpr ⟨?_, hz.1.2⟩⟩
            by_contra hlt'; exact hz.2 ⟨hz.1.1, by omega⟩
          have hcard2 := card_le_card hsub2
          have hne : x.val + 1 ≠ y.val := hgap x y hx hy
          rw [card_image_of_injective _ Fin.val_injective,
            card_erase_of_mem (mem_Ico.mpr ⟨by omega, by omega⟩), Nat.card_Ico] at hcard2
          omega
        have hsub3 : I.filter (fun z => z.val < x.val) ⊆ I.filter (fun z => z.val < y.val) :=
          fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans hxy⟩
        have hsdiff := card_sdiff_of_subset hsub3
        have hle_x : (I.filter fun z => z.val < x.val).card ≤ x.val := by
          have hsub4 : (I.filter fun z => z.val < x.val).image Fin.val ⊆ range x.val := by
            intro v hv; rcases mem_image.mp hv with ⟨z, hz, rfl⟩
            exact mem_range.mpr (mem_filter.mp hz).2
          have := card_le_card hsub4
          rwa [card_image_of_injective _ Fin.val_injective, card_range] at this
        omega
      ext v
      simp only [mem_image, compress]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x.val - (I.filter fun z => z.val < x.val).card, ⟨x, hx, rfl⟩, ?_⟩
        have hrank : ((I.image fun z => z.val - (I.filter fun w => w.val < z.val).card).filter
            (· < x.val - (I.filter fun z => z.val < x.val).card)).card =
            (I.filter fun z => z.val < x.val).card := by
          refine (card_bij (fun z _ => z.val - (I.filter fun w => w.val < z.val).card) ?_ ?_ ?_).symm
          · intro z hz
            obtain ⟨hzI, hzx⟩ := mem_filter.mp hz
            exact mem_filter.mpr ⟨mem_image_of_mem _ hzI, hlt_lt z hzI x hx hzx⟩
          · intro z₁ hz₁ z₂ hz₂ h
            rcases lt_trichotomy z₁.val z₂.val with hlt | heq' | hlt
            · exact ((hlt_lt z₁ (mem_filter.mp hz₁).1 z₂ (mem_filter.mp hz₂).1 hlt).ne h).elim
            · exact Fin.ext heq'
            · exact ((hlt_lt z₂ (mem_filter.mp hz₂).1 z₁ (mem_filter.mp hz₁).1 hlt).ne h.symm).elim
          · intro c hc
            obtain ⟨hcimg, hclt⟩ := mem_filter.mp hc
            obtain ⟨z, hzI, rfl⟩ := mem_image.mp hcimg
            refine ⟨z, mem_filter.mpr ⟨hzI, ?_⟩, rfl⟩
            by_contra hge
            rcases eq_or_lt_of_le (not_lt.mp hge) with hEq | hgt
            · rw [Fin.ext hEq] at hclt; exact lt_irrefl _ hclt
            · exact (lt_asymm hclt (hlt_lt x hx z hzI hgt)).elim
        rw [hrank]
        have hle_x : (I.filter fun z => z.val < x.val).card ≤ x.val := by
          have hsub4 : (I.filter fun z => z.val < x.val).image Fin.val ⊆ range x.val := by
            intro u hu; rcases mem_image.mp hu with ⟨z, hz, rfl⟩
            exact mem_range.mpr (mem_filter.mp hz).2
          have := card_le_card hsub4
          rwa [card_image_of_injective _ Fin.val_injective, card_range] at this
        omega
      · rintro ⟨c, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        have hrank : ((I.image fun z => z.val - (I.filter fun w => w.val < z.val).card).filter
            (· < x.val - (I.filter fun z => z.val < x.val).card)).card =
            (I.filter fun z => z.val < x.val).card := by
          refine (card_bij (fun z _ => z.val - (I.filter fun w => w.val < z.val).card) ?_ ?_ ?_).symm
          · intro z hz
            obtain ⟨hzI, hzx⟩ := mem_filter.mp hz
            exact mem_filter.mpr ⟨mem_image_of_mem _ hzI, hlt_lt z hzI x hx hzx⟩
          · intro z₁ hz₁ z₂ hz₂ h
            rcases lt_trichotomy z₁.val z₂.val with hlt | heq' | hlt
            · exact ((hlt_lt z₁ (mem_filter.mp hz₁).1 z₂ (mem_filter.mp hz₂).1 hlt).ne h).elim
            · exact Fin.ext heq'
            · exact ((hlt_lt z₂ (mem_filter.mp hz₂).1 z₁ (mem_filter.mp hz₁).1 hlt).ne h.symm).elim
          · intro c hc
            obtain ⟨hcimg, hclt⟩ := mem_filter.mp hc
            obtain ⟨z, hzI, rfl⟩ := mem_image.mp hcimg
            refine ⟨z, mem_filter.mpr ⟨hzI, ?_⟩, rfl⟩
            by_contra hge
            rcases eq_or_lt_of_le (not_lt.mp hge) with hEq | hgt
            · rw [Fin.ext hEq] at hclt; exact lt_irrefl _ hclt
            · exact (lt_asymm hclt (hlt_lt x hx z hzI hgt)).elim
        rw [hrank]
        have hle_x : (I.filter fun z => z.val < x.val).card ≤ x.val := by
          have hsub4 : (I.filter fun z => z.val < x.val).image Fin.val ⊆ range x.val := by
            intro u hu; rcases mem_image.mp hu with ⟨z, hz, rfl⟩
            exact mem_range.mpr (mem_filter.mp hz).2
          have := card_le_card hsub4
          rwa [card_image_of_injective _ Fin.val_injective, card_range] at this
        omega
    have h1 := recover I₁ (mem_filter.mp hI₁).2.2
    have h2 := recover I₂ (mem_filter.mp hI₂).2.2
    rw [heq] at h1
    have himg : I₁.image Fin.val = I₂.image Fin.val := h1.trans h2.symm
    ext x
    have hx := Finset.ext_iff.mp himg x.val
    simp only [mem_image] at hx
    constructor
    · intro h; obtain ⟨y, hy, hyx⟩ := hx.mp ⟨x, h, rfl⟩; exact (Fin.ext hyx) ▸ hy
    · intro h; obtain ⟨y, hy, hyx⟩ := hx.mpr ⟨x, h, rfl⟩; exact (Fin.ext hyx) ▸ hy

/-- At most `2 * (2*R + l).choose (2*l)` independent sets of size `2*R - l` on the `4*R`-cycle. -/
theorem cycleIndep_card_le {R l : ℕ} (hR : 1 ≤ R) (hl : l ≤ 2 * R) :
    #{I : Finset (Fin (4 * R)) | CycleIndep R I ∧ I.card = 2 * R - l} ≤
      2 * (2 * R + l).choose (2 * l) := by
  let S := univ.filter fun I : Finset (Fin (4 * R)) => CycleIndep R I ∧ I.card = 2 * R - l
  have hzero : (0 : ℕ) < 4 * R := by omega
  let z0 : Fin (4 * R) := ⟨0, hzero⟩
  let S0 := S.filter fun I => z0 ∉ I
  let S1 := S.filter fun I => z0 ∈ I
  have hsplit : S.card = S0.card + S1.card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext I; simp only [S0, S1, mem_union, mem_filter]; tauto
    · exact disjoint_left.mpr fun I h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
  -- Bound `S0.card ≤ (2*R + l).choose (2*l)` via `path_indep_card_le (4*R - 1) (2*R - l)`.
  have hS0 : S0.card ≤ (2 * R + l).choose (2 * l) := by
    let shift (I : Finset (Fin (4 * R))) : Finset (Fin (4 * R - 1)) :=
      I.biUnion fun x => if h : 0 < x.val then {⟨x.val - 1, by omega⟩} else ∅
    have hle : S0.card ≤ #{J : Finset (Fin (4 * R - 1)) | J.card = 2 * R - l ∧
        ∀ i j : Fin (4 * R - 1), i ∈ J → j ∈ J → i.val + 1 ≠ j.val} := by
      refine card_le_card_of_injOn shift ?_ ?_
      · intro I hI
        obtain ⟨hIS, h0⟩ := mem_filter.mp hI
        obtain ⟨hcyc, hcard⟩ := (mem_filter.mp hIS).2
        have hpos : ∀ x ∈ I, 0 < x.val := fun x hx =>
          Nat.pos_of_ne_zero fun h => h0 ((show z0 = x from Fin.ext h.symm) ▸ hx)
        have hmem_shift : ∀ y : Fin (4 * R - 1), y ∈ shift I ↔
            (⟨y.val + 1, by omega⟩ : Fin (4 * R)) ∈ I := by
          intro y; simp only [shift, mem_biUnion]
          constructor
          · rintro ⟨x, hxI, hxy⟩
            have hxp := hpos x hxI
            rw [dite_eq_left hxp, mem_singleton] at hxy
            have hv := congrArg Fin.val hxy
            simp only at hv
            have : (⟨y.val + 1, by omega⟩ : Fin (4 * R)) = x := Fin.ext (by dsimp only; omega)
            rwa [this]
          · intro hyI
            refine ⟨⟨y.val + 1, by omega⟩, hyI, ?_⟩
            rw [dite_eq_left (by omega : 0 < y.val + 1), mem_singleton]
            ext; simp
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
        · rw [← hcard]
          refine card_bij (fun y _ => (⟨y.val + 1, by omega⟩ : Fin (4 * R))) ?_ ?_ ?_
          · intro y hy; exact (hmem_shift y).mp hy
          · intro _ _ _ _ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
          · intro x hx
            have hxp := hpos x hx
            refine ⟨⟨x.val - 1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
            rw [hmem_shift]; convert hx using 1; ext; dsimp only; omega
        · intro i j hi hj hadj
          have hi' := (hmem_shift i).mp hi
          have hj' := (hmem_shift j).mp hj
          refine hcyc ⟨i.val + 1, by omega⟩ ⟨hi', ?_⟩
          have hmod : (i.val + 1 + 1) % (4 * R) = j.val + 1 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          convert hj' using 1; exact Fin.ext hmod
      · intro I₁ hI₁ I₂ hI₂ heq
        have h0₁ := (mem_filter.mp hI₁).2
        have h0₂ := (mem_filter.mp hI₂).2
        ext x
        by_cases hx0 : x.val = 0
        · have hx : x = z0 := Fin.ext hx0; rw [hx]; simp [h0₁, h0₂]
        · have hxp : 0 < x.val := Nat.pos_of_ne_zero hx0
          let y : Fin (4 * R - 1) := ⟨x.val - 1, by omega⟩
          have hmem : ∀ I, z0 ∉ I → (y ∈ shift I ↔ x ∈ I) := fun I h0 => by
            simp only [shift, mem_biUnion]
            constructor
            · rintro ⟨w, hwI, hwy⟩
              have hwp : 0 < w.val := Nat.pos_of_ne_zero fun h =>
                h0 ((show z0 = w from Fin.ext h.symm) ▸ hwI)
              rw [dite_eq_left hwp, mem_singleton] at hwy
              have hv := congrArg Fin.val hwy; simp [y] at hv
              have : x = w := Fin.ext (by omega)
              rwa [this]
            · intro hxI
              refine ⟨x, hxI, ?_⟩
              rw [dite_eq_left hxp, mem_singleton]
          rw [← hmem I₁ h0₁, ← hmem I₂ h0₂, heq]
    have hp := hle.trans (path_indep_card_le (4 * R - 1) (2 * R - l))
    have hsub : 4 * R - 1 + 1 - (2 * R - l) = 2 * R + l := by omega
    rw [hsub, ← Nat.choose_symm (by omega : 2 * R - l ≤ 2 * R + l),
      show 2 * R + l - (2 * R - l) = 2 * l by omega] at hp
    exact hp
  -- Bound `S1.card ≤ (2*R + l).choose (2*l)` via `path_indep_card_le (4*R - 3) (2*R - l - 1)`.
  have hS1 : S1.card ≤ (2 * R + l).choose (2 * l) := by
    by_cases hm0 : 2 * R - l = 0
    · have hempty : S1 = ∅ := by
        ext I; simp only [S1, S, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        rintro ⟨⟨_, hc⟩, h0⟩
        have := card_pos.mpr ⟨z0, h0⟩; omega
      rw [hempty, card_empty]; exact Nat.zero_le _
    let shift2 (I : Finset (Fin (4 * R))) : Finset (Fin (4 * R - 3)) :=
      I.biUnion fun x => if h : 2 ≤ x.val ∧ x.val < 4 * R - 1 then {⟨x.val - 2, by omega⟩} else ∅
    have hle : S1.card ≤ #{J : Finset (Fin (4 * R - 3)) | J.card = 2 * R - l - 1 ∧
        ∀ i j : Fin (4 * R - 3), i ∈ J → j ∈ J → i.val + 1 ≠ j.val} := by
      refine card_le_card_of_injOn shift2 ?_ ?_
      · intro I hI
        obtain ⟨hIS, h0⟩ := mem_filter.mp hI
        obtain ⟨hcyc, hcard⟩ := (mem_filter.mp hIS).2
        have hnot1 : (⟨1, by omega⟩ : Fin (4 * R)) ∉ I := fun h1 =>
          hcyc z0 ⟨h0, by convert h1 using 1; ext; simp [z0, Nat.mod_eq_of_lt (by omega : 1 < 4 * R)]⟩
        have hnotlast : (⟨4 * R - 1, by omega⟩ : Fin (4 * R)) ∉ I := fun hlast =>
          hcyc ⟨4 * R - 1, by omega⟩ ⟨hlast, by
            convert h0 using 1; ext; simp [z0, show 4 * R - 1 + 1 = 4 * R by omega]⟩
        have hrange : ∀ x ∈ I.erase z0, 2 ≤ x.val ∧ x.val < 4 * R - 1 := by
          intro x hx
          obtain ⟨hne, hxI⟩ := mem_erase.mp hx
          have hx0 : x.val ≠ 0 := fun h => hne (Fin.ext h)
          have hx1 : x.val ≠ 1 := fun h =>
            hnot1 ((show (⟨1, by omega⟩ : Fin (4 * R)) = x from Fin.ext h.symm) ▸ hxI)
          have hxl : x.val ≠ 4 * R - 1 := fun h =>
            hnotlast ((show (⟨4 * R - 1, by omega⟩ : Fin (4 * R)) = x from Fin.ext h.symm) ▸ hxI)
          omega
        have hmem_shift : ∀ y : Fin (4 * R - 3), y ∈ shift2 I ↔
            (⟨y.val + 2, by omega⟩ : Fin (4 * R)) ∈ I := by
          intro y; simp only [shift2, mem_biUnion]
          constructor
          · rintro ⟨x, hxI, hxy⟩
            by_cases hr : 2 ≤ x.val ∧ x.val < 4 * R - 1
            · rw [dite_eq_left hr, mem_singleton] at hxy
              have hv := congrArg Fin.val hxy; simp at hv
              have : (⟨y.val + 2, by omega⟩ : Fin (4 * R)) = x := Fin.ext (by dsimp only; omega)
              rwa [this]
            · rw [dite_eq_right hr] at hxy; exact (notMem_empty _ hxy).elim
          · intro hyI
            refine ⟨⟨y.val + 2, by omega⟩, hyI, ?_⟩
            rw [dite_eq_left (by omega : 2 ≤ y.val + 2 ∧ y.val + 2 < 4 * R - 1), mem_singleton]
            ext; simp
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
        · have her : (I.erase z0).card = 2 * R - l - 1 := by rw [card_erase_of_mem h0, hcard]
          rw [← her]
          refine card_bij (fun y _ => (⟨y.val + 2, by omega⟩ : Fin (4 * R))) ?_ ?_ ?_
          · intro y hy
            exact mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp [z0] at this,
              (hmem_shift y).mp hy⟩
          · intro _ _ _ _ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
          · intro x hx
            have hr := hrange x hx
            refine ⟨⟨x.val - 2, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
            rw [hmem_shift]; convert (mem_erase.mp hx).2 using 1; ext; dsimp only; omega
        · intro i j hi hj hadj
          have hi' := (hmem_shift i).mp hi
          have hj' := (hmem_shift j).mp hj
          refine hcyc ⟨i.val + 2, by omega⟩ ⟨hi', ?_⟩
          have hmod : (i.val + 2 + 1) % (4 * R) = j.val + 2 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          convert hj' using 1; exact Fin.ext hmod
      · intro I₁ hI₁ I₂ hI₂ heq
        have h0₁ := (mem_filter.mp hI₁).2
        have h0₂ := (mem_filter.mp hI₂).2
        have hcyc₁ := (mem_filter.mp (mem_filter.mp hI₁).1).2.1
        have hcyc₂ := (mem_filter.mp (mem_filter.mp hI₂).1).2.1
        have hnot1 : ∀ I, CycleIndep R I → z0 ∈ I → (⟨1, by omega⟩ : Fin (4 * R)) ∉ I :=
          fun I hc h0 h1 => hc z0 ⟨h0, by
            convert h1 using 1; ext; simp [z0, Nat.mod_eq_of_lt (by omega : 1 < 4 * R)]⟩
        have hnotl : ∀ I, CycleIndep R I → z0 ∈ I → (⟨4 * R - 1, by omega⟩ : Fin (4 * R)) ∉ I :=
          fun I hc h0 hl' => hc ⟨4 * R - 1, by omega⟩ ⟨hl', by
            convert h0 using 1; ext; simp [z0, show 4 * R - 1 + 1 = 4 * R by omega]⟩
        ext x
        by_cases hx0 : x.val = 0
        · rw [show x = z0 from Fin.ext hx0]; simp [h0₁, h0₂]
        · by_cases hx1 : x.val = 1
          · rw [show x = ⟨1, by omega⟩ from Fin.ext hx1]
            simp [hnot1 I₁ hcyc₁ h0₁, hnot1 I₂ hcyc₂ h0₂]
          · by_cases hxl : x.val = 4 * R - 1
            · rw [show x = ⟨4 * R - 1, by omega⟩ from Fin.ext hxl]
              simp [hnotl I₁ hcyc₁ h0₁, hnotl I₂ hcyc₂ h0₂]
            · let y : Fin (4 * R - 3) := ⟨x.val - 2, by omega⟩
              have hmem : ∀ I, (y ∈ shift2 I ↔ x ∈ I) := fun I => by
                simp only [shift2, mem_biUnion]
                constructor
                · rintro ⟨w, hwI, hwy⟩
                  by_cases hr : 2 ≤ w.val ∧ w.val < 4 * R - 1
                  · rw [dite_eq_left hr, mem_singleton] at hwy
                    have hv := congrArg Fin.val hwy; simp [y] at hv
                    have : x = w := Fin.ext (by omega)
                    rwa [this]
                  · rw [dite_eq_right hr] at hwy; exact (notMem_empty _ hwy).elim
                · intro hxI
                  refine ⟨x, hxI, ?_⟩
                  rw [dite_eq_left (by omega : 2 ≤ x.val ∧ x.val < 4 * R - 1), mem_singleton]
              rw [← hmem I₁, ← hmem I₂, heq]
    have hp := hle.trans (path_indep_card_le (4 * R - 3) (2 * R - l - 1))
    have hsub : 4 * R - 3 + 1 - (2 * R - l - 1) = 2 * R + l - 1 := by omega
    rw [hsub, ← Nat.choose_symm (by omega : 2 * R - l - 1 ≤ 2 * R + l - 1),
      show 2 * R + l - 1 - (2 * R - l - 1) = 2 * l by omega] at hp
    exact hp.trans (Nat.choose_le_choose (2 * l) (by omega))
  change S.card ≤ 2 * (2 * R + l).choose (2 * l)
  omega

/-- Number of permutations `π : Equiv.Perm (Fin R)` mapping `A` disjointly from `C`. -/
theorem avoidBijection_card {R : ℕ} (A C : Finset (Fin R)) :
    #{π : Equiv.Perm (Fin R) | ∀ i ∈ A, π i ∉ C} =
      (R - C.card).descFactorial A.card * (R - A.card).factorial := by
  -- Induction on `A` using `Finset.induction_on`? Better: fibre over `f : ↥A ↪ ↥(univ \ C)`.
  let Good := univ.filter fun π : Equiv.Perm (Fin R) => ∀ i ∈ A, π i ∉ C
  let Emb := (↥A ↪ ↥(univ \ C))
  let restrict (π : ↥Good) : Emb :=
    ⟨fun x => ⟨π.val x.val, mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp π.property).2 x.val x.property⟩⟩,
     fun x y h => Subtype.ext (π.val.injective (congrArg Subtype.val h))⟩
  have hfibre : ∀ f : Emb, #{π : ↥Good | restrict π = f} = (R - A.card).factorial := by
    intro f
    let img : Finset (Fin R) := univ.image fun x : ↥A => (f x).val
    have himg_card : img.card = A.card := by
      rw [card_image_of_injective _ (fun x y h => f.injective (Subtype.ext h)),
        card_univ, Fintype.card_coe]
    let e : {π : ↥Good // restrict π = f} ≃ ({i : Fin R // i ∉ A} ≃ {j : Fin R // j ∉ img}) :=
      { toFun := fun ⟨⟨π, hπ⟩, hf⟩ =>
          { toFun := fun ⟨i, hi⟩ => ⟨π i, fun hmem => by
              rcases mem_image.mp hmem with ⟨x, _, hx⟩
              have hfx : π x.val = (f x).val := by
                have := congrFun (congrArg DFunLike.coe hf) x
                exact congrArg Subtype.val this
              exact hi ((π.injective (hx.symm.trans hfx.symm)) ▸ x.property)⟩
            invFun := fun ⟨j, hj⟩ => ⟨π.symm j, fun hmem => hj (by
              have hfx : π (π.symm j) = (f ⟨π.symm j, hmem⟩).val := by
                have := congrFun (congrArg DFunLike.coe hf) ⟨π.symm j, hmem⟩
                exact congrArg Subtype.val this
              rw [Equiv.apply_symm_apply] at hfx
              exact mem_image.mpr ⟨⟨π.symm j, hmem⟩, mem_univ _, hfx.symm⟩)⟩
            left_inv := fun ⟨i, _⟩ => Subtype.ext (π.symm_apply_apply i)
            right_inv := fun ⟨j, _⟩ => Subtype.ext (π.apply_symm_apply j) }
        invFun := fun τ =>
          let fwd (i : Fin R) : Fin R := if h : i ∈ A then (f ⟨i, h⟩).val else (τ ⟨i, h⟩).val
          have hfinj : Function.Injective fwd := by
            intro i₁ i₂ heq
            by_cases h1 : i₁ ∈ A <;> by_cases h2 : i₂ ∈ A
            · simp only [fwd, dite_eq_left h1, dite_eq_left h2] at heq
              exact congrArg Subtype.val (f.injective (Subtype.ext heq))
            · simp only [fwd, dite_eq_left h1, dite_eq_right h2] at heq
              exact ((τ ⟨i₂, h2⟩).property (heq ▸ mem_image.mpr ⟨⟨i₁, h1⟩, mem_univ _, rfl⟩)).elim
            · simp only [fwd, dite_eq_right h1, dite_eq_left h2] at heq
              exact ((τ ⟨i₁, h1⟩).property (heq.symm ▸ mem_image.mpr ⟨⟨i₂, h2⟩, mem_univ _, rfl⟩)).elim
            · simp only [fwd, dite_eq_right h1, dite_eq_right h2] at heq
              exact congrArg Subtype.val (τ.injective (Subtype.ext heq))
          let π : Equiv.Perm (Fin R) := Equiv.ofBijective fwd (Finite.injective_iff_bijective.mp hfinj)
          ⟨⟨π, mem_filter.mpr ⟨mem_univ _, fun i hi => by
              change fwd i ∉ C
              simp only [fwd, dite_eq_left hi]
              exact (mem_sdiff.mp (f ⟨i, hi⟩).property).2⟩⟩,
           by
             ext x
             simp only [restrict, Function.Embedding.coeFn_mk, π, Equiv.ofBijective_apply,
               fwd, dite_eq_left x.property]⟩
        left_inv := fun ⟨⟨π, hπ⟩, hf⟩ => by
          apply Subtype.ext; apply Subtype.ext; ext i
          simp only [Equiv.ofBijective_apply]
          by_cases h : i ∈ A
          · simp only [dite_eq_left h]
            have := congrFun (congrArg DFunLike.coe hf) ⟨i, h⟩
            exact congrArg Fin.val (congrArg Subtype.val this).symm
          · simp [h]
        right_inv := fun τ => by
          ext ⟨i, hi⟩
          simp only [Equiv.coe_fn_mk, Equiv.ofBijective_apply, dite_eq_right hi] }
    have hcard_eq : Fintype.card {i : Fin R // i ∉ A} = Fintype.card {j : Fin R // j ∉ img} := by
      simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, himg_card]
    have hcard_l : Fintype.card {i : Fin R // i ∉ A} = R - A.card := by
      simp [Fintype.card_subtype_compl, Fintype.card_fin]
    have hcard_e := Fintype.card_congr e
    rw [Fintype.card_subtype] at hcard_e
    rw [hcard_e, Fintype.card_equiv (Fintype.equivOfCardEq hcard_eq), hcard_l]
  have htotal : Good.card = ∑ f : Emb, #{π : ↥Good | restrict π = f} := by
    rw [← Fintype.card_coe, ← card_univ]
    rw [card_eq_sum_card_fiberwise (f := restrict) (t := univ) (fun _ _ => mem_univ _)]
  rw [htotal, sum_congr rfl fun f _ => hfibre f, sum_const, card_univ, smul_eq_mul,
    Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe,
    card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin]

/-! ### 3.3 Elementary Stirling Bounds and the Entropy Gap at `δ = 4/25` -/

/-- Elementary Stirling lower bound: `(n / e)^n ≤ n!` for all `n : ℕ`. -/
theorem stirling_lower (n : ℕ) : (n : ℝ) ^ n / Real.exp n ≤ (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one]
      rw [div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hstep : ((n + 1 : ℝ) / n) ^ n ≤ Real.exp 1 := by
      have h1 : (n + 1 : ℝ) / n = 1 + 1 / n := by field_simp
      rw [h1]
      calc (1 + 1 / (n : ℝ)) ^ n
          ≤ (Real.exp (1 / (n : ℝ))) ^ n := by
            gcongr; linarith [Real.add_one_le_exp (1 / (n : ℝ))]
        _ = Real.exp (n * (1 / (n : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp 1 := by congr 1; field_simp
    have hpow : ((n + 1 : ℕ) : ℝ) ^ (n + 1) / Real.exp (n + 1 : ℕ) ≤
        ((n + 1 : ℕ) : ℝ) * ((n : ℝ) ^ n / Real.exp n) := by
      push_cast
      rw [pow_succ, Real.exp_add, div_le_iff₀ (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
      have hmul : (n + 1 : ℝ) ^ n = (n : ℝ) ^ n * ((n + 1 : ℝ) / n) ^ n := by
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero n hnpos.ne')]
      calc (n + 1 : ℝ) ^ n * (n + 1)
          = (n + 1) * (n : ℝ) ^ n * ((n + 1 : ℝ) / n) ^ n := by rw [hmul]; ring
        _ ≤ (n + 1) * (n : ℝ) ^ n * Real.exp 1 := by
            gcongr
        _ = (n + 1) * ((n : ℝ) ^ n / Real.exp n) * (Real.exp n * Real.exp 1) := by
            field_simp [Real.exp_ne_zero]
    calc ((n + 1 : ℕ) : ℝ) ^ (n + 1) / Real.exp (n + 1 : ℕ)
        ≤ ((n + 1 : ℕ) : ℝ) * ((n : ℝ) ^ n / Real.exp n) := hpow
      _ ≤ ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by gcongr
      _ = ((n + 1).factorial : ℝ) := by rw [Nat.factorial_succ, Nat.cast_mul]

/-- Elementary Stirling upper bound: `n! ≤ e * (n + 1) * (n / e)^n` for all `n : ℕ`. -/
theorem stirling_upper (n : ℕ) :
    (n.factorial : ℝ) ≤ Real.exp 1 * (n + 1 : ℝ) * ((n : ℝ) ^ n / Real.exp n) := by
  -- Stronger form for `n ≥ 1`: `n! ≤ e * n * (n^n / exp n)`.
  suffices hpos : ∀ m : ℕ, 1 ≤ m →
      (m.factorial : ℝ) ≤ Real.exp 1 * (m : ℝ) * ((m : ℝ) ^ m / Real.exp m) by
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add, pow_zero, Real.exp_zero,
        div_one, mul_one]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    · refine (hpos n (Nat.pos_of_ne_zero hn)).trans ?_
      have hnn : (0 : ℝ) ≤ Real.exp 1 * ((n : ℝ) ^ n / Real.exp n) := by positivity
      nlinarith
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Nat.factorial_one, Nat.cast_one, pow_one, mul_one]
    rw [mul_div_cancel₀ _ (Real.exp_ne_zero 1)]
  | succ m hm ih =>
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hstep : Real.exp 1 ≤ ((m + 1 : ℝ) / m) ^ (m + 1) := by
      have h1 : (m : ℝ) / (m + 1) ≤ Real.exp (-(1 / (m + 1 : ℝ))) := by
        have := Real.add_one_le_exp (-(1 / (m + 1 : ℝ)))
        have heq : -(1 / (m + 1 : ℝ)) + 1 = (m : ℝ) / (m + 1) := by field_simp; ring
        linarith
      have h2 : Real.exp (1 / (m + 1 : ℝ)) ≤ (m + 1 : ℝ) / m := by
        rw [Real.exp_neg] at h1
        have hpos1 : (0 : ℝ) < (m : ℝ) / (m + 1) := by positivity
        have := inv_anti₀ hpos1 h1
        rwa [inv_inv, inv_div] at this
      calc Real.exp 1 = Real.exp (((m + 1 : ℕ) : ℝ) * (1 / (m + 1 : ℝ))) := by
            congr 1; push_cast; field_simp
        _ = (Real.exp (1 / (m + 1 : ℝ))) ^ (m + 1) := Real.exp_nat_mul _ _
        _ ≤ ((m + 1 : ℝ) / m) ^ (m + 1) := by gcongr
    calc ((m + 1).factorial : ℝ)
        = (m + 1 : ℝ) * (m.factorial : ℝ) := by rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
      _ ≤ (m + 1 : ℝ) * (Real.exp 1 * m * ((m : ℝ) ^ m / Real.exp m)) := by gcongr
      _ ≤ Real.exp 1 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (m + 1) / Real.exp (m + 1 : ℕ)) := by
          push_cast
          rw [Real.exp_add]
          have hpow : ((m + 1 : ℝ) / m) ^ (m + 1) = (m + 1 : ℝ) ^ (m + 1) / (m : ℝ) ^ (m + 1) :=
            div_pow _ _ _
          rw [hpow] at hstep
          have hm1 : (m : ℝ) ^ (m + 1) = (m : ℝ) ^ m * m := pow_succ _ _
          have hexp : Real.exp 1 * ((m : ℝ) ^ m * m) ≤ (m + 1 : ℝ) ^ (m + 1) := by
            rw [← hm1, ← le_div_iff₀ (pow_pos hmpos _)]; exact hstep
          have hdiv : (m + 1 : ℝ) * (Real.exp 1 * m * ((m : ℝ) ^ m / Real.exp m)) =
              Real.exp 1 * (m + 1) * (Real.exp 1 * ((m : ℝ) ^ m * m)) / (Real.exp m * Real.exp 1) := by
            field_simp [Real.exp_ne_zero]
          rw [hdiv, mul_div_assoc]
          gcongr

/-- `x * log x` extended by `0` at `x ≤ 0`. -/
def xlogx (x : ℝ) : ℝ := if x ≤ 0 then 0 else x * Real.log x

/-- `g(u) = (1 + u) * log ((1 + u) / 2) - u * log u`. -/
def gEnt (u : ℝ) : ℝ := (1 + u) * Real.log ((1 + u) / 2) - xlogx u

/-- `H(z) = ((1 + z) * log (1 + z) + (1 - z) * log (1 - z)) / 2`. -/
def HEnt (z : ℝ) : ℝ := (xlogx (1 + z) + xlogx (1 - z)) / 2

/-- `W(z) = (2 + z) * log (2 + z) - 2*z * log (2*z) - (2 - z) * log (2 - z)`. -/
def WEnt (z : ℝ) : ℝ := (2 + z) * Real.log (2 + z) - xlogx (2 * z) - (2 - z) * Real.log (2 - z)

set_option exponentiation.threshold 1000 in
/-- Exact numerical entropy gap at `δ = 4/25`: `W(4/25) + 2*g(2/25) + H(4/25) ≤ -1/200`. -/
theorem entropy_gap_4_25 :
    WEnt (4 / 25) + 2 * gEnt (2 / 25) + HEnt (4 / 25) ≤ -(1 / 200 : ℝ) := by
  have h50 : 50 * (WEnt (4 / 25) + 2 * gEnt (2 / 25) + HEnt (4 / 25)) =
      Real.log (((3 : ℝ) ^ 669 * 7 ^ 21 * 29 ^ 29) / (2 ^ 148 * 5 ^ 300 * 23 ^ 92)) := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    conv_lhs => unfold WEnt gEnt HEnt xlogx; norm_num
    have l54 : Real.log (54 / 25 : ℝ) = Real.log 2 + 3 * Real.log 3 - 2 * Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (54 : ℝ) = 2 * 3 ^ 3 by norm_num, show (25 : ℝ) = 5 ^ 2 by norm_num,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]; ring
    have l8 : Real.log (8 / 25 : ℝ) = 3 * Real.log 2 - 2 * Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (8 : ℝ) = 2 ^ 3 by norm_num, show (25 : ℝ) = 5 ^ 2 by norm_num,
        Real.log_pow, Real.log_pow]; ring
    have l46 : Real.log (46 / 25 : ℝ) = Real.log 2 + Real.log 23 - 2 * Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (46 : ℝ) = 2 * 23 by norm_num, show (25 : ℝ) = 5 ^ 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; ring
    have l27 : Real.log (27 / 50 : ℝ) = 3 * Real.log 3 - Real.log 2 - 2 * Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (27 : ℝ) = 3 ^ 3 by norm_num, show (50 : ℝ) = 2 * 5 ^ 2 by norm_num,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]; ring
    have l2 : Real.log (2 / 25 : ℝ) = Real.log 2 - 2 * Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]; ring
    have l29 : Real.log (29 / 25 : ℝ) = Real.log 29 - 2 * Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]; ring
    have l21 : Real.log (21 / 25 : ℝ) = Real.log 3 + Real.log 7 - 2 * Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (21 : ℝ) = 3 * 7 by norm_num, show (25 : ℝ) = 5 ^ 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; ring
    rw [l54, l8, l46, l27, l2, l29, l21]
    push_cast
    ring
  have hrat : ((3 : ℝ) ^ 669 * 7 ^ 21 * 29 ^ 29) / (2 ^ 148 * 5 ^ 300 * 23 ^ 92) ≤ 3 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have hnat : 4 * (3 ^ 669 * 7 ^ 21 * 29 ^ 29) ≤ 3 * (2 ^ 148 * 5 ^ 300 * 23 ^ 92) := by
      norm_num
    have hreal : (4 : ℝ) * (3 ^ 669 * 7 ^ 21 * 29 ^ 29) ≤ 3 * (2 ^ 148 * 5 ^ 300 * 23 ^ 92) := by
      exact_mod_cast hnat
    linarith
  have hlog : Real.log (((3 : ℝ) ^ 669 * 7 ^ 21 * 29 ^ 29) / (2 ^ 148 * 5 ^ 300 * 23 ^ 92)) ≤
      -(1 / 4 : ℝ) := by
    calc Real.log (((3 : ℝ) ^ 669 * 7 ^ 21 * 29 ^ 29) / (2 ^ 148 * 5 ^ 300 * 23 ^ 92))
        ≤ Real.log (3 / 4 : ℝ) := Real.log_le_log (by positivity) hrat
      _ ≤ (3 / 4 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      _ = -(1 / 4 : ℝ) := by norm_num
  linarith

/-! ### 3.4 Monotonicity and Concavity of `gEnt`, `HEnt`, `WEnt` -/

private theorem continuousOn_xlogx : ContinuousOn xlogx (Set.Ici 0) := by
  have hc : Continuous fun x : ℝ => x * Real.log x := Real.continuous_mul_log
  refine hc.continuousOn.congr fun x hx => ?_
  simp only [Set.mem_Ici] at hx
  unfold xlogx
  split_ifs with h
  · have hx0 : x = 0 := le_antisymm h hx
    simp [hx0]
  · rfl

private theorem hasDerivAt_xlogx {x : ℝ} (hx : 0 < x) :
    HasDerivAt xlogx (Real.log x + 1) x := by
  have heq : xlogx =ᶠ[nhds x] fun y => y * Real.log y := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    simp [xlogx, not_le.mpr hy]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have h : HasDerivAt (fun y : ℝ => y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')
  refine h.congr_deriv ?_
  have hxne : x ≠ 0 := hx.ne'
  field_simp

private theorem hasDerivAt_gEnt {x : ℝ} (hx : 0 < x) :
    HasDerivAt gEnt (Real.log ((1 + x) / 2) - Real.log x) x := by
  have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 x := by simpa using (hasDerivAt_id x).const_add 1
  have h2 : HasDerivAt (fun u : ℝ => (1 + u) / 2) (1 / 2) x := h1.div_const 2
  have h3 : HasDerivAt (fun u : ℝ => (1 + u) * Real.log ((1 + u) / 2))
      (1 * Real.log ((1 + x) / 2) + (1 + x) * (1 / 2 / ((1 + x) / 2))) x :=
    h1.mul (h2.log (by linarith : (1 + x) / 2 ≠ 0))
  have h4 : HasDerivAt (fun u : ℝ => (1 + u) * Real.log ((1 + u) / 2))
      (Real.log ((1 + x) / 2) + 1) x := by
    refine h3.congr_deriv ?_
    have hne : (1 + x) ≠ 0 := by linarith
    field_simp
  have h5 : HasDerivAt (fun u : ℝ => (1 + u) * Real.log ((1 + u) / 2) - xlogx u)
      ((Real.log ((1 + x) / 2) + 1) - (Real.log x + 1)) x :=
    h4.sub (hasDerivAt_xlogx hx)
  exact h5.congr_deriv (by ring)

private theorem continuousOn_gEnt : ContinuousOn gEnt (Set.Ici 0) := by
  refine ContinuousOn.sub ?_ continuousOn_xlogx
  exact (continuousOn_const.add continuousOn_id).mul
    (Real.continuousOn_log.comp ((continuousOn_const.add continuousOn_id).div_const 2)
      fun x hx => by
        simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
        linarith)

private theorem gEnt_mono : MonotoneOn gEnt (Set.Icc 0 (1 / 2)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2))
    (f' := fun x => Real.log ((1 + x) / 2) - Real.log x)
    (continuousOn_gEnt.mono fun x hx => hx.1) ?_ ?_
  · intro x hx
    simp only [interior_Icc, Set.mem_Ioo] at hx
    exact (hasDerivAt_gEnt hx.1).hasDerivWithinAt
  · intro x hx
    simp only [interior_Icc, Set.mem_Ioo] at hx
    have hge : x ≤ (1 + x) / 2 := by linarith
    linarith [Real.log_le_log hx.1 hge]

private theorem gEnt_add_le {u u' : ℝ} (hu0 : 0 ≤ u) (hu'0 : 0 ≤ u') (_hsum : u + u' ≤ 1) :
    gEnt u + gEnt u' ≤ 2 * gEnt ((u + u') / 2) := by
  let m : ℝ := (u + u') / 2
  let d : ℝ := |u - u'| / 2
  have hm0 : 0 ≤ m := by dsimp only [m]; linarith
  have hd0 : 0 ≤ d := by positivity
  have hdm : d ≤ m := by
    dsimp only [d, m]
    rcases le_or_gt u u' with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hpair : gEnt u + gEnt u' = gEnt (m - d) + gEnt (m + d) := by
    dsimp only [d, m]
    rcases le_or_gt u u' with h | h
    · rw [abs_of_nonpos (by linarith)]
      have h1 : (u + u') / 2 - -(u - u') / 2 = u := by ring
      have h2 : (u + u') / 2 + -(u - u') / 2 = u' := by ring
      rw [h1, h2]
    · rw [abs_of_pos (by linarith)]
      have h1 : (u + u') / 2 - (u - u') / 2 = u' := by ring
      have h2 : (u + u') / 2 + (u - u') / 2 = u := by ring
      rw [h1, h2, add_comm]
  rw [hpair]
  rcases eq_or_lt_of_le hm0 with hm0' | hmpos
  · have hd0' : d = 0 := by linarith
    rw [hd0', sub_zero, add_zero, two_mul]
  let φ : ℝ → ℝ := fun t => gEnt (m - t) + gEnt (m + t)
  let φ' : ℝ → ℝ := fun t =>
    -(Real.log ((1 + (m - t)) / 2) - Real.log (m - t)) +
    (Real.log ((1 + (m + t)) / 2) - Real.log (m + t))
  have hanti : AntitoneOn φ (Set.Icc (0 : ℝ) m) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) m) (f' := φ') ?_ ?_ ?_
    · have hc1 : ContinuousOn (fun t : ℝ => gEnt (m - t)) (Set.Icc (0 : ℝ) m) :=
        continuousOn_gEnt.comp (continuousOn_const.sub continuousOn_id) fun x hx => by
          simp only [Set.mem_Icc, Set.mem_Ici] at hx ⊢; linarith
      have hc2 : ContinuousOn (fun t : ℝ => gEnt (m + t)) (Set.Icc (0 : ℝ) m) :=
        continuousOn_gEnt.comp (continuousOn_const.add continuousOn_id) fun x hx => by
          simp only [Set.mem_Icc, Set.mem_Ici] at hx ⊢; linarith
      exact hc1.add hc2
    · intro t ht
      simp only [interior_Icc, Set.mem_Ioo] at ht
      have hd1 : HasDerivAt (fun s : ℝ => gEnt (m - s))
          ((Real.log ((1 + (m - t)) / 2) - Real.log (m - t)) * (-1)) t :=
        (hasDerivAt_gEnt (by linarith : 0 < m - t)).comp t ((hasDerivAt_id t).const_sub m)
      have hd2 : HasDerivAt (fun s : ℝ => gEnt (m + s))
          ((Real.log ((1 + (m + t)) / 2) - Real.log (m + t)) * 1) t :=
        (hasDerivAt_gEnt (by linarith : 0 < m + t)).comp t ((hasDerivAt_id t).const_add m)
      exact ((hd1.add hd2).congr_deriv (by dsimp only [φ']; ring)).hasDerivWithinAt
    · intro t ht
      simp only [interior_Icc, Set.mem_Ioo] at ht
      have hmt : 0 < m - t := by linarith
      have hpt : 0 < m + t := by linarith
      have hlog1 : Real.log ((1 + (m + t)) / (2 * (m + t))) ≤
          Real.log ((1 + (m - t)) / (2 * (m - t))) := by
        apply Real.log_le_log (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      rw [Real.log_div (by linarith) (by positivity),
          Real.log_div (by linarith) (by positivity),
          Real.log_mul (by norm_num) hpt.ne',
          Real.log_mul (by norm_num) hmt.ne'] at hlog1
      change -(Real.log ((1 + (m - t)) / 2) - Real.log (m - t)) +
        (Real.log ((1 + (m + t)) / 2) - Real.log (m + t)) ≤ 0
      rw [Real.log_div (by linarith) (by norm_num),
          Real.log_div (by linarith) (by norm_num)]
      linarith
  have hle := hanti ⟨le_rfl, hm0⟩ ⟨hd0, hdm⟩ hd0
  simpa [φ, two_mul] using hle

private theorem hasDerivAt_HEnt {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt HEnt ((Real.log (1 + z) - Real.log (1 - z)) / 2) z := by
  have hd1 : HasDerivAt (fun x : ℝ => xlogx (1 + x)) ((Real.log (1 + z) + 1) * 1) z :=
    (hasDerivAt_xlogx (by linarith : 0 < 1 + z)).comp z ((hasDerivAt_id z).const_add 1)
  have hd2 : HasDerivAt (fun x : ℝ => xlogx (1 - x)) ((Real.log (1 - z) + 1) * (-1)) z :=
    (hasDerivAt_xlogx (by linarith : 0 < 1 - z)).comp z ((hasDerivAt_id z).const_sub 1)
  have h : HasDerivAt (fun x : ℝ => (xlogx (1 + x) + xlogx (1 - x)) / 2)
      (((Real.log (1 + z) + 1) * 1 + (Real.log (1 - z) + 1) * (-1)) / 2) z :=
    (hd1.add hd2).div_const 2
  exact h.congr_deriv (by ring)

private theorem continuousOn_HEnt : ContinuousOn HEnt (Set.Icc 0 1) := by
  refine ContinuousOn.div_const (ContinuousOn.add ?_ ?_) 2
  · exact continuousOn_xlogx.comp (continuousOn_const.add continuousOn_id)
      fun x hx => by simp only [Set.mem_Icc, Set.mem_Ici] at hx ⊢; linarith
  · exact continuousOn_xlogx.comp (continuousOn_const.sub continuousOn_id)
      fun x hx => by simp only [Set.mem_Icc, Set.mem_Ici] at hx ⊢; linarith

private theorem HEnt_mono : MonotoneOn HEnt (Set.Icc 0 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (f' := fun x => (Real.log (1 + x) - Real.log (1 - x)) / 2) continuousOn_HEnt ?_ ?_
  · intro x hx
    simp only [interior_Icc, Set.mem_Ioo] at hx
    exact (hasDerivAt_HEnt hx.1 hx.2).hasDerivWithinAt
  · intro x hx
    simp only [interior_Icc, Set.mem_Ioo] at hx
    have := Real.log_le_log (by linarith : 0 < 1 - x) (by linarith : 1 - x ≤ 1 + x)
    linarith

private theorem HEnt_scale_le {u v : ℝ} (hu : 0 ≤ u) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (1 + u) * HEnt (v / (1 + u)) ≤ HEnt v := by
  rcases eq_or_lt_of_le hv0 with rfl | hvpos
  · simp [HEnt, xlogx]
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simp
  let ψ : ℝ → ℝ := fun t => t * HEnt (v / t)
  let ψ' : ℝ → ℝ := fun t => Real.log ((1 + v / t) * (1 - v / t)) / 2
  have hanti : AntitoneOn ψ (Set.Icc (1 : ℝ) (1 + u)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (1 : ℝ) (1 + u)) (f' := ψ') ?_ ?_ ?_
    · refine continuousOn_id.mul (continuousOn_HEnt.comp (continuousOn_const.div continuousOn_id
        fun t ht => by simp only [Set.mem_Icc] at ht ⊢; linarith) fun t ht => ?_)
      simp only [Set.mem_Icc] at ht ⊢
      have ht0 : 0 < t := by linarith
      exact ⟨by positivity, (div_le_one ht0).mpr (by linarith)⟩
    · intro t ht
      simp only [interior_Icc, Set.mem_Ioo] at ht
      have ht0 : 0 < t := by linarith
      have hvt0 : 0 < v / t := div_pos hvpos ht0
      have hvt1 : v / t < 1 := (div_lt_one ht0).mpr (by linarith)
      have hd_div : HasDerivAt (fun s : ℝ => v / s) (-(v / t ^ 2)) t := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id t).inv ht0.ne').const_mul v
      have hd : HasDerivAt ψ
          (1 * HEnt (v / t) + t * ((Real.log (1 + v / t) - Real.log (1 - v / t)) / 2 * -(v / t ^ 2))) t :=
        (hasDerivAt_id t).mul ((hasDerivAt_HEnt hvt0 hvt1).comp t hd_div)
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      dsimp only [ψ']
      set z := v / t
      have htz : t * (v / t ^ 2) = z := by simp only [z]; field_simp
      rw [Real.log_mul (by linarith) (by linarith)]
      unfold HEnt xlogx
      rw [ite_eq_right (by linarith : ¬ 1 + z ≤ 0), ite_eq_right (by linarith : ¬ 1 - z ≤ 0)]
      have h1 : t * ((Real.log (1 + z) - Real.log (1 - z)) / 2 * -(v / t ^ 2)) =
          -(t * (v / t ^ 2)) * ((Real.log (1 + z) - Real.log (1 - z)) / 2) := by ring
      rw [h1, htz]; ring
    · intro t ht
      simp only [interior_Icc, Set.mem_Ioo] at ht
      have ht0 : 0 < t := by linarith
      have hvt0 : 0 < v / t := div_pos hvpos ht0
      have hvt1 : v / t < 1 := (div_lt_one ht0).mpr (by linarith)
      have hle1 : (1 + v / t) * (1 - v / t) ≤ 1 := by nlinarith
      have hlog0 : Real.log ((1 + v / t) * (1 - v / t)) ≤ 0 :=
        (Real.log_le_log (by nlinarith) hle1).trans (by simp)
      change Real.log ((1 + v / t) * (1 - v / t)) / 2 ≤ 0
      linarith
  have hle := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : (1 : ℝ) ≤ 1 + u)
  simpa [ψ] using hle

private theorem HEnt_superadd {v v' : ℝ} (hv : 0 ≤ v) (hv' : 0 ≤ v') (hsum : v + v' ≤ 1) :
    HEnt v + HEnt v' ≤ HEnt (v + v') := by
  rcases eq_or_lt_of_le hv' with rfl | hv'pos
  · simp [HEnt, xlogx]
  let χ : ℝ → ℝ := fun t => HEnt (v + t) - HEnt v - HEnt t
  let χ' : ℝ → ℝ := fun t =>
    (Real.log (1 + (v + t)) - Real.log (1 - (v + t))) / 2 -
    (Real.log (1 + t) - Real.log (1 - t)) / 2
  have hmono : MonotoneOn χ (Set.Icc (0 : ℝ) v') := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) v') (f' := χ') ?_ ?_ ?_
    · exact ((continuousOn_HEnt.comp (continuousOn_const.add continuousOn_id) fun t ht => by
          simp only [Set.mem_Icc, Pi.add_apply, id_eq] at ht ⊢; exact ⟨by linarith, by linarith⟩).sub
        continuousOn_const).sub
        (continuousOn_HEnt.mono fun t ht => by
          simp only [Set.mem_Icc] at ht ⊢; exact ⟨ht.1, by linarith⟩)
    · intro t ht
      simp only [interior_Icc, Set.mem_Ioo] at ht
      have hd1 : HasDerivAt (fun s : ℝ => HEnt (v + s))
          ((Real.log (1 + (v + t)) - Real.log (1 - (v + t))) / 2 * 1) t :=
        (hasDerivAt_HEnt (by linarith : 0 < v + t) (by linarith : v + t < 1)).comp t
          ((hasDerivAt_id t).const_add v)
      have hd2 := hasDerivAt_HEnt ht.1 (by linarith : t < 1)
      exact (((hd1.sub_const (HEnt v)).sub hd2).congr_deriv (by dsimp only [χ']; ring)).hasDerivWithinAt
    · intro t ht
      simp only [interior_Icc, Set.mem_Ioo] at ht
      have h1 : Real.log (1 + t) ≤ Real.log (1 + (v + t)) :=
        Real.log_le_log (by linarith) (by linarith)
      have h2 : Real.log (1 - (v + t)) ≤ Real.log (1 - t) :=
        Real.log_le_log (by linarith) (by linarith)
      change (Real.log (1 + (v + t)) - Real.log (1 - (v + t))) / 2 -
        (Real.log (1 + t) - Real.log (1 - t)) / 2 ≥ 0
      linarith
  have hle := hmono ⟨le_rfl, hv'⟩ ⟨hv', le_rfl⟩ hv'
  simp only [χ, add_zero, sub_self, show HEnt 0 = 0 by simp [HEnt, xlogx]] at hle
  linarith

private theorem WEnt_mono : MonotoneOn WEnt (Set.Icc (0 : ℝ) (4 / 25)) := by
  let W' : ℝ → ℝ := fun x => Real.log (2 + x) + Real.log (2 - x) - 2 * Real.log (2 * x)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) (4 / 25)) (f' := W') ?_ ?_ ?_
  · refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) ?_
    · exact (continuousOn_const.add continuousOn_id).mul
        (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
          fun x hx => by
            simp only [Set.mem_Icc, Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
            linarith)
    · exact continuousOn_xlogx.comp (continuousOn_const.mul continuousOn_id)
        fun x hx => by simp only [Set.mem_Icc, Set.mem_Ici] at hx ⊢; linarith
    · exact (continuousOn_const.sub continuousOn_id).mul
        (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
          fun x hx => by
            simp only [Set.mem_Icc, Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
            linarith)
  · intro x hx
    simp only [interior_Icc, Set.mem_Ioo] at hx
    have hd1 : HasDerivAt (fun z : ℝ => (2 + z) * Real.log (2 + z)) (Real.log (2 + x) + 1) x := by
      have h1 : HasDerivAt (fun z : ℝ => 2 + z) 1 x := by simpa using (hasDerivAt_id x).const_add 2
      have h2 := h1.mul (h1.log (by linarith))
      refine h2.congr_deriv ?_
      have hne : (2 + x) ≠ 0 := by linarith
      field_simp
    have hd2 : HasDerivAt (fun z : ℝ => xlogx (2 * z)) (2 * (Real.log (2 * x) + 1)) x := by
      have h1 : HasDerivAt (fun z : ℝ => 2 * z) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
      have h2 : HasDerivAt (fun z : ℝ => xlogx (2 * z)) ((Real.log (2 * x) + 1) * 2) x :=
        (hasDerivAt_xlogx (by linarith : 0 < 2 * x)).comp x h1
      exact h2.congr_deriv (by ring)
    have hd3 : HasDerivAt (fun z : ℝ => (2 - z) * Real.log (2 - z)) (-(Real.log (2 - x) + 1)) x := by
      have h1 : HasDerivAt (fun z : ℝ => 2 - z) (-1) x := by simpa using (hasDerivAt_id x).const_sub 2
      have h2 := h1.mul (h1.log (by linarith))
      refine h2.congr_deriv ?_
      have hne : (2 - x) ≠ 0 := by linarith
      field_simp; ring
    exact (((hd1.sub hd2).sub hd3).congr_deriv (by dsimp only [W']; ring)).hasDerivWithinAt
  · intro x hx
    simp only [interior_Icc, Set.mem_Ioo] at hx
    have h2x : 0 < 2 * x := by linarith
    have hlog : Real.log ((2 * x) * (2 * x)) ≤ Real.log ((2 + x) * (2 - x)) := by
      apply Real.log_le_log (mul_pos h2x h2x)
      nlinarith
    rw [Real.log_mul h2x.ne' h2x.ne',
        Real.log_mul (by linarith : (2 + x) ≠ 0) (by linarith : (2 - x) ≠ 0)] at hlog
    change 0 ≤ Real.log (2 + x) + Real.log (2 - x) - 2 * Real.log (2 * x)
    linarith

/-! ### 3.5 Switching Histories, Final Bad-History Bound, and Multiplicity -/

private theorem exp_xlogx_nat (n : ℕ) : Real.exp (xlogx (n : ℝ)) = ((n : ℝ) ^ n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [xlogx]
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [xlogx, ite_eq_right (not_le.mpr hpos)]
    rw [mul_comm, Real.exp_mul, Real.exp_log hpos, Real.rpow_natCast]

private theorem xlogx_mul {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    xlogx (a * b) = a * xlogx b + (a * b) * Real.log a := by
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · simp [xlogx]
  · have hab : 0 < a * b := mul_pos ha hbpos
    simp only [xlogx, ite_eq_right (not_le.mpr hbpos), ite_eq_right (not_le.mpr hab)]
    rw [Real.log_mul ha.ne' hbpos.ne']
    ring

private theorem stirling_choose_le {R l : ℕ} (hR : 1 ≤ R) (hl : l ≤ R) :
    (((2 * R + l).choose (2 * l) : ℕ) : ℝ) ≤
      Real.exp 1 * (3 * R + 1 : ℝ) * Real.exp ((R : ℝ) * WEnt ((l : ℝ) / R)) := by
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  have h2l : 2 * l ≤ 2 * R + l := by omega
  have hsub : 2 * R + l - 2 * l = 2 * R - l := by omega
  have hch_eq : (((2 * R + l).choose (2 * l) : ℕ) : ℝ) *
      (((2 * l).factorial : ℝ) * ((2 * R - l).factorial : ℝ)) =
      ((2 * R + l).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial h2l
    rw [hsub, mul_assoc] at h
    exact_mod_cast h
  have hden_pos : (0 : ℝ) < ((2 * l).factorial : ℝ) * ((2 * R - l).factorial : ℝ) := by
    positivity
  have hupper := stirling_upper (2 * R + l)
  have hlow1 := stirling_lower (2 * l)
  have hlow2 := stirling_lower (2 * R - l)
  have hexp_eq : Real.exp (2 * R + l : ℕ) = Real.exp (2 * l : ℕ) * Real.exp (2 * R - l : ℕ) := by
    rw [← Real.exp_add]; congr 1; exact_mod_cast (by omega : 2 * R + l = 2 * l + (2 * R - l))
  have hpow_pos1 : (0 : ℝ) < ((2 * l : ℕ) : ℝ) ^ (2 * l) / Real.exp (2 * l : ℕ) := by
    rcases eq_or_ne l 0 with rfl | hl0
    · simp
    · positivity
  have hpow_pos2 : (0 : ℝ) < ((2 * R - l : ℕ) : ℝ) ^ (2 * R - l) / Real.exp (2 * R - l : ℕ) := by
    have : 0 < 2 * R - l := by omega
    positivity
  have hdiv : (((2 * R + l).choose (2 * l) : ℕ) : ℝ) ≤
      Real.exp 1 * ((2 * R + l : ℕ) + 1 : ℝ) *
        (((2 * R + l : ℕ) : ℝ) ^ (2 * R + l) /
          (((2 * l : ℕ) : ℝ) ^ (2 * l) * ((2 * R - l : ℕ) : ℝ) ^ (2 * R - l))) := by
    have h1 : (((2 * R + l).choose (2 * l) : ℕ) : ℝ) =
        ((2 * R + l).factorial : ℝ) / (((2 * l).factorial : ℝ) * ((2 * R - l).factorial : ℝ)) := by
      rw [eq_div_iff hden_pos.ne']; exact hch_eq
    rw [h1]
    have hlow_mul : (((2 * l : ℕ) : ℝ) ^ (2 * l) / Real.exp (2 * l : ℕ)) *
        (((2 * R - l : ℕ) : ℝ) ^ (2 * R - l) / Real.exp (2 * R - l : ℕ)) ≤
        ((2 * l).factorial : ℝ) * ((2 * R - l).factorial : ℝ) :=
      mul_le_mul hlow1 hlow2 hpow_pos2.le (by positivity)
    calc ((2 * R + l).factorial : ℝ) / (((2 * l).factorial : ℝ) * ((2 * R - l).factorial : ℝ))
        ≤ (Real.exp 1 * ((2 * R + l : ℕ) + 1 : ℝ) *
            (((2 * R + l : ℕ) : ℝ) ^ (2 * R + l) / Real.exp (2 * R + l : ℕ))) /
          ((((2 * l : ℕ) : ℝ) ^ (2 * l) / Real.exp (2 * l : ℕ)) *
            (((2 * R - l : ℕ) : ℝ) ^ (2 * R - l) / Real.exp (2 * R - l : ℕ))) :=
          div_le_div₀ (by positivity) hupper (mul_pos hpow_pos1 hpow_pos2) hlow_mul
      _ = Real.exp 1 * ((2 * R + l : ℕ) + 1 : ℝ) *
            (((2 * R + l : ℕ) : ℝ) ^ (2 * R + l) /
              (((2 * l : ℕ) : ℝ) ^ (2 * l) * ((2 * R - l : ℕ) : ℝ) ^ (2 * R - l))) := by
          rw [hexp_eq]
          have he1 := Real.exp_ne_zero (2 * l : ℕ)
          have he2 := Real.exp_ne_zero (2 * R - l : ℕ)
          field_simp
  have hW : (((2 * R + l : ℕ) : ℝ) ^ (2 * R + l)) /
      (((2 * l : ℕ) : ℝ) ^ (2 * l) * ((2 * R - l : ℕ) : ℝ) ^ (2 * R - l)) =
      Real.exp ((R : ℝ) * WEnt ((l : ℝ) / R)) := by
    rw [← exp_xlogx_nat (2 * R + l), ← exp_xlogx_nat (2 * l), ← exp_xlogx_nat (2 * R - l),
      ← Real.exp_add, ← Real.exp_sub]
    congr 1
    have h2Rp : ((2 * R + l : ℕ) : ℝ) = (R : ℝ) * (2 + (l : ℝ) / R) := by
      push_cast; field_simp
    have h2l' : ((2 * l : ℕ) : ℝ) = (R : ℝ) * (2 * ((l : ℝ) / R)) := by
      push_cast; field_simp
    have h2Rm : ((2 * R - l : ℕ) : ℝ) = (R : ℝ) * (2 - (l : ℝ) / R) := by
      rw [Nat.cast_sub (by omega : l ≤ 2 * R)]; push_cast; field_simp
    rw [h2Rp, h2l', h2Rm,
      xlogx_mul hRpos (by positivity),
      xlogx_mul hRpos (by positivity),
      xlogx_mul hRpos (by
        have : (l : ℝ) / R ≤ 1 := (div_le_one hRpos).mpr (Nat.cast_le.mpr hl)
        linarith)]
    have h2p : 0 < 2 + (l : ℝ) / R := by positivity
    have h2m : 0 < 2 - (l : ℝ) / R := by
      have : (l : ℝ) / R ≤ 1 := (div_le_one hRpos).mpr (Nat.cast_le.mpr hl)
      linarith
    unfold WEnt
    rw [show xlogx (2 + (l : ℝ) / R) = (2 + (l : ℝ) / R) * Real.log (2 + (l : ℝ) / R) by
          simp [xlogx, not_le.mpr h2p],
        show xlogx (2 - (l : ℝ) / R) = (2 - (l : ℝ) / R) * Real.log (2 - (l : ℝ) / R) by
          simp [xlogx, not_le.mpr h2m]]
    ring
  rw [hW] at hdiv
  refine hdiv.trans ?_
  have hle : ((2 * R + l : ℕ) + 1 : ℝ) ≤ 3 * R + 1 := by
    have : (l : ℝ) ≤ R := Nat.cast_le.mpr hl
    push_cast; linarith
  gcongr

private theorem stirling_avoid_le {R a c : ℕ} (hR : 1 ≤ R) (hac : a + c ≤ R) :
    ((((R - c).descFactorial a * (R - a).factorial : ℕ) : ℝ) / (R.factorial : ℝ)) ≤
      (Real.exp 1 * (R + 1 : ℝ)) ^ 2 *
        Real.exp ((R : ℝ) * (gEnt (1 - ((a : ℝ) + c) / R) +
          (1 + (1 - ((a : ℝ) + c) / R)) *
            HEnt ((|(a : ℝ) - c| / R) / (1 + (1 - ((a : ℝ) + c) / R))))) := by
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  have hdesc : (R - c).descFactorial a * (R - a - c).factorial = (R - c).factorial := by
    have hgen : ∀ n k : ℕ, k ≤ n → n.descFactorial k * (n - k).factorial = n.factorial := by
      intro n k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hstep : (n - k) * (n - (k + 1)).factorial = (n - k).factorial := by
          rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ]
        calc n.descFactorial (k + 1) * (n - (k + 1)).factorial
            = n.descFactorial k * ((n - k) * (n - (k + 1)).factorial) := by
              rw [Nat.descFactorial_succ]; ring
          _ = n.descFactorial k * (n - k).factorial := by rw [hstep]
          _ = n.factorial := ih (by omega)
    simpa [Nat.sub_sub, add_comm] using hgen (R - c) a (by omega)
  have hratio : (((R - c).descFactorial a * (R - a).factorial : ℕ) : ℝ) / (R.factorial : ℝ) =
      (((R - a).factorial : ℝ) * ((R - c).factorial : ℝ)) /
        ((R.factorial : ℝ) * ((R - a - c).factorial : ℝ)) := by
    have h1 : (((R - c).descFactorial a : ℕ) : ℝ) * ((R - a - c).factorial : ℝ) =
        ((R - c).factorial : ℝ) := by exact_mod_cast hdesc
    have hfac1 : (R.factorial : ℝ) ≠ 0 := by positivity
    have hfac2 : ((R - a - c).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    rw [div_eq_div_iff hfac1 (mul_ne_zero hfac1 hfac2)]
    calc (((R - c).descFactorial a : ℕ) : ℝ) * ((R - a).factorial : ℝ) *
            ((R.factorial : ℝ) * ((R - a - c).factorial : ℝ))
        = ((((R - c).descFactorial a : ℕ) : ℝ) * ((R - a - c).factorial : ℝ)) *
            ((R - a).factorial : ℝ) * (R.factorial : ℝ) := by ring
      _ = ((R - c).factorial : ℝ) * ((R - a).factorial : ℝ) * (R.factorial : ℝ) := by rw [h1]
      _ = ((R - a).factorial : ℝ) * ((R - c).factorial : ℝ) * (R.factorial : ℝ) := by ring
  rw [hratio]
  have hu1 := stirling_upper (R - a)
  have hu2 := stirling_upper (R - c)
  have hl1 := stirling_lower R
  have hl2 := stirling_lower (R - a - c)
  have hp1 : (0 : ℝ) < ((R : ℝ) ^ R / Real.exp R) := by positivity
  have hp2 : (0 : ℝ) < (((R - a - c : ℕ) : ℝ) ^ (R - a - c) / Real.exp (R - a - c : ℕ)) := by
    rcases eq_or_ne (R - a - c) 0 with h0 | h0
    · rw [h0]; simp
    · positivity
  have hexp_eq : Real.exp (R - a : ℕ) * Real.exp (R - c : ℕ) =
      Real.exp R * Real.exp (R - a - c : ℕ) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    exact_mod_cast (by omega : (R - a) + (R - c) = R + (R - a - c))
  have hle1 : ((R - a : ℕ) + 1 : ℝ) ≤ R + 1 := by
    have : (R - a : ℕ) ≤ R := Nat.sub_le _ _; exact_mod_cast Nat.add_le_add_right this 1
  have hle2 : ((R - c : ℕ) + 1 : ℝ) ≤ R + 1 := by
    have : (R - c : ℕ) ≤ R := Nat.sub_le _ _; exact_mod_cast Nat.add_le_add_right this 1
  have hbound : (((R - a).factorial : ℝ) * ((R - c).factorial : ℝ)) /
      ((R.factorial : ℝ) * ((R - a - c).factorial : ℝ)) ≤
      (Real.exp 1 * (R + 1 : ℝ)) ^ 2 *
        ((((R - a : ℕ) : ℝ) ^ (R - a) * ((R - c : ℕ) : ℝ) ^ (R - c)) /
          (((R : ℝ) ^ R) * ((R - a - c : ℕ) : ℝ) ^ (R - a - c))) := by
    have hnum : ((R - a).factorial : ℝ) * ((R - c).factorial : ℝ) ≤
        (Real.exp 1 * (R + 1 : ℝ) * (((R - a : ℕ) : ℝ) ^ (R - a) / Real.exp (R - a : ℕ))) *
        (Real.exp 1 * (R + 1 : ℝ) * (((R - c : ℕ) : ℝ) ^ (R - c) / Real.exp (R - c : ℕ))) := by
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · exact hu1.trans (by gcongr)
      · exact hu2.trans (by gcongr)
    have hden : ((R : ℝ) ^ R / Real.exp R) *
        (((R - a - c : ℕ) : ℝ) ^ (R - a - c) / Real.exp (R - a - c : ℕ)) ≤
        (R.factorial : ℝ) * ((R - a - c).factorial : ℝ) :=
      mul_le_mul hl1 hl2 hp2.le (by positivity)
    calc (((R - a).factorial : ℝ) * ((R - c).factorial : ℝ)) /
            ((R.factorial : ℝ) * ((R - a - c).factorial : ℝ))
        ≤ ((Real.exp 1 * (R + 1 : ℝ) * (((R - a : ℕ) : ℝ) ^ (R - a) / Real.exp (R - a : ℕ))) *
            (Real.exp 1 * (R + 1 : ℝ) * (((R - c : ℕ) : ℝ) ^ (R - c) / Real.exp (R - c : ℕ)))) /
          (((R : ℝ) ^ R / Real.exp R) *
            (((R - a - c : ℕ) : ℝ) ^ (R - a - c) / Real.exp (R - a - c : ℕ))) :=
          div_le_div₀ (by positivity) hnum (mul_pos hp1 hp2) hden
      _ = (Real.exp 1 * (R + 1 : ℝ)) ^ 2 *
            ((((R - a : ℕ) : ℝ) ^ (R - a) * ((R - c : ℕ) : ℝ) ^ (R - c)) /
              (((R : ℝ) ^ R) * ((R - a - c : ℕ) : ℝ) ^ (R - a - c))) := by
          have h1 : Real.exp (R - a : ℕ) ≠ 0 := Real.exp_ne_zero _
          have h2 : Real.exp (R - c : ℕ) ≠ 0 := Real.exp_ne_zero _
          have h3 : Real.exp (R : ℝ) ≠ 0 := Real.exp_ne_zero _
          have h4 : Real.exp (R - a - c : ℕ) ≠ 0 := Real.exp_ne_zero _
          have h5 : Real.exp (R - a : ℕ) * Real.exp (R - c : ℕ) =
              Real.exp (R : ℝ) * Real.exp (R - a - c : ℕ) := hexp_eq
          field_simp
          exact h5.symm
  refine hbound.trans_eq ?_
  congr 1
  rw [← exp_xlogx_nat (R - a), ← exp_xlogx_nat (R - c), ← exp_xlogx_nat R,
    ← exp_xlogx_nat (R - a - c), ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
  congr 1
  set u : ℝ := 1 - ((a : ℝ) + c) / R
  set v : ℝ := |(a : ℝ) - c| / R
  set z : ℝ := v / (1 + u)
  have hu0 : 0 ≤ u := by
    simp only [u]
    have : ((a : ℝ) + c) / R ≤ 1 := (div_le_one hRpos).mpr (by exact_mod_cast hac)
    linarith
  have h1u : 0 < 1 + u := by linarith
  have h1u2 : 0 < (1 + u) / 2 := by linarith
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z ≤ 1 := by
    simp only [z, v, u]
    rw [div_le_one (by linarith : 0 < 1 + (1 - ((a : ℝ) + c) / R))]
    have habs : |(a : ℝ) - c| ≤ (a : ℝ) + c := by
      rcases le_or_gt (a : ℝ) c with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hleR : ((a : ℝ) + c) / R ≤ 1 := (div_le_one hRpos).mpr (by exact_mod_cast hac)
    have hdiv : |(a : ℝ) - c| / R ≤ ((a : ℝ) + c) / R := div_le_div_of_nonneg_right habs hRpos.le
    linarith
  have hRa : ((R - a : ℕ) : ℝ) = (R : ℝ) * (1 - (a : ℝ) / R) := by
    rw [Nat.cast_sub (by omega : a ≤ R)]; field_simp
  have hRc : ((R - c : ℕ) : ℝ) = (R : ℝ) * (1 - (c : ℝ) / R) := by
    rw [Nat.cast_sub (by omega : c ≤ R)]; field_simp
  have hRac : ((R - a - c : ℕ) : ℝ) = (R : ℝ) * u := by
    rw [Nat.cast_sub (by omega : c ≤ R - a), Nat.cast_sub (by omega : a ≤ R)]
    simp only [u]; field_simp; ring
  have hpair_xlogx :
      xlogx (1 - (a : ℝ) / R) + xlogx (1 - (c : ℝ) / R) =
      xlogx ((1 + u) / 2 * (1 + z)) + xlogx ((1 + u) / 2 * (1 - z)) := by
    have h1u_ne : (1 + u) ≠ 0 := h1u.ne'
    have h1 : (1 + u) / 2 * (1 + z) = (2 - ((a : ℝ) + c) / R + |(a : ℝ) - c| / R) / 2 := by
      have hz_mul : (1 + u) * z = v := mul_div_cancel₀ v h1u_ne
      calc (1 + u) / 2 * (1 + z) = ((1 + u) + (1 + u) * z) / 2 := by ring
        _ = ((1 + u) + v) / 2 := by rw [hz_mul]
        _ = (2 - ((a : ℝ) + c) / R + |(a : ℝ) - c| / R) / 2 := by simp only [u, v]; ring
    have h2 : (1 + u) / 2 * (1 - z) = (2 - ((a : ℝ) + c) / R - |(a : ℝ) - c| / R) / 2 := by
      have hz_mul : (1 + u) * z = v := mul_div_cancel₀ v h1u_ne
      calc (1 + u) / 2 * (1 - z) = ((1 + u) - (1 + u) * z) / 2 := by ring
        _ = ((1 + u) - v) / 2 := by rw [hz_mul]
        _ = (2 - ((a : ℝ) + c) / R - |(a : ℝ) - c| / R) / 2 := by simp only [u, v]; ring
    rw [h1, h2]
    rcases le_or_gt (a : ℝ) c with h | h
    · rw [abs_of_nonpos (by linarith)]
      have e1 : (2 - ((a : ℝ) + c) / R + -((a : ℝ) - c) / R) / 2 = 1 - (a : ℝ) / R := by ring
      have e2 : (2 - ((a : ℝ) + c) / R - -((a : ℝ) - c) / R) / 2 = 1 - (c : ℝ) / R := by ring
      rw [e1, e2]
    · rw [abs_of_pos (by linarith)]
      have e1 : (2 - ((a : ℝ) + c) / R + ((a : ℝ) - c) / R) / 2 = 1 - (c : ℝ) / R := by ring
      have e2 : (2 - ((a : ℝ) + c) / R - ((a : ℝ) - c) / R) / 2 = 1 - (a : ℝ) / R := by ring
      rw [e1, e2, add_comm]
  rw [hRa, hRc, hRac,
    xlogx_mul hRpos (by
      have : (a : ℝ) / R ≤ 1 := (div_le_one hRpos).mpr (by exact_mod_cast (by omega : a ≤ R))
      linarith),
    xlogx_mul hRpos (by
      have : (c : ℝ) / R ≤ 1 := (div_le_one hRpos).mpr (by exact_mod_cast (by omega : c ≤ R))
      linarith),
    xlogx_mul hRpos hu0,
    show xlogx (R : ℝ) = (R : ℝ) * Real.log R by simp [xlogx, not_le.mpr hRpos]]
  have hcomb : xlogx ((1 + u) / 2 * (1 + z)) + xlogx ((1 + u) / 2 * (1 - z)) =
      (1 + u) * HEnt z + (1 + u) * Real.log ((1 + u) / 2) := by
    rw [xlogx_mul h1u2 (by linarith), xlogx_mul h1u2 (by linarith)]
    unfold HEnt; ring
  have hsum_coef : (1 - (a : ℝ) / R) + (1 - (c : ℝ) / R) - (1 + u) = 0 := by
    simp only [u]; ring
  unfold gEnt
  have hkey : (R : ℝ) * xlogx (1 - (a : ℝ) / R) + (R : ℝ) * xlogx (1 - (c : ℝ) / R) =
      (R : ℝ) * ((1 + u) * HEnt z + (1 + u) * Real.log ((1 + u) / 2)) := by
    rw [← mul_add, hpair_xlogx, hcomb]
  linear_combination hkey + ((R : ℝ) * Real.log R) * hsum_coef

/-- Switching history on `R` blocks: four permutations of `Fin R`. -/
abbrev SwitchHist (R : ℕ) :=
  Equiv.Perm (Fin R) × Equiv.Perm (Fin R) × Equiv.Perm (Fin R) × Equiv.Perm (Fin R)

/-- The matching on `Fin (4 * R)` at step `j ∈ {0, ..., R}` of switching history `h`:
slots `< j` are switched to AC / BD; slots `≥ j` remain AB / CD. -/
def switchMatch {R : ℕ} (h : SwitchHist R) (j : Fin (R + 1)) (x : Fin (4 * R)) : Fin (4 * R) :=
  let (πA, πB, πC, πD) := h
  let blk : Fin R := ⟨x.val / 4, by omega⟩
  match x.val % 4 with
  | 0 =>
    let k := πA.symm blk
    if k.val < j.val then ⟨4 * (πC k).val + 2, by omega⟩
    else ⟨4 * (πB k).val + 1, by omega⟩
  | 1 =>
    let k := πB.symm blk
    if k.val < j.val then ⟨4 * (πD k).val + 3, by omega⟩
    else ⟨4 * (πA k).val, by omega⟩
  | 2 =>
    let k := πC.symm blk
    if k.val < j.val then ⟨4 * (πA k).val, by omega⟩
    else ⟨4 * (πD k).val + 3, by omega⟩
  | _ =>
    let k := πD.symm blk
    if k.val < j.val then ⟨4 * (πB k).val + 1, by omega⟩
    else ⟨4 * (πC k).val + 2, by omega⟩

private theorem switchMatch_0 {R : ℕ} (h : SwitchHist R) (j : Fin (R + 1)) (i : Fin R) :
    switchMatch h j ⟨4 * i.val, by omega⟩ =
      if (h.1.symm i).val < j.val then ⟨4 * (h.2.2.1 (h.1.symm i)).val + 2, by omega⟩
      else ⟨4 * (h.2.1 (h.1.symm i)).val + 1, by omega⟩ := by
  rcases h with ⟨πA, πB, πC, πD⟩
  dsimp only [switchMatch]
  have hm : (4 * i.val) % 4 = 0 := by omega
  have hd : (⟨(4 * i.val) / 4, by omega⟩ : Fin R) = i := Fin.ext (by dsimp only; omega)
  simp only [hm, hd]

private theorem switchMatch_1 {R : ℕ} (h : SwitchHist R) (j : Fin (R + 1)) (i : Fin R) :
    switchMatch h j ⟨4 * i.val + 1, by omega⟩ =
      if (h.2.1.symm i).val < j.val then ⟨4 * (h.2.2.2 (h.2.1.symm i)).val + 3, by omega⟩
      else ⟨4 * (h.1 (h.2.1.symm i)).val, by omega⟩ := by
  rcases h with ⟨πA, πB, πC, πD⟩
  dsimp only [switchMatch]
  have hm : (4 * i.val + 1) % 4 = 1 := by omega
  have hd : (⟨(4 * i.val + 1) / 4, by omega⟩ : Fin R) = i := Fin.ext (by dsimp only; omega)
  simp only [hm, hd]

private theorem switchMatch_2 {R : ℕ} (h : SwitchHist R) (j : Fin (R + 1)) (i : Fin R) :
    switchMatch h j ⟨4 * i.val + 2, by omega⟩ =
      if (h.2.2.1.symm i).val < j.val then ⟨4 * (h.1 (h.2.2.1.symm i)).val, by omega⟩
      else ⟨4 * (h.2.2.2 (h.2.2.1.symm i)).val + 3, by omega⟩ := by
  rcases h with ⟨πA, πB, πC, πD⟩
  dsimp only [switchMatch]
  have hm : (4 * i.val + 2) % 4 = 2 := by omega
  have hd : (⟨(4 * i.val + 2) / 4, by omega⟩ : Fin R) = i := Fin.ext (by dsimp only; omega)
  simp only [hm, hd]

private theorem switchMatch_3 {R : ℕ} (h : SwitchHist R) (j : Fin (R + 1)) (i : Fin R) :
    switchMatch h j ⟨4 * i.val + 3, by omega⟩ =
      if (h.2.2.2.symm i).val < j.val then ⟨4 * (h.2.1 (h.2.2.2.symm i)).val + 1, by omega⟩
      else ⟨4 * (h.2.2.1 (h.2.2.2.symm i)).val + 2, by omega⟩ := by
  rcases h with ⟨πA, πB, πC, πD⟩
  dsimp only [switchMatch]
  have hm : (4 * i.val + 3) % 4 = 3 := by omega
  have hd : (⟨(4 * i.val + 3) / 4, by omega⟩ : Fin R) = i := Fin.ext (by dsimp only; omega)
  simp only [hm, hd]

theorem switchMatch_inv {R : ℕ} (h : SwitchHist R) (j : Fin (R + 1)) (x : Fin (4 * R)) :
    switchMatch h j (switchMatch h j x) = x := by
  let i : Fin R := ⟨x.val / 4, by omega⟩
  have hmod : x.val % 4 = 0 ∨ x.val % 4 = 1 ∨ x.val % 4 = 2 ∨ x.val % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · have hx : x = ⟨4 * i.val, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_0]
    by_cases hk : (h.1.symm i).val < j.val
    · simp only [ite_eq_left hk, switchMatch_2, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    · simp only [ite_eq_right hk, switchMatch_1, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  · have hx : x = ⟨4 * i.val + 1, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_1]
    by_cases hk : (h.2.1.symm i).val < j.val
    · simp only [ite_eq_left hk, switchMatch_3, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    · simp only [ite_eq_right hk, switchMatch_0, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  · have hx : x = ⟨4 * i.val + 2, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_2]
    by_cases hk : (h.2.2.1.symm i).val < j.val
    · simp only [ite_eq_left hk, switchMatch_0, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    · simp only [ite_eq_right hk, switchMatch_3, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  · have hx : x = ⟨4 * i.val + 3, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_3]
    by_cases hk : (h.2.2.2.symm i).val < j.val
    · simp only [ite_eq_left hk, switchMatch_1, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    · simp only [ite_eq_right hk, switchMatch_2, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

theorem switchMatch_proper {R : ℕ} (h : SwitchHist R) (j : Fin (R + 1)) (x : Fin (4 * R)) :
    (switchMatch h j x).val % 4 ≠ x.val % 4 := by
  let i : Fin R := ⟨x.val / 4, by omega⟩
  have hmod : x.val % 4 = 0 ∨ x.val % 4 = 1 ∨ x.val % 4 = 2 ∨ x.val % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · have hx : x = ⟨4 * i.val, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_0]; split_ifs <;> dsimp only <;> omega
  · have hx : x = ⟨4 * i.val + 1, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_1]; split_ifs <;> dsimp only <;> omega
  · have hx : x = ⟨4 * i.val + 2, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_2]; split_ifs <;> dsimp only <;> omega
  · have hx : x = ⟨4 * i.val + 3, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_3]; split_ifs <;> dsimp only <;> omega

theorem switchMatch_avoids_cycle {R : ℕ} (h : SwitchHist R) (j : Fin (R + 1))
    (hAB : h.2.1 * h.1⁻¹ ∈ derangements R)
    (hCD : h.2.2.2 * h.2.2.1⁻¹ ∈ derangements R)
    (x : Fin (4 * R)) :
    (switchMatch h j x).val ≠ (x.val + 1) % (4 * R) ∧
    x.val ≠ ((switchMatch h j x).val + 1) % (4 * R) := by
  have hAB' : ∀ k : Fin R, h.2.1 k ≠ h.1 k := fun k heq => by
    have hmem := (mem_filter.mp hAB).2 (h.1 k)
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hmem
    exact hmem heq
  have hCD' : ∀ k : Fin R, h.2.2.2 k ≠ h.2.2.1 k := fun k heq => by
    have hmem := (mem_filter.mp hCD).2 (h.2.2.1 k)
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hmem
    exact hmem heq
  have hsucc : ∀ y : Fin (4 * R), (y.val + 1) % (4 * R) = if y.val + 1 < 4 * R then y.val + 1 else 0 := by
    intro y
    by_cases hlt : y.val + 1 < 4 * R
    · rw [ite_eq_left hlt, Nat.mod_eq_of_lt hlt]
    · rw [ite_eq_right hlt, show y.val + 1 = 4 * R by omega, Nat.mod_self]
  let i : Fin R := ⟨x.val / 4, by omega⟩
  have hmod : x.val % 4 = 0 ∨ x.val % 4 = 1 ∨ x.val % 4 = 2 ∨ x.val % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · have hx : x = ⟨4 * i.val, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_0]
    by_cases hk : (h.1.symm i).val < j.val
    · rw [ite_eq_left hk]
      have hs1 := hsucc ⟨4 * i.val, by omega⟩
      have hs2 := hsucc ⟨4 * (h.2.2.1 (h.1.symm i)).val + 2, by omega⟩
      dsimp only at hs1 hs2 ⊢; rw [hs1, hs2]; split_ifs <;> constructor <;> omega
    · rw [ite_eq_right hk]
      have hne := hAB' (h.1.symm i)
      rw [Equiv.apply_symm_apply] at hne
      have hne' : (h.2.1 (h.1.symm i)).val ≠ i.val := fun heq => hne (Fin.ext heq)
      have hs1 := hsucc ⟨4 * i.val, by omega⟩
      have hs2 := hsucc ⟨4 * (h.2.1 (h.1.symm i)).val + 1, by omega⟩
      dsimp only at hs1 hs2 ⊢; rw [hs1, hs2]; split_ifs <;> constructor <;> omega
  · have hx : x = ⟨4 * i.val + 1, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_1]
    by_cases hk : (h.2.1.symm i).val < j.val
    · rw [ite_eq_left hk]
      have hs1 := hsucc ⟨4 * i.val + 1, by omega⟩
      have hs2 := hsucc ⟨4 * (h.2.2.2 (h.2.1.symm i)).val + 3, by omega⟩
      dsimp only at hs1 hs2 ⊢; rw [hs1, hs2]; split_ifs <;> constructor <;> omega
    · rw [ite_eq_right hk]
      have hne := hAB' (h.2.1.symm i)
      rw [Equiv.apply_symm_apply] at hne
      have hne' : i.val ≠ (h.1 (h.2.1.symm i)).val := fun heq => hne (Fin.ext heq)
      have hs1 := hsucc ⟨4 * i.val + 1, by omega⟩
      have hs2 := hsucc ⟨4 * (h.1 (h.2.1.symm i)).val, by omega⟩
      dsimp only at hs1 hs2 ⊢; rw [hs1, hs2]; split_ifs <;> constructor <;> omega
  · have hx : x = ⟨4 * i.val + 2, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_2]
    by_cases hk : (h.2.2.1.symm i).val < j.val
    · rw [ite_eq_left hk]
      have hs1 := hsucc ⟨4 * i.val + 2, by omega⟩
      have hs2 := hsucc ⟨4 * (h.1 (h.2.2.1.symm i)).val, by omega⟩
      dsimp only at hs1 hs2 ⊢; rw [hs1, hs2]; split_ifs <;> constructor <;> omega
    · rw [ite_eq_right hk]
      have hne := hCD' (h.2.2.1.symm i)
      rw [Equiv.apply_symm_apply] at hne
      have hne' : (h.2.2.2 (h.2.2.1.symm i)).val ≠ i.val := fun heq => hne (Fin.ext heq)
      have hs1 := hsucc ⟨4 * i.val + 2, by omega⟩
      have hs2 := hsucc ⟨4 * (h.2.2.2 (h.2.2.1.symm i)).val + 3, by omega⟩
      dsimp only at hs1 hs2 ⊢; rw [hs1, hs2]; split_ifs <;> constructor <;> omega
  · have hx : x = ⟨4 * i.val + 3, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hx, switchMatch_3]
    by_cases hk : (h.2.2.2.symm i).val < j.val
    · rw [ite_eq_left hk]
      have hs1 := hsucc ⟨4 * i.val + 3, by omega⟩
      have hs2 := hsucc ⟨4 * (h.2.1 (h.2.2.2.symm i)).val + 1, by omega⟩
      dsimp only at hs1 hs2 ⊢; rw [hs1, hs2]; split_ifs <;> constructor <;> omega
    · rw [ite_eq_right hk]
      have hne := hCD' (h.2.2.2.symm i)
      rw [Equiv.apply_symm_apply] at hne
      have hne' : i.val ≠ (h.2.2.1 (h.2.2.2.symm i)).val := fun heq => hne (Fin.ext heq)
      have hs1 := hsucc ⟨4 * i.val + 3, by omega⟩
      have hs2 := hsucc ⟨4 * (h.2.2.1 (h.2.2.2.symm i)).val + 2, by omega⟩
      dsimp only at hs1 hs2 ⊢; rw [hs1, hs2]; split_ifs <;> constructor <;> omega

/-- Final bad-history bound: for `R ≥ 30000` and `25 * l ≤ 4 * R`, strictly fewer than
`(R!)^4 / 18` switching histories have a cycle-independent set of size `2R - l` that is
also independent under the final AC/BD matching. -/
theorem switching_final_bad_le {R l : ℕ} (hR : 30000 ≤ R) (hl : 25 * l ≤ 4 * R) :
    18 * #{h : SwitchHist R | ∃ I : Finset (Fin (4 * R)),
        CycleIndep R I ∧ I.card = 2 * R - l ∧
        ∀ x ∈ I, switchMatch h ⟨R, Nat.lt_succ_self R⟩ x ∉ I} ≤ (R.factorial) ^ 4 := by
  let S : Finset (Finset (Fin (4 * R))) :=
    univ.filter fun I => CycleIndep R I ∧ I.card = 2 * R - l
  let BadI (I : Finset (Fin (4 * R))) : Finset (SwitchHist R) :=
    univ.filter fun h => ∀ x ∈ I, switchMatch h ⟨R, Nat.lt_succ_self R⟩ x ∉ I
  have hsub : (univ.filter fun h : SwitchHist R => ∃ I : Finset (Fin (4 * R)),
      CycleIndep R I ∧ I.card = 2 * R - l ∧
      ∀ x ∈ I, switchMatch h ⟨R, Nat.lt_succ_self R⟩ x ∉ I) ⊆ S.biUnion BadI := by
    intro h hh
    rcases (mem_filter.mp hh).2 with ⟨I, hcyc, hcard, havoid⟩
    exact mem_biUnion.mpr ⟨I, mem_filter.mpr ⟨mem_univ _, hcyc, hcard⟩,
      mem_filter.mpr ⟨mem_univ _, havoid⟩⟩
  have hcard_union : #{h : SwitchHist R | ∃ I : Finset (Fin (4 * R)),
      CycleIndep R I ∧ I.card = 2 * R - l ∧
      ∀ x ∈ I, switchMatch h ⟨R, Nat.lt_succ_self R⟩ x ∉ I} ≤ ∑ I ∈ S, (BadI I).card :=
    (card_le_card hsub).trans card_biUnion_le
  -- Bound each `(BadI I).card` for `I ∈ S`.
  have hR1 : 1 ≤ R := by omega
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  set δ : ℝ := (l : ℝ) / R
  have hδ0 : 0 ≤ δ := by positivity
  have hδmax : δ ≤ 4 / 25 := by
    simp only [δ]; rw [div_le_div_iff₀ hRpos (by norm_num : (0 : ℝ) < 25)]
    exact_mod_cast (by omega : l * 25 ≤ 4 * R)
  have hterm : ∀ I ∈ S, ((BadI I).card : ℝ) ≤
      ((R.factorial : ℝ) ^ 4) * (Real.exp 1 * (R + 1 : ℝ)) ^ 4 *
        Real.exp ((R : ℝ) * (2 * gEnt (δ / 2) + HEnt δ)) := by
    intro I hI
    obtain ⟨hcyc, hIcard⟩ := (mem_filter.mp hI).2
    let A : Finset (Fin R) := univ.filter fun i => (⟨4 * i.val, by omega⟩ : Fin (4 * R)) ∈ I
    let B : Finset (Fin R) := univ.filter fun i => (⟨4 * i.val + 1, by omega⟩ : Fin (4 * R)) ∈ I
    let C : Finset (Fin R) := univ.filter fun i => (⟨4 * i.val + 2, by omega⟩ : Fin (4 * R)) ∈ I
    let F : Finset (Fin R) := univ.filter fun i => (⟨4 * i.val + 3, by omega⟩ : Fin (4 * R)) ∈ I
    have hBad_eq : (BadI I).card =
        (R.factorial * ((R - C.card).descFactorial A.card * (R - A.card).factorial)) *
        (R.factorial * ((R - F.card).descFactorial B.card * (R - B.card).factorial)) := by
      -- Map `(πA, πB, πC, πD) ↦ ((πA, πC * πA⁻¹), (πB, πD * πB⁻¹))`.
      let AC := univ.filter fun π : Equiv.Perm (Fin R) => ∀ i ∈ A, π i ∉ C
      let BD := univ.filter fun π : Equiv.Perm (Fin R) => ∀ i ∈ B, π i ∉ F
      have hAC : AC.card = (R - C.card).descFactorial A.card * (R - A.card).factorial :=
        avoidBijection_card A C
      have hBD : BD.card = (R - F.card).descFactorial B.card * (R - B.card).factorial :=
        avoidBijection_card B F
      rw [← hAC, ← hBD]
      have hbij : (BadI I).card =
          (((univ : Finset (Equiv.Perm (Fin R))) ×ˢ AC) ×ˢ
           ((univ : Finset (Equiv.Perm (Fin R))) ×ˢ BD)).card := by
        refine card_bij
          (fun h _ => ((h.1, h.2.2.1 * h.1⁻¹), (h.2.1, h.2.2.2 * h.2.1⁻¹))) ?_ ?_ ?_
        · rintro ⟨πA, πB, πC, πD⟩ hh
          have hav := (mem_filter.mp hh).2
          refine mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩,
            mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
          · intro i hi hmem
            have h1 := hav ⟨4 * i.val, by omega⟩ (mem_filter.mp hi).2
            have h2 := (mem_filter.mp hmem).2
            simp only [switchMatch, show (4 * i.val) % 4 = 0 by omega,
              show (4 * i.val) / 4 = i.val by omega, Fin.eta,
              ite_eq_left (πA.symm i).isLt] at h1
            exact h1 h2
          · intro i hi hmem
            have h1 := hav ⟨4 * i.val + 1, by omega⟩ (mem_filter.mp hi).2
            have h2 := (mem_filter.mp hmem).2
            simp only [switchMatch, show (4 * i.val + 1) % 4 = 1 by omega,
              show (4 * i.val + 1) / 4 = i.val by omega, Fin.eta,
              ite_eq_left (πB.symm i).isLt] at h1
            exact h1 h2
        · rintro ⟨πA₁, πB₁, πC₁, πD₁⟩ _ ⟨πA₂, πB₂, πC₂, πD₂⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨⟨rfl, hC⟩, ⟨rfl, hD⟩⟩
          have hC' : πC₁ = πC₂ := mul_right_cancel hC
          have hD' : πD₁ = πD₂ := mul_right_cancel hD
          rw [hC', hD']
        · rintro ⟨⟨πA, σAC⟩, ⟨πB, σBD⟩⟩ hmem
          have hσAC := (mem_filter.mp (mem_product.mp (mem_product.mp hmem).1).2).2
          have hσBD := (mem_filter.mp (mem_product.mp (mem_product.mp hmem).2).2).2
          refine ⟨(πA, πB, σAC * πA, σBD * πB), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
          · intro x hx
            have hmod : x.val % 4 = 0 ∨ x.val % 4 = 1 ∨ x.val % 4 = 2 ∨ x.val % 4 = 3 := by omega
            dsimp only [switchMatch]
            rcases hmod with hm | hm | hm | hm <;> rw [hm]
            · rw [ite_eq_left (πA.symm _).isLt]
              have hi : (⟨x.val / 4, by omega⟩ : Fin R) ∈ A :=
                mem_filter.mpr ⟨mem_univ _, by convert hx using 1; exact Fin.ext (by simp only; omega)⟩
              have hnot := hσAC _ hi
              simp only [C, mem_filter, mem_univ, true_and] at hnot
              simpa [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] using hnot
            · rw [ite_eq_left (πB.symm _).isLt]
              have hi : (⟨x.val / 4, by omega⟩ : Fin R) ∈ B :=
                mem_filter.mpr ⟨mem_univ _, by convert hx using 1; exact Fin.ext (by simp only; omega)⟩
              have hnot := hσBD _ hi
              simp only [F, mem_filter, mem_univ, true_and] at hnot
              simpa [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] using hnot
            · rw [ite_eq_left ((σAC * πA).symm _).isLt]
              intro hmemA
              let i : Fin R := πA ((σAC * πA).symm ⟨x.val / 4, by omega⟩)
              have hiA : i ∈ A := mem_filter.mpr ⟨mem_univ _, hmemA⟩
              have hnot := hσAC i hiA
              have hσi : σAC i = ⟨x.val / 4, by omega⟩ := by
                change (σAC * πA) ((σAC * πA).symm ⟨x.val / 4, by omega⟩) = _
                exact Equiv.apply_symm_apply _ _
              rw [hσi] at hnot
              exact hnot (mem_filter.mpr ⟨mem_univ _, by convert hx using 1; exact Fin.ext (by simp only; omega)⟩)
            · rw [ite_eq_left ((σBD * πB).symm _).isLt]
              intro hmemB
              let i : Fin R := πB ((σBD * πB).symm ⟨x.val / 4, by omega⟩)
              have hiB : i ∈ B := mem_filter.mpr ⟨mem_univ _, hmemB⟩
              have hnot := hσBD i hiB
              have hσi : σBD i = ⟨x.val / 4, by omega⟩ := by
                change (σBD * πB) ((σBD * πB).symm ⟨x.val / 4, by omega⟩) = _
                exact Equiv.apply_symm_apply _ _
              rw [hσi] at hnot
              exact hnot (mem_filter.mpr ⟨mem_univ _, by convert hx using 1; exact Fin.ext (by simp only; omega)⟩)
          · simp [mul_assoc]
      rw [hbij, card_product, card_product, card_product, card_univ, Fintype.card_perm,
        Fintype.card_fin]
    by_cases hvalid : A.card + C.card ≤ R ∧ B.card + F.card ≤ R
    · rcases hvalid with ⟨hAC_le, hBF_le⟩
      have hsum_card : A.card + B.card + C.card + F.card = 2 * R - l := by
        rw [← hIcard]
        let f0 : Fin R → Fin (4 * R) := fun i => ⟨4 * i.val, by omega⟩
        let f1 : Fin R → Fin (4 * R) := fun i => ⟨4 * i.val + 1, by omega⟩
        let f2 : Fin R → Fin (4 * R) := fun i => ⟨4 * i.val + 2, by omega⟩
        let f3 : Fin R → Fin (4 * R) := fun i => ⟨4 * i.val + 3, by omega⟩
        have hI_eq : I = A.image f0 ∪ B.image f1 ∪ C.image f2 ∪ F.image f3 := by
          ext x
          simp only [mem_union, mem_image, A, B, C, F, mem_filter, mem_univ, true_and,
            f0, f1, f2, f3]
          constructor
          · intro hx
            have hm : x.val % 4 = 0 ∨ x.val % 4 = 1 ∨ x.val % 4 = 2 ∨ x.val % 4 = 3 := by omega
            rcases hm with hm | hm | hm | hm
            · left; left; left; exact ⟨⟨x.val / 4, by omega⟩,
                by convert hx using 1; exact Fin.ext (by simp only; omega), Fin.ext (by simp only; omega)⟩
            · left; left; right; exact ⟨⟨x.val / 4, by omega⟩,
                by convert hx using 1; exact Fin.ext (by simp only; omega), Fin.ext (by simp only; omega)⟩
            · left; right; exact ⟨⟨x.val / 4, by omega⟩,
                by convert hx using 1; exact Fin.ext (by simp only; omega), Fin.ext (by simp only; omega)⟩
            · right; exact ⟨⟨x.val / 4, by omega⟩,
                by convert hx using 1; exact Fin.ext (by simp only; omega), Fin.ext (by simp only; omega)⟩
          · rintro (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) <;> exact hi
        have hd01 : Disjoint (A.image f0) (B.image f1) := disjoint_left.mpr fun x h1 h2 => by
          rcases mem_image.mp h1 with ⟨i, _, rfl⟩; rcases mem_image.mp h2 with ⟨j, _, h⟩
          have := congrArg Fin.val h; dsimp [f0, f1] at this; omega
        have hd012 : Disjoint (A.image f0 ∪ B.image f1) (C.image f2) :=
          disjoint_left.mpr fun x h1 h2 => by
            rcases mem_image.mp h2 with ⟨j, _, rfl⟩
            rcases mem_union.mp h1 with h1 | h1 <;>
              (rcases mem_image.mp h1 with ⟨i, _, h⟩; have := congrArg Fin.val h;
                dsimp [f0, f1, f2] at this; omega)
        have hd0123 : Disjoint (A.image f0 ∪ B.image f1 ∪ C.image f2) (F.image f3) :=
          disjoint_left.mpr fun x h1 h2 => by
            rcases mem_image.mp h2 with ⟨j, _, rfl⟩
            rcases mem_union.mp h1 with h1 | h1
            · rcases mem_union.mp h1 with h1 | h1 <;>
                (rcases mem_image.mp h1 with ⟨i, _, h⟩; have := congrArg Fin.val h;
                  dsimp [f0, f1, f3] at this; omega)
            · rcases mem_image.mp h1 with ⟨i, _, h⟩; have := congrArg Fin.val h
              dsimp [f2, f3] at this; omega
        rw [hI_eq, card_union_of_disjoint hd0123, card_union_of_disjoint hd012,
          card_union_of_disjoint hd01,
          card_image_of_injective _ (fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp [f0] at this; omega)),
          card_image_of_injective _ (fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp [f1] at this; omega)),
          card_image_of_injective _ (fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp [f2] at this; omega)),
          card_image_of_injective _ (fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp [f3] at this; omega))]
      -- Adjacent colour disjointness on the cycle:
      have hAB_le : A.card + B.card ≤ R := by
        have hdisj : Disjoint A B := disjoint_left.mpr fun i hA hB =>
          hcyc ⟨4 * i.val, by omega⟩ ⟨(mem_filter.mp hA).2, by
            have := (mem_filter.mp hB).2
            convert this using 1; apply Fin.ext; dsimp only
            rw [Nat.mod_eq_of_lt (by omega)]⟩
        calc A.card + B.card = (A ∪ B).card := (card_union_of_disjoint hdisj).symm
          _ ≤ (univ : Finset (Fin R)).card := card_le_card (subset_univ _)
          _ = R := by simp
      have hBC_le : B.card + C.card ≤ R := by
        have hdisj : Disjoint B C := disjoint_left.mpr fun i hB hC =>
          hcyc ⟨4 * i.val + 1, by omega⟩ ⟨(mem_filter.mp hB).2, by
            have := (mem_filter.mp hC).2
            convert this using 1; apply Fin.ext; dsimp only
            rw [Nat.mod_eq_of_lt (by omega)]⟩
        calc B.card + C.card = (B ∪ C).card := (card_union_of_disjoint hdisj).symm
          _ ≤ (univ : Finset (Fin R)).card := card_le_card (subset_univ _)
          _ = R := by simp
      have hCF_le : C.card + F.card ≤ R := by
        have hdisj : Disjoint C F := disjoint_left.mpr fun i hC hF =>
          hcyc ⟨4 * i.val + 2, by omega⟩ ⟨(mem_filter.mp hC).2, by
            have := (mem_filter.mp hF).2
            convert this using 1; apply Fin.ext; dsimp only
            rw [Nat.mod_eq_of_lt (by omega)]⟩
        calc C.card + F.card = (C ∪ F).card := (card_union_of_disjoint hdisj).symm
          _ ≤ (univ : Finset (Fin R)).card := card_le_card (subset_univ _)
          _ = R := by simp
      have hFA_le : F.card + A.card ≤ R := by
        let rot : Fin R → Fin R := fun i => ⟨(i.val + 1) % R, Nat.mod_lt _ (by omega)⟩
        have hrot_inj : Function.Injective rot := fun i j h => by
          have hv := congrArg Fin.val h; dsimp only [rot] at hv
          by_cases hi : i.val + 1 < R <;> by_cases hj : j.val + 1 < R
          · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv; exact Fin.ext (by omega)
          · rw [Nat.mod_eq_of_lt hi, show j.val + 1 = R by omega, Nat.mod_self] at hv; omega
          · rw [show i.val + 1 = R by omega, Nat.mod_self, Nat.mod_eq_of_lt hj] at hv; omega
          · exact Fin.ext (by omega)
        have hdisj : Disjoint (F.image rot) A := disjoint_left.mpr fun j hF' hA => by
          rcases mem_image.mp hF' with ⟨i, hiF, rfl⟩
          refine hcyc ⟨4 * i.val + 3, by omega⟩ ⟨(mem_filter.mp hiF).2, ?_⟩
          have := (mem_filter.mp hA).2
          convert this using 1
          apply Fin.ext
          dsimp only [rot]
          by_cases hi : i.val + 1 < R
          · rw [Nat.mod_eq_of_lt (by omega : 4 * i.val + 3 + 1 < 4 * R),
              Nat.mod_eq_of_lt hi]; omega
          · rw [show i.val + 1 = R by omega, show 4 * i.val + 3 + 1 = 4 * R by omega,
              Nat.mod_self, Nat.mod_self]
        calc F.card + A.card = (F.image rot).card + A.card := by
              rw [card_image_of_injective _ hrot_inj]
          _ = (F.image rot ∪ A).card := (card_union_of_disjoint hdisj).symm
          _ ≤ (univ : Finset (Fin R)).card := card_le_card (subset_univ _)
          _ = R := by simp
      set u : ℝ := 1 - ((A.card : ℝ) + C.card) / R
      set v : ℝ := |(A.card : ℝ) - C.card| / R
      set u' : ℝ := 1 - ((B.card : ℝ) + F.card) / R
      set v' : ℝ := |(B.card : ℝ) - F.card| / R
      have hu0 : 0 ≤ u := by
        simp only [u]; have : ((A.card : ℝ) + C.card) / R ≤ 1 :=
          (div_le_one hRpos).mpr (by exact_mod_cast hAC_le); linarith
      have hu'0 : 0 ≤ u' := by
        simp only [u']; have : ((B.card : ℝ) + F.card) / R ≤ 1 :=
          (div_le_one hRpos).mpr (by exact_mod_cast hBF_le); linarith
      have hv0 : 0 ≤ v := by positivity
      have hv'0 : 0 ≤ v' := by positivity
      have huu' : u + u' = δ := by
        simp only [u, u', δ]
        have hsumR : (A.card : ℝ) + B.card + C.card + F.card = 2 * R - l := by
          have := congrArg (Nat.cast (R := ℝ)) hsum_card
          rw [Nat.cast_sub (by omega : l ≤ 2 * R)] at this
          push_cast at this; linarith
        field_simp; linarith
      have hvv' : v + v' ≤ δ := by
        have h1 : |(A.card : ℝ) - C.card| + |(B.card : ℝ) - F.card| ≤ (l : ℝ) := by
          have hAB' : (A.card : ℝ) + B.card ≤ R := by exact_mod_cast hAB_le
          have hBC' : (B.card : ℝ) + C.card ≤ R := by exact_mod_cast hBC_le
          have hCF' : (C.card : ℝ) + F.card ≤ R := by exact_mod_cast hCF_le
          have hFA' : (F.card : ℝ) + A.card ≤ R := by exact_mod_cast hFA_le
          have hsumR : (A.card : ℝ) + B.card + C.card + F.card = 2 * R - l := by
            have := congrArg (Nat.cast (R := ℝ)) hsum_card
            rw [Nat.cast_sub (by omega : l ≤ 2 * R)] at this
            push_cast at this; linarith
          rcases le_or_gt (A.card : ℝ) C.card with h1 | h1 <;>
            rcases le_or_gt (B.card : ℝ) F.card with h2 | h2
          · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith), abs_of_pos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith), abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
        simp only [v, v', δ]
        rw [← add_div]
        exact div_le_div_of_nonneg_right h1 hRpos.le
      have hv1 : v ≤ 1 := by linarith
      have hv'1 : v' ≤ 1 := by linarith
      have hAC_bd := stirling_avoid_le hR1 hAC_le
      have hBF_bd := stirling_avoid_le hR1 hBF_le
      have hmul_fac : ((BadI I).card : ℝ) =
          ((R.factorial : ℝ) ^ 4) *
            ((((R - C.card).descFactorial A.card * (R - A.card).factorial : ℕ) : ℝ) / (R.factorial : ℝ)) *
            ((((R - F.card).descFactorial B.card * (R - B.card).factorial : ℕ) : ℝ) / (R.factorial : ℝ)) := by
        rw [hBad_eq]; push_cast
        have hRf : (R.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      rw [hmul_fac]
      have hent : (gEnt u + (1 + u) * HEnt (v / (1 + u))) +
          (gEnt u' + (1 + u') * HEnt (v' / (1 + u'))) ≤ 2 * gEnt (δ / 2) + HEnt δ := by
        have hg := gEnt_add_le hu0 hu'0 (by linarith)
        rw [huu'] at hg
        have hH1 := HEnt_scale_le hu0 hv0 hv1
        have hH2 := HEnt_scale_le hu'0 hv'0 hv'1
        have hH3 := HEnt_superadd hv0 hv'0 (by linarith)
        have hH4 : HEnt (v + v') ≤ HEnt δ :=
          HEnt_mono ⟨by linarith, by linarith⟩ ⟨hδ0, by linarith⟩ hvv'
        linarith
      calc ((R.factorial : ℝ) ^ 4) *
              ((((R - C.card).descFactorial A.card * (R - A.card).factorial : ℕ) : ℝ) / (R.factorial : ℝ)) *
              ((((R - F.card).descFactorial B.card * (R - B.card).factorial : ℕ) : ℝ) / (R.factorial : ℝ))
          ≤ ((R.factorial : ℝ) ^ 4) *
              ((Real.exp 1 * (R + 1 : ℝ)) ^ 2 *
                Real.exp ((R : ℝ) * (gEnt u + (1 + u) * HEnt (v / (1 + u))))) *
              ((Real.exp 1 * (R + 1 : ℝ)) ^ 2 *
                Real.exp ((R : ℝ) * (gEnt u' + (1 + u') * HEnt (v' / (1 + u'))))) := by
            gcongr
        _ = ((R.factorial : ℝ) ^ 4) * (Real.exp 1 * (R + 1 : ℝ)) ^ 4 *
              Real.exp ((R : ℝ) * ((gEnt u + (1 + u) * HEnt (v / (1 + u))) +
                (gEnt u' + (1 + u') * HEnt (v' / (1 + u'))))) := by
            rw [mul_add (R : ℝ) (gEnt u + _), Real.exp_add]; ring
        _ ≤ ((R.factorial : ℝ) ^ 4) * (Real.exp 1 * (R + 1 : ℝ)) ^ 4 *
              Real.exp ((R : ℝ) * (2 * gEnt (δ / 2) + HEnt δ)) := by
            gcongr
    · -- Invalid case: either `a + c > R` or `b + f > R`, so `BadI I` is empty.
      have hC_le : C.card ≤ R := by simpa using card_le_univ C
      have hF_le : F.card ≤ R := by simpa using card_le_univ F
      have hzero : (BadI I).card = 0 := by
        rw [hBad_eq]
        rw [not_and_or] at hvalid
        rcases hvalid with h | h
        · have h0 : (R - C.card).descFactorial A.card = 0 :=
            Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          rw [h0]; simp
        · have h0 : (R - F.card).descFactorial B.card = 0 :=
            Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          rw [h0]; simp
      rw [hzero, Nat.cast_zero]
      positivity
  -- Sum over `I ∈ S` and combine with `cycleIndep_card_le` and `stirling_choose_le`.
  have hsum_le : ((#{h : SwitchHist R | ∃ I : Finset (Fin (4 * R)),
      CycleIndep R I ∧ I.card = 2 * R - l ∧
      ∀ x ∈ I, switchMatch h ⟨R, Nat.lt_succ_self R⟩ x ∉ I} : ℕ) : ℝ) ≤
      (S.card : ℝ) * (((R.factorial : ℝ) ^ 4) * (Real.exp 1 * (R + 1 : ℝ)) ^ 4 *
        Real.exp ((R : ℝ) * (2 * gEnt (δ / 2) + HEnt δ))) := by
    calc ((#{h : SwitchHist R | ∃ I : Finset (Fin (4 * R)),
            CycleIndep R I ∧ I.card = 2 * R - l ∧
            ∀ x ∈ I, switchMatch h ⟨R, Nat.lt_succ_self R⟩ x ∉ I} : ℕ) : ℝ)
        ≤ (∑ I ∈ S, (BadI I).card : ℕ) := by exact_mod_cast hcard_union
      _ = ∑ I ∈ S, ((BadI I).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _I ∈ S, (((R.factorial : ℝ) ^ 4) * (Real.exp 1 * (R + 1 : ℝ)) ^ 4 *
            Real.exp ((R : ℝ) * (2 * gEnt (δ / 2) + HEnt δ))) := sum_le_sum hterm
      _ = (S.card : ℝ) * (((R.factorial : ℝ) ^ 4) * (Real.exp 1 * (R + 1 : ℝ)) ^ 4 *
            Real.exp ((R : ℝ) * (2 * gEnt (δ / 2) + HEnt δ))) := by
          rw [sum_const, nsmul_eq_mul]
  have hS_le : (S.card : ℝ) ≤ 2 * (Real.exp 1 * (3 * R + 1 : ℝ) * Real.exp ((R : ℝ) * WEnt δ)) := by
    have h1 : (S.card : ℝ) ≤ 2 * (((2 * R + l).choose (2 * l) : ℕ) : ℝ) := by
      exact_mod_cast cycleIndep_card_le (by omega) (by omega)
    exact h1.trans (by gcongr; exact stirling_choose_le hR1 (by omega))
  have hent_total : WEnt δ + (2 * gEnt (δ / 2) + HEnt δ) ≤ -(1 / 200 : ℝ) := by
    have hW := WEnt_mono ⟨hδ0, hδmax⟩ ⟨by norm_num, le_rfl⟩ hδmax
    have hg := gEnt_mono ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ (by linarith : δ / 2 ≤ 2 / 25)
    have hH := HEnt_mono ⟨hδ0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hδmax
    linarith [entropy_gap_4_25]
  -- Numerical bound: `36 * (e * (3R + 1))^5 ≤ exp (R / 200)` for `R ≥ 30000`.
  have hpoly_exp : 36 * (Real.exp 1 * (3 * R + 1 : ℝ)) ^ 5 ≤ Real.exp ((R : ℝ) / 200) := by
    have h52 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have h16 : (7 / 6 : ℝ) ≤ Real.exp (1 / 6 : ℝ) := by
        linarith [Real.add_one_le_exp (1 / 6 : ℝ)]
      calc (5 / 2 : ℝ) ≤ (7 / 6 : ℝ) ^ 6 := by norm_num
        _ ≤ (Real.exp (1 / 6 : ℝ)) ^ 6 := by gcongr
        _ = Real.exp (6 * (1 / 6 : ℝ)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp 1 := by norm_num
    have hlog52 : Real.log (5 / 2 : ℝ) ≤ 1 := by
      calc Real.log (5 / 2 : ℝ) ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h52
        _ = 1 := Real.log_exp 1
    have hlog36 : Real.log 36 ≤ 4 := by
      calc Real.log (36 : ℝ) ≤ Real.log ((5 / 2 : ℝ) ^ 4) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 4 * Real.log (5 / 2 : ℝ) := by rw [Real.log_pow]; norm_num
        _ ≤ 4 := by linarith
    have hlog90001 : Real.log 90001 ≤ 13 := by
      calc Real.log (90001 : ℝ) ≤ Real.log ((5 / 2 : ℝ) ^ 13) :=
            Real.log_le_log (by norm_num) (by norm_num)
        _ = 13 * Real.log (5 / 2 : ℝ) := by rw [Real.log_pow]; norm_num
        _ ≤ 13 := by linarith
    have hlogR : Real.log (3 * R + 1 : ℝ) ≤ 13 + (3 * R + 1 : ℝ) / 90001 - 1 := by
      have h1 : Real.log ((3 * R + 1 : ℝ) / 90001) ≤ (3 * R + 1 : ℝ) / 90001 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) (by norm_num)] at h1
      linarith
    have hlog_lhs : Real.log (36 * (Real.exp 1 * (3 * R + 1 : ℝ)) ^ 5) ≤ (R : ℝ) / 200 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      have hR30k : (30000 : ℝ) ≤ R := by exact_mod_cast hR
      push_cast
      linarith
    calc 36 * (Real.exp 1 * (3 * R + 1 : ℝ)) ^ 5
        = Real.exp (Real.log (36 * (Real.exp 1 * (3 * R + 1 : ℝ)) ^ 5)) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((R : ℝ) / 200) := Real.exp_le_exp.mpr hlog_lhs
  have hfinal_real : 18 * ((#{h : SwitchHist R | ∃ I : Finset (Fin (4 * R)),
      CycleIndep R I ∧ I.card = 2 * R - l ∧
      ∀ x ∈ I, switchMatch h ⟨R, Nat.lt_succ_self R⟩ x ∉ I} : ℕ) : ℝ) ≤ (R.factorial : ℝ) ^ 4 := by
    calc 18 * ((#{h : SwitchHist R | ∃ I : Finset (Fin (4 * R)),
            CycleIndep R I ∧ I.card = 2 * R - l ∧
            ∀ x ∈ I, switchMatch h ⟨R, Nat.lt_succ_self R⟩ x ∉ I} : ℕ) : ℝ)
        ≤ 18 * ((2 * (Real.exp 1 * (3 * R + 1 : ℝ) * Real.exp ((R : ℝ) * WEnt δ))) *
            (((R.factorial : ℝ) ^ 4) * (Real.exp 1 * (R + 1 : ℝ)) ^ 4 *
              Real.exp ((R : ℝ) * (2 * gEnt (δ / 2) + HEnt δ)))) := by
          have h1 := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 18)
          refine h1.trans ?_
          gcongr
      _ ≤ ((R.factorial : ℝ) ^ 4) *
            (36 * (Real.exp 1 * (3 * R + 1 : ℝ)) ^ 5 *
              Real.exp ((R : ℝ) * (WEnt δ + (2 * gEnt (δ / 2) + HEnt δ)))) := by
          have hR13 : Real.exp 1 * (R + 1 : ℝ) ≤ Real.exp 1 * (3 * R + 1 : ℝ) := by
            gcongr; linarith
          have hpow4 : (Real.exp 1 * (R + 1 : ℝ)) ^ 4 ≤ (Real.exp 1 * (3 * R + 1 : ℝ)) ^ 4 := by
            gcongr
          rw [mul_add (R : ℝ) (WEnt δ), Real.exp_add]
          have hrew : 18 * (2 * (Real.exp 1 * (3 * R + 1 : ℝ) * Real.exp ((R : ℝ) * WEnt δ)) *
              ((R.factorial : ℝ) ^ 4 * (Real.exp 1 * (R + 1 : ℝ)) ^ 4 *
                Real.exp ((R : ℝ) * (2 * gEnt (δ / 2) + HEnt δ)))) =
              (R.factorial : ℝ) ^ 4 * (36 * (Real.exp 1 * (3 * R + 1 : ℝ)) *
                (Real.exp 1 * (R + 1 : ℝ)) ^ 4 *
                (Real.exp ((R : ℝ) * WEnt δ) *
                  Real.exp ((R : ℝ) * (2 * gEnt (δ / 2) + HEnt δ)))) := by ring
          rw [hrew]
          have hrew2 : (R.factorial : ℝ) ^ 4 *
              (36 * (Real.exp 1 * (3 * R + 1 : ℝ)) ^ 5 *
                (Real.exp ((R : ℝ) * WEnt δ) *
                  Real.exp ((R : ℝ) * (2 * gEnt (δ / 2) + HEnt δ)))) =
              (R.factorial : ℝ) ^ 4 * (36 * (Real.exp 1 * (3 * R + 1 : ℝ)) *
                (Real.exp 1 * (3 * R + 1 : ℝ)) ^ 4 *
                (Real.exp ((R : ℝ) * WEnt δ) *
                  Real.exp ((R : ℝ) * (2 * gEnt (δ / 2) + HEnt δ)))) := by ring
          rw [hrew2]
          gcongr
      _ ≤ ((R.factorial : ℝ) ^ 4) *
            (Real.exp ((R : ℝ) / 200) * Real.exp ((R : ℝ) * (-(1 / 200 : ℝ)))) := by
          gcongr
      _ = (R.factorial : ℝ) ^ 4 := by
          rw [← Real.exp_add, show (R : ℝ) / 200 + (R : ℝ) * (-(1 / 200 : ℝ)) = 0 by ring,
            Real.exp_zero, mul_one]
  exact_mod_cast hfinal_real

/-- Multiplicity bound: for any matching `M : Fin (4 * R) → Fin (4 * R)` and any `j : Fin (R + 1)`,
at most `(R!)^2` switching histories satisfy `switchMatch h j = M`. -/
theorem switchMatch_mult_le {R : ℕ} (M : Fin (4 * R) → Fin (4 * R)) (j : Fin (R + 1)) :
    #{h : SwitchHist R | switchMatch h j = M} ≤ (R.factorial) ^ 2 := by
  let F := univ.filter fun h : SwitchHist R => switchMatch h j = M
  -- Every `h = (πA, πB, πC, πD) ∈ F` is uniquely determined by `(πA, πB)`? Wait:
  -- For `k < j`, `πC k` is determined by `M` and `πA k`, and `πD k` is determined by `M` and `πB k`.
  -- For `k ≥ j`, `πB k` is determined by `M` and `πA k`, and `πD k` is determined by `M` and `πC k`.
  -- Better: map `h ↦ (πA, σ)` where `σ : Equiv.Perm (Fin R)` is:
  -- `σ k = πB k` for `k < j` and `σ k = πC k` for `k ≥ j`? Wait: `πB` on `< j` and `πC` on `≥ j`
  -- might overlap in `Fin R`! Instead, map `h ↦ (πA, τ)` where `τ : Fin j → Fin R` is `πB` on `< j`
  -- and `υ : Fin (R - j) → Fin R` is `πC` on `≥ j` — no, even simpler!
  -- Define `σ_A : Equiv.Perm (Fin R) := πA`, and define `σ_2 : Fin R → Fin R` by:
  -- on `k < j`: `σ_2 k = πB k` (lands in `S_BD`, which has size `j`!),
  -- on `k ≥ j`: `σ_2 k = πC k` (Wait: `S_BD` and `S_CD` might not be disjoint in `Fin R`,
  -- they are subsets of different colour copies!).
  -- So fix ANY bijection `e : ↥S_CD ≃ ↥(univ \ S_BD)` (since both have card `R - j` if `F` is nonempty!),
  -- and set `σ_2 k = if k < j then πB k else e (πC k)`! Then `σ_2` IS a permutation of `Fin R`,
  -- and `(πA, σ_2)` uniquely determines `(πA, πB, πC, πD)`!
  rcases F.eq_empty_or_nonempty with hempty | ⟨h0, hh0⟩
  · simp [F, hempty]
  have hM0 : switchMatch h0 j = M := (mem_filter.mp hh0).2
  -- Define `S_BD` (B-indices matched to D by M) and `S_CD` (C-indices matched to D by M).
  let S_BD : Finset (Fin R) :=
    univ.filter fun i => (M ⟨4 * i.val + 1, by omega⟩).val % 4 = 3
  let S_CD : Finset (Fin R) :=
    univ.filter fun i => (M ⟨4 * i.val + 2, by omega⟩).val % 4 = 3
  have hS_BD : ∀ h ∈ F, ∀ k : Fin R, (h.2.1 k ∈ S_BD ↔ k.val < j.val) := by
    intro h hh k
    have hM := (mem_filter.mp hh).2
    have hval := congrFun hM ⟨4 * (h.2.1 k).val + 1, by omega⟩
    simp only [switchMatch, show (4 * (h.2.1 k).val + 1) % 4 = 1 by omega,
      show (4 * (h.2.1 k).val + 1) / 4 = (h.2.1 k).val by omega, Fin.eta,
      Equiv.symm_apply_apply] at hval
    simp only [S_BD, mem_filter, mem_univ, true_and, ← hval]
    by_cases hk : k.val < j.val
    · rw [ite_eq_left hk]; exact iff_of_true (by dsimp only; omega) hk
    · rw [ite_eq_right hk]; exact iff_of_false (by dsimp only; omega) hk
  have hS_CD : ∀ h ∈ F, ∀ k : Fin R, (h.2.2.1 k ∈ S_CD ↔ ¬ k.val < j.val) := by
    intro h hh k
    have hM := (mem_filter.mp hh).2
    have hval := congrFun hM ⟨4 * (h.2.2.1 k).val + 2, by omega⟩
    simp only [switchMatch, show (4 * (h.2.2.1 k).val + 2) % 4 = 2 by omega,
      show (4 * (h.2.2.1 k).val + 2) / 4 = (h.2.2.1 k).val by omega, Fin.eta,
      Equiv.symm_apply_apply] at hval
    simp only [S_CD, mem_filter, mem_univ, true_and, ← hval]
    by_cases hk : k.val < j.val
    · rw [ite_eq_left hk]; simp only [hk, not_true_eq_false, iff_false]; omega
    · rw [ite_eq_right hk]; simp only [hk, not_false_eq_true, iff_true]; omega
  have hcard_BD : S_BD.card = #{k : Fin R | k.val < j.val} := by
    refine card_bij (fun i _ => h0.2.1.symm i) ?_ ?_ ?_
    · intro i hi
      refine mem_filter.mpr ⟨mem_univ _, (hS_BD h0 hh0 _).mp ?_⟩
      rwa [Equiv.apply_symm_apply]
    · intro _ _ _ _ h; exact h0.2.1.symm.injective h
    · intro k hk
      exact ⟨h0.2.1 k, (hS_BD h0 hh0 k).mpr (mem_filter.mp hk).2, Equiv.symm_apply_apply _ _⟩
  have hcard_CD : S_CD.card = #{k : Fin R | ¬ k.val < j.val} := by
    refine card_bij (fun i _ => h0.2.2.1.symm i) ?_ ?_ ?_
    · intro i hi
      refine mem_filter.mpr ⟨mem_univ _, (hS_CD h0 hh0 _).mp ?_⟩
      rwa [Equiv.apply_symm_apply]
    · intro _ _ _ _ h; exact h0.2.2.1.symm.injective h
    · intro k hk
      exact ⟨h0.2.2.1 k, (hS_CD h0 hh0 k).mpr (mem_filter.mp hk).2, Equiv.symm_apply_apply _ _⟩
  have hcard_compl : S_CD.card = (univ \ S_BD).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcard_BD, hcard_CD]
    have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin R)))
      (p := fun k : Fin R => k.val < j.val)
    rw [card_univ, Fintype.card_fin] at htot
    omega
  let e : ↥S_CD ≃ ↥(univ \ S_BD) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcard_compl)
  -- Map `h ∈ F` injectively into `Perm (Fin R) × Perm (Fin R)`.
  let toPair (h : ↥F) : Equiv.Perm (Fin R) × Equiv.Perm (Fin R) :=
    let fwd (k : Fin R) : Fin R :=
      if hk : k.val < j.val then h.val.2.1 k
      else (e ⟨h.val.2.2.1 k, (hS_CD h.val h.property k).mpr hk⟩).val
    have hinj : Function.Injective fwd := by
      intro k₁ k₂ heq
      by_cases h1 : k₁.val < j.val <;> by_cases h2 : k₂.val < j.val
      · simp only [fwd, dite_eq_left h1, dite_eq_left h2] at heq
        exact h.val.2.1.injective heq
      · simp only [fwd, dite_eq_left h1, dite_eq_right h2] at heq
        have hmem1 : h.val.2.1 k₁ ∈ S_BD := (hS_BD h.val h.property k₁).mpr h1
        have hmem2 := (mem_sdiff.mp (e ⟨h.val.2.2.1 k₂, (hS_CD h.val h.property k₂).mpr h2⟩).property).2
        exact (hmem2 (heq ▸ hmem1)).elim
      · simp only [fwd, dite_eq_right h1, dite_eq_left h2] at heq
        have hmem2 : h.val.2.1 k₂ ∈ S_BD := (hS_BD h.val h.property k₂).mpr h2
        have hmem1 := (mem_sdiff.mp (e ⟨h.val.2.2.1 k₁, (hS_CD h.val h.property k₁).mpr h1⟩).property).2
        exact (hmem1 (heq.symm ▸ hmem2)).elim
      · simp only [fwd, dite_eq_right h1, dite_eq_right h2] at heq
        have he := e.injective (Subtype.ext heq)
        exact h.val.2.2.1.injective (congrArg Subtype.val he)
    (h.val.1, Equiv.ofBijective fwd (Finite.injective_iff_bijective.mp hinj))
  have htoPair_inj : Function.Injective toPair := by
    rintro ⟨⟨πA₁, πB₁, πC₁, πD₁⟩, h₁⟩ ⟨⟨πA₂, πB₂, πC₂, πD₂⟩, h₂⟩ heq
    have hM₁ : switchMatch (πA₁, πB₁, πC₁, πD₁) j = M := (mem_filter.mp h₁).2
    have hM₂ : switchMatch (πA₂, πB₂, πC₂, πD₂) j = M := (mem_filter.mp h₂).2
    have hA : πA₁ = πA₂ := congrArg Prod.fst heq
    have h2eq : (toPair ⟨(πA₁, πB₁, πC₁, πD₁), h₁⟩).2 = (toPair ⟨(πA₂, πB₂, πC₂, πD₂), h₂⟩).2 :=
      congrArg Prod.snd heq
    have hB : πB₁ = πB₂ := by
      ext k
      by_cases hk : k.val < j.val
      · have := congrFun (congrArg DFunLike.coe h2eq) k
        simp only [toPair, Equiv.ofBijective_apply, dite_eq_left hk] at this
        exact congrArg Fin.val this
      · have e1 := congrFun hM₁ ⟨4 * (πA₁ k).val, by omega⟩
        have e2 := congrFun hM₂ ⟨4 * (πA₂ k).val, by omega⟩
        simp only [switchMatch_0, Equiv.symm_apply_apply, ite_eq_right hk] at e1 e2
        rw [hA] at e1
        have hv := congrArg Fin.val (e1.trans e2.symm)
        dsimp only at hv; omega
    have hC : πC₁ = πC₂ := by
      ext k
      by_cases hk : k.val < j.val
      · have e1 := congrFun hM₁ ⟨4 * (πA₁ k).val, by omega⟩
        have e2 := congrFun hM₂ ⟨4 * (πA₂ k).val, by omega⟩
        simp only [switchMatch_0, Equiv.symm_apply_apply, ite_eq_left hk] at e1 e2
        rw [hA] at e1
        have hv := congrArg Fin.val (e1.trans e2.symm)
        dsimp only at hv; omega
      · have := congrFun (congrArg DFunLike.coe h2eq) k
        simp only [toPair, Equiv.ofBijective_apply, dite_eq_right hk] at this
        exact congrArg Fin.val (congrArg Subtype.val (e.injective (Subtype.ext this)))
    have hD : πD₁ = πD₂ := by
      ext k
      by_cases hk : k.val < j.val
      · have e1 := congrFun hM₁ ⟨4 * (πB₁ k).val + 1, by omega⟩
        have e2 := congrFun hM₂ ⟨4 * (πB₂ k).val + 1, by omega⟩
        simp only [switchMatch_1, Equiv.symm_apply_apply, ite_eq_left hk] at e1 e2
        rw [hB] at e1
        have hv := congrArg Fin.val (e1.trans e2.symm)
        dsimp only at hv; omega
      · have e1 := congrFun hM₁ ⟨4 * (πC₁ k).val + 2, by omega⟩
        have e2 := congrFun hM₂ ⟨4 * (πC₂ k).val + 2, by omega⟩
        simp only [switchMatch_2, Equiv.symm_apply_apply, ite_eq_right hk] at e1 e2
        rw [hC] at e1
        have hv := congrArg Fin.val (e1.trans e2.symm)
        dsimp only at hv; omega
    apply Subtype.ext; dsimp only; rw [hA, hB, hC, hD]
  calc F.card = Fintype.card ↥F := (Fintype.card_coe F).symm
    _ ≤ Fintype.card (Equiv.Perm (Fin R) × Equiv.Perm (Fin R)) :=
        Fintype.card_le_of_injective toPair htoPair_inj
    _ = (R.factorial) ^ 2 := by simp [Fintype.card_perm, Fintype.card_fin, sq]

/-- Single-step independence change: replacing `switchMatch h j` by `switchMatch h (j + 1)`
on a `4R`-vertex subset of any ambient graph changes any independent set's size by at most `1`. -/
theorem switchMatch_step_indep {V : Type} [DecidableEq V] {R : ℕ}
    (E0 : V → V → Prop) (emb : Fin (4 * R) ↪ V)
    (h : SwitchHist R) (j : Fin R) (I : Finset V)
    (hI0 : ∀ u ∈ I, ∀ v ∈ I, ¬ E0 u v)
    (hIm : ∀ x : Fin (4 * R), emb x ∈ I → emb (switchMatch h ⟨j.val, by omega⟩ x) ∉ I) :
    ∃ I' : Finset V, I' ⊆ I ∧ I.card ≤ I'.card + 1 ∧
      (∀ u ∈ I', ∀ v ∈ I', ¬ E0 u v) ∧
      (∀ x : Fin (4 * R), emb x ∈ I' → emb (switchMatch h ⟨j.val + 1, by omega⟩ x) ∉ I') := by
  let a : Fin (4 * R) := ⟨4 * (h.1 j).val, by omega⟩
  let b : Fin (4 * R) := ⟨4 * (h.2.1 j).val + 1, by omega⟩
  let c : Fin (4 * R) := ⟨4 * (h.2.2.1 j).val + 2, by omega⟩
  let d : Fin (4 * R) := ⟨4 * (h.2.2.2 j).val + 3, by omega⟩
  have hab_old : switchMatch h ⟨j.val, by omega⟩ a = b := by
    simp only [switchMatch, a, b, show (4 * (h.1 j).val) % 4 = 0 by omega,
      show (4 * (h.1 j).val) / 4 = (h.1 j).val by omega, Fin.eta, Equiv.symm_apply_apply,
      ite_eq_right (lt_irrefl j.val)]
  have hcd_old : switchMatch h ⟨j.val, by omega⟩ c = d := by
    simp only [switchMatch, c, d, show (4 * (h.2.2.1 j).val + 2) % 4 = 2 by omega,
      show (4 * (h.2.2.1 j).val + 2) / 4 = (h.2.2.1 j).val by omega, Fin.eta,
      Equiv.symm_apply_apply, ite_eq_right (lt_irrefl j.val)]
  have hnot_ab : ¬ (emb a ∈ I ∧ emb b ∈ I) := fun ⟨ha, hb⟩ => hIm a ha (hab_old ▸ hb)
  have hnot_cd : ¬ (emb c ∈ I ∧ emb d ∈ I) := fun ⟨hc, hd⟩ => hIm c hc (hcd_old ▸ hd)
  -- Outside `{a, b, c, d}`, `switchMatch h j` and `switchMatch h (j + 1)` agree!
  have hagree : ∀ x : Fin (4 * R), x ≠ a → x ≠ b → x ≠ c → x ≠ d →
      switchMatch h ⟨j.val + 1, by omega⟩ x = switchMatch h ⟨j.val, by omega⟩ x := by
    intro x hxa hxb hxc hxd
    dsimp only [switchMatch]
    have hm : x.val % 4 = 0 ∨ x.val % 4 = 1 ∨ x.val % 4 = 2 ∨ x.val % 4 = 3 := by omega
    rcases hm with hm | hm | hm | hm <;> rw [hm]
    · have hne : h.1.symm ⟨x.val / 4, by omega⟩ ≠ j := fun heq => hxa (Fin.ext (by
        have := congrArg h.1 heq; rw [Equiv.apply_symm_apply] at this
        have := congrArg Fin.val this; dsimp [a] at *; omega))
      have hiff : (h.1.symm ⟨x.val / 4, by omega⟩).val < j.val + 1 ↔
          (h.1.symm ⟨x.val / 4, by omega⟩).val < j.val := by
        have : (h.1.symm ⟨x.val / 4, by omega⟩).val ≠ j.val := fun hv => hne (Fin.ext hv)
        omega
      simp only [hiff]
    · have hne : h.2.1.symm ⟨x.val / 4, by omega⟩ ≠ j := fun heq => hxb (Fin.ext (by
        have := congrArg h.2.1 heq; rw [Equiv.apply_symm_apply] at this
        have := congrArg Fin.val this; dsimp [b] at *; omega))
      have hiff : (h.2.1.symm ⟨x.val / 4, by omega⟩).val < j.val + 1 ↔
          (h.2.1.symm ⟨x.val / 4, by omega⟩).val < j.val := by
        have : (h.2.1.symm ⟨x.val / 4, by omega⟩).val ≠ j.val := fun hv => hne (Fin.ext hv)
        omega
      simp only [hiff]
    · have hne : h.2.2.1.symm ⟨x.val / 4, by omega⟩ ≠ j := fun heq => hxc (Fin.ext (by
        have := congrArg h.2.2.1 heq; rw [Equiv.apply_symm_apply] at this
        have := congrArg Fin.val this; dsimp [c] at *; omega))
      have hiff : (h.2.2.1.symm ⟨x.val / 4, by omega⟩).val < j.val + 1 ↔
          (h.2.2.1.symm ⟨x.val / 4, by omega⟩).val < j.val := by
        have : (h.2.2.1.symm ⟨x.val / 4, by omega⟩).val ≠ j.val := fun hv => hne (Fin.ext hv)
        omega
      simp only [hiff]
    · have hne : h.2.2.2.symm ⟨x.val / 4, by omega⟩ ≠ j := fun heq => hxd (Fin.ext (by
        have := congrArg h.2.2.2 heq; rw [Equiv.apply_symm_apply] at this
        have := congrArg Fin.val this; dsimp [d] at *; omega))
      have hiff : (h.2.2.2.symm ⟨x.val / 4, by omega⟩).val < j.val + 1 ↔
          (h.2.2.2.symm ⟨x.val / 4, by omega⟩).val < j.val := by
        have : (h.2.2.2.symm ⟨x.val / 4, by omega⟩).val ≠ j.val := fun hv => hne (Fin.ext hv)
        omega
      simp only [hiff]
  have hac_new : switchMatch h ⟨j.val + 1, by omega⟩ a = c := by
    simp only [switchMatch, a, c, show (4 * (h.1 j).val) % 4 = 0 by omega,
      show (4 * (h.1 j).val) / 4 = (h.1 j).val by omega, Fin.eta, Equiv.symm_apply_apply,
      ite_eq_left (Nat.lt_succ_self j.val)]
  have hca_new : switchMatch h ⟨j.val + 1, by omega⟩ c = a := by
    rw [← hac_new, switchMatch_inv]
  have hbd_new : switchMatch h ⟨j.val + 1, by omega⟩ b = d := by
    simp only [switchMatch, b, d, show (4 * (h.2.1 j).val + 1) % 4 = 1 by omega,
      show (4 * (h.2.1 j).val + 1) / 4 = (h.2.1 j).val by omega, Fin.eta, Equiv.symm_apply_apply,
      ite_eq_left (Nat.lt_succ_self j.val)]
  have hdb_new : switchMatch h ⟨j.val + 1, by omega⟩ d = b := by
    rw [← hbd_new, switchMatch_inv]
  by_cases hac : emb a ∈ I ∧ emb c ∈ I
  · refine ⟨I.erase (emb a), erase_subset _ _, by
        have := card_erase_add_one hac.1; omega,
      fun u hu v hv => hI0 u (mem_of_mem_erase hu) v (mem_of_mem_erase hv), fun x hx => ?_⟩
    have hxI := mem_of_mem_erase hx
    have hxna : x ≠ a := fun h' => (mem_erase.mp hx).1 (congrArg emb h')
    by_cases hxb : x = b
    · exact absurd ⟨hac.1, hxb ▸ hxI⟩ hnot_ab
    · by_cases hxc : x = c
      · rw [hxc, hca_new]; exact notMem_erase _ _
      · by_cases hxd : x = d
        · exact absurd ⟨hac.2, hxd ▸ hxI⟩ hnot_cd
        · rw [hagree x hxna hxb hxc hxd]
          exact fun hmem => hIm x hxI (mem_of_mem_erase hmem)
  · by_cases hbd : emb b ∈ I ∧ emb d ∈ I
    · refine ⟨I.erase (emb b), erase_subset _ _, by
          have := card_erase_add_one hbd.1; omega,
        fun u hu v hv => hI0 u (mem_of_mem_erase hu) v (mem_of_mem_erase hv), fun x hx => ?_⟩
      have hxI := mem_of_mem_erase hx
      have hxnb : x ≠ b := fun h' => (mem_erase.mp hx).1 (congrArg emb h')
      by_cases hxa : x = a
      · exact absurd ⟨hxa ▸ hxI, hbd.1⟩ hnot_ab
      · by_cases hxc : x = c
        · exact absurd ⟨hxc ▸ hxI, hbd.2⟩ hnot_cd
        · by_cases hxd : x = d
          · rw [hxd, hdb_new]; exact notMem_erase _ _
          · rw [hagree x hxa hxnb hxc hxd]
            exact fun hmem => hIm x hxI (mem_of_mem_erase hmem)
    · refine ⟨I, Subset.rfl, by omega, hI0, fun x hx => ?_⟩
      by_cases hxa : x = a
      · rw [hxa, hac_new]; exact fun hc => hac ⟨hxa ▸ hx, hc⟩
      · by_cases hxb : x = b
        · rw [hxb, hbd_new]; exact fun hd => hbd ⟨hxb ▸ hx, hd⟩
        · by_cases hxc : x = c
          · rw [hxc, hca_new]; exact fun ha => hac ⟨ha, hxc ▸ hx⟩
          · by_cases hxd : x = d
            · rw [hxd, hdb_new]; exact fun hb => hbd ⟨hb, hxd ▸ hx⟩
            · rw [hagree x hxa hxb hxc hxd]; exact hIm x hx

/-- Reverse step independence change (`j + 1` to `j`), by identical 4-vertex argument. -/
theorem switchMatch_step_indep_rev {V : Type} [DecidableEq V] {R : ℕ}
    (E0 : V → V → Prop) (emb : Fin (4 * R) ↪ V)
    (h : SwitchHist R) (j : Fin R) (I : Finset V)
    (hI0 : ∀ u ∈ I, ∀ v ∈ I, ¬ E0 u v)
    (hIm : ∀ x : Fin (4 * R), emb x ∈ I → emb (switchMatch h ⟨j.val + 1, by omega⟩ x) ∉ I) :
    ∃ I' : Finset V, I' ⊆ I ∧ I.card ≤ I'.card + 1 ∧
      (∀ u ∈ I', ∀ v ∈ I', ¬ E0 u v) ∧
      (∀ x : Fin (4 * R), emb x ∈ I' → emb (switchMatch h ⟨j.val, by omega⟩ x) ∉ I') := by
  let a : Fin (4 * R) := ⟨4 * (h.1 j).val, by omega⟩
  let b : Fin (4 * R) := ⟨4 * (h.2.1 j).val + 1, by omega⟩
  let c : Fin (4 * R) := ⟨4 * (h.2.2.1 j).val + 2, by omega⟩
  let d : Fin (4 * R) := ⟨4 * (h.2.2.2 j).val + 3, by omega⟩
  have hac_new : switchMatch h ⟨j.val + 1, by omega⟩ a = c := by
    simp only [switchMatch, a, c, show (4 * (h.1 j).val) % 4 = 0 by omega,
      show (4 * (h.1 j).val) / 4 = (h.1 j).val by omega, Fin.eta, Equiv.symm_apply_apply,
      ite_eq_left (Nat.lt_succ_self j.val)]
  have hbd_new : switchMatch h ⟨j.val + 1, by omega⟩ b = d := by
    simp only [switchMatch, b, d, show (4 * (h.2.1 j).val + 1) % 4 = 1 by omega,
      show (4 * (h.2.1 j).val + 1) / 4 = (h.2.1 j).val by omega, Fin.eta, Equiv.symm_apply_apply,
      ite_eq_left (Nat.lt_succ_self j.val)]
  have hnot_ac : ¬ (emb a ∈ I ∧ emb c ∈ I) := fun ⟨ha, hc⟩ => hIm a ha (hac_new ▸ hc)
  have hnot_bd : ¬ (emb b ∈ I ∧ emb d ∈ I) := fun ⟨hb, hd⟩ => hIm b hb (hbd_new ▸ hd)
  have hagree : ∀ x : Fin (4 * R), x ≠ a → x ≠ b → x ≠ c → x ≠ d →
      switchMatch h ⟨j.val, by omega⟩ x = switchMatch h ⟨j.val + 1, by omega⟩ x := by
    intro x hxa hxb hxc hxd
    dsimp only [switchMatch]
    have hm : x.val % 4 = 0 ∨ x.val % 4 = 1 ∨ x.val % 4 = 2 ∨ x.val % 4 = 3 := by omega
    rcases hm with hm | hm | hm | hm <;> rw [hm]
    · have hne : h.1.symm ⟨x.val / 4, by omega⟩ ≠ j := fun heq => hxa (Fin.ext (by
        have := congrArg h.1 heq; rw [Equiv.apply_symm_apply] at this
        have := congrArg Fin.val this; dsimp [a] at *; omega))
      have hiff : (h.1.symm ⟨x.val / 4, by omega⟩).val < j.val ↔
          (h.1.symm ⟨x.val / 4, by omega⟩).val < j.val + 1 := by
        have : (h.1.symm ⟨x.val / 4, by omega⟩).val ≠ j.val := fun hv => hne (Fin.ext hv)
        omega
      simp only [hiff]
    · have hne : h.2.1.symm ⟨x.val / 4, by omega⟩ ≠ j := fun heq => hxb (Fin.ext (by
        have := congrArg h.2.1 heq; rw [Equiv.apply_symm_apply] at this
        have := congrArg Fin.val this; dsimp [b] at *; omega))
      have hiff : (h.2.1.symm ⟨x.val / 4, by omega⟩).val < j.val ↔
          (h.2.1.symm ⟨x.val / 4, by omega⟩).val < j.val + 1 := by
        have : (h.2.1.symm ⟨x.val / 4, by omega⟩).val ≠ j.val := fun hv => hne (Fin.ext hv)
        omega
      simp only [hiff]
    · have hne : h.2.2.1.symm ⟨x.val / 4, by omega⟩ ≠ j := fun heq => hxc (Fin.ext (by
        have := congrArg h.2.2.1 heq; rw [Equiv.apply_symm_apply] at this
        have := congrArg Fin.val this; dsimp [c] at *; omega))
      have hiff : (h.2.2.1.symm ⟨x.val / 4, by omega⟩).val < j.val ↔
          (h.2.2.1.symm ⟨x.val / 4, by omega⟩).val < j.val + 1 := by
        have : (h.2.2.1.symm ⟨x.val / 4, by omega⟩).val ≠ j.val := fun hv => hne (Fin.ext hv)
        omega
      simp only [hiff]
    · have hne : h.2.2.2.symm ⟨x.val / 4, by omega⟩ ≠ j := fun heq => hxd (Fin.ext (by
        have := congrArg h.2.2.2 heq; rw [Equiv.apply_symm_apply] at this
        have := congrArg Fin.val this; dsimp [d] at *; omega))
      have hiff : (h.2.2.2.symm ⟨x.val / 4, by omega⟩).val < j.val ↔
          (h.2.2.2.symm ⟨x.val / 4, by omega⟩).val < j.val + 1 := by
        have : (h.2.2.2.symm ⟨x.val / 4, by omega⟩).val ≠ j.val := fun hv => hne (Fin.ext hv)
        omega
      simp only [hiff]
  have hab_old : switchMatch h ⟨j.val, by omega⟩ a = b := by
    simp only [switchMatch, a, b, show (4 * (h.1 j).val) % 4 = 0 by omega,
      show (4 * (h.1 j).val) / 4 = (h.1 j).val by omega, Fin.eta, Equiv.symm_apply_apply,
      ite_eq_right (lt_irrefl j.val)]
  have hba_old : switchMatch h ⟨j.val, by omega⟩ b = a := by rw [← hab_old, switchMatch_inv]
  have hcd_old : switchMatch h ⟨j.val, by omega⟩ c = d := by
    simp only [switchMatch, c, d, show (4 * (h.2.2.1 j).val + 2) % 4 = 2 by omega,
      show (4 * (h.2.2.1 j).val + 2) / 4 = (h.2.2.1 j).val by omega, Fin.eta,
      Equiv.symm_apply_apply, ite_eq_right (lt_irrefl j.val)]
  have hdc_old : switchMatch h ⟨j.val, by omega⟩ d = c := by rw [← hcd_old, switchMatch_inv]
  by_cases hab : emb a ∈ I ∧ emb b ∈ I
  · refine ⟨I.erase (emb a), erase_subset _ _, by
        have := card_erase_add_one hab.1; omega,
      fun u hu v hv => hI0 u (mem_of_mem_erase hu) v (mem_of_mem_erase hv), fun x hx => ?_⟩
    have hxI := mem_of_mem_erase hx
    have hxna : x ≠ a := fun h' => (mem_erase.mp hx).1 (congrArg emb h')
    by_cases hxb : x = b
    · rw [hxb, hba_old]; exact notMem_erase _ _
    · by_cases hxc : x = c
      · exact absurd ⟨hab.1, hxc ▸ hxI⟩ hnot_ac
      · by_cases hxd : x = d
        · exact absurd ⟨hab.2, hxd ▸ hxI⟩ hnot_bd
        · rw [hagree x hxna hxb hxc hxd]
          exact fun hmem => hIm x hxI (mem_of_mem_erase hmem)
  · by_cases hcd : emb c ∈ I ∧ emb d ∈ I
    · refine ⟨I.erase (emb c), erase_subset _ _, by
          have := card_erase_add_one hcd.1; omega,
        fun u hu v hv => hI0 u (mem_of_mem_erase hu) v (mem_of_mem_erase hv), fun x hx => ?_⟩
      have hxI := mem_of_mem_erase hx
      have hxnc : x ≠ c := fun h' => (mem_erase.mp hx).1 (congrArg emb h')
      by_cases hxa : x = a
      · exact absurd ⟨hxa ▸ hxI, hcd.1⟩ hnot_ac
      · by_cases hxb : x = b
        · exact absurd ⟨hxb ▸ hxI, hcd.2⟩ hnot_bd
        · by_cases hxd : x = d
          · rw [hxd, hdc_old]; exact notMem_erase _ _
          · rw [hagree x hxa hxb hxnc hxd]
            exact fun hmem => hIm x hxI (mem_of_mem_erase hmem)
    · refine ⟨I, Subset.rfl, by omega, hI0, fun x hx => ?_⟩
      by_cases hxa : x = a
      · rw [hxa, hab_old]; exact fun hb => hab ⟨hxa ▸ hx, hb⟩
      · by_cases hxb : x = b
        · rw [hxb, hba_old]; exact fun ha => hab ⟨ha, hxb ▸ hx⟩
        · by_cases hxc : x = c
          · rw [hxc, hcd_old]; exact fun hd => hcd ⟨hxc ▸ hx, hd⟩
          · by_cases hxd : x = d
            · rw [hxd, hdc_old]; exact fun hc => hcd ⟨hc, hxd ▸ hx⟩
            · rw [hagree x hxa hxb hxc hxd]; exact hIm x hx

/-! ### 3.6 Cubic Hamiltonian Cycle Bound and Combined Family `Y` at Cover Size `k = n/2 + d` -/

/-- A simple 3-regular graph on `n ≥ 3` vertices admits at most `3 * n * 2 ^ n`
rooted directed Hamiltonian cycles. -/
theorem cubic_hamCycle_le {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (hn_eq : Fintype.card V = n)
    (G : Finset (Finset V)) (hG : Graph G) (hcub : ∀ v : V, #{e ∈ G | v ∈ e} = 3)
    (hn : 3 ≤ n) :
    #{c : Fin n ≃ V |
      ∀ i : Fin n,
        ({c i, c ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩} : Finset V) ∈ G} ≤
      3 * n * 2 ^ n := by
  let nbr (v : V) : Finset V := univ.filter fun u => u ≠ v ∧ ({v, u} : Finset V) ∈ G
  have hnbr_card : ∀ v : V, (nbr v).card = 3 := by
    intro v
    rw [← hcub v]
    refine card_bij (fun u _ => ({v, u} : Finset V)) ?_ ?_ ?_
    · intro u hu
      exact mem_filter.mpr ⟨(mem_filter.mp hu).2.2, mem_insert_self v {u}⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have hne1 : u₁ ≠ v := (mem_filter.mp hu₁).2.1
      have hmem : u₁ ∈ ({v, u₂} : Finset V) := heq ▸ mem_insert_of_mem (mem_singleton_self u₁)
      simp only [mem_insert, mem_singleton] at hmem
      exact hmem.resolve_left hne1
    · intro e he
      obtain ⟨heG, hve⟩ := mem_filter.mp he
      have h2 : e.card = 2 := hG e heG
      have hcard_er : (e.erase v).card = 1 := by rw [card_erase_of_mem hve, h2]
      obtain ⟨u, hu⟩ := card_eq_one.mp hcard_er
      have hue : u ∈ e.erase v := by rw [hu]; exact mem_singleton_self u
      have huv : u ≠ v := (mem_erase.mp hue).1
      have he_eq : ({v, u} : Finset V) = e := by
        rw [← insert_erase hve, hu]
      exact ⟨u, mem_filter.mpr ⟨mem_univ _, huv, he_eq.symm ▸ heG⟩, he_eq⟩
  let Walks (v₀ v₁ : V) (k : ℕ) : Finset (Fin (k + 2) → V) :=
    univ.filter fun p =>
      p ⟨0, by omega⟩ = v₀ ∧ p ⟨1, by omega⟩ = v₁ ∧
      Function.Injective p ∧
      ∀ i : Fin (k + 1), ({p ⟨i.val, by omega⟩, p ⟨i.val + 1, by omega⟩} : Finset V) ∈ G
  have hwalks : ∀ (v₀ v₁ : V) (k : ℕ), (Walks v₀ v₁ k).card ≤ 2 ^ k := by
    intro v₀ v₁ k
    induction k with
    | zero =>
      calc (Walks v₀ v₁ 0).card ≤ 1 := card_le_one.mpr fun p hp q hq => by
            obtain ⟨hp0, hp1, _, _⟩ := (mem_filter.mp hp).2
            obtain ⟨hq0, hq1, _, _⟩ := (mem_filter.mp hq).2
            ext ⟨i, hi⟩
            interval_cases i
            · exact hp0.trans hq0.symm
            · exact hp1.trans hq1.symm
        _ = 2 ^ 0 := by simp
    | succ k ih =>
      let proj (p : Fin (k + 3) → V) : Fin (k + 2) → V := fun i => p ⟨i.val, by omega⟩
      have hproj_mem : ∀ p ∈ Walks v₀ v₁ (k + 1), proj p ∈ Walks v₀ v₁ k := by
        intro p hp
        obtain ⟨hp0, hp1, hpinj, hpedge⟩ := (mem_filter.mp hp).2
        refine mem_filter.mpr ⟨mem_univ _, hp0, hp1, fun i j hij => ?_, fun i => hpedge ⟨i.val, by omega⟩⟩
        have hv := congrArg Fin.val (hpinj hij)
        exact Fin.ext hv
      have hfibre : ∀ q ∈ Walks v₀ v₁ k,
          #{p ∈ Walks v₀ v₁ (k + 1) | proj p = q} ≤ 2 := by
        intro q hq
        obtain ⟨_, _, hqinj, hqedge⟩ := (mem_filter.mp hq).2
        let last := q ⟨k + 1, by omega⟩
        let prev := q ⟨k, by omega⟩
        have hprev_nbr : prev ∈ nbr last := by
          refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
          · intro heq
            have := congrArg Fin.val (hqinj heq)
            dsimp only at this; omega
          · rw [pair_comm]; exact hqedge ⟨k, by omega⟩
        let S : Finset V := (nbr last).erase prev
        have hS_card : S.card = 2 := by rw [card_erase_of_mem hprev_nbr, hnbr_card]
        calc #{p ∈ Walks v₀ v₁ (k + 1) | proj p = q}
            ≤ S.card := by
              refine card_le_card_of_injOn (fun p => p ⟨k + 2, by omega⟩) ?_ ?_
              · intro p hp
                obtain ⟨hpW, hpq⟩ := mem_filter.mp hp
                obtain ⟨_, _, hpinj, hpedge⟩ := (mem_filter.mp hpW).2
                have hpl : p ⟨k + 1, by omega⟩ = last := congrFun hpq ⟨k + 1, by omega⟩
                have hpp : p ⟨k, by omega⟩ = prev := congrFun hpq ⟨k, by omega⟩
                refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
                · intro heq
                  have := congrArg Fin.val (hpinj (heq.trans hpp.symm))
                  dsimp only at this; omega
                · intro heq
                  have := congrArg Fin.val (hpinj (heq.trans hpl.symm))
                  dsimp only at this; omega
                · rw [← hpl]; exact hpedge ⟨k + 1, by omega⟩
              · intro p₁ hp₁ p₂ hp₂ heq
                have hq1 := (mem_filter.mp hp₁).2
                have hq2 := (mem_filter.mp hp₂).2
                funext ⟨i, hi⟩
                by_cases hlt : i < k + 2
                · exact (congrFun hq1 ⟨i, hlt⟩).trans (congrFun hq2 ⟨i, hlt⟩).symm
                · have hi' : i = k + 2 := by omega
                  subst hi'; exact heq
          _ = 2 := hS_card
      calc (Walks v₀ v₁ (k + 1)).card
          = ∑ q ∈ Walks v₀ v₁ k, #{p ∈ Walks v₀ v₁ (k + 1) | proj p = q} :=
            card_eq_sum_card_fiberwise hproj_mem
        _ ≤ ∑ _q ∈ Walks v₀ v₁ k, 2 := sum_le_sum hfibre
        _ = (Walks v₀ v₁ k).card * 2 := by rw [sum_const, smul_eq_mul]
        _ ≤ 2 ^ k * 2 := Nat.mul_le_mul_right 2 ih
        _ = 2 ^ (k + 1) := (pow_succ 2 k).symm
  let Ham := univ.filter fun c : Fin n ≃ V =>
    ∀ i : Fin n, ({c i, c ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩} : Finset V) ∈ G
  let Pairs := (univ : Finset V).sigma fun v₀ => nbr v₀
  have hPairs_card : Pairs.card = 3 * n := by
    rw [card_sigma, sum_congr rfl fun v₀ _ => hnbr_card v₀, sum_const, card_univ, hn_eq, smul_eq_mul, mul_comm]
  let toPair (c : Fin n ≃ V) : Σ _ : V, V := ⟨c ⟨0, by omega⟩, c ⟨1, by omega⟩⟩
  have hmem_pair : ∀ c ∈ Ham, toPair c ∈ Pairs := by
    intro c hc
    have hce := (mem_filter.mp hc).2 ⟨0, by omega⟩
    refine mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
    · intro heq; have := congrArg Fin.val (c.injective heq); dsimp only at this; omega
    · have h1 : (⟨(0 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      simpa [h1] using hce
  have hfib_ham : ∀ p ∈ Pairs, #{c ∈ Ham | toPair c = p} ≤ 2 ^ (n - 2) := by
    rintro ⟨v₀, v₁⟩ _
    refine (card_le_card_of_injOn (fun (c : Fin n ≃ V) => fun i : Fin ((n - 2) + 2) => c ⟨i.val, by omega⟩)
      ?_ ?_).trans (hwalks v₀ v₁ (n - 2))
    · intro c hc
      obtain ⟨hcH, hcp⟩ := mem_filter.mp hc
      have h0 : c ⟨0, by omega⟩ = v₀ := congrArg Sigma.fst hcp
      have h1 : c ⟨1, by omega⟩ = v₁ := by
        have := congrArg Sigma.snd hcp; simpa [toPair] using this
      refine mem_filter.mpr ⟨mem_univ _, h0, h1,
        fun i j hij => by have hv := congrArg Fin.val (c.injective hij); exact Fin.ext hv, ?_⟩
      intro i
      have hce := (mem_filter.mp hcH).2 ⟨i.val, by omega⟩
      have hmod : (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      simpa [hmod] using hce
    · intro c₁ _ c₂ _ heq
      ext ⟨i, hi⟩
      exact congrFun heq ⟨i, by omega⟩
  calc Ham.card = ∑ p ∈ Pairs, #{c ∈ Ham | toPair c = p} := card_eq_sum_card_fiberwise hmem_pair
    _ ≤ ∑ _p ∈ Pairs, 2 ^ (n - 2) := sum_le_sum hfib_ham
    _ = Pairs.card * 2 ^ (n - 2) := by rw [sum_const, smul_eq_mul]
    _ = 3 * n * 2 ^ (n - 2) := by rw [hPairs_card]
    _ ≤ 3 * n * 2 ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

/-- Colour-preserving vertex permutation permuting ordinary vertices within each colour class
and fixing the extra vertices (if `η = true`). -/
def permVertex {r : ℕ} {η : Bool} (π : Fin 4 → Equiv.Perm (Fin r)) :
    Vertex r η ≃ Vertex r η :=
  Equiv.sumCongr
    { toFun := fun ⟨i, c⟩ => ⟨π c i, c⟩
      invFun := fun ⟨i, c⟩ => ⟨(π c).symm i, c⟩
      left_inv := fun ⟨i, c⟩ => by simp
      right_inv := fun ⟨i, c⟩ => by simp }
    (Equiv.refl _)

@[simp] theorem colour_permVertex {r : ℕ} {η : Bool}
    (π : Fin 4 → Equiv.Perm (Fin r)) (v : Vertex r η) :
    colour (permVertex π v) = colour v := by
  cases v with
  | inl p => rfl
  | inr j => rfl

/-- 6-vertex matching helper for the extra vertices (`e = 0` or `e ≥ 1`). -/
def sixMatch (e i : ℕ) : ℕ :=
  if e = 0 then (if i < 3 then i + 3 else i - 3)
  else match i with | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | _ => 3

private theorem sixMatch_lt {e i : ℕ} (hi : i < 6) : sixMatch e i < 6 := by
  unfold sixMatch; by_cases he : e = 0
  · rw [ite_eq_left he]; split_ifs <;> omega
  · rw [ite_eq_right he]; interval_cases i <;> decide

private theorem sixMatch_inv {e i : ℕ} (hi : i < 6) : sixMatch e (sixMatch e i) = i := by
  unfold sixMatch; by_cases he : e = 0
  · rw [ite_eq_left he, ite_eq_left he]; split_ifs <;> omega
  · rw [ite_eq_right he, ite_eq_right he]; interval_cases i <;> decide

private theorem sixMatch_no_next {e i : ℕ} (hi : i < 6) : sixMatch e i ≠ i + 1 := by
  unfold sixMatch; by_cases he : e = 0
  · rw [ite_eq_left he]; split_ifs <;> omega
  · rw [ite_eq_right he]; interval_cases i <;> decide

/-- Unified variable matching function on `Fin (4 * r + if η then 6 else 0)`:
- `if η then 6 else 0` extra vertices with parameter `e ≤ if η then 1 else 0`;
- `t` triangle groups of 12 vertices (`3 * t ≤ r`) with centre bijections `σ₁, σ₂ : Perm (Fin t)`;
- arbitrary matching `M_suf` on the remaining `R = r - 3 * t` blocks (`4 * R` vertices). -/
def varMatchFun (r : ℕ) (η : Bool) (e t : ℕ) (ht : 3 * t ≤ r)
    (σ₁ σ₂ : Equiv.Perm (Fin t))
    (M_suf : Fin (4 * (r - 3 * t)) → Fin (4 * (r - 3 * t)))
    (i : Fin (4 * r + if η then 6 else 0)) : Fin (4 * r + if η then 6 else 0) :=
  let b := if η then 6 else 0
  if h1 : i.val < b then
    ⟨sixMatch e i.val, by
      have hi6 : i.val < 6 := by cases η <;> simp_all [b]
      have := sixMatch_lt (e := e) hi6
      cases η <;> simp_all [b]; omega⟩
  else if h2 : i.val - b < 12 * t then
    let g : Fin t := ⟨(i.val - b) / 12, by omega⟩
    let k := (i.val - b) % 12
    match k with
    | 0 => ⟨b + 12 * g.val + 2, by omega⟩
    | 1 => ⟨b + 12 * (σ₁ g).val + 4, by omega⟩
    | 2 => ⟨b + 12 * g.val + 0, by omega⟩
    | 3 => ⟨b + 12 * g.val + 5, by omega⟩
    | 4 => ⟨b + 12 * (σ₁.symm g).val + 1, by omega⟩
    | 5 => ⟨b + 12 * g.val + 3, by omega⟩
    | 6 => ⟨b + 12 * g.val + 8, by omega⟩
    | 7 => ⟨b + 12 * (σ₂ g).val + 10, by omega⟩
    | 8 => ⟨b + 12 * g.val + 6, by omega⟩
    | 9 => ⟨b + 12 * g.val + 11, by omega⟩
    | 10 => ⟨b + 12 * (σ₂.symm g).val + 7, by omega⟩
    | _ => ⟨b + 12 * g.val + 9, by omega⟩
  else
    ⟨b + 12 * t + (M_suf ⟨i.val - b - 12 * t, by omega⟩).val, by omega⟩

private theorem varMatchFun_six {r : ℕ} {η : Bool} (e : ℕ) {t : ℕ} (ht : 3 * t ≤ r)
    (σ₁ σ₂ : Equiv.Perm (Fin t))
    (M_suf : Fin (4 * (r - 3 * t)) → Fin (4 * (r - 3 * t)))
    (i : Fin (4 * r + if η then 6 else 0)) (h1 : i.val < if η then 6 else 0) :
    (varMatchFun r η e t ht σ₁ σ₂ M_suf i).val = sixMatch e i.val := by
  unfold varMatchFun; simp only [dite_eq_left h1]

private theorem varMatchFun_tri {r : ℕ} {η : Bool} (e : ℕ) {t : ℕ} (ht : 3 * t ≤ r)
    (σ₁ σ₂ : Equiv.Perm (Fin t))
    (M_suf : Fin (4 * (r - 3 * t)) → Fin (4 * (r - 3 * t)))
    (i : Fin (4 * r + if η then 6 else 0))
    (h1 : ¬ i.val < if η then 6 else 0)
    (h2 : i.val - (if η then 6 else 0) < 12 * t) :
    let b := if η then 6 else 0
    let g : Fin t := ⟨(i.val - b) / 12, by omega⟩
    (varMatchFun r η e t ht σ₁ σ₂ M_suf i).val =
    match (i.val - b) % 12 with
    | 0 => b + 12 * g.val + 2
    | 1 => b + 12 * (σ₁ g).val + 4
    | 2 => b + 12 * g.val + 0
    | 3 => b + 12 * g.val + 5
    | 4 => b + 12 * (σ₁.symm g).val + 1
    | 5 => b + 12 * g.val + 3
    | 6 => b + 12 * g.val + 8
    | 7 => b + 12 * (σ₂ g).val + 10
    | 8 => b + 12 * g.val + 6
    | 9 => b + 12 * g.val + 11
    | 10 => b + 12 * (σ₂.symm g).val + 7
    | _ => b + 12 * g.val + 9 := by
  unfold varMatchFun
  simp only [dite_eq_right h1, dite_eq_left h2]
  set k := (i.val - if η then 6 else 0) % 12
  have hk : k < 12 := Nat.mod_lt _ (by omega)
  interval_cases k <;> rfl

private theorem varMatchFun_suf {r : ℕ} {η : Bool} (e : ℕ) {t : ℕ} (ht : 3 * t ≤ r)
    (σ₁ σ₂ : Equiv.Perm (Fin t))
    (M_suf : Fin (4 * (r - 3 * t)) → Fin (4 * (r - 3 * t)))
    (i : Fin (4 * r + if η then 6 else 0))
    (h1 : ¬ i.val < if η then 6 else 0)
    (h2 : ¬ i.val - (if η then 6 else 0) < 12 * t) :
    let b := if η then 6 else 0
    (varMatchFun r η e t ht σ₁ σ₂ M_suf i).val =
      b + 12 * t + (M_suf ⟨i.val - b - 12 * t, by omega⟩).val := by
  unfold varMatchFun; simp only [dite_eq_right h1, dite_eq_right h2]

theorem varMatchFun_inv {r : ℕ} {η : Bool} {e t : ℕ} (ht : 3 * t ≤ r)
    (σ₁ σ₂ : Equiv.Perm (Fin t))
    (M_suf : Fin (4 * (r - 3 * t)) → Fin (4 * (r - 3 * t)))
    (hMinv : ∀ x, M_suf (M_suf x) = x)
    (i : Fin (4 * r + if η then 6 else 0)) :
    varMatchFun r η e t ht σ₁ σ₂ M_suf (varMatchFun r η e t ht σ₁ σ₂ M_suf i) = i := by
  revert i
  set b := if η then 6 else 0
  have hb_eq : (if η then 6 else 0) = b := rfl
  intro i
  apply Fin.ext
  have hb6 : b = 0 ∨ b = 6 := by cases η <;> simp [b]
  by_cases h1 : i.val < b
  · have hv1 := varMatchFun_six (η := η) e ht σ₁ σ₂ M_suf i h1
    have hi6 : i.val < 6 := by omega
    have h1' : (varMatchFun r η e t ht σ₁ σ₂ M_suf i).val < b := by
      have := sixMatch_lt (e := e) hi6; omega
    have hv2 := varMatchFun_six (η := η) e ht σ₁ σ₂ M_suf (varMatchFun r η e t ht σ₁ σ₂ M_suf i) h1'
    rw [hv2, hv1, sixMatch_inv hi6]
  · by_cases h2 : i.val - b < 12 * t
    · have hv1 := varMatchFun_tri (η := η) e ht σ₁ σ₂ M_suf i h1 h2
      dsimp only at hv1
      simp only [hb_eq] at hv1
      set g : Fin t := ⟨(i.val - b) / 12, by omega⟩
      set k := (i.val - b) % 12
      have hgk : 12 * g.val + k = i.val - b := Nat.div_add_mod _ 12
      have hk12 : k < 12 := Nat.mod_lt _ (by omega)
      have hstep : ∀ (g' : Fin t) (c : ℕ), c < 12 →
          (varMatchFun r η e t ht σ₁ σ₂ M_suf i).val = b + 12 * g'.val + c →
          (varMatchFun r η e t ht σ₁ σ₂ M_suf (varMatchFun r η e t ht σ₁ σ₂ M_suf i)).val =
          match c with
          | 0 => b + 12 * g'.val + 2
          | 1 => b + 12 * (σ₁ g').val + 4
          | 2 => b + 12 * g'.val + 0
          | 3 => b + 12 * g'.val + 5
          | 4 => b + 12 * (σ₁.symm g').val + 1
          | 5 => b + 12 * g'.val + 3
          | 6 => b + 12 * g'.val + 8
          | 7 => b + 12 * (σ₂ g').val + 10
          | 8 => b + 12 * g'.val + 6
          | 9 => b + 12 * g'.val + 11
          | 10 => b + 12 * (σ₂.symm g').val + 7
          | _ => b + 12 * g'.val + 9 := by
        intro g' c hc heq
        have hv2 := varMatchFun_tri (η := η) e ht σ₁ σ₂ M_suf (varMatchFun r η e t ht σ₁ σ₂ M_suf i)
          (by omega) (by omega)
        dsimp only at hv2
        simp only [hb_eq] at hv2
        rw [hv2]
        have hd : ((varMatchFun r η e t ht σ₁ σ₂ M_suf i).val - b) / 12 = g'.val := by omega
        have hm : ((varMatchFun r η e t ht σ₁ σ₂ M_suf i).val - b) % 12 = c := by omega
        have hgeq : (⟨((varMatchFun r η e t ht σ₁ σ₂ M_suf i).val - b) / 12, by omega⟩ : Fin t) = g' :=
          Fin.ext hd
        rw [hm]
        interval_cases c <;> simp only [hd]
      interval_cases hkv : k <;>
        · simp only at hv1
          try rw [show (i.val - b) / 12 = g.val from rfl] at hv1
          rw [hstep _ _ (by omega) hv1]
          simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
          omega
    · have hv1 := varMatchFun_suf (η := η) e ht σ₁ σ₂ M_suf i h1 h2
      dsimp only at hv1; simp only [hb_eq] at hv1
      have hv2 := varMatchFun_suf (η := η) e ht σ₁ σ₂ M_suf (varMatchFun r η e t ht σ₁ σ₂ M_suf i)
        (by omega) (by omega)
      dsimp only at hv2; simp only [hb_eq] at hv2
      have hsub : (⟨(varMatchFun r η e t ht σ₁ σ₂ M_suf i).val - b - 12 * t, by omega⟩ :
          Fin (4 * (r - 3 * t))) = M_suf ⟨i.val - b - 12 * t, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hv2, hsub, hMinv]
      dsimp only; omega

/-- `varMatch` packaged as an `Equiv.Perm`. -/
def varMatchPerm {r : ℕ} {η : Bool} (e : ℕ) {t : ℕ} (ht : 3 * t ≤ r)
    (σ₁ σ₂ : Equiv.Perm (Fin t))
    (M_suf : Fin (4 * (r - 3 * t)) → Fin (4 * (r - 3 * t)))
    (hMinv : ∀ x, M_suf (M_suf x) = x) :
    Equiv.Perm (Fin (4 * r + if η then 6 else 0)) where
  toFun := varMatchFun r η e t ht σ₁ σ₂ M_suf
  invFun := varMatchFun r η e t ht σ₁ σ₂ M_suf
  left_inv := varMatchFun_inv ht σ₁ σ₂ M_suf hMinv
  right_inv := varMatchFun_inv ht σ₁ σ₂ M_suf hMinv

theorem varMatchPerm_valid {r : ℕ} {η : Bool} {e t : ℕ} (hr : 1 ≤ r) (ht : 3 * t ≤ r)
    (σ₁ σ₂ : Equiv.Perm (Fin t))
    (M_suf : Fin (4 * (r - 3 * t)) → Fin (4 * (r - 3 * t)))
    (hMinv : ∀ x, M_suf (M_suf x) = x)
    (hMprop : ∀ x, (M_suf x).val % 4 ≠ x.val % 4)
    (hMcyc : ∀ x, (M_suf x).val ≠ (x.val + 1) % (4 * (r - 3 * t)) ∧
                  x.val ≠ ((M_suf x).val + 1) % (4 * (r - 3 * t)))
    (hR_ne1 : r - 3 * t = 0 ∨ 2 ≤ r - 3 * t) :
    ValidMatching (canonPos r η) (varMatchPerm (η := η) e ht σ₁ σ₂ M_suf hMinv) := by
  set b := if η then 6 else 0
  set n := 4 * r + b
  have hb6 : b = 0 ∨ b = 6 := by cases η <;> simp [b]
  have hinv : ∀ i : Fin n, varMatchPerm (η := η) e ht σ₁ σ₂ M_suf hMinv
      (varMatchPerm (η := η) e ht σ₁ σ₂ M_suf hMinv i) = i :=
    varMatchFun_inv ht σ₁ σ₂ M_suf hMinv
  have hprop : ∀ i : Fin n,
      colour (canonPos r η i) ≠ colour (canonPos r η (varMatchPerm (η := η) e ht σ₁ σ₂ M_suf hMinv i)) := by
    intro i
    change colour (canonPos r η i) ≠ colour (canonPos r η (varMatchFun r η e t ht σ₁ σ₂ M_suf i))
    by_cases h1 : i.val < b
    · have hv := varMatchFun_six (η := η) e ht σ₁ σ₂ M_suf i h1
      cases η
      · simp [b] at h1
      · simp only [b, ite_true] at h1
        have hlt : (varMatchFun r true e t ht σ₁ σ₂ M_suf i).val < 6 := hv ▸ sixMatch_lt h1
        intro hcol
        have hfv := congrArg Fin.val hcol
        rw [canonPos_colour, canonPos_colour] at hfv
        simp only [ite_true] at hfv
        rw [ite_eq_left h1, ite_eq_left hlt, hv] at hfv
        have hi6 : i.val < 6 := h1
        by_cases he0 : e = 0
        · interval_cases i.val <;> simp [sixMatch, he0] at hfv
        · interval_cases i.val <;> simp [sixMatch, he0] at hfv
    · by_cases h2 : i.val - b < 12 * t
      · have hv := varMatchFun_tri (η := η) e ht σ₁ σ₂ M_suf i h1 h2
        dsimp only at hv
        have hb_eq : (if η then 6 else 0) = b := rfl
        simp only [hb_eq] at hv
        have hdm := Nat.div_add_mod (i.val - b) 12
        have hy1 : ¬ (varMatchFun r η e t ht σ₁ σ₂ M_suf i).val < b := by
          set k := (i.val - b) % 12
          have hk : k < 12 := Nat.mod_lt _ (by omega)
          interval_cases k <;> (simp only at hv; rw [hv]; exact Nat.not_lt.mpr (by exact Nat.le_trans (Nat.le_add_right b _) (Nat.le_add_right _ _)))
        intro hcol
        have hfv := congrArg Fin.val hcol
        rw [canonPos_colour, canonPos_colour] at hfv
        simp only [hb_eq, ite_eq_right h1, ite_eq_right hy1] at hfv
        have h12 : ∀ a x c, (a + 12 * x + c) % 4 = (a + c) % 4 := fun a x c => by omega
        have hmod : (varMatchFun r η e t ht σ₁ σ₂ M_suf i).val % 4 ≠ i.val % 4 := by
          have hi_eq : i.val = b + 12 * ((i.val - b) / 12) + (i.val - b) % 12 := by omega
          have hi_mod : i.val % 4 = (b + (i.val - b) % 12) % 4 := by
            conv_lhs => rw [hi_eq]; exact h12 b _ _
          set k := (i.val - b) % 12
          have hk : k < 12 := Nat.mod_lt _ (by omega)
          rw [hi_mod]
          interval_cases k <;> (simp only at hv; rw [hv, h12]; omega)
        rcases hb6 with hb0 | hb0 <;> (simp only [hb0] at h1 hy1 hfv hmod ⊢; omega)
      · have hv := varMatchFun_suf (η := η) e ht σ₁ σ₂ M_suf i h1 h2
        dsimp only at hv
        have hb_eq : (if η then 6 else 0) = b := rfl
        simp only [hb_eq] at hv
        have hy1 : ¬ (varMatchFun r η e t ht σ₁ σ₂ M_suf i).val < b := by
          rw [hv]; exact Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right b _) (Nat.le_add_right _ _))
        intro hcol
        have hfv := congrArg Fin.val hcol
        rw [canonPos_colour, canonPos_colour] at hfv
        simp only [hb_eq, ite_eq_right h1, ite_eq_right hy1] at hfv
        have hp := hMprop ⟨i.val - b - 12 * t, by omega⟩
        dsimp only at hp; rw [hv] at hfv
        rcases hb6 with hb0 | hb0 <;> (simp only [hb0] at h1 hy1 hfv hp ⊢; omega)
  have hno_fix : ∀ i : Fin n, varMatchPerm (η := η) e ht σ₁ σ₂ M_suf hMinv i ≠ i :=
    fun i heq => hprop i (congrArg (fun x => colour (canonPos r η x)) heq.symm)
  have hno_next : ∀ i : Fin n, (varMatchPerm (η := η) e ht σ₁ σ₂ M_suf hMinv i).val ≠ (i.val + 1) % n := by
    intro i
    change (varMatchFun r η e t ht σ₁ σ₂ M_suf i).val ≠ (i.val + 1) % n
    have hsucc : (i.val + 1) % n = if i.val + 1 < n then i.val + 1 else 0 := by
      by_cases hlt : i.val + 1 < n
      · rw [ite_eq_left hlt, Nat.mod_eq_of_lt hlt]
      · rw [ite_eq_right hlt, show i.val + 1 = n by omega, Nat.mod_self]
    rw [hsucc]
    have hb_eq : (if η then 6 else 0) = b := rfl
    by_cases h1 : i.val < b
    · rw [varMatchFun_six (η := η) e ht σ₁ σ₂ M_suf i h1, ite_eq_left (by omega : i.val + 1 < n)]
      exact sixMatch_no_next (by omega)
    · by_cases h2 : i.val - b < 12 * t
      · have hv := varMatchFun_tri (η := η) e ht σ₁ σ₂ M_suf i h1 h2
        dsimp only at hv; simp only [hb_eq] at hv; rw [hv]
        have hi_eq : i.val = b + 12 * ((i.val - b) / 12) + (i.val - b) % 12 := by omega
        have hne_step : ∀ a x y c k : ℕ, c % 12 ≠ (k + 1) % 12 →
            a + 12 * x + c ≠ a + 12 * y + k + 1 := fun a x y c k h => by omega
        have hi_mod : (i.val + 1) % 12 = (b + ((i.val - b) % 12) + 1) % 12 := by
          rw [hi_eq]; omega
        have h12 : ∀ a x c, (a + 12 * x + c) % 12 = (a + c) % 12 := fun a x c => by omega
        set k := (i.val - b) % 12
        have hk : k < 12 := Nat.mod_lt _ (by omega)
        by_cases hlt : i.val + 1 < n
        · rw [ite_eq_left hlt]
          interval_cases k <;> (
            simp only
            intro heq
            have hmod := congrArg (· % 12) heq
            rw [h12] at hmod
            rw [hi_mod] at hmod
            omega)
        · rw [ite_eq_right hlt]
          interval_cases k <;> (
            simp only
            try (rcases hb6 with hb0 | hb0 <;> (simp only [hb0] at h1 h2 hlt hi_eq ⊢; omega)))
          change b + 12 * ((i.val - b) / 12) + 9 ≠ 0; omega
      · have hv := varMatchFun_suf (η := η) e ht σ₁ σ₂ M_suf i h1 h2
        dsimp only at hv; simp only [hb_eq] at hv; rw [hv]
        have hR2 : 2 ≤ r - 3 * t := by omega
        have hmc := (hMcyc ⟨i.val - b - 12 * t, by omega⟩).1
        dsimp only at hmc
        by_cases hwrap : i.val - b - 12 * t + 1 < 4 * (r - 3 * t)
        · rw [Nat.mod_eq_of_lt hwrap] at hmc
          rw [ite_eq_left (by omega : i.val + 1 < n)]
          omega
        · rw [show i.val - b - 12 * t + 1 = 4 * (r - 3 * t) by omega, Nat.mod_self] at hmc
          rw [ite_eq_right (by omega : ¬ i.val + 1 < n)]
          omega
  have hno_prev : ∀ i : Fin n, ((varMatchPerm (η := η) e ht σ₁ σ₂ M_suf hMinv i).val + 1) % n ≠ i.val := by
    intro i heq
    have hnx := hno_next (varMatchPerm (η := η) e ht σ₁ σ₂ M_suf hMinv i)
    rw [hinv] at hnx
    exact hnx heq.symm
  exact ⟨hinv, hno_fix, hno_next, hno_prev, hprop⟩

/-- Upper bound on independence in the 6-vertex + `t`-triangle-group prefix of `varMatchPerm`. -/
private theorem varMatchPerm_prefix_indep_le {r : ℕ} {η : Bool} {e t : ℕ} (hr : 1 ≤ r) (ht : 3 * t ≤ r)
    (he : e ≤ if η then 1 else 0) (σ₁ σ₂ : Equiv.Perm (Fin t))
    (M_suf : Fin (4 * (r - 3 * t)) → Fin (4 * (r - 3 * t)))
    (hMinv : ∀ x, M_suf (M_suf x) = x)
    (I : Finset (Vertex r η))
    (hI : Indep (cycleMatchingGraph (canonPos r η) (varMatchPerm (η := η) e ht σ₁ σ₂ M_suf hMinv)) I) :
    let b := if η then 6 else 0
    let cnt (lo hi : ℕ) := #{v ∈ I | lo ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < hi}
    cnt 0 b ≤ (if η then 3 else 0) - e ∧ cnt b (b + 12 * t) ≤ 4 * t := by
  dsimp only
  let b := if η then 6 else 0
  let n := 4 * r + b
  have hb_def : b = if η then 6 else 0 := rfl
  have hn_def : n = 4 * r + b := rfl
  have hb6 : b = 0 ∨ b = 6 := by cases η <;> simp [b]
  have hn_pos : 0 < n := by omega
  let σ := varMatchPerm (η := η) e ht σ₁ σ₂ M_suf hMinv
  let cnt (lo hi : ℕ) := #{v ∈ I | lo ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < hi}
  change cnt 0 b ≤ (if η then 3 else 0) - e ∧ cnt b (b + 12 * t) ≤ 4 * t
  have no_cyc : ∀ i : Fin (4 * r + if η then 6 else 0),
      ¬ (canonPos r η i ∈ I ∧
         canonPos r η ⟨(i.val + 1) % (4 * r + if η then 6 else 0), Nat.mod_lt _ (Fin.pos i)⟩ ∈ I) := by
    intro i ⟨h1, h2⟩
    have he_mem : cycleEdge (canonPos r η) i ∈ cycleMatchingGraph (canonPos r η) σ :=
      mem_union_left _ (mem_image_of_mem _ (mem_univ i))
    exact hI _ he_mem (insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩)
  have no_mat' : ∀ i : Fin (4 * r + if η then 6 else 0),
      ¬ (canonPos r η i ∈ I ∧ canonPos r η (σ i) ∈ I) := by
    intro i ⟨h1, h2⟩
    have he_mem : matchEdge (canonPos r η) σ i ∈ cycleMatchingGraph (canonPos r η) σ :=
      mem_union_right _ (mem_image_of_mem _ (mem_univ i))
    exact hI _ he_mem (insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩)
  have cnt_add : ∀ a c d, a ≤ c → c ≤ d → cnt a d = cnt a c + cnt c d := by
    intro a c d hac hcd
    dsimp only [cnt]
    have hdisj : Disjoint
        {v ∈ I | a ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < c}
        {v ∈ I | c ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < d} :=
      disjoint_left.mpr fun v h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [← card_union_of_disjoint hdisj]
    congr 1; ext v; simp only [mem_union, mem_filter]; constructor
    · rintro ⟨hv, hlo, hhi⟩; by_cases h : ((canonPos r η).symm v).val < c
      · left; exact ⟨hv, hlo, h⟩
      · right; exact ⟨hv, by omega, hhi⟩
    · rintro (⟨hv, hlo, hhi⟩ | ⟨hv, hlo, hhi⟩) <;> exact ⟨hv, by omega, by omega⟩
  have pair_le : ∀ a, a + 2 ≤ n → cnt a (a + 2) ≤ 1 := by
    intro a ha
    refine card_le_one.mpr fun u hu v hv => ?_
    obtain ⟨huI, hulo, huhi⟩ := mem_filter.mp hu
    obtain ⟨hvI, hvlo, hvhi⟩ := mem_filter.mp hv
    by_contra hne
    have hne' : ((canonPos r η).symm u).val ≠ ((canonPos r η).symm v).val :=
      fun h => hne ((canonPos r η).symm.injective (Fin.ext h))
    have hpair : (((canonPos r η).symm u).val = a ∧ ((canonPos r η).symm v).val = a + 1) ∨
        (((canonPos r η).symm v).val = a ∧ ((canonPos r η).symm u).val = a + 1) := by omega
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hu_eq : canonPos r η ⟨a, by omega⟩ = u :=
        ((canonPos r η).symm_apply_eq.mp (Fin.ext h1)).symm
      have hv_eq : canonPos r η ⟨(a + 1) % n, Nat.mod_lt _ hn_pos⟩ = v :=
        ((canonPos r η).symm_apply_eq.mp (Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega : a + 1 < n)]; exact h2))).symm
      exact no_cyc ⟨a, by omega⟩ ⟨hu_eq ▸ huI, hv_eq ▸ hvI⟩
    · have hv_eq : canonPos r η ⟨a, by omega⟩ = v :=
        ((canonPos r η).symm_apply_eq.mp (Fin.ext h1)).symm
      have hu_eq : canonPos r η ⟨(a + 1) % n, Nat.mod_lt _ hn_pos⟩ = u :=
        ((canonPos r η).symm_apply_eq.mp (Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega : a + 1 < n)]; exact h2))).symm
      exact no_cyc ⟨a, by omega⟩ ⟨hv_eq ▸ hvI, hu_eq ▸ huI⟩
  have tri_le : ∀ (a : ℕ) (ha : a + 3 ≤ n), (σ ⟨a, by omega⟩).val = a + 2 → cnt a (a + 3) ≤ 1 := by
    intro a ha hsig
    refine card_le_one.mpr fun u hu v hv => ?_
    obtain ⟨huI, hulo, huhi⟩ := mem_filter.mp hu
    obtain ⟨hvI, hvlo, hvhi⟩ := mem_filter.mp hv
    by_contra hne
    have hne' : ((canonPos r η).symm u).val ≠ ((canonPos r η).symm v).val :=
      fun h => hne ((canonPos r η).symm.injective (Fin.ext h))
    have hcases : ∀ x y : Vertex r η, x ∈ I → y ∈ I →
        a ≤ ((canonPos r η).symm x).val → ((canonPos r η).symm x).val < ((canonPos r η).symm y).val →
        ((canonPos r η).symm y).val < a + 3 → False := by
      intro x y hxI hyI hlo hlt hhi
      have hxy : (((canonPos r η).symm x).val = a ∧ ((canonPos r η).symm y).val = a + 1) ∨
          (((canonPos r η).symm x).val = a + 1 ∧ ((canonPos r η).symm y).val = a + 2) ∨
          (((canonPos r η).symm x).val = a ∧ ((canonPos r η).symm y).val = a + 2) := by omega
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hx_eq : canonPos r η ⟨a, by omega⟩ = x :=
          ((canonPos r η).symm_apply_eq.mp (Fin.ext h1)).symm
        have hy_eq : canonPos r η ⟨(a + 1) % n, Nat.mod_lt _ hn_pos⟩ = y :=
          ((canonPos r η).symm_apply_eq.mp (Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega : a + 1 < n)]; exact h2))).symm
        exact no_cyc ⟨a, by omega⟩ ⟨hx_eq ▸ hxI, hy_eq ▸ hyI⟩
      · have hx_eq : canonPos r η ⟨a + 1, by omega⟩ = x :=
          ((canonPos r η).symm_apply_eq.mp (Fin.ext h1)).symm
        have hy_eq : canonPos r η ⟨(a + 1 + 1) % n, Nat.mod_lt _ hn_pos⟩ = y :=
          ((canonPos r η).symm_apply_eq.mp (Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega : a + 1 + 1 < n)]; exact h2))).symm
        exact no_cyc ⟨a + 1, by omega⟩ ⟨hx_eq ▸ hxI, hy_eq ▸ hyI⟩
      · have hx_eq : canonPos r η ⟨a, by omega⟩ = x :=
          ((canonPos r η).symm_apply_eq.mp (Fin.ext h1)).symm
        have hy_eq : canonPos r η (σ ⟨a, by omega⟩) = y :=
          ((canonPos r η).symm_apply_eq.mp (Fin.ext (by rw [hsig]; exact h2))).symm
        exact no_mat' ⟨a, by omega⟩ ⟨hx_eq ▸ hxI, hy_eq ▸ hyI⟩
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact hcases u v huI hvI hulo hlt hvhi
    · exact hcases v u hvI huI hvlo hgt huhi
  constructor
  · cases η
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_tsub]
      have hb0 : b = 0 := rfl
      rw [hb0]
      have : cnt 0 0 = 0 := by simp [cnt]
      omega
    · simp only [↓reduceIte] at he ⊢
      have hb6' : b = 6 := rfl
      rw [hb6']
      by_cases he0 : e = 0
      · rw [he0, Nat.sub_zero]
        have h1 := cnt_add 0 2 6 (by omega) (by omega)
        have h2 := cnt_add 2 4 6 (by omega) (by omega)
        have p1 := pair_le 0 (by omega)
        have p2 := pair_le 2 (by omega)
        have p3 := pair_le 4 (by omega)
        norm_num at p1 p2 p3
        omega
      · have he1 : e = 1 := by omega
        rw [he1]
        have h1 := cnt_add 0 3 6 (by omega) (by omega)
        have t1 : cnt 0 3 ≤ 1 := tri_le 0 (by omega) (by
          have h := varMatchFun_six (η := true) e ht σ₁ σ₂ M_suf ⟨0, by omega⟩ (by simp)
          change (varMatchFun r true e t ht σ₁ σ₂ M_suf ⟨0, by omega⟩).val = 2
          rw [h]; simp [sixMatch, he1])
        have t2 : cnt 3 6 ≤ 1 := tri_le 3 (by omega) (by
          have h := varMatchFun_six (η := true) e ht σ₁ σ₂ M_suf ⟨3, by omega⟩ (by simp)
          change (varMatchFun r true e t ht σ₁ σ₂ M_suf ⟨3, by omega⟩).val = 5
          rw [h]; simp [sixMatch, he1])
        omega
  · have htri_prefix : ∀ k ≤ t, cnt b (b + 12 * k) ≤ 4 * k := by
      intro k
      induction k with
      | zero => intro _; simp [cnt]
      | succ k ih =>
        intro hk
        have hsplit := cnt_add b (b + 12 * k) (b + 12 * (k + 1)) (by omega) (by omega)
        have hstep : cnt (b + 12 * k) (b + 12 * (k + 1)) ≤ 4 := by
          have s1 := cnt_add (b + 12 * k) (b + 12 * k + 3) (b + 12 * (k + 1)) (by omega) (by omega)
          have s2 := cnt_add (b + 12 * k + 3) (b + 12 * k + 6) (b + 12 * (k + 1)) (by omega) (by omega)
          have s3 := cnt_add (b + 12 * k + 6) (b + 12 * k + 9) (b + 12 * (k + 1)) (by omega) (by omega)
          have htri_at : ∀ (off : ℕ) (hoff : off = 0 ∨ off = 3 ∨ off = 6 ∨ off = 9),
              (σ ⟨b + 12 * k + off, by omega⟩).val = b + 12 * k + off + 2 := by
            intro off hoff
            have htri := varMatchFun_tri (η := η) e ht σ₁ σ₂ M_suf ⟨b + 12 * k + off, by omega⟩
              (by dsimp only [b]; omega) (by dsimp only [b]; omega)
            dsimp only at htri
            change (varMatchFun r η e t ht σ₁ σ₂ M_suf ⟨b + 12 * k + off, by omega⟩).val = _
            rw [htri]
            have hm : (b + 12 * k + off - if η then 6 else 0) % 12 = off := by
              rcases hoff with rfl | rfl | rfl | rfl <;> omega
            have hd : (b + 12 * k + off - if η then 6 else 0) / 12 = k := by
              rcases hoff with rfl | rfl | rfl | rfl <;> omega
            rcases hoff with rfl | rfl | rfl | rfl <;> (rw [hm]; simp only; rw [hd])
          have c1 := tri_le (b + 12 * k) (by omega) (by simpa using htri_at 0 (.inl rfl))
          have c2 := tri_le (b + 12 * k + 3) (by omega) (htri_at 3 (.inr (.inl rfl)))
          have c3 := tri_le (b + 12 * k + 6) (by omega) (htri_at 6 (.inr (.inr (.inl rfl))))
          have c4 := tri_le (b + 12 * k + 9) (by omega) (htri_at 9 (.inr (.inr (.inr rfl))))
          have h6 : b + 12 * k + 3 + 3 = b + 12 * k + 6 := by omega
          have h9 : b + 12 * k + 6 + 3 = b + 12 * k + 9 := by omega
          have h12 : b + 12 * k + 9 + 3 = b + 12 * (k + 1) := by omega
          rw [h6] at c2; rw [h9] at c3; rw [h12] at c4
          omega
        have := ih (by omega)
        omega
    exact htri_prefix t le_rfl

/-- Discrete intermediate value theorem on `Fin (R + 1)`. -/
private theorem discrete_ivt {R : ℕ} (f : Fin (R + 1) → ℕ) (target : ℕ)
    (hstart : target ≤ f ⟨0, Nat.zero_lt_succ R⟩)
    (hend : f ⟨R, Nat.lt_succ_self R⟩ ≤ target)
    (hstep : ∀ j : Fin R, f ⟨j.val, by omega⟩ ≤ f ⟨j.val + 1, by omega⟩ + 1) :
    ∃ j : Fin (R + 1), f j = target := by
  suffices h : ∀ k (hk : k ≤ R), (∃ j : Fin (R + 1), f j = target) ∨ target < f ⟨k, by omega⟩ by
    rcases h R le_rfl with hex | hgt
    · exact hex
    · omega
  intro k
  induction k with
  | zero =>
    intro _
    rcases eq_or_lt_of_le hstart with heq | hlt
    · exact .inl ⟨⟨0, Nat.zero_lt_succ R⟩, heq.symm⟩
    · exact .inr hlt
  | succ k ih =>
    intro hk
    rcases ih (by omega) with hex | hgt
    · exact .inl hex
    · have hs := hstep ⟨k, by omega⟩
      dsimp only at hs
      rcases le_or_gt (f ⟨k + 1, by omega⟩) target with hle | hlt
      · exact .inl ⟨⟨k + 1, by omega⟩, by omega⟩
      · exact .inr hlt

/-- Maximum independent set size of a graph `G` on `V`. -/
noncomputable def maxIndep {V : Type} [Fintype V] [DecidableEq V] (G : Finset (Finset V)) : ℕ :=
  (univ.filter (Indep G)).sup Finset.card

theorem indep_card_le_maxIndep {V : Type} [Fintype V] [DecidableEq V]
    {G : Finset (Finset V)} {I : Finset V} (hI : Indep G I) :
    I.card ≤ maxIndep G :=
  Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ I, hI⟩)

theorem exists_maxIndep {V : Type} [Fintype V] [DecidableEq V] {G : Finset (Finset V)}
    (hG : Graph G) :
    ∃ I : Finset V, Indep G I ∧ I.card = maxIndep G := by
  have hne : (univ.filter (Indep G)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_univ ∅, fun e he hsub => by
      have h2 := hG e he
      have h0 : e = ∅ := subset_empty.mp hsub
      rw [h0] at h2; simp at h2⟩⟩
  obtain ⟨I, hImem, hImax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨I, (mem_filter.mp hImem).2, hImax.symm⟩

/-- Exact minimum vertex cover size predicate `τ(G) = k`. -/
def ExactCover {V : Type} [Fintype V] [DecidableEq V] (G : Finset (Finset V)) (k : ℕ) : Prop :=
  (∃ C, Cover G C ∧ C.card = k) ∧ (∀ C, Cover G C → k ≤ C.card)

theorem exactCover_iff_sub_maxIndep {V : Type} [Fintype V] [DecidableEq V]
    {G : Finset (Finset V)} (hG : Graph G) (k : ℕ) :
    ExactCover G k ↔ Fintype.card V - maxIndep G = k := by
  have hle : maxIndep G ≤ Fintype.card V := by
    obtain ⟨I, _, hI⟩ := exists_maxIndep hG
    rw [← hI]; exact card_le_univ I
  have hcov_to_indep : ∀ C : Finset V, Cover G C → Indep G (univ \ C) := by
    intro C hC e he hsub
    obtain ⟨v, hve, hvC⟩ := hC e he
    exact (mem_sdiff.mp (hsub hve)).2 hvC
  have hindep_to_cov : ∀ I : Finset V, Indep G I → Cover G (univ \ I) := by
    intro I hI e he
    by_contra hnone
    push Not at hnone
    apply hI e he
    intro v hve
    by_contra hvI
    exact hnone v hve (mem_sdiff.mpr ⟨mem_univ v, hvI⟩)
  constructor
  · rintro ⟨⟨C₀, hC₀cov, hC₀card⟩, hmin⟩
    have h1 : Fintype.card V - maxIndep G ≤ k := by
      have hle' := indep_card_le_maxIndep (hcov_to_indep C₀ hC₀cov)
      rw [card_sdiff_of_subset (subset_univ C₀), card_univ, hC₀card] at hle'
      omega
    have h2 : k ≤ Fintype.card V - maxIndep G := by
      obtain ⟨I₀, hI₀, hI₀c⟩ := exists_maxIndep hG
      have hcard0 : (univ \ I₀).card = Fintype.card V - maxIndep G := by
        rw [card_sdiff_of_subset (subset_univ I₀), card_univ, hI₀c]
      exact (hmin _ (hindep_to_cov I₀ hI₀)).trans_eq hcard0
    omega
  · intro heq
    obtain ⟨I₀, hI₀, hI₀c⟩ := exists_maxIndep hG
    refine ⟨⟨univ \ I₀, hindep_to_cov I₀ hI₀, ?_⟩, fun C hC => ?_⟩
    · rw [card_sdiff_of_subset (subset_univ I₀), card_univ, hI₀c, heq]
    · have hle' := indep_card_le_maxIndep (hcov_to_indep C hC)
      rw [card_sdiff_of_subset (subset_univ C), card_univ] at hle'
      have hCle : C.card ≤ Fintype.card V := card_le_univ C
      omega

/-- The family `Y` of connected, properly 4-coloured, simple cubic graphs on `Vertex r η`
of exact cover size `k = 2*r + (if η then 3 else 0) + d`. -/
noncomputable def familyY (r : ℕ) (η : Bool) (d : ℕ) : Finset (Finset (Finset (Vertex r η))) :=
  univ.filter fun G =>
    Graph G ∧ Prism.Connected G ∧ Proper G ∧ (∀ v, #{e ∈ G | v ∈ e} = 3) ∧
    ExactCover G (2 * r + (if η then 3 else 0) + d)

/-- The target lower-bound coefficient `B(n, d) = 3n/2 - (50/19) * max(0, d - n/25)`. -/
def B_bound (n d : ℕ) : ℝ :=
  (3 * (n : ℝ)) / 2 - (50 / 19 : ℝ) * max 0 ((d : ℝ) - (n : ℝ) / 25)

/-- Universal Stirling lower bound: `log (j!) ≥ j * log n - n` for ALL `j : ℕ` and `n ≥ 1`. -/
theorem log_factorial_ge (j n : ℕ) (hn : 1 ≤ n) :
    (j : ℝ) * Real.log n - (n : ℝ) ≤ Real.log (j.factorial : ℝ) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
    have hst := stirling_lower j
    have hlog_st : (j : ℝ) * Real.log j - (j : ℝ) ≤ Real.log (j.factorial : ℝ) := by
      have h1 : Real.log ((j : ℝ) ^ j / Real.exp j) ≤ Real.log (j.factorial : ℝ) :=
        Real.log_le_log (by positivity) hst
      rw [Real.log_div (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp] at h1
      exact h1
    have hdiv : Real.log ((n : ℝ) / j) ≤ (n : ℝ) / j - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hnpos hjpos)
    rw [Real.log_div hnpos.ne' hjpos.ne'] at hdiv
    have hmul : (j : ℝ) * (Real.log n - Real.log j) ≤ (n : ℝ) - (j : ℝ) := by
      have := mul_le_mul_of_nonneg_left hdiv hjpos.le
      have hcancel : (j : ℝ) * ((n : ℝ) / j - 1) = (n : ℝ) - (j : ℝ) := by field_simp
      linarith
    linarith

set_option maxHeartbeats 4000000 in
/-- Lower bound on `|familyY r η d|`: for `r ≥ 4` and `d < (4*r + if η then 6 else 0)/6`,
`log₂ |familyY| ≥ B(n, d) * log₂ n - 80050 * n`. -/
theorem familyY_card_lower {r : ℕ} {η : Bool} {d : ℕ} (hr : 4 ≤ r)
    (hd : d < (4 * r + if η then 6 else 0) / 6) :
    let n := 4 * r + if η then 6 else 0
    B_bound n d * Real.logb 2 n - 80050 * (n : ℝ) ≤ Real.logb 2 ((familyY r η d).card : ℝ) := by
  set b := if η then 6 else 0
  set n := 4 * r + b
  have hb6 : b = 0 ∨ b = 6 := by cases η <;> simp [b]
  have hn_ge : 16 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  -- Step 1: Any set `M_set` of valid matchings on `canonPos r η` with exact cover size `2*r + 3*η + d`
  -- yields `(r!)^4 * M_set.card ≤ 3 * n * 2^n * (familyY r η d).card`.
  have hlift : ∀ M_set : Finset (Equiv.Perm (Fin n)),
      (∀ σ ∈ M_set, ValidMatching (canonPos r η) σ ∧
        ExactCover (cycleMatchingGraph (canonPos r η) σ) (2 * r + (if η then 3 else 0) + d)) →
      (r.factorial) ^ 4 * M_set.card ≤ 3 * n * 2 ^ n * (familyY r η d).card := by
    intro M_set hM
    let Perms := (univ : Finset (Fin 4 → Equiv.Perm (Fin r)))
    let build (p : (Fin 4 → Equiv.Perm (Fin r)) × Equiv.Perm (Fin n)) : Finset (Finset (Vertex r η)) :=
      cycleMatchingGraph ((canonPos r η).trans (permVertex p.1)) p.2
    have hbuild_mem : ∀ p ∈ Perms ×ˢ M_set, build p ∈ familyY r η d := by
      intro ⟨π, σ⟩ hp
      have hσ := hM σ (mem_product.mp hp).2
      have hvm : ValidMatching ((canonPos r η).trans (permVertex π)) σ :=
        ⟨hσ.1.involution, hσ.1.no_fix, hσ.1.no_next, hσ.1.no_prev, fun i => by
          simpa only [Equiv.trans_apply, colour_permVertex] using hσ.1.proper_match i⟩
      have hcyc_prop : ∀ i : Fin n,
          colour (((canonPos r η).trans (permVertex π)) i) ≠
          colour (((canonPos r η).trans (permVertex π)) ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
        intro i; simpa only [Equiv.trans_apply, colour_permVertex] using canonPos_cycle_proper (by omega : 1 ≤ r) i
      have hprops := cycleMatchingGraph_props (by omega : 3 ≤ n)
        ((canonPos r η).trans (permVertex π)) σ hcyc_prop hvm
      have hcov_eq : ExactCover (build (π, σ)) (2 * r + (if η then 3 else 0) + d) := by
        let f := permVertex (r := r) (η := η) π
        have hG_eq : build (π, σ) = (cycleMatchingGraph (canonPos r η) σ).image (Finset.image f) := by
          ext e
          simp only [build, cycleMatchingGraph, mem_union, mem_image, mem_univ, true_and,
            cycleEdge, matchEdge, Equiv.trans_apply]
          constructor
          · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
            · exact ⟨{canonPos r η i, canonPos r η ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩},
                .inl ⟨i, rfl⟩, by simp only [Finset.image_insert, Finset.image_singleton, f]; rfl⟩
            · exact ⟨{canonPos r η i, canonPos r η (σ i)}, .inr ⟨i, rfl⟩,
                by simp only [Finset.image_insert, Finset.image_singleton, f]⟩
          · rintro ⟨e', (⟨i, rfl⟩ | ⟨i, rfl⟩), rfl⟩
            · left; exact ⟨i, by simp only [Finset.image_insert, Finset.image_singleton, f]⟩
            · right; exact ⟨i, by simp only [Finset.image_insert, Finset.image_singleton, f]⟩
        have hcov_iff : ∀ C : Finset (Vertex r η),
            Cover (cycleMatchingGraph (canonPos r η) σ) C ↔ Cover (build (π, σ)) (C.image f) := by
          intro C
          rw [hG_eq]
          constructor
          · intro hC e he
            rcases mem_image.mp he with ⟨e', he', rfl⟩
            obtain ⟨v, hvC, hve'⟩ := hC e' he'
            exact ⟨f v, mem_image_of_mem f hvC, mem_image_of_mem f hve'⟩
          · intro hC e' he'
            obtain ⟨u, huC, hue⟩ := hC (e'.image f) (mem_image_of_mem _ he')
            rcases mem_image.mp huC with ⟨v, hvC, rfl⟩
            rcases mem_image.mp hue with ⟨w, hwe', hfw⟩
            exact ⟨v, hvC, (f.injective hfw) ▸ hwe'⟩
        refine ⟨?_, ?_⟩
        · obtain ⟨C, hCcov, hCcard⟩ := hσ.2.1
          exact ⟨C.image f, (hcov_iff C).mp hCcov, by rw [card_image_of_injective C f.injective, hCcard]⟩
        · intro C hCcov
          have hCeq : C = (C.image f.symm).image f := by
            ext v
            simp only [mem_image]
            constructor
            · intro hv; exact ⟨f.symm v, ⟨v, hv, rfl⟩, f.apply_symm_apply v⟩
            · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw
          have hcov' : Cover (cycleMatchingGraph (canonPos r η) σ) (C.image f.symm) :=
            (hcov_iff _).mpr (hCeq ▸ hCcov)
          have h1 := hσ.2.2 _ hcov'
          rwa [card_image_of_injective C f.symm.injective] at h1
      exact mem_filter.mpr ⟨mem_univ _, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2, hcov_eq⟩
    have hfibre : ∀ G ∈ familyY r η d,
        #{p ∈ Perms ×ˢ M_set | build p = G} ≤ 3 * n * 2 ^ n := by
      intro G hG
      obtain ⟨hG_gr, _, _, hG_cub, _⟩ := (mem_filter.mp hG).2
      have hcardV : Fintype.card (Vertex r η) = n := card_vertex r η
      let Ham := univ.filter fun c : Fin n ≃ Vertex r η =>
        ∀ i : Fin n, ({c i, c ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩} : Finset (Vertex r η)) ∈ G
      have hHam_le : Ham.card ≤ 3 * n * 2 ^ n :=
        cubic_hamCycle_le hcardV G hG_gr hG_cub (by omega)
      refine (card_le_card_of_injOn
        (fun p => (canonPos r η).trans (permVertex p.1)) ?_ ?_).trans hHam_le
      · intro ⟨π, σ⟩ hp
        obtain ⟨_, hbuild⟩ := mem_filter.mp hp
        refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
        rw [← hbuild]
        exact mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
      · intro ⟨π₁, σ₁⟩ hp₁ ⟨π₂, σ₂⟩ hp₂ heq
        have hπ : π₁ = π₂ := by
          funext c; ext i
          have hval := congrFun (congrArg DFunLike.coe heq) ((canonPos r η).symm (Sum.inl (i, c)))
          simp only [Equiv.trans_apply, Equiv.apply_symm_apply, permVertex, Equiv.sumCongr_apply,
            Sum.map_inl, Equiv.coe_fn_mk, Sum.inl.injEq, Prod.mk.injEq] at hval
          exact congrArg Fin.val hval.1
        subst hπ
        have hG1 : build (π₁, σ₁) = G := (mem_filter.mp hp₁).2
        have hG2 : build (π₁, σ₂) = G := (mem_filter.mp hp₂).2
        have hvm1 := (hM σ₁ (mem_product.mp (mem_filter.mp hp₁).1).2).1
        have hvm2 := (hM σ₂ (mem_product.mp (mem_filter.mp hp₂).1).2).1
        have hσ : σ₁ = σ₂ := by
          ext i
          let pos := (canonPos r η).trans (permVertex π₁)
          have hmem : matchEdge pos σ₁ i ∈ build (π₁, σ₂) := by
            rw [hG2, ← hG1]
            exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))
          rcases mem_union.mp hmem with hc | hm
          · rcases mem_image.mp hc with ⟨j, _, hj⟩
            have h1 : pos i ∈ cycleEdge pos j := hj ▸ mem_insert_self _ _
            have h2 : pos (σ₁ i) ∈ cycleEdge pos j := hj ▸ mem_insert_of_mem (mem_singleton_self _)
            simp only [cycleEdge, mem_insert, mem_singleton] at h1 h2
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact (hvm1.no_fix i (pos.injective (h2.trans h1.symm))).elim
            · have hij := pos.injective h1
              have hnext := pos.injective h2
              exact (hvm1.no_next i (by rw [hnext, ← hij])).elim
            · have hnext := pos.injective h1
              have hij := pos.injective h2
              exact (hvm1.no_prev i (by rw [hij]; exact congrArg Fin.val hnext.symm)).elim
            · exact (hvm1.no_fix i (pos.injective (h2.trans h1.symm))).elim
          · rcases mem_image.mp hm with ⟨j, _, hj⟩
            have h1 : pos i ∈ matchEdge pos σ₂ j := hj ▸ mem_insert_self _ _
            have h2 : pos (σ₁ i) ∈ matchEdge pos σ₂ j := hj ▸ mem_insert_of_mem (mem_singleton_self _)
            simp only [matchEdge, mem_insert, mem_singleton] at h1 h2
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact (hvm1.no_fix i (pos.injective (h2.trans h1.symm))).elim
            · rw [pos.injective h2, ← pos.injective h1]
            · rw [pos.injective h2, ← hvm2.involution j, ← pos.injective h1]
            · exact (hvm1.no_fix i (pos.injective (h2.trans h1.symm))).elim
        rw [hσ]
    have hPerms_card : Perms.card = (r.factorial) ^ 4 := by
      simp [Perms, Fintype.card_perm, Fintype.card_fin]
    calc (r.factorial) ^ 4 * M_set.card
        = (Perms ×ˢ M_set).card := by rw [card_product, hPerms_card]
      _ = ∑ G ∈ familyY r η d, #{p ∈ Perms ×ˢ M_set | build p = G} :=
          card_eq_sum_card_fiberwise hbuild_mem
      _ ≤ ∑ _G ∈ familyY r η d, 3 * n * 2 ^ n := sum_le_sum hfibre
      _ = 3 * n * 2 ^ n * (familyY r η d).card := by rw [sum_const, smul_eq_mul, mul_comm]
  -- Step 2: Construct `M_set` in the switching regime (`3 * t_raw + 30000 ≤ r`) or cutoff regime.
  let e := min (if η then 1 else 0) d
  let D₀ := d - e
  have he_le : e ≤ if η then 1 else 0 := Nat.min_le_left _ _
  have hD₀_le : D₀ ≤ (2 * r) / 3 := by
    cases η <;> simp_all [e, D₀] <;> omega
  let t_raw := if 25 * D₀ ≤ 4 * r then 0 else (25 * D₀ - 4 * r + 37) / 38
  by_cases hswitch : 3 * t_raw + 30000 ≤ r
  · -- Regime 1: Switching construction with `t = t_raw`, `R = r - 3 * t ≥ 30000`, `l = D₀ - 2 * t`.
    let t := t_raw
    let R := r - 3 * t
    let l := D₀ - 2 * t
    have ht_le : 3 * t ≤ r := by omega
    have hR30k : 30000 ≤ R := by omega
    have h2t_le : 2 * t ≤ D₀ := by
      by_cases h0 : 25 * D₀ ≤ 4 * r
      · simp [t, t_raw, h0]
      · have ht_def : t = (25 * D₀ - 4 * r + 37) / 38 := by simp [t, t_raw, h0]
        omega
    have hl_le : 25 * l ≤ 4 * R := by
      by_cases h0 : 25 * D₀ ≤ 4 * r
      · have ht0 : t = 0 := by simp [t, t_raw, h0]
        omega
      · have ht_def : t = (25 * D₀ - 4 * r + 37) / 38 := by simp [t, t_raw, h0]
        omega
    let GoodH : Finset (SwitchHist R) := univ.filter fun h =>
      h.2.1 * h.1⁻¹ ∈ derangements R ∧
      h.2.2.2 * h.2.2.1⁻¹ ∈ derangements R ∧
      ¬ ∃ I : Finset (Fin (4 * R)),
        CycleIndep R I ∧ I.card = 2 * R - l ∧
        ∀ x ∈ I, switchMatch h ⟨R, Nat.lt_succ_self R⟩ x ∉ I
    have hGoodH_card : (R.factorial) ^ 4 ≤ 18 * GoodH.card := by
      let Init := univ.filter fun h : SwitchHist R =>
        h.2.1 * h.1⁻¹ ∈ derangements R ∧ h.2.2.2 * h.2.2.1⁻¹ ∈ derangements R
      let Bad := univ.filter fun h : SwitchHist R =>
        ∃ I : Finset (Fin (4 * R)),
          CycleIndep R I ∧ I.card = 2 * R - l ∧
          ∀ x ∈ I, switchMatch h ⟨R, Nat.lt_succ_self R⟩ x ∉ I
      have hInit_card : Init.card = (R.factorial * (derangements R).card) ^ 2 := by
        have hbij : Init.card =
            (((univ : Finset (Equiv.Perm (Fin R))) ×ˢ derangements R) ×ˢ
             ((univ : Finset (Equiv.Perm (Fin R))) ×ˢ derangements R)).card := by
          refine card_bij (fun h _ => ((h.1, h.2.1 * h.1⁻¹), (h.2.2.1, h.2.2.2 * h.2.2.1⁻¹)))
            ?_ ?_ ?_
          · intro h hh
            obtain ⟨h1, h2⟩ := (mem_filter.mp hh).2
            exact mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _, h1⟩, mem_product.mpr ⟨mem_univ _, h2⟩⟩
          · rintro ⟨a1, b1, c1, d1⟩ _ ⟨a2, b2, c2, d2⟩ _ heq
            simp only [Prod.mk.injEq] at heq
            rcases heq with ⟨⟨rfl, hb⟩, ⟨rfl, hd⟩⟩
            rw [mul_right_cancel hb, mul_right_cancel hd]
          · rintro ⟨⟨a, s1⟩, ⟨c, s2⟩⟩ hmem
            refine ⟨(a, s1 * a, c, s2 * c), mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
            · simpa [mul_assoc] using (mem_product.mp (mem_product.mp hmem).1).2
            · simpa [mul_assoc] using (mem_product.mp (mem_product.mp hmem).2).2
            · simp [mul_assoc]
        rw [hbij, card_product, card_product, card_univ, Fintype.card_perm,
          Fintype.card_fin, sq]
      have hder := derangement_card_ge (by omega : 2 ≤ R)
      have hInit_ge : (R.factorial) ^ 4 ≤ 9 * Init.card := by
        rw [hInit_card]
        have h1 : (R.factorial * R.factorial) ^ 2 ≤ (R.factorial * (3 * (derangements R).card)) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hder) 2
        have h2 : (R.factorial * R.factorial) ^ 2 = (R.factorial) ^ 4 := by ring
        have h3 : (R.factorial * (3 * (derangements R).card)) ^ 2 =
            9 * (R.factorial * (derangements R).card) ^ 2 := by ring
        omega
      have hBad_le : 18 * Bad.card ≤ (R.factorial) ^ 4 := switching_final_bad_le hR30k hl_le
      have hsub : Init \ Bad ⊆ GoodH := fun h hh => by
        obtain ⟨hi, hnb⟩ := mem_sdiff.mp hh
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1, (mem_filter.mp hi).2.2,
          fun hex => hnb (mem_filter.mpr ⟨mem_univ _, hex⟩)⟩
      have hdiff : Init.card - Bad.card ≤ GoodH.card :=
        (le_card_sdiff Bad Init).trans (card_le_card hsub)
      omega
    have hexists_j : ∀ (σ₁ σ₂ : Equiv.Perm (Fin t)) (h : SwitchHist R), h ∈ GoodH →
        ∃ j : Fin (R + 1),
          let M := varMatchPerm e ht_le σ₁ σ₂ (switchMatch h j) (switchMatch_inv h j)
          ValidMatching (canonPos r η) M ∧
          ExactCover (cycleMatchingGraph (canonPos r η) M) (2 * r + (if η then 3 else 0) + d) := by
      intro σ₁ σ₂ h hh
      obtain ⟨hAB, hCD, hnoBad⟩ := (mem_filter.mp hh).2
      let M_j (j : Fin (R + 1)) : Equiv.Perm (Fin n) :=
        varMatchPerm (η := η) e ht_le σ₁ σ₂ (switchMatch h j) (switchMatch_inv h j)
      let f (j : Fin (R + 1)) : ℕ :=
        maxIndep (cycleMatchingGraph (canonPos r η) (M_j j))
      let target := 2 * r + (if η then 3 else 0) - d
      have hval_j : ∀ j : Fin (R + 1), ValidMatching (canonPos r η) (M_j j) := fun j =>
        varMatchPerm_valid (by omega) ht_le σ₁ σ₂ (switchMatch h j)
          (switchMatch_inv h j) (switchMatch_proper h j)
          (switchMatch_avoids_cycle h j hAB hCD) (Or.inr (by omega))
      have hstart : target ≤ f ⟨0, Nat.zero_lt_succ R⟩ := by
        let S6 : Finset (Fin n) :=
          if η then
            if e = 0 then {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩}
            else {⟨0, by omega⟩, ⟨3, by omega⟩}
          else ∅
        let Stri : Finset (Fin n) := univ.filter fun i =>
          b ≤ i.val ∧ i.val < b + 12 * t ∧ (i.val - b) % 3 = 0
        let Ssuf : Finset (Fin n) := univ.filter fun i =>
          b + 12 * t ≤ i.val ∧ (i.val - b - 12 * t) % 2 = 0
        let I0 : Finset (Vertex r η) := (S6 ∪ Stri ∪ Ssuf).image (canonPos r η)
        have hI0_ind : Indep (cycleMatchingGraph (canonPos r η) (M_j ⟨0, Nat.zero_lt_succ R⟩)) I0 := by
          intro edge hedge hsub
          have hmem : ∀ x : Fin n, canonPos r η x ∈ I0 ↔ x ∈ S6 ∪ Stri ∪ Ssuf := fun x => by
            simp only [I0, mem_image]
            exact ⟨fun ⟨y, hy, hxy⟩ => ((canonPos r η).injective hxy) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
          rcases mem_union.mp hedge with hc | hm
          · rcases mem_image.mp hc with ⟨i, _, rfl⟩
            have hboth : i ∈ S6 ∪ Stri ∪ Ssuf ∧
                (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∈ S6 ∪ Stri ∪ Ssuf :=
              ⟨(hmem _).mp (hsub (by simp [cycleEdge])),
               (hmem _).mp (hsub (by simp [cycleEdge]; right; rfl))⟩
            have hS6_lt : ∀ x ∈ S6, x.val < b ∧ x.val ≠ b - 1 := by
              intro x hx
              cases η
              · simp [S6] at hx
              · simp only [S6, b, ite_true] at hx ⊢
                by_cases he0 : e = 0
                · simp only [ite_eq_left he0, mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩
                · simp only [ite_eq_right he0, mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩
            have hnot_last : ∀ x ∈ S6 ∪ Stri ∪ Ssuf,
                (x.val < b → x.val ≠ b - 1) ∧
                (b ≤ x.val → x.val < b + 12 * t → (x.val - b) % 3 = 0) ∧
                (b + 12 * t ≤ x.val → (x.val - b - 12 * t) % 2 = 0) := by
              intro x hx
              simp only [mem_union, Stri, Ssuf, mem_filter, mem_univ, true_and] at hx
              rcases hx with (hx | hx) | hx
              · have := hS6_lt x hx; exact ⟨fun _ => this.2, by omega, by omega⟩
              · exact ⟨by omega, fun _ _ => hx.2.2, by omega⟩
              · exact ⟨by omega, by omega, fun _ => hx.2⟩
            obtain ⟨h1, h2⟩ := hboth
            have hp1 := hnot_last i h1
            have hp2 := hnot_last ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ h2
            by_cases hwrap : i.val + 1 < n
            · dsimp only at hp2; simp only [Nat.mod_eq_of_lt hwrap] at hp2
              by_cases hb1 : i.val < b
              · by_cases hb2 : i.val + 1 < b
                · have h1' : i ∈ S6 := by
                    simp only [mem_union, Stri, Ssuf, mem_filter, mem_univ, true_and] at h1
                    rcases h1 with (h1 | h1) | h1 <;> (try exact h1) <;> omega
                  have h2' : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S6 := by
                    simp only [mem_union, Stri, Ssuf, mem_filter, mem_univ, true_and] at h2
                    rcases h2 with (h2 | h2) | h2
                    · convert h2 using 1; exact Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt hwrap])
                    · rw [Nat.mod_eq_of_lt hwrap] at h2; omega
                    · rw [Nat.mod_eq_of_lt hwrap] at h2; omega
                  cases η
                  · simp [S6] at h1'
                  · simp only [S6, ite_true] at h1' h2'
                    by_cases he0 : e = 0
                    · simp only [ite_eq_left he0, mem_insert, mem_singleton] at h1' h2'
                      rcases h1' with h1' | h1' | h1' <;> rcases h2' with h2' | h2' | h2' <;>
                        (have := congrArg Fin.val h1'; have := congrArg Fin.val h2'; dsimp only at *; omega)
                    · simp only [ite_eq_right he0, mem_insert, mem_singleton] at h1' h2'
                      rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2' <;>
                        (have := congrArg Fin.val h1'; have := congrArg Fin.val h2'; dsimp only at *; omega)
                · omega
              · by_cases ht1 : i.val < b + 12 * t
                · have := hp1.2.1 (by omega) ht1
                  by_cases ht2 : i.val + 1 < b + 12 * t
                  · have := hp2.2.1 (by omega) ht2; omega
                  · omega
                · have := hp1.2.2 (by omega); have := hp2.2.2 (by omega); omega
            · have := hp1.2.2 (by omega); omega
          · rcases mem_image.mp hm with ⟨i, _, rfl⟩
            let σ0 := M_j ⟨0, Nat.zero_lt_succ R⟩
            have hboth : i ∈ S6 ∪ Stri ∪ Ssuf ∧ σ0 i ∈ S6 ∪ Stri ∪ Ssuf :=
              ⟨(hmem _).mp (hsub (by simp [matchEdge])),
               (hmem _).mp (hsub (by simp [matchEdge]; right; rfl))⟩
            obtain ⟨h1, h2⟩ := hboth
            have hS6_lt : ∀ x ∈ S6, x.val < b := by
              intro x hx
              cases η
              · simp [S6] at hx
              · simp only [S6, b, ite_true] at hx ⊢
                by_cases he0 : e = 0
                · simp only [ite_eq_left he0, mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl <;> (dsimp only; omega)
                · simp only [ite_eq_right he0, mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl <;> (dsimp only; omega)
            have hb_eq' : (if η then 6 else 0) = b := rfl
            by_cases hb1 : i.val < b
            · have h1' : i ∈ S6 := by
                simp only [mem_union, Stri, Ssuf, mem_filter, mem_univ, true_and] at h1
                rcases h1 with (h1 | h1) | h1 <;> (try exact h1) <;> omega
              have hval2 : (σ0 i).val = sixMatch e i.val := by
                exact varMatchFun_six (η := η) e ht_le σ₁ σ₂ (switchMatch h ⟨0, Nat.zero_lt_succ R⟩) i hb1
              have h2lt : (σ0 i).val < b := by
                rw [hval2]
                cases η
                · simp [b] at hb1
                · exact sixMatch_lt hb1
              have h2' : σ0 i ∈ S6 := by
                simp only [mem_union, Stri, Ssuf, mem_filter, mem_univ, true_and] at h2
                rcases h2 with (h2 | h2) | h2 <;> (try exact h2) <;> omega
              cases η
              · simp [S6] at h1'
              · simp only [S6, ite_true] at h1' h2'
                by_cases he0 : e = 0
                · simp only [ite_eq_left he0, mem_insert, mem_singleton] at h1' h2'
                  rcases h1' with rfl | rfl | rfl <;> rcases h2' with h2' | h2' | h2' <;>
                    (have := congrArg Fin.val h2'; rw [hval2] at this; simp [sixMatch, he0] at this)
                · simp only [ite_eq_right he0, mem_insert, mem_singleton] at h1' h2'
                  rcases h1' with rfl | rfl <;> rcases h2' with h2' | h2' <;>
                    (have := congrArg Fin.val h2'; rw [hval2] at this; simp [sixMatch, he0] at this)
            · by_cases ht1 : i.val < b + 12 * t
              · have hm1 : (i.val - b) % 3 = 0 := by
                  simp only [mem_union, Stri, Ssuf, mem_filter, mem_univ, true_and] at h1
                  rcases h1 with (h1 | h1) | h1
                  · have := hS6_lt i h1; omega
                  · exact h1.2.2
                  · omega
                have h2tri : b ≤ (σ0 i).val ∧ (σ0 i).val < b + 12 * t ∧ ((σ0 i).val - b) % 3 = 2 := by
                  have htri := varMatchFun_tri (η := η) e ht_le σ₁ σ₂
                    (switchMatch h ⟨0, Nat.zero_lt_succ R⟩) i hb1 (by omega)
                  dsimp only at htri; simp only [hb_eq'] at htri
                  change (σ0 i).val = _ at htri
                  have hdm := Nat.div_add_mod (i.val - b) 12
                  have hq : (i.val - b) / 12 < t := by omega
                  set k := (i.val - b) % 12
                  have hk : k = 0 ∨ k = 3 ∨ k = 6 ∨ k = 9 := by omega
                  have hsub_add : ∀ x c : ℕ, b + 12 * x + c - b = 12 * x + c := fun x c => by omega
                  rcases hk with hk | hk | hk | hk <;>
                    (rw [hk] at htri; simp only at htri; rw [htri];
                      refine ⟨Nat.le_trans (Nat.le_add_right b _) (Nat.le_add_right _ _),
                        by rw [add_assoc]; exact Nat.add_lt_add_left (by omega) b,
                        by rw [hsub_add]; omega⟩)
                simp only [mem_union, Stri, Ssuf, mem_filter, mem_univ, true_and] at h2
                rcases h2 with (h2 | h2) | h2
                · have := hS6_lt (σ0 i) h2; omega
                · omega
                · omega
              · have hm1 : (i.val - b - 12 * t) % 2 = 0 := by
                  simp only [mem_union, Stri, Ssuf, mem_filter, mem_univ, true_and] at h1
                  rcases h1 with (h1 | h1) | h1
                  · have := hS6_lt i h1; omega
                  · omega
                  · exact h1.2
                have h2suf : b + 12 * t ≤ (σ0 i).val ∧ ((σ0 i).val - b - 12 * t) % 2 = 1 := by
                  have hsuf := varMatchFun_suf (η := η) e ht_le σ₁ σ₂
                    (switchMatch h ⟨0, Nat.zero_lt_succ R⟩) i hb1 (by omega)
                  dsimp only at hsuf; simp only [hb_eq'] at hsuf
                  change (σ0 i).val = _ at hsuf
                  rw [hsuf]
                  refine ⟨by omega, ?_⟩
                  have hsub : b + 12 * t + (switchMatch h ⟨0, Nat.zero_lt_succ R⟩
                      ⟨i.val - b - 12 * t, by omega⟩).val - b - 12 * t =
                      (switchMatch h ⟨0, Nat.zero_lt_succ R⟩ ⟨i.val - b - 12 * t, by omega⟩).val := by omega
                  rw [hsub]
                  let idx : Fin R := ⟨(i.val - b - 12 * t) / 4, by omega⟩
                  have hm4 : (i.val - b - 12 * t) % 4 = 0 ∨ (i.val - b - 12 * t) % 4 = 2 := by omega
                  rcases hm4 with hm4 | hm4
                  · have hx : (⟨i.val - b - 12 * t, by omega⟩ : Fin (4 * R)) = ⟨4 * idx.val, by omega⟩ :=
                      Fin.ext (by dsimp only [idx]; omega)
                    rw [hx, switchMatch_0, ite_eq_right (Nat.not_lt_zero _)]; dsimp only; omega
                  · have hx : (⟨i.val - b - 12 * t, by omega⟩ : Fin (4 * R)) = ⟨4 * idx.val + 2, by omega⟩ :=
                      Fin.ext (by dsimp only [idx]; omega)
                    rw [hx, switchMatch_2, ite_eq_right (Nat.not_lt_zero _)]; dsimp only; omega
                simp only [mem_union, Stri, Ssuf, mem_filter, mem_univ, true_and] at h2
                rcases h2 with (h2 | h2) | h2
                · have := hS6_lt (σ0 i) h2; omega
                · omega
                · omega
        have hI0_card : I0.card = ((if η then 3 else 0) - e) + 4 * t + 2 * R := by
          rw [card_image_of_injective _ (canonPos r η).injective]
          have hS6_lt : ∀ x ∈ S6, x.val < b := by
            intro x hx
            cases η
            · simp [S6] at hx
            · simp only [S6, ite_true] at hx
              have hb6' : b = 6 := rfl
              rw [hb6']
              by_cases he0 : e = 0
              · simp only [ite_eq_left he0, mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> (dsimp only; omega)
              · simp only [ite_eq_right he0, mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl <;> (dsimp only; omega)
          have hd1 : Disjoint S6 Stri := disjoint_left.mpr fun x h1 h2 => by
            have := (mem_filter.mp h2).2.1; have := hS6_lt x h1; omega
          have hd2 : Disjoint (S6 ∪ Stri) Ssuf := disjoint_left.mpr fun x h1 h2 => by
            have := (mem_filter.mp h2).2.1
            rcases mem_union.mp h1 with h1 | h1
            · have := hS6_lt x h1; omega
            · have := (mem_filter.mp h1).2.2.1; omega
          rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1]
          have hS6c : S6.card = (if η then 3 else 0) - e := by
            cases η
            · simp [S6]
            · simp only [S6, ite_true]
              by_cases he0 : e = 0
              · rw [ite_eq_left he0, he0, Nat.sub_zero,
                  card_insert_of_notMem (by simp [Fin.ext_iff]),
                  card_insert_of_notMem (by simp [Fin.ext_iff]), card_singleton]
              · simp only [ite_true] at he_le
                have he1 : e = 1 := by omega
                rw [ite_eq_right he0, he1,
                  card_insert_of_notMem (by simp [Fin.ext_iff]), card_singleton]
          have hStric : Stri.card = 4 * t := by
            have hbij : Stri.card = (univ : Finset (Fin (4 * t))).card := by
              refine card_bij (fun x hx => ⟨(x.val - b) / 3, by have := (mem_filter.mp hx).2; omega⟩) ?_ ?_ ?_
              · intro _ _; exact mem_univ _
              · intro x hx y hy heq
                have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2
                have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)
              · intro k _
                refine ⟨⟨b + 3 * k.val, by omega⟩,
                  mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩,
                  Fin.ext (by dsimp only; omega)⟩
            simpa using hbij
          have hSsufc : Ssuf.card = 2 * R := by
            have hbij : Ssuf.card = (univ : Finset (Fin (2 * R))).card := by
              refine card_bij (fun x hx => ⟨(x.val - b - 12 * t) / 2, by have := (mem_filter.mp hx).2; omega⟩) ?_ ?_ ?_
              · intro _ _; exact mem_univ _
              · intro x hx y hy heq
                have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2
                have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)
              · intro k _
                refine ⟨⟨b + 12 * t + 2 * k.val, by omega⟩,
                  mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
                  Fin.ext (by dsimp only; omega)⟩
            simpa using hbij
          rw [hS6c, hStric, hSsufc]
        have hle := indep_card_le_maxIndep hI0_ind
        change I0.card ≤ f ⟨0, Nat.zero_lt_succ R⟩ at hle
        cases η <;> simp_all [b, target, D₀, e, l, R] <;> omega
      have hend : f ⟨R, Nat.lt_succ_self R⟩ ≤ target := by
        have hGR : Graph (cycleMatchingGraph (canonPos r η) (M_j ⟨R, Nat.lt_succ_self R⟩)) :=
          (cycleMatchingGraph_props (by omega : 3 ≤ n) (canonPos r η) _
            (canonPos_cycle_proper (by omega : 1 ≤ r)) (hval_j ⟨R, Nat.lt_succ_self R⟩)).1
        obtain ⟨I, hI, hIc⟩ := exists_maxIndep hGR
        have hpref := varMatchPerm_prefix_indep_le (by omega) ht_le he_le σ₁ σ₂
          (switchMatch h ⟨R, Nat.lt_succ_self R⟩) (switchMatch_inv h ⟨R, Nat.lt_succ_self R⟩) I hI
        let I_suf : Finset (Fin (4 * R)) :=
          univ.filter fun x => canonPos r η ⟨b + 12 * t + x.val, by omega⟩ ∈ I
        have hI_split : I.card =
            #{v ∈ I | 0 ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < b} +
            #{v ∈ I | b ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < b + 12 * t} +
            I_suf.card := by
          have hsuf_eq : I_suf.card =
              #{v ∈ I | b + 12 * t ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < n} := by
            refine card_bij (fun x _ => canonPos r η ⟨b + 12 * t + x.val, by omega⟩) ?_ ?_ ?_
            · intro x hx
              refine mem_filter.mpr ⟨(mem_filter.mp hx).2, ?_, ?_⟩ <;>
                (rw [Equiv.symm_apply_apply]; dsimp only; omega)
            · intro x _ y _ heq
              have := congrArg Fin.val ((canonPos r η).injective heq); dsimp only at this
              exact Fin.ext (by omega)
            · intro v hv
              obtain ⟨hvI, hlo, hhi⟩ := mem_filter.mp hv
              refine ⟨⟨((canonPos r η).symm v).val - b - 12 * t, by omega⟩,
                mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
              · convert hvI using 1
                have heq : (⟨b + 12 * t + (((canonPos r η).symm v).val - b - 12 * t), by omega⟩ : Fin n) =
                    (canonPos r η).symm v := Fin.ext (by dsimp only; omega)
                rw [heq, Equiv.apply_symm_apply]
              · have heq : (⟨b + 12 * t + (((canonPos r η).symm v).val - b - 12 * t), by omega⟩ : Fin n) =
                    (canonPos r η).symm v := Fin.ext (by dsimp only; omega)
                rw [heq, Equiv.apply_symm_apply]
          rw [hsuf_eq]
          let A1 := {v ∈ I | 0 ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < b}
          let A2 := {v ∈ I | b ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < b + 12 * t}
          let A3 := {v ∈ I | b + 12 * t ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < n}
          have hd12 : Disjoint A1 A2 := disjoint_left.mpr fun v h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have hd123 : Disjoint (A1 ∪ A2) A3 := disjoint_left.mpr fun v h1 h2 => by
            have h2' := (mem_filter.mp h2).2
            rcases mem_union.mp h1 with h1 | h1 <;> (have := (mem_filter.mp h1).2; omega)
          rw [← card_union_of_disjoint hd12, ← card_union_of_disjoint hd123]
          congr 1; ext v; simp only [A1, A2, A3, mem_union, mem_filter]
          constructor
          · intro hv
            have hlt := ((canonPos r η).symm v).isLt
            by_cases h1 : ((canonPos r η).symm v).val < b
            · left; left; exact ⟨hv, Nat.zero_le _, h1⟩
            · by_cases h2 : ((canonPos r η).symm v).val < b + 12 * t
              · left; right; exact ⟨hv, by omega, h2⟩
              · right; exact ⟨hv, by omega, hlt⟩
          · rintro ((⟨hv, _, _⟩ | ⟨hv, _, _⟩) | ⟨hv, _, _⟩) <;> exact hv
        have hsuf_le : I_suf.card ≤ 2 * R - l := by
          by_contra hgt
          push Not at hgt
          let J0 : Finset (Fin (4 * R)) := I_suf.erase ⟨0, by omega⟩
          have hJ0_card : 2 * R - l ≤ J0.card := by
            dsimp only [J0]
            by_cases h0 : (⟨0, by omega⟩ : Fin (4 * R)) ∈ I_suf
            · have := card_erase_add_one h0; omega
            · rw [erase_eq_of_notMem h0]; omega
          obtain ⟨J, hJJ0, hJcard⟩ := exists_subset_card_eq hJ0_card
          have hJsub : J ⊆ I_suf := hJJ0.trans (erase_subset _ _)
          have hJcyc : CycleIndep R J := by
            intro x ⟨hxJ, hx1J⟩
            by_cases hwrap : x.val + 1 < 4 * R
            · have hxI : canonPos r η ⟨b + 12 * t + x.val, by omega⟩ ∈ I :=
                (mem_filter.mp (hJsub hxJ)).2
              have hx1I : canonPos r η ⟨b + 12 * t + x.val + 1, by omega⟩ ∈ I := by
                have := (mem_filter.mp (hJsub hx1J)).2
                convert this using 2; exact Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt hwrap]; omega)
              have he_mem : cycleEdge (canonPos r η) ⟨b + 12 * t + x.val, by omega⟩ ∈
                  cycleMatchingGraph (canonPos r η) (M_j ⟨R, Nat.lt_succ_self R⟩) :=
                mem_union_left _ (mem_image_of_mem _ (mem_univ _))
              refine hI _ he_mem (insert_subset_iff.mpr ⟨hxI, singleton_subset_iff.mpr ?_⟩)
              convert hx1I using 2
              exact Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega : b + 12 * t + x.val + 1 < n)])
            · have h0mem : (⟨0, by omega⟩ : Fin (4 * R)) ∈ J := by
                convert hx1J using 1
                exact Fin.ext (by dsimp only; rw [show x.val + 1 = 4 * R by omega, Nat.mod_self])
              exact (notMem_erase _ _) (hJJ0 h0mem)
          have hJav : ∀ x ∈ J, switchMatch h ⟨R, Nat.lt_succ_self R⟩ x ∉ J := by
            intro x hxJ hmxJ
            have hxI := (mem_filter.mp (hJsub hxJ)).2
            have hmxI := (mem_filter.mp (hJsub hmxJ)).2
            let i : Fin n := ⟨b + 12 * t + x.val, by omega⟩
            have hsig : M_j ⟨R, Nat.lt_succ_self R⟩ i =
                ⟨b + 12 * t + (switchMatch h ⟨R, Nat.lt_succ_self R⟩ x).val, by omega⟩ := by
              apply Fin.ext
              have hsuf := varMatchFun_suf (η := η) e ht_le σ₁ σ₂ (switchMatch h ⟨R, Nat.lt_succ_self R⟩) i
                (by dsimp only [i, b]; omega) (by dsimp only [i, b]; omega)
              dsimp only at hsuf
              have hb_eq' : (if η then 6 else 0) = b := rfl
              simp only [hb_eq'] at hsuf
              change (varMatchFun r η e t ht_le σ₁ σ₂ _ i).val = _
              rw [hsuf]
              have hx : (⟨i.val - b - 12 * t, by omega⟩ : Fin (4 * R)) = x := Fin.ext (by dsimp only [i]; omega)
              rw [hx]
            have he_mem : matchEdge (canonPos r η) (M_j ⟨R, Nat.lt_succ_self R⟩) i ∈
                cycleMatchingGraph (canonPos r η) (M_j ⟨R, Nat.lt_succ_self R⟩) :=
              mem_union_right _ (mem_image_of_mem _ (mem_univ i))
            exact hI _ he_mem (insert_subset_iff.mpr ⟨hxI, singleton_subset_iff.mpr (by rw [hsig]; exact hmxI)⟩)
          exact hnoBad ⟨J, hJcyc, hJcard, hJav⟩
        change I.card = f ⟨R, Nat.lt_succ_self R⟩ at hIc
        rw [← hIc, hI_split]
        cases η <;> simp_all [b, target, D₀, e, l, R] <;> omega
      have hstep : ∀ j : Fin R, f ⟨j.val, by omega⟩ ≤ f ⟨j.val + 1, by omega⟩ + 1 := by
        intro j
        have hGj : Graph (cycleMatchingGraph (canonPos r η) (M_j ⟨j.val, by omega⟩)) :=
          (cycleMatchingGraph_props (by omega : 3 ≤ n) (canonPos r η) _
            (canonPos_cycle_proper (by omega : 1 ≤ r)) (hval_j ⟨j.val, by omega⟩)).1
        have hGj1 : Graph (cycleMatchingGraph (canonPos r η) (M_j ⟨j.val + 1, by omega⟩)) :=
          (cycleMatchingGraph_props (by omega : 3 ≤ n) (canonPos r η) _
            (canonPos_cycle_proper (by omega : 1 ≤ r)) (hval_j ⟨j.val + 1, by omega⟩)).1
        obtain ⟨I, hI, hIc⟩ := exists_maxIndep hGj
        let emb : Fin (4 * R) ↪ Vertex r η :=
          ⟨fun x => canonPos r η ⟨b + 12 * t + x.val, by omega⟩, fun x y hxy =>
            Fin.ext (by have := congrArg Fin.val ((canonPos r η).injective hxy); dsimp only at this; omega)⟩
        let E0 : Vertex r η → Vertex r η → Prop := fun u v =>
          u ≠ v ∧ ∃ e' ∈ cycleMatchingGraph (canonPos r η) (M_j ⟨j.val + 1, by omega⟩),
            u ∈ e' ∧ v ∈ e' ∧
            (∀ x : Fin (4 * R), e' ≠ {emb x, emb (switchMatch h ⟨j.val + 1, by omega⟩ x)})
        have hI0 : ∀ u ∈ I, ∀ v ∈ I, ¬ E0 u v := by
          intro u hu v hv hE0
          rcases hE0 with ⟨huv, edge, hedge, hue, hve, hnot_suf⟩
          have hedge_j : edge ∈ cycleMatchingGraph (canonPos r η) (M_j ⟨j.val, by omega⟩) := by
            rcases mem_union.mp hedge with hc | hm
            · exact Finset.mem_union_left (univ.image (matchEdge (canonPos r η) (M_j ⟨j.val, by omega⟩))) hc
            · rcases mem_image.mp hm with ⟨i, _, rfl⟩
              by_cases hsuf : b + 12 * t ≤ i.val
              · let x : Fin (4 * R) := ⟨i.val - b - 12 * t, by omega⟩
                exfalso
                refine hnot_suf x ?_
                have hi_eq : i = ⟨b + 12 * t + x.val, by omega⟩ := Fin.ext (by dsimp only [x]; omega)
                have hsig_eq : M_j ⟨j.val + 1, by omega⟩ i =
                    ⟨b + 12 * t + (switchMatch h ⟨j.val + 1, by omega⟩ x).val, by omega⟩ := by
                  apply Fin.ext
                  have hb_eq' : (if η then 6 else 0) = b := rfl
                  have hsuf' := varMatchFun_suf (η := η) e ht_le σ₁ σ₂ (switchMatch h ⟨j.val + 1, by omega⟩) i
                    (by change ¬ i.val < b; omega) (by change ¬ i.val - b < 12 * t; omega)
                  dsimp only at hsuf'
                  simp only [hb_eq'] at hsuf'
                  change (varMatchFun r η e t ht_le σ₁ σ₂ _ i).val = _
                  rw [hsuf']
                have hL : matchEdge (canonPos r η) (M_j ⟨j.val + 1, by omega⟩) i =
                    {canonPos r η i, canonPos r η (M_j ⟨j.val + 1, by omega⟩ i)} := rfl
                have hR : ({emb x, emb (switchMatch h ⟨j.val + 1, by omega⟩ x)} : Finset (Vertex r η)) =
                    {canonPos r η ⟨b + 12 * t + x.val, by omega⟩,
                     canonPos r η ⟨b + 12 * t + (switchMatch h ⟨j.val + 1, by omega⟩ x).val, by omega⟩} := rfl
                rw [hL, hR]
                congr 1
                · exact congrArg (canonPos r η) hi_eq
                · exact congrArg (fun v => ({v} : Finset (Vertex r η))) (congrArg (canonPos r η) hsig_eq)
              · refine mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, ?_⟩)
                have hsame : M_j ⟨j.val, by omega⟩ i = M_j ⟨j.val + 1, by omega⟩ i := by
                  apply Fin.ext
                  change (varMatchFun r η e t ht_le σ₁ σ₂ _ i).val = (varMatchFun r η e t ht_le σ₁ σ₂ _ i).val
                  by_cases h1 : i.val < b
                  · rw [varMatchFun_six (η := η) e ht_le _ _ _ i h1, varMatchFun_six (η := η) e ht_le _ _ _ i h1]
                  · rw [varMatchFun_tri (η := η) e ht_le _ _ _ i (by change ¬ i.val < b; exact h1) (by change i.val - b < 12 * t; omega),
                        varMatchFun_tri (η := η) e ht_le _ _ _ i (by change ¬ i.val < b; exact h1) (by change i.val - b < 12 * t; omega)]
                simp only [matchEdge, hsame]
          have hcard2 : edge.card = 2 := hGj edge hedge_j
          have hedge_uv : edge = {u, v} :=
            (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hue, singleton_subset_iff.mpr hve⟩)
              (by rw [card_pair huv, hcard2])).symm
          exact hI edge hedge_j (by rw [hedge_uv]; exact insert_subset_iff.mpr ⟨hu, singleton_subset_iff.mpr hv⟩)
        have hIm : ∀ x : Fin (4 * R), emb x ∈ I →
            emb (switchMatch h ⟨j.val, by omega⟩ x) ∉ I := by
          intro x hx hmx
          let i : Fin n := ⟨b + 12 * t + x.val, by omega⟩
          have hsig : M_j ⟨j.val, by omega⟩ i =
              ⟨b + 12 * t + (switchMatch h ⟨j.val, by omega⟩ x).val, by omega⟩ := by
            apply Fin.ext
            have hsuf := varMatchFun_suf (η := η) e ht_le σ₁ σ₂ (switchMatch h ⟨j.val, by omega⟩) i
              (by dsimp only [i, b]; omega) (by dsimp only [i, b]; omega)
            dsimp only at hsuf
            have hb_eq' : (if η then 6 else 0) = b := rfl
            simp only [hb_eq'] at hsuf
            change (varMatchFun r η e t ht_le σ₁ σ₂ _ i).val = _
            rw [hsuf]
            have hx' : (⟨i.val - b - 12 * t, by omega⟩ : Fin (4 * R)) = x := Fin.ext (by dsimp only [i]; omega)
            rw [hx']
          have he_mem : matchEdge (canonPos r η) (M_j ⟨j.val, by omega⟩) i ∈
              cycleMatchingGraph (canonPos r η) (M_j ⟨j.val, by omega⟩) :=
            mem_union_right _ (mem_image_of_mem _ (mem_univ i))
          exact hI _ he_mem (insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr (by rw [hsig]; exact hmx)⟩)
        obtain ⟨I', _, hcard_le, hI'0, hI'm⟩ := switchMatch_step_indep E0 emb h j I hI0 hIm
        have hI'_ind : Indep (cycleMatchingGraph (canonPos r η) (M_j ⟨j.val + 1, by omega⟩)) I' := by
          intro edge hedge hsub
          by_cases hsuf : ∃ x : Fin (4 * R), edge = {emb x, emb (switchMatch h ⟨j.val + 1, by omega⟩ x)}
          · rcases hsuf with ⟨x, rfl⟩
            exact hI'm x (hsub (mem_insert_self _ _)) (hsub (mem_insert_of_mem (mem_singleton_self _)))
          · push Not at hsuf
            obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (hGj1 edge hedge)
            exact hI'0 u (hsub (mem_insert_self _ _)) v (hsub (mem_insert_of_mem (mem_singleton_self _)))
              ⟨huv, {u, v}, hedge, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _), hsuf⟩
        have hle := indep_card_le_maxIndep hI'_ind
        change I'.card ≤ f ⟨j.val + 1, by omega⟩ at hle
        change I.card = f ⟨j.val, by omega⟩ at hIc
        rw [← hIc]; omega
      obtain ⟨jstar, hjstar⟩ := discrete_ivt f target hstart hend hstep
      refine ⟨jstar, hval_j jstar, ?_⟩
      have hGstar : Graph (cycleMatchingGraph (canonPos r η) (M_j jstar)) :=
        (cycleMatchingGraph_props (by omega : 3 ≤ n) (canonPos r η) _
          (canonPos_cycle_proper (by omega : 1 ≤ r)) (hval_j jstar)).1
      rw [exactCover_iff_sub_maxIndep hGstar, card_vertex r η]
      change n - f jstar = 2 * r + (if η then 3 else 0) + d
      rw [hjstar]; cases η <;> simp_all [n, b, target] <;> omega
    choose jstar hjstar_val hjstar_cov using hexists_j
    let Triple := (univ : Finset (Equiv.Perm (Fin t))) ×ˢ (univ : Finset (Equiv.Perm (Fin t))) ×ˢ GoodH
    let mkM (p : Equiv.Perm (Fin t) × Equiv.Perm (Fin t) × SwitchHist R) : Equiv.Perm (Fin n) :=
      if hp : p.2.2 ∈ GoodH then
        varMatchPerm e ht_le p.1 p.2.1 (switchMatch p.2.2 (jstar p.1 p.2.1 p.2.2 hp))
          (switchMatch_inv p.2.2 (jstar p.1 p.2.1 p.2.2 hp))
      else 1
    let M_set : Finset (Equiv.Perm (Fin n)) := Triple.image mkM
    have hM_props : ∀ M ∈ M_set, ValidMatching (canonPos r η) M ∧
        ExactCover (cycleMatchingGraph (canonPos r η) M) (2 * r + (if η then 3 else 0) + d) := by
      intro M hM
      rcases mem_image.mp hM with ⟨⟨σ₁, σ₂, h⟩, hp, rfl⟩
      have hh : h ∈ GoodH := (mem_product.mp (mem_product.mp hp).2).2
      simp only [mkM, dite_eq_left hh]
      exact ⟨hjstar_val σ₁ σ₂ h hh, hjstar_cov σ₁ σ₂ h hh⟩
    have hmkM_fib : ∀ M ∈ M_set, #{p ∈ Triple | mkM p = M} ≤ (R + 1) * (R.factorial) ^ 2 := by
      intro M hM
      rcases mem_image.mp hM with ⟨⟨σ₁₀, σ₂₀, h₀⟩, hp₀, rfl⟩
      have hh₀ : h₀ ∈ GoodH := (mem_product.mp (mem_product.mp hp₀).2).2
      let M_suf0 : Fin (4 * R) → Fin (4 * R) := switchMatch h₀ (jstar σ₁₀ σ₂₀ h₀ hh₀)
      have hsub_fib : {p ∈ Triple | mkM p = mkM (σ₁₀, σ₂₀, h₀)} ⊆
          (univ : Finset (Fin (R + 1))).biUnion fun j =>
            (univ.filter fun h : SwitchHist R => switchMatch h j = M_suf0).image
              fun h => (σ₁₀, σ₂₀, h) := by
        intro ⟨σ₁, σ₂, h⟩ hp
        obtain ⟨hpT, hMeq⟩ := mem_filter.mp hp
        have hh : h ∈ GoodH := (mem_product.mp (mem_product.mp hpT).2).2
        simp only [mkM, dite_eq_left hh, dite_eq_left hh₀] at hMeq
        have hfeq : (varMatchPerm (η := η) e ht_le σ₁ σ₂ (switchMatch h (jstar σ₁ σ₂ h hh))
            (switchMatch_inv h (jstar σ₁ σ₂ h hh)) : Fin n → Fin n) =
            (varMatchPerm (η := η) e ht_le σ₁₀ σ₂₀ (switchMatch h₀ (jstar σ₁₀ σ₂₀ h₀ hh₀))
            (switchMatch_inv h₀ (jstar σ₁₀ σ₂₀ h₀ hh₀)) : Fin n → Fin n) := congrArg DFunLike.coe hMeq
        have hb_eq' : (if η then 6 else 0) = b := rfl
        have hσ1 : σ₁ = σ₁₀ := by
          ext g
          have hval := congrArg Fin.val (congrFun hfeq ⟨b + 12 * g.val + 1, by omega⟩)
          have hL := varMatchFun_tri (η := η) e ht_le σ₁ σ₂ (switchMatch h (jstar σ₁ σ₂ h hh))
            ⟨b + 12 * g.val + 1, by omega⟩ (by dsimp only [b]; omega) (by dsimp only [b]; omega)
          have hR := varMatchFun_tri (η := η) e ht_le σ₁₀ σ₂₀ (switchMatch h₀ (jstar σ₁₀ σ₂₀ h₀ hh₀))
            ⟨b + 12 * g.val + 1, by omega⟩ (by dsimp only [b]; omega) (by dsimp only [b]; omega)
          dsimp only at hL hR; simp only [hb_eq'] at hL hR
          have hm : (b + 12 * g.val + 1 - b) % 12 = 1 := by omega
          have hd : (b + 12 * g.val + 1 - b) / 12 = g.val := by omega
          simp only [hm, hd, Fin.eta] at hL hR
          change (varMatchFun r η e t ht_le σ₁ σ₂ _ _).val = (varMatchFun r η e t ht_le σ₁₀ σ₂₀ _ _).val at hval
          rw [hL, hR] at hval
          have h12 := Nat.add_left_cancel (Nat.add_right_cancel hval)
          omega
        have hσ2 : σ₂ = σ₂₀ := by
          ext g
          have hval := congrArg Fin.val (congrFun hfeq ⟨b + 12 * g.val + 7, by omega⟩)
          have hL := varMatchFun_tri (η := η) e ht_le σ₁ σ₂ (switchMatch h (jstar σ₁ σ₂ h hh))
            ⟨b + 12 * g.val + 7, by omega⟩ (by dsimp only [b]; omega) (by dsimp only [b]; omega)
          have hR := varMatchFun_tri (η := η) e ht_le σ₁₀ σ₂₀ (switchMatch h₀ (jstar σ₁₀ σ₂₀ h₀ hh₀))
            ⟨b + 12 * g.val + 7, by omega⟩ (by dsimp only [b]; omega) (by dsimp only [b]; omega)
          dsimp only at hL hR; simp only [hb_eq'] at hL hR
          have hm : (b + 12 * g.val + 7 - b) % 12 = 7 := by omega
          have hd : (b + 12 * g.val + 7 - b) / 12 = g.val := by omega
          simp only [hm, hd, Fin.eta] at hL hR
          change (varMatchFun r η e t ht_le σ₁ σ₂ _ _).val = (varMatchFun r η e t ht_le σ₁₀ σ₂₀ _ _).val at hval
          rw [hL, hR] at hval
          have h12 := Nat.add_left_cancel (Nat.add_right_cancel hval)
          omega
        have hMsuf : switchMatch h (jstar σ₁ σ₂ h hh) = M_suf0 := by
          funext x
          have hval := congrArg Fin.val (congrFun hfeq ⟨b + 12 * t + x.val, by omega⟩)
          have hL := varMatchFun_suf (η := η) e ht_le σ₁ σ₂ (switchMatch h (jstar σ₁ σ₂ h hh))
            ⟨b + 12 * t + x.val, by omega⟩ (by dsimp only [b]; omega) (by dsimp only [b]; omega)
          have hR := varMatchFun_suf (η := η) e ht_le σ₁₀ σ₂₀ (switchMatch h₀ (jstar σ₁₀ σ₂₀ h₀ hh₀))
            ⟨b + 12 * t + x.val, by omega⟩ (by dsimp only [b]; omega) (by dsimp only [b]; omega)
          dsimp only at hL hR
          have hx : (⟨b + 12 * t + x.val - (if η then 6 else 0) - 12 * t, by omega⟩ : Fin (4 * R)) = x :=
            Fin.ext (by dsimp only [b]; omega)
          rw [hx] at hL hR
          change (varMatchFun r η e t ht_le σ₁ σ₂ _ _).val = (varMatchFun r η e t ht_le σ₁₀ σ₂₀ _ _).val at hval
          rw [hL, hR] at hval
          exact Fin.ext (by dsimp only [M_suf0]; omega)
        refine mem_biUnion.mpr ⟨jstar σ₁ σ₂ h hh, mem_univ _,
          mem_image.mpr ⟨h, mem_filter.mpr ⟨mem_univ _, hMsuf⟩, by rw [hσ1, hσ2]⟩⟩
      calc #{p ∈ Triple | mkM p = mkM (σ₁₀, σ₂₀, h₀)}
          ≤ ∑ j : Fin (R + 1),
              ((univ.filter fun h : SwitchHist R => switchMatch h j = M_suf0).image
                fun h => (σ₁₀, σ₂₀, h)).card :=
            (card_le_card hsub_fib).trans card_biUnion_le
        _ ≤ ∑ j : Fin (R + 1), #{h : SwitchHist R | switchMatch h j = M_suf0} :=
            sum_le_sum fun j _ => card_image_le
        _ ≤ ∑ _j : Fin (R + 1), (R.factorial) ^ 2 :=
            sum_le_sum fun j _ => switchMatch_mult_le M_suf0 j
        _ = (R + 1) * (R.factorial) ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hM_card : (t.factorial) ^ 2 * (R.factorial) ^ 4 ≤
        18 * (R + 1) * (R.factorial) ^ 2 * M_set.card := by
      have hTcard : Triple.card = (t.factorial) ^ 2 * GoodH.card := by
        dsimp only [Triple]
        rw [card_product, card_product, card_univ, Fintype.card_perm, Fintype.card_fin, sq, mul_assoc]
      have hfib_sum : Triple.card ≤ M_set.card * ((R + 1) * (R.factorial) ^ 2) := by
        calc Triple.card = ∑ M ∈ M_set, #{p ∈ Triple | mkM p = M} :=
              card_eq_sum_card_fiberwise (fun p hp => mem_image_of_mem mkM hp)
          _ ≤ ∑ _M ∈ M_set, (R + 1) * (R.factorial) ^ 2 := sum_le_sum hmkM_fib
          _ = M_set.card * ((R + 1) * (R.factorial) ^ 2) := by rw [sum_const, smul_eq_mul]
      have h1 : (t.factorial) ^ 2 * (R.factorial) ^ 4 ≤ 18 * Triple.card := by
        rw [hTcard]; nlinarith [hGoodH_card]
      nlinarith
    have hM_card' : (t.factorial) ^ 2 * (R.factorial) ^ 2 ≤ 18 * (R + 1) * M_set.card := by
      have hRf2 : 0 < (R.factorial) ^ 2 := by positivity
      have h1 : (t.factorial) ^ 2 * (R.factorial) ^ 2 * (R.factorial) ^ 2 ≤
          18 * (R + 1) * M_set.card * (R.factorial) ^ 2 := by
        calc (t.factorial) ^ 2 * (R.factorial) ^ 2 * (R.factorial) ^ 2
            = (t.factorial) ^ 2 * (R.factorial) ^ 4 := by ring
          _ ≤ 18 * (R + 1) * (R.factorial) ^ 2 * M_set.card := hM_card
          _ = 18 * (R + 1) * M_set.card * (R.factorial) ^ 2 := by ring
      exact Nat.le_of_mul_le_mul_right h1 hRf2
    have hY_nat : (r.factorial) ^ 4 * (t.factorial) ^ 2 * (R.factorial) ^ 2 ≤
        18 * (R + 1) * (3 * n * 2 ^ n) * (familyY r η d).card := by
      have hl := hlift M_set hM_props
      calc (r.factorial) ^ 4 * (t.factorial) ^ 2 * (R.factorial) ^ 2
          = (r.factorial) ^ 4 * ((t.factorial) ^ 2 * (R.factorial) ^ 2) := by ring
        _ ≤ (r.factorial) ^ 4 * (18 * (R + 1) * M_set.card) := Nat.mul_le_mul_left _ hM_card'
        _ = 18 * (R + 1) * ((r.factorial) ^ 4 * M_set.card) := by ring
        _ ≤ 18 * (R + 1) * (3 * n * 2 ^ n * (familyY r η d).card) := Nat.mul_le_mul_left _ hl
        _ = 18 * (R + 1) * (3 * n * 2 ^ n) * (familyY r η d).card := by ring
    have hY_pos : 0 < (familyY r η d).card := by
      by_contra h0
      have h0' : (familyY r η d).card = 0 := by omega
      rw [h0', mul_zero] at hY_nat
      have : 0 < (r.factorial) ^ 4 * (t.factorial) ^ 2 * (R.factorial) ^ 2 := by positivity
      omega
    have hlog_nat : 4 * Real.log (r.factorial : ℝ) + 2 * Real.log (t.factorial : ℝ) +
        2 * Real.log (R.factorial : ℝ) ≤
        Real.log (18 * (R + 1 : ℝ) * (3 * (n : ℝ) * (2 : ℝ) ^ n)) +
        Real.log ((familyY r η d).card : ℝ) := by
      generalize hYc : (familyY r η d).card = Yc at hY_nat hY_pos ⊢
      have hreal : ((r.factorial : ℝ) ^ 4 * (t.factorial : ℝ) ^ 2 * (R.factorial : ℝ) ^ 2) ≤
          (18 * (R + 1 : ℝ) * (3 * (n : ℝ) * (2 : ℝ) ^ n)) * (Yc : ℝ) := by
        exact_mod_cast hY_nat
      have h1 := Real.log_le_log (by positivity) hreal
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow] at h1
      push_cast at h1; linarith
    have hfac_r := log_factorial_ge r n (by omega)
    have hfac_t := log_factorial_ge t n (by omega)
    have hfac_R := log_factorial_ge R n (by omega)
    have hcoef : B_bound n d - 15 ≤ (4 * r + 2 * t + 2 * R : ℝ) := by
      unfold B_bound
      have h4r : (4 * r + 2 * t + 2 * R : ℝ) = 6 * (r : ℝ) - 4 * (t : ℝ) := by
        have : (R : ℝ) = (r : ℝ) - 3 * (t : ℝ) := by
          rw [Nat.cast_sub ht_le]; push_cast; ring
        linarith
      rw [h4r]
      have hn_eq : (n : ℝ) ≤ 4 * (r : ℝ) + 6 := by
        have : n ≤ 4 * r + 6 := by omega
        exact_mod_cast this
      have hn_ge4 : 4 * (r : ℝ) ≤ (n : ℝ) := by
        have : 4 * r ≤ n := by omega
        exact_mod_cast this
      have hd_D0 : (D₀ : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.sub_le d e)
      have hd_D0' : (d : ℝ) ≤ (D₀ : ℝ) + 1 := by
        have : d ≤ D₀ + 1 := by
          cases η
          · simp [e, D₀]
          · simp [e, D₀]; omega
        exact_mod_cast this
      by_cases h0 : 25 * D₀ ≤ 4 * r
      · have ht0 : (t : ℝ) = 0 := by simp [t, t_raw, h0]
        rw [ht0, mul_zero, sub_zero]
        have hmax_nn : (0 : ℝ) ≤ max (0 : ℝ) ((d : ℝ) - (n : ℝ) / 25) := le_max_left _ _
        linarith
      · have ht_le' : (t : ℝ) ≤ (25 * (D₀ : ℝ) - 4 * (r : ℝ)) / 38 + 1 := by
          have h1 : 38 * t ≤ 25 * D₀ - 4 * r + 37 := by
            have ht_def : t = (25 * D₀ - 4 * r + 37) / 38 := by simp [t, t_raw, h0]
            rw [ht_def]; exact Nat.mul_div_le _ 38
          have h2 : (38 : ℝ) * t ≤ (25 * (D₀ : ℝ) - 4 * (r : ℝ)) + 37 := by
            have h3 : 4 * r ≤ 25 * D₀ := by omega
            have h4 : ((25 * D₀ - 4 * r + 37 : ℕ) : ℝ) = 25 * (D₀ : ℝ) - 4 * (r : ℝ) + 37 := by
              rw [Nat.cast_add, Nat.cast_sub h3]; push_cast; ring
            have h5 : ((38 * t : ℕ) : ℝ) ≤ ((25 * D₀ - 4 * r + 37 : ℕ) : ℝ) := by exact_mod_cast h1
            rw [h4] at h5; push_cast at h5; linarith
          linarith
        have hmax_ge : (d : ℝ) - (n : ℝ) / 25 ≤ max (0 : ℝ) ((d : ℝ) - (n : ℝ) / 25) := le_max_right _ _
        linarith [hn_eq, hn_ge4, hd_D0, ht_le', hmax_ge]
    have hover : Real.log (18 * (R + 1 : ℝ) * (3 * (n : ℝ) * (2 : ℝ) ^ n)) ≤ 4 * (n : ℝ) := by
      have hRn : (R + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : R + 1 ≤ n)
      have h1 : 18 * (R + 1 : ℝ) * (3 * (n : ℝ) * (2 : ℝ) ^ n) ≤ 54 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by
        have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
        have h3 : 18 * (R + 1 : ℝ) * (3 * (n : ℝ)) ≤ 54 * (n : ℝ) ^ 2 := by nlinarith
        calc 18 * (R + 1 : ℝ) * (3 * (n : ℝ) * (2 : ℝ) ^ n)
            = (18 * (R + 1 : ℝ) * (3 * (n : ℝ))) * (2 : ℝ) ^ n := by ring
          _ ≤ (54 * (n : ℝ) ^ 2) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right h3 h2p
      have h2 := Real.log_le_log (by positivity) h1
      have hRlog : Real.log (54 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) =
          Real.log 54 + 2 * Real.log n + (n : ℝ) * Real.log 2 := by
        rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.log_pow]
        push_cast; ring
      rw [hRlog] at h2
      have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn_ge
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlog54' : Real.log 54 ≤ 7 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 54 / 16)
        have h16 : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
        rw [Real.log_div (by norm_num) (by norm_num), h16] at this; linarith
      have h2logn : 2 * Real.log n ≤ n := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 4)
        rw [Real.log_div hnpos.ne' (by norm_num)] at this
        have h4 : Real.log 4 ≤ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith
        linarith
      have hlog2_mul : (n : ℝ) * Real.log 2 ≤ n := mul_le_of_le_one_right hnpos.le hlog2
      linarith [h2, hlog54', h2logn, hlog2_mul, hn16]
    have hlog_final : B_bound n d * Real.log n - 30 * (n : ℝ) ≤ Real.log ((familyY r η d).card : ℝ) := by
      have hlogn_le_n : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos hnpos]
      have hsum_fac : (4 * r + 2 * t + 2 * R : ℝ) * Real.log n - 8 * (n : ℝ) ≤
          4 * Real.log (r.factorial : ℝ) + 2 * Real.log (t.factorial : ℝ) +
          2 * Real.log (R.factorial : ℝ) := by linarith
      have hB_mul : (B_bound n d - 15) * Real.log n ≤ (4 * r + 2 * t + 2 * R : ℝ) * Real.log n :=
        mul_le_mul_of_nonneg_right hcoef hlogn_pos.le
      linarith [hlog_nat, hsum_fac, hB_mul, hover, hlogn_le_n]
    simp only [Real.logb]
    have hdiv := div_le_div_of_nonneg_right hlog_final hlog2_pos.le
    rw [sub_div, mul_div_assoc] at hdiv
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at this; linarith
    have h30 : 30 * (n : ℝ) / Real.log 2 ≤ 80050 * (n : ℝ) := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith
    linarith
  · -- Regime 2 (cutoff): `r < 3 * t_raw + 30000`. Use `exactParams r η d` and vary centre bijections.
    rcases hpar_eq : exactParams r η d with ⟨e', t', h', s'⟩
    have hspec := exactParams_spec hr (by omega : d ≤ n / 6)
    rw [hpar_eq] at hspec
    obtain ⟨he'1, he'2, hsum', hD0', hs'⟩ := hspec
    have he'_eq : e' = e := by
      unfold exactParams at hpar_eq
      cases η <;> simp only [Bool.false_eq_true, ↓reduceIte, e] at hpar_eq ⊢ <;>
        split_ifs at hpar_eq <;> (simp only [Prod.mk.injEq] at hpar_eq; exact hpar_eq.1.symm)
    subst he'_eq
    have ht'le : 3 * t' ≤ r := by omega
    let R' := r - 3 * t'
    have hR'_eq : R' = 2 * h' + s' := by omega
    let exM := exactMatching hr (by omega : d ≤ n / 6)
    let M_suf (x : Fin (4 * R')) : Fin (4 * R') :=
      ⟨(exM ⟨b + 12 * t' + x.val, by omega⟩).val - b - 12 * t', by
        have hlt : (exM ⟨b + 12 * t' + x.val, by omega⟩).val < 4 * r + b :=
          (exM ⟨b + 12 * t' + x.val, by omega⟩).isLt
        have hxlt := x.isLt
        dsimp only [R'] at hxlt ⊢
        rcases hb6 with hb0 | hb0 <;> (simp only [hb0] at hlt ⊢; omega)⟩
    have hb_eq : (if η then 6 else 0) = b := rfl
    have hMsuf_ge : ∀ x : Fin (4 * R'),
        b + 12 * t' ≤ (exM ⟨b + 12 * t' + x.val, by omega⟩).val := by
      intro x
      change b + 12 * t' ≤ exactMatchFun r η d (b + 12 * t' + x.val)
      dsimp only [exactMatchFun]
      rw [hpar_eq]; simp only [hb_eq]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      split_ifs <;>
        first
        | exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        | exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hMsuf_val : ∀ x : Fin (4 * R'),
        b + 12 * t' + (M_suf x).val = (exM ⟨b + 12 * t' + x.val, by omega⟩).val := by
      intro x; dsimp only [M_suf]; have := hMsuf_ge x; omega
    have hex_val := exactMatching_valid hr (by omega : d ≤ n / 6)
    have hMinv : ∀ x, M_suf (M_suf x) = x := by
      intro x
      apply Fin.ext
      have h1 := hMsuf_val (M_suf x)
      have h2 := hMsuf_val x
      have h3 : (⟨b + 12 * t' + (M_suf x).val, by omega⟩ : Fin n) =
          exM ⟨b + 12 * t' + x.val, by omega⟩ := Fin.ext h2
      rw [h3, hex_val.involution] at h1
      dsimp only at h1; omega
    have hMprop : ∀ x, (M_suf x).val % 4 ≠ x.val % 4 := by
      intro x
      have hp := hex_val.proper_match ⟨b + 12 * t' + x.val, by omega⟩
      have h1 := hMsuf_val x
      have h2 : exM ⟨b + 12 * t' + x.val, by omega⟩ =
          ⟨b + 12 * t' + (M_suf x).val, by omega⟩ := Fin.ext h1.symm
      rw [h2] at hp
      intro heq; apply hp; apply Fin.ext
      rw [canonPos_colour, canonPos_colour]
      simp only [hb_eq, ite_eq_right (by omega : ¬ b + 12 * t' + x.val < b),
        ite_eq_right (by omega : ¬ b + 12 * t' + (M_suf x).val < b)]
      omega
    have hMcyc : ∀ x, (M_suf x).val ≠ (x.val + 1) % (4 * R') ∧
        x.val ≠ ((M_suf x).val + 1) % (4 * R') := by
      intro x
      have hnx := hex_val.no_next ⟨b + 12 * t' + x.val, by omega⟩
      have h1 := hMsuf_val x
      have hnot_wrap : ∀ y : Fin (4 * R'), y.val + 1 = 4 * R' → (M_suf y).val ≠ 0 := by
        intro y hy
        change exactMatchFun r η d (b + 12 * t' + y.val) - b - 12 * t' ≠ 0
        dsimp only [exactMatchFun]; rw [hpar_eq]; simp only [hb_eq]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        by_cases hdia : b + 12 * t' + y.val - b < 12 * t' + 8 * h'
        · rw [ite_eq_left hdia]
          have hs0 : s' = 0 := by omega
          have hh1 : 1 ≤ h' := by omega
          have hd : (b + 12 * t' + y.val - b - 12 * t') / 4 = 2 * h' - 1 := by omega
          have hm : (b + 12 * t' + y.val - b - 12 * t') % 4 = 3 := by omega
          rw [hd, hm]; norm_num; omega
        · rw [ite_eq_right hdia]
          have hs2 : 2 ≤ s' := by omega
          have hm : (b + 12 * t' + y.val - b - 12 * t' - 8 * h') % 4 = 3 := by omega
          rw [hm]; norm_num; omega
      have hnot_wrap0 : ∀ y : Fin (4 * R'), y.val = 0 → (M_suf y).val + 1 ≠ 4 * R' := by
        intro y hy heq
        have := hnot_wrap (M_suf y) heq
        rw [hMinv] at this; exact this hy
      constructor
      · by_cases hw : x.val + 1 < 4 * R'
        · rw [Nat.mod_eq_of_lt hw]
          have h1' : b + 12 * t' + (M_suf x).val = (exactMatching hr (by omega : d ≤ n / 6) ⟨b + 12 * t' + x.val, by omega⟩).val := h1
          rw [Nat.mod_eq_of_lt (by omega : b + 12 * t' + x.val + 1 < 4 * r + if η then 6 else 0)] at hnx
          omega
        · rw [show x.val + 1 = 4 * R' by omega, Nat.mod_self]
          exact hnot_wrap x (by omega)
      · by_cases hw : (M_suf x).val + 1 < 4 * R'
        · rw [Nat.mod_eq_of_lt hw]
          intro heq
          have hnx' := hex_val.no_next ⟨b + 12 * t' + (M_suf x).val, by omega⟩
          have hinv' := hMsuf_val (M_suf x)
          rw [hMinv] at hinv'
          have hinv'' : b + 12 * t' + x.val = (exactMatching hr (by omega : d ≤ n / 6) ⟨b + 12 * t' + (M_suf x).val, by omega⟩).val := hinv'
          rw [Nat.mod_eq_of_lt (by omega : b + 12 * t' + (M_suf x).val + 1 < 4 * r + if η then 6 else 0)] at hnx'
          omega
        · rw [show (M_suf x).val + 1 = 4 * R' by omega, Nat.mod_self]
          intro h0; exact hnot_wrap0 x h0 (by omega)
    have hR'_ne1 : R' = 0 ∨ 2 ≤ R' := by omega
    let mkM (p : Equiv.Perm (Fin t') × Equiv.Perm (Fin t')) : Equiv.Perm (Fin n) :=
      varMatchPerm e ht'le p.1 p.2 M_suf hMinv
    have hmkM_props : ∀ σ₁ σ₂ : Equiv.Perm (Fin t'),
        ValidMatching (canonPos r η) (mkM (σ₁, σ₂)) ∧
        ExactCover (cycleMatchingGraph (canonPos r η) (mkM (σ₁, σ₂)))
          (2 * r + (if η then 3 else 0) + d) := by
      intro σ₁ σ₂
      have hvm := varMatchPerm_valid (η := η) (e := e) (by omega) ht'le σ₁ σ₂ M_suf hMinv hMprop hMcyc hR'_ne1
      refine ⟨hvm, ?_⟩
      have hGgr := (cycleMatchingGraph_props (by omega : 3 ≤ n) (canonPos r η) _
        (canonPos_cycle_proper (by omega : 1 ≤ r)) hvm).1
      rw [exactCover_iff_sub_maxIndep hGgr, card_vertex r η]
      have hmax_le : maxIndep (cycleMatchingGraph (canonPos r η) (mkM (σ₁, σ₂))) ≤
          2 * r + (if η then 3 else 0) - d := by
        have hn_def : n = 4 * r + b := rfl
        have hb_def : b = if η then 6 else 0 := rfl
        have hsum_n : n = b + 12 * t' + 8 * h' + 4 * s' := by omega
        obtain ⟨I, hI, hIc⟩ := exists_maxIndep hGgr
        have hpref := varMatchPerm_prefix_indep_le (by omega) ht'le he_le σ₁ σ₂ M_suf hMinv I hI
        let cnt (lo hi : ℕ) := #{v ∈ I | lo ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < hi}
        have cnt_add : ∀ a c d', a ≤ c → c ≤ d' → cnt a d' = cnt a c + cnt c d' := by
          intro a c d' hac hcd
          have hdisj : Disjoint
              {v ∈ I | a ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < c}
              {v ∈ I | c ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < d'} :=
            disjoint_left.mpr fun v h1 h2 => by
              have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          dsimp only [cnt]
          rw [← card_union_of_disjoint hdisj]
          congr 1; ext v; simp only [mem_union, mem_filter]; constructor
          · rintro ⟨hv, hlo, hhi⟩; by_cases h : ((canonPos r η).symm v).val < c
            · left; exact ⟨hv, hlo, h⟩
            · right; exact ⟨hv, by omega, hhi⟩
          · rintro (⟨hv, hlo, hhi⟩ | ⟨hv, hlo, hhi⟩) <;> exact ⟨hv, by omega, by omega⟩
        have no_cyc : ∀ i : Fin n,
            ¬ (canonPos r η i ∈ I ∧ canonPos r η ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∈ I) := by
          intro i ⟨h1, h2⟩
          exact hI _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
            (insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩)
        have no_mat : ∀ i : Fin n, ¬ (canonPos r η i ∈ I ∧ canonPos r η (mkM (σ₁, σ₂) i) ∈ I) := by
          intro i ⟨h1, h2⟩
          exact hI _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
            (insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩)
        have pair_le : ∀ a, a + 2 ≤ n → cnt a (a + 2) ≤ 1 := by
          intro a ha
          refine card_le_one.mpr fun u hu v hv => ?_
          obtain ⟨huI, hulo, huhi⟩ := mem_filter.mp hu
          obtain ⟨hvI, hvlo, hvhi⟩ := mem_filter.mp hv
          by_contra hne
          have hne' : ((canonPos r η).symm u).val ≠ ((canonPos r η).symm v).val :=
            fun h => hne ((canonPos r η).symm.injective (Fin.ext h))
          have hpair : (((canonPos r η).symm u).val = a ∧ ((canonPos r η).symm v).val = a + 1) ∨
              (((canonPos r η).symm v).val = a ∧ ((canonPos r η).symm u).val = a + 1) := by omega
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hu_eq : u = canonPos r η ⟨a, by omega⟩ :=
              (canonPos r η).symm_apply_eq.mp (Fin.ext h1)
            have hv_eq : v = canonPos r η ⟨a + 1, by omega⟩ :=
              (canonPos r η).symm_apply_eq.mp (Fin.ext h2)
            exact no_cyc ⟨a, by omega⟩ ⟨hu_eq ▸ huI, by
              simpa [Nat.mod_eq_of_lt (by omega : a + 1 < n)] using hv_eq ▸ hvI⟩
          · have hv_eq : v = canonPos r η ⟨a, by omega⟩ :=
              (canonPos r η).symm_apply_eq.mp (Fin.ext h1)
            have hu_eq : u = canonPos r η ⟨a + 1, by omega⟩ :=
              (canonPos r η).symm_apply_eq.mp (Fin.ext h2)
            exact no_cyc ⟨a, by omega⟩ ⟨hv_eq ▸ hvI, by
              simpa [Nat.mod_eq_of_lt (by omega : a + 1 < n)] using hu_eq ▸ huI⟩
        have tri_le : ∀ (a : ℕ) (_ : a + 3 ≤ n), (mkM (σ₁, σ₂) ⟨a, by omega⟩).val = a + 2 → cnt a (a + 3) ≤ 1 := by
          intro a ha hsig
          refine card_le_one.mpr fun u hu v hv => ?_
          obtain ⟨huI, hulo, huhi⟩ := mem_filter.mp hu
          obtain ⟨hvI, hvlo, hvhi⟩ := mem_filter.mp hv
          by_contra hne
          have hne' : ((canonPos r η).symm u).val ≠ ((canonPos r η).symm v).val :=
            fun h => hne ((canonPos r η).symm.injective (Fin.ext h))
          have hcases : ∀ x y : Vertex r η, x ∈ I → y ∈ I →
              a ≤ ((canonPos r η).symm x).val → ((canonPos r η).symm x).val < ((canonPos r η).symm y).val →
              ((canonPos r η).symm y).val < a + 3 → False := by
            intro x y hxI hyI hlo hlt hhi
            have hxy : (((canonPos r η).symm x).val = a ∧ ((canonPos r η).symm y).val = a + 1) ∨
                (((canonPos r η).symm x).val = a + 1 ∧ ((canonPos r η).symm y).val = a + 2) ∨
                (((canonPos r η).symm x).val = a ∧ ((canonPos r η).symm y).val = a + 2) := by omega
            rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hx_eq : x = canonPos r η ⟨a, by omega⟩ :=
                (canonPos r η).symm_apply_eq.mp (Fin.ext h1)
              have hy_eq : y = canonPos r η ⟨a + 1, by omega⟩ :=
                (canonPos r η).symm_apply_eq.mp (Fin.ext h2)
              exact no_cyc ⟨a, by omega⟩ ⟨hx_eq ▸ hxI, by
                simpa [Nat.mod_eq_of_lt (by omega : a + 1 < n)] using hy_eq ▸ hyI⟩
            · have hx_eq : x = canonPos r η ⟨a + 1, by omega⟩ :=
                (canonPos r η).symm_apply_eq.mp (Fin.ext h1)
              have hy_eq : y = canonPos r η ⟨a + 2, by omega⟩ :=
                (canonPos r η).symm_apply_eq.mp (Fin.ext h2)
              exact no_cyc ⟨a + 1, by omega⟩ ⟨hx_eq ▸ hxI, by
                simpa [Nat.mod_eq_of_lt (by omega : a + 2 < n)] using hy_eq ▸ hyI⟩
            · have hx_eq : x = canonPos r η ⟨a, by omega⟩ :=
                (canonPos r η).symm_apply_eq.mp (Fin.ext h1)
              have hy_eq : y = canonPos r η ⟨a + 2, by omega⟩ :=
                (canonPos r η).symm_apply_eq.mp (Fin.ext h2)
              refine no_mat ⟨a, by omega⟩ ⟨hx_eq ▸ hxI, ?_⟩
              have hseq : mkM (σ₁, σ₂) ⟨a, by omega⟩ = ⟨a + 2, by omega⟩ := Fin.ext hsig
              rw [hseq]; exact hy_eq ▸ hyI
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · exact hcases u v huI hvI hulo hlt hvhi
          · exact hcases v u hvI huI hvlo hgt huhi
        have hdia_le : ∀ k ≤ h', cnt (b + 12 * t') (b + 12 * t' + 8 * k) ≤ 3 * k := by
          intro k
          induction k with
          | zero => intro _; simp [cnt]
          | succ k ih =>
            intro hk
            have hsp := cnt_add (b + 12 * t') (b + 12 * t' + 8 * k) (b + 12 * t' + 8 * (k + 1))
              (by omega) (by omega)
            let a := b + 12 * t' + 8 * k
            have h8 : cnt a (a + 8) ≤ 3 := by
              have hblk : ∀ (off : ℕ) (hoff : off = 0 ∨ off = 4),
                  cnt (a + off) (a + off + 4) ≤ 2 ∧
                  (cnt (a + off) (a + off + 4) = 2 →
                    canonPos r η ⟨a + off, by rcases hoff with rfl | rfl <;> omega⟩ ∈ I ∧
                    canonPos r η ⟨a + off + 3, by rcases hoff with rfl | rfl <;> omega⟩ ∈ I) := by
                intro off hoff
                have hoff4 : off ≤ 4 := by rcases hoff with rfl | rfl <;> omega
                have hR'_eq : 4 * R' = 8 * h' + 4 * s' := by dsimp only [R']; omega
                have hs0 : (mkM (σ₁, σ₂) ⟨a + off, by omega⟩).val = a + off + 2 := by
                  have h1 := hMsuf_val ⟨a + off - b - 12 * t', by omega⟩
                  have h2 : (mkM (σ₁, σ₂) ⟨a + off, by omega⟩).val =
                      (exM ⟨a + off, by omega⟩).val := by
                    change (varMatchFun r η e t' ht'le σ₁ σ₂ M_suf _).val = _
                    dsimp only [varMatchFun]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
                    have heq : (⟨b + 12 * t' + (a + off - b - 12 * t'), by omega⟩ : Fin n) =
                        ⟨a + off, by omega⟩ := Fin.ext (by dsimp only; omega)
                    exact h1.trans (congrArg (fun x => (exM x).val) heq)
                  rw [h2]; change exactMatchFun r η d (a + off) = a + off + 2
                  dsimp only [exactMatchFun]; rw [hpar_eq]; simp only [hb_eq]
                  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
                  have hm : (a + off - b - 12 * t') % 4 = 0 := by rcases hoff with rfl | rfl <;> omega
                  have hd : (a + off - b - 12 * t') / 4 = 2 * k + off / 4 := by rcases hoff with rfl | rfl <;> omega
                  rw [hm, hd]; rcases hoff with rfl | rfl <;> (norm_num; omega)
                have hs1 : (mkM (σ₁, σ₂) ⟨a + off + 1, by omega⟩).val = a + off + 3 := by
                  have h1 := hMsuf_val ⟨a + off + 1 - b - 12 * t', by omega⟩
                  have h2 : (mkM (σ₁, σ₂) ⟨a + off + 1, by omega⟩).val =
                      (exM ⟨a + off + 1, by omega⟩).val := by
                    change (varMatchFun r η e t' ht'le σ₁ σ₂ M_suf _).val = _
                    dsimp only [varMatchFun]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
                    have heq : (⟨b + 12 * t' + (a + off + 1 - b - 12 * t'), by omega⟩ : Fin n) =
                        ⟨a + off + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                    exact h1.trans (congrArg (fun x => (exM x).val) heq)
                  rw [h2]; change exactMatchFun r η d (a + off + 1) = a + off + 3
                  dsimp only [exactMatchFun]; rw [hpar_eq]; simp only [hb_eq]
                  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
                  have hm : (a + off + 1 - b - 12 * t') % 4 = 1 := by rcases hoff with rfl | rfl <;> omega
                  have hd : (a + off + 1 - b - 12 * t') / 4 = 2 * k + off / 4 := by rcases hoff with rfl | rfl <;> omega
                  rw [hm, hd]; rcases hoff with rfl | rfl <;> (norm_num; omega)
                have ht3 := tri_le (a + off) (by omega) hs0
                have hsp4 := cnt_add (a + off) (a + off + 3) (a + off + 4) (by omega) (by omega)
                have hl1 : cnt (a + off + 3) (a + off + 4) ≤ 1 := card_le_one.mpr fun u hu v hv => by
                  have := (mem_filter.mp hu).2; have := (mem_filter.mp hv).2
                  exact (canonPos r η).symm.injective (Fin.ext (by omega))
                refine ⟨by omega, fun h2 => ?_⟩
                have hlast1 : cnt (a + off + 3) (a + off + 4) = 1 := by omega
                obtain ⟨v₃, hv₃⟩ := card_pos.mp (by omega : 0 < cnt (a + off + 3) (a + off + 4))
                have hv₃_eq : v₃ = canonPos r η ⟨a + off + 3, by omega⟩ :=
                  ((canonPos r η).symm_apply_eq).mp (Fin.ext (by have := (mem_filter.mp hv₃).2; dsimp only; omega))
                have h3I : canonPos r η ⟨a + off + 3, by omega⟩ ∈ I := hv₃_eq ▸ (mem_filter.mp hv₃).1
                have h1not : canonPos r η ⟨a + off + 1, by omega⟩ ∉ I := fun h1I =>
                  no_mat ⟨a + off + 1, by omega⟩ ⟨h1I, by
                    have hseq : mkM (σ₁, σ₂) ⟨a + off + 1, by omega⟩ = ⟨a + off + 3, by omega⟩ := Fin.ext hs1
                    rwa [hseq]⟩
                have h2not : canonPos r η ⟨a + off + 2, by omega⟩ ∉ I := fun h2I =>
                  no_cyc ⟨a + off + 2, by omega⟩ ⟨h2I, by
                    simpa [Nat.mod_eq_of_lt (by omega : a + off + 3 < n)] using h3I⟩
                obtain ⟨v₀, hv₀⟩ := card_pos.mp (by omega : 0 < cnt (a + off) (a + off + 3))
                have hv₀_eq : v₀ = canonPos r η ⟨a + off, by omega⟩ := by
                  obtain ⟨hv₀I, hlo, hhi⟩ := mem_filter.mp hv₀
                  have hv0 : ((canonPos r η).symm v₀).val = a + off := by
                    by_contra hne
                    have hc : ((canonPos r η).symm v₀).val = a + off + 1 ∨
                        ((canonPos r η).symm v₀).val = a + off + 2 := by omega
                    rcases hc with h1 | h2
                    · have heq : v₀ = canonPos r η ⟨a + off + 1, by omega⟩ :=
                        (canonPos r η).symm_apply_eq.mp (Fin.ext h1)
                      exact h1not (heq ▸ hv₀I)
                    · have heq : v₀ = canonPos r η ⟨a + off + 2, by omega⟩ :=
                        (canonPos r η).symm_apply_eq.mp (Fin.ext h2)
                      exact h2not (heq ▸ hv₀I)
                  exact ((canonPos r η).symm_apply_eq).mp (Fin.ext hv0)
                exact ⟨hv₀_eq ▸ (mem_filter.mp hv₀).1, h3I⟩
              have hsp8 := cnt_add a (a + 4) (a + 8) (by omega) (by omega)
              have b1 := hblk 0 (.inl rfl)
              have b2 := hblk 4 (.inr rfl)
              have hb1 : cnt a (a + 4) ≤ 2 := by simpa using b1.1
              have hb2 : cnt (a + 4) (a + 8) ≤ 2 := by
                simpa [show a + 4 + 4 = a + 8 by omega] using b2.1
              by_contra hgt
              have h1eq : cnt (a + 0) (a + 0 + 4) = 2 := by
                have : cnt (a + 0) (a + 0 + 4) = cnt a (a + 4) := by simp
                rw [this]; omega
              have h2eq : cnt (a + 4) (a + 4 + 4) = 2 := by
                have : cnt (a + 4) (a + 4 + 4) = cnt (a + 4) (a + 8) := by congr 1
                rw [this]; omega
              exact no_cyc ⟨a + 3, by omega⟩ ⟨(b1.2 h1eq).2, by
                simpa [Nat.mod_eq_of_lt (by omega : a + 4 < n)] using (b2.2 h2eq).1⟩
            have h8eq : b + 12 * t' + 8 * (k + 1) = a + 8 := by dsimp only [a]; ring
            have hih_k := ih (by omega)
            have ha_eq : b + 12 * t' + 8 * k = a := rfl
            rw [h8eq, ha_eq] at hsp
            rw [ha_eq] at hih_k
            rw [h8eq]; omega
        have hsuf_le : ∀ k ≤ s', cnt (b + 12 * t' + 8 * h') (b + 12 * t' + 8 * h' + 4 * k) ≤ 2 * k := by
          intro k
          induction k with
          | zero => intro _; simp [cnt]
          | succ k ih =>
            intro hk
            have hsp := cnt_add (b + 12 * t' + 8 * h') (b + 12 * t' + 8 * h' + 4 * k)
              (b + 12 * t' + 8 * h' + 4 * (k + 1)) (by omega) (by omega)
            have h4 := cnt_add (b + 12 * t' + 8 * h' + 4 * k) (b + 12 * t' + 8 * h' + 4 * k + 2)
              (b + 12 * t' + 8 * h' + 4 * (k + 1)) (by omega) (by omega)
            have p1 := pair_le (b + 12 * t' + 8 * h' + 4 * k) (by omega)
            have p2 := pair_le (b + 12 * t' + 8 * h' + 4 * k + 2) (by omega)
            have heq4 : b + 12 * t' + 8 * h' + 4 * k + 2 + 2 = b + 12 * t' + 8 * h' + 4 * (k + 1) := by omega
            rw [heq4] at p2
            have := ih (by omega); omega
        have htot : I.card = cnt 0 n := by
          symm; apply card_filter_eq_iff.mpr
          intro v _; exact ⟨Nat.zero_le _, ((canonPos r η).symm v).isLt⟩
        have h1 := cnt_add 0 b n (by omega) (by omega)
        have h2 := cnt_add b (b + 12 * t') n (by omega) (by omega)
        have h3 := cnt_add (b + 12 * t') (b + 12 * t' + 8 * h') n (by omega) (by omega)
        have hd := hdia_le h' le_rfl
        have hs := hsuf_le s' le_rfl
        have hneq : b + 12 * t' + 8 * h' + 4 * s' = n := by omega
        rw [hneq] at hs
        rw [← hIc, htot]
        have hpref1 : cnt 0 b ≤ (if η then 3 else 0) - e := hpref.1
        have hpref2 : cnt b (b + 12 * t') ≤ 4 * t' := hpref.2
        have he3 : e ≤ if η then 3 else 0 := by by_cases hη : η = true <;> simp [hη] at he'1 ⊢ <;> omega
        omega
      have hmax_ge : 2 * r + (if η then 3 else 0) - d ≤
          maxIndep (cycleMatchingGraph (canonPos r η) (mkM (σ₁, σ₂))) := by
        have hn_def : n = 4 * r + b := rfl
        have hb_def : b = if η then 6 else 0 := rfl
        have hsum_n : n = b + 12 * t' + 8 * h' + 4 * s' := by omega
        have hR'_eq : 4 * R' = 8 * h' + 4 * s' := by dsimp only [R']; omega
        let S6 : Finset (Fin n) :=
          if η then
            if e = 0 then {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩}
            else {⟨0, by omega⟩, ⟨3, by omega⟩}
          else ∅
        let Stri : Finset (Fin n) := univ.filter fun i =>
          b ≤ i.val ∧ i.val < b + 12 * t' ∧ (i.val - b) % 3 = 0
        let Sdia : Finset (Fin n) := univ.filter fun i =>
          b + 12 * t' ≤ i.val ∧ i.val < b + 12 * t' + 8 * h' ∧
          ((i.val - b - 12 * t') % 8 = 0 ∨ (i.val - b - 12 * t') % 8 = 3 ∨ (i.val - b - 12 * t') % 8 = 5)
        let Ssuf : Finset (Fin n) := univ.filter fun i =>
          b + 12 * t' + 8 * h' ≤ i.val ∧ (i.val - b - 12 * t' - 8 * h') % 2 = 0
        let I0 : Finset (Vertex r η) := (S6 ∪ Stri ∪ Sdia ∪ Ssuf).image (canonPos r η)
        have hI0_ind : Indep (cycleMatchingGraph (canonPos r η) (mkM (σ₁, σ₂))) I0 := by
          intro edge hedge hsub
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (hGgr edge hedge)
          have hu1 : u ∈ I0 := hsub (mem_insert_self _ _)
          have hv1 : v ∈ I0 := hsub (mem_insert_of_mem (mem_singleton_self _))
          rcases mem_image.mp hu1 with ⟨i, hi, rfl⟩
          rcases mem_image.mp hv1 with ⟨j, hj, rfl⟩
          have hne_ij : i ≠ j := fun h => huv (congrArg (canonPos r η) h)
          have hprop_x : ∀ x ∈ S6 ∪ Stri ∪ Sdia ∪ Ssuf,
              (x.val < b → x.val ≠ b - 1) ∧
              (b ≤ x.val → x.val < b + 12 * t' → (x.val - b) % 3 = 0) ∧
              (b + 12 * t' ≤ x.val → x.val < b + 12 * t' + 8 * h' →
                (x.val - b - 12 * t') % 8 = 0 ∨ (x.val - b - 12 * t') % 8 = 3 ∨
                (x.val - b - 12 * t') % 8 = 5) ∧
              (b + 12 * t' + 8 * h' ≤ x.val → (x.val - b - 12 * t' - 8 * h') % 2 = 0) := by
            intro x hx
            simp only [mem_union, S6, Stri, Sdia, Ssuf, mem_filter, mem_univ, true_and] at hx
            rcases hx with ((hx | hx) | hx) | hx
            · by_cases hη : η = true
              · simp only [hη, ↓reduceIte] at hx
                have hb6' : b = 6 := by simp [b, hη]
                split_ifs at hx <;> simp only [mem_insert, mem_singleton] at hx <;>
                  (rcases hx with rfl | rfl | rfl <;>
                    refine ⟨by dsimp only; omega, by dsimp only; omega,
                      by dsimp only; omega, by dsimp only; omega⟩)
              · simp [hη] at hx
            · exact ⟨by omega, fun _ _ => hx.2.2, by omega, by omega⟩
            · exact ⟨by omega, by omega, fun _ _ => hx.2.2, by omega⟩
            · exact ⟨by omega, by omega, by omega, fun _ => hx.2⟩
          rcases mem_union.mp hedge with hc | hm
          · rcases mem_image.mp hc with ⟨k, _, hk⟩
            have h1 : canonPos r η i ∈ cycleEdge (canonPos r η) k := hk ▸ mem_insert_self _ _
            have h2 : canonPos r η j ∈ cycleEdge (canonPos r η) k := hk ▸ mem_insert_of_mem (mem_singleton_self _)
            simp only [cycleEdge, mem_insert, mem_singleton] at h1 h2
            have hadj : (j.val = (i.val + 1) % n) ∨ (i.val = (j.val + 1) % n) := by
              rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
              · exact (hne_ij ((canonPos r η).injective (h1.trans h2.symm))).elim
              · left; rw [(canonPos r η).injective h1]; exact congrArg Fin.val ((canonPos r η).injective h2)
              · right; rw [(canonPos r η).injective h2]; exact congrArg Fin.val ((canonPos r η).injective h1)
              · exact (hne_ij ((canonPos r η).injective (h1.trans h2.symm))).elim
            have hno_adj : ∀ x ∈ S6 ∪ Stri ∪ Sdia ∪ Ssuf, ∀ y ∈ S6 ∪ Stri ∪ Sdia ∪ Ssuf,
                y.val ≠ (x.val + 1) % n := by
              intro x hx y hy
              have px := hprop_x x hx; have py := hprop_x y hy
              by_cases hwrap : x.val + 1 < n
              · rw [Nat.mod_eq_of_lt hwrap]
                by_cases h1 : x.val < b
                · by_cases h1' : x.val + 1 < b
                  · intro heq
                    have hx6 : x ∈ S6 := by
                      simp only [mem_union, Stri, Sdia, Ssuf, mem_filter, mem_univ, true_and] at hx
                      rcases hx with ((hx | hx) | hx) | hx <;> (try exact hx) <;> omega
                    have hy6 : y ∈ S6 := by
                      simp only [mem_union, Stri, Sdia, Ssuf, mem_filter, mem_univ, true_and] at hy
                      rcases hy with ((hy | hy) | hy) | hy <;> (try exact hy) <;> omega
                    by_cases hη : η = true
                    · simp only [S6, hη, ↓reduceIte] at hx6 hy6
                      split_ifs at hx6 hy6 <;> simp only [mem_insert, mem_singleton] at hx6 hy6 <;>
                        (rcases hx6 with rfl | rfl | rfl <;> rcases hy6 with rfl | rfl | rfl <;>
                          (dsimp only at heq; omega))
                    · simp [S6, hη] at hx6
                  · have := px.1 h1; omega
                · by_cases h2 : x.val < b + 12 * t'
                  · have := px.2.1 (by omega) h2
                    intro heq; by_cases h2' : x.val + 1 < b + 12 * t'
                    · have := py.2.1 (by omega) (by omega); omega
                    · omega
                  · by_cases h3 : x.val < b + 12 * t' + 8 * h'
                    · have := px.2.2.1 (by omega) h3
                      intro heq; by_cases h3' : x.val + 1 < b + 12 * t' + 8 * h'
                      · have := py.2.2.1 (by omega) (by omega); omega
                      · omega
                    · have := px.2.2.2 (by omega); intro heq; have := py.2.2.2 (by omega); omega
              · by_cases hs0 : s' = 0
                · by_cases hh0 : h' = 0
                  · by_cases ht0 : t' = 0
                    · omega
                    · have := px.2.1 (by omega) (by omega); omega
                  · have := px.2.2.1 (by omega) (by omega); omega
                · have := px.2.2.2 (by omega); omega
            rcases hadj with h | h
            · exact hno_adj i hi j hj h
            · exact hno_adj j hj i hi h
          · rcases mem_image.mp hm with ⟨k, _, hk⟩
            have h1 : canonPos r η i ∈ matchEdge (canonPos r η) (mkM (σ₁, σ₂)) k := hk ▸ mem_insert_self _ _
            have h2 : canonPos r η j ∈ matchEdge (canonPos r η) (mkM (σ₁, σ₂)) k := hk ▸ mem_insert_of_mem (mem_singleton_self _)
            simp only [matchEdge, mem_insert, mem_singleton] at h1 h2
            have hmat : mkM (σ₁, σ₂) i = j := by
              rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
              · exact (hne_ij ((canonPos r η).injective (h1.trans h2.symm))).elim
              · rw [(canonPos r η).injective h1, (canonPos r η).injective h2]
              · rw [(canonPos r η).injective h1, hvm.involution, (canonPos r η).injective h2]
              · exact (hne_ij ((canonPos r η).injective (h1.trans h2.symm))).elim
            have pi := hprop_x i hi; have pj := hprop_x j hj
            by_cases h1 : i.val < b
            · have hi6 : i ∈ S6 := by
                simp only [mem_union, Stri, Sdia, Ssuf, mem_filter, mem_univ, true_and] at hi
                rcases hi with ((hi | hi) | hi) | hi <;> (try exact hi) <;> omega
              by_cases hη : η = true
              · have hb6' : b = 6 := by simp [b, hη]
                have hval_j : j.val = sixMatch e i.val := by
                  rw [← hmat]; change (varMatchFun r η e t' ht'le σ₁ σ₂ M_suf i).val = _
                  dsimp only [varMatchFun]; rw [dite_eq_left h1]
                have hj6 : j ∈ S6 := by
                  have hjlt : j.val < 6 := hval_j ▸ sixMatch_lt (by omega)
                  simp only [mem_union, Stri, Sdia, Ssuf, mem_filter, mem_univ, true_and] at hj
                  rcases hj with ((hj | hj) | hj) | hj <;> (try exact hj) <;> omega
                simp only [S6, hη, ↓reduceIte] at hi6 hj6
                by_cases he0 : e = 0
                · simp only [ite_eq_left he0, mem_insert, mem_singleton] at hi6 hj6
                  rcases hi6 with rfl | rfl | rfl <;> rcases hj6 with rfl | rfl | rfl <;>
                    simp [sixMatch, he0] at hval_j
                · simp only [ite_eq_right he0, mem_insert, mem_singleton] at hi6 hj6
                  rcases hi6 with rfl | rfl <;> rcases hj6 with rfl | rfl <;>
                    simp [sixMatch, he0] at hval_j
              · simp [S6, hη] at hi6
            · by_cases h2 : i.val < b + 12 * t'
              · have hm := pi.2.1 (by omega) h2
                have hmj : b ≤ j.val ∧ j.val < b + 12 * t' ∧ (j.val - b) % 3 = 2 := by
                  have hjv : j.val = (varMatchFun r η e t' ht'le σ₁ σ₂ M_suf i).val := by rw [← hmat]; rfl
                  rw [hjv]
                  dsimp only [varMatchFun]
                  rw [dite_eq_right h1, dite_eq_left (by omega)]
                  simp only [hb_eq]
                  have hk : (i.val - b) % 12 = 0 ∨ (i.val - b) % 12 = 3 ∨
                      (i.val - b) % 12 = 6 ∨ (i.val - b) % 12 = 9 := by omega
                  rcases hk with hk | hk | hk | hk <;> (rw [hk]; simp only [Fin.val_mk]; omega)
                have := pj.2.1 hmj.1 hmj.2.1; omega
              · have hmv : j.val = exactMatchFun r η d i.val := by
                  rw [← hmat]; change (varMatchFun r η e t' ht'le σ₁ σ₂ M_suf i).val = _
                  dsimp only [varMatchFun]
                  rw [dite_eq_right h1, dite_eq_right (by omega)]
                  have hv := hMsuf_val ⟨i.val - b - 12 * t', by omega⟩
                  have heq : (⟨b + 12 * t' + (i.val - b - 12 * t'), by omega⟩ : Fin n) = i :=
                    Fin.ext (by dsimp only; omega)
                  exact hv.trans (congrArg (fun x => (exM x).val) heq)
                dsimp only [exactMatchFun] at hmv
                rw [hpar_eq] at hmv; simp only [hb_eq] at hmv
                have h2' : ¬ i.val - b < 12 * t' := by omega
                rw [ite_eq_right h1, ite_eq_right h2'] at hmv
                by_cases h3 : i.val < b + 12 * t' + 8 * h'
                · have h3' : i.val - b < 12 * t' + 8 * h' := by omega
                  rw [ite_eq_left h3'] at hmv
                  have hi8 := pi.2.2.1 (by omega) h3
                  have hq : (i.val - b - 12 * t') / 4 < 2 * h' := by omega
                  have hm4_lt : (i.val - b - 12 * t') % 4 < 4 := Nat.mod_lt _ (by omega)
                  have hj_in : b + 12 * t' ≤ j.val ∧ j.val < b + 12 * t' + 8 * h' := by
                    by_cases hlt2 : (i.val - b - 12 * t') % 4 < 2
                    · rw [ite_eq_left hlt2] at hmv; omega
                    · rw [ite_eq_right hlt2] at hmv; omega
                  have hj8 := pj.2.2.1 hj_in.1 hj_in.2
                  rcases hi8 with hm8 | hm8 | hm8
                  · have hm4 : (i.val - b - 12 * t') % 4 = 0 := by omega
                    rw [hm4] at hmv; rw [ite_eq_left (show (0 : ℕ) < 2 by decide)] at hmv; omega
                  · have hm4 : (i.val - b - 12 * t') % 4 = 3 := by omega
                    rw [hm4] at hmv; rw [ite_eq_right (show ¬ (3 : ℕ) < 2 by decide)] at hmv; omega
                  · have hm4 : (i.val - b - 12 * t') % 4 = 1 := by omega
                    rw [hm4] at hmv; rw [ite_eq_left (show (1 : ℕ) < 2 by decide)] at hmv; omega
                · have h3' : ¬ i.val - b < 12 * t' + 8 * h' := by omega
                  rw [ite_eq_right h3'] at hmv
                  have hi2 := pi.2.2.2 (by omega)
                  have hm4 : (i.val - b - 12 * t' - 8 * h') % 4 = 0 ∨
                      (i.val - b - 12 * t' - 8 * h') % 4 = 2 := by omega
                  rcases hm4 with hm4 | hm4
                  · rw [hm4, ite_eq_left rfl] at hmv
                    have hj_in : b + 12 * t' + 8 * h' ≤ j.val := by omega
                    have hj2 := pj.2.2.2 hj_in; omega
                  · rw [hm4] at hmv
                    rw [ite_eq_right (show (2 : ℕ) ≠ 0 by decide),
                      ite_eq_right (show (2 : ℕ) ≠ 1 by decide),
                      ite_eq_left (show (2 : ℕ) = 2 by rfl)] at hmv
                    have hj_in : b + 12 * t' + 8 * h' ≤ j.val := by omega
                    have hj2 := pj.2.2.2 hj_in; omega
        have hI0_card : I0.card = ((if η then 3 else 0) - e) + 4 * t' + 3 * h' + 2 * s' := by
          rw [card_image_of_injective _ (canonPos r η).injective]
          have hS6_lt : ∀ x ∈ S6, x.val < b := by
            intro x hx
            by_cases hη : η = true
            · have hb6' : b = 6 := by simp [b, hη]
              simp only [S6, hη, ↓reduceIte] at hx
              split_ifs at hx <;> simp only [mem_insert, mem_singleton] at hx <;>
                (rcases hx with rfl | rfl | rfl <;> dsimp only <;> omega)
            · simp [S6, hη] at hx
          have hd1 : Disjoint S6 Stri := disjoint_left.mpr fun x h1 h2 => by
            have := hS6_lt x h1; have := (mem_filter.mp h2).2.1; omega
          have hd2 : Disjoint (S6 ∪ Stri) Sdia := disjoint_left.mpr fun x h1 h2 => by
            have := (mem_filter.mp h2).2.1
            rcases mem_union.mp h1 with h1 | h1
            · have := hS6_lt x h1; omega
            · have := (mem_filter.mp h1).2.2.1; omega
          have hd3 : Disjoint (S6 ∪ Stri ∪ Sdia) Ssuf := disjoint_left.mpr fun x h1 h2 => by
            have := (mem_filter.mp h2).2.1
            rcases mem_union.mp h1 with h1 | h1
            · rcases mem_union.mp h1 with h1 | h1
              · have := hS6_lt x h1; omega
              · have := (mem_filter.mp h1).2.2.1; omega
            · have := (mem_filter.mp h1).2.2.1; omega
          rw [card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
          have hS6c : S6.card = (if η then 3 else 0) - e := by
            by_cases hη : η = true
            · simp only [S6, hη, ↓reduceIte]
              by_cases he0 : e = 0
              · rw [ite_eq_left he0, he0]
                rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
                · intro h; simp only [mem_singleton, Fin.mk.injEq] at h; omega
                · intro h; simp only [mem_insert, mem_singleton, Fin.mk.injEq] at h; omega
              · have he1 : e = 1 := by simp [hη] at he_le; omega
                rw [ite_eq_right he0, he1]
                rw [card_insert_of_notMem, card_singleton]
                intro h; simp only [mem_singleton, Fin.mk.injEq] at h; omega
            · simp [S6, hη]
          have hStric : Stri.card = 4 * t' := by
            have hbij : Stri.card = (univ : Finset (Fin (4 * t'))).card := by
              refine card_bij (fun x hx => ⟨(x.val - b) / 3, by have := (mem_filter.mp hx).2; omega⟩) ?_ ?_ ?_
              · intro _ _; exact mem_univ _
              · intro x hx y hy heq
                have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2
                have hv := congrArg Fin.val heq; dsimp only at hv
                have := Nat.div_add_mod (x.val - b) 3
                have := Nat.div_add_mod (y.val - b) 3
                exact Fin.ext (by omega)
              · intro k _
                refine ⟨⟨b + 3 * k.val, by omega⟩,
                  mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩,
                  Fin.ext (by dsimp only; omega)⟩
            simpa using hbij
          have hSdiac : Sdia.card = 3 * h' := by
            have hbij : Sdia.card = (univ : Finset (Fin h' × Fin 3)).card := by
              refine card_bij (fun x hx => (⟨(x.val - b - 12 * t') / 8, by have := (mem_filter.mp hx).2; omega⟩,
                if (x.val - b - 12 * t') % 8 = 0 then ⟨0, by omega⟩
                else if (x.val - b - 12 * t') % 8 = 3 then ⟨1, by omega⟩
                else ⟨2, by omega⟩)) ?_ ?_ ?_
              · intro _ _; exact mem_univ _
              · intro x hx y hy heq
                have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
                have h1 := congrArg (fun p => p.1.val) heq
                have h2 := congrArg (fun p => p.2.val) heq
                dsimp only at h1 h2
                have hdx := Nat.div_add_mod (x.val - b - 12 * t') 8
                have hdy := Nat.div_add_mod (y.val - b - 12 * t') 8
                rcases hx'.2.2 with hx8 | hx8 | hx8 <;> rcases hy'.2.2 with hy8 | hy8 | hy8 <;>
                  (simp only [hx8, hy8] at h2; try norm_num at h2) <;>
                  exact Fin.ext (by omega)
              · rintro ⟨g, c⟩ _
                let off := if c.val = 0 then 0 else if c.val = 1 then 3 else 5
                have hoff_le : off ≤ 5 := by dsimp only [off]; split_ifs <;> omega
                refine ⟨⟨b + 12 * t' + 8 * g.val + off, by omega⟩,
                  mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega, ?_⟩, ?_⟩
                · dsimp only
                  have hc3 : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
                  rcases hc3 with hc | hc | hc
                  · have : off = 0 := by simp [off, hc]
                    rw [this]; omega
                  · have : off = 3 := by simp [off, hc]
                    rw [this]; omega
                  · have : off = 5 := by simp [off, hc]
                    rw [this]; omega
                · have hc3 : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
                  rcases hc3 with hc | hc | hc
                  · have hoff0 : off = 0 := by simp [off, hc]
                    have hsub : b + 12 * t' + 8 * g.val + off - b - 12 * t' = 8 * g.val := by omega
                    refine Prod.ext (Fin.ext (by dsimp only; rw [hsub]; omega))
                      (Fin.ext (by dsimp only; rw [hsub, Nat.mul_mod_right]; simp [hc]))
                  · have hoff3 : off = 3 := by simp [off, hc]
                    have hsub : b + 12 * t' + 8 * g.val + off - b - 12 * t' = 8 * g.val + 3 := by omega
                    refine Prod.ext (Fin.ext (by dsimp only; rw [hsub]; omega))
                      (Fin.ext (by dsimp only; rw [hsub, Nat.mul_add_mod]; simp [hc]))
                  · have hoff5 : off = 5 := by simp [off, hc]
                    have hsub : b + 12 * t' + 8 * g.val + off - b - 12 * t' = 8 * g.val + 5 := by omega
                    refine Prod.ext (Fin.ext (by dsimp only; rw [hsub]; omega))
                      (Fin.ext (by dsimp only; rw [hsub, Nat.mul_add_mod]; simp [hc]))
            simpa [mul_comm] using hbij
          have hSsufc : Ssuf.card = 2 * s' := by
            have hbij : Ssuf.card = (univ : Finset (Fin (2 * s'))).card := by
              refine card_bij (fun x hx => ⟨(x.val - b - 12 * t' - 8 * h') / 2, by have := (mem_filter.mp hx).2; omega⟩) ?_ ?_ ?_
              · intro _ _; exact mem_univ _
              · intro x hx y hy heq
                have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2
                have hv := congrArg Fin.val heq; dsimp only at hv
                have := Nat.div_add_mod (x.val - b - 12 * t' - 8 * h') 2
                have := Nat.div_add_mod (y.val - b - 12 * t' - 8 * h') 2
                exact Fin.ext (by omega)
              · intro k _
                refine ⟨⟨b + 12 * t' + 8 * h' + 2 * k.val, by omega⟩,
                  mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
                  Fin.ext (by dsimp only; omega)⟩
            simpa using hbij
          rw [hS6c, hStric, hSdiac, hSsufc]
        have hle := indep_card_le_maxIndep hI0_ind
        rw [hI0_card] at hle; omega
      have hmax_eq : maxIndep (cycleMatchingGraph (canonPos r η) (mkM (σ₁, σ₂))) =
          2 * r + (if η then 3 else 0) - d := by omega
      rw [hmax_eq]; cases η <;> simp_all [b, n] <;> omega
    have hmkM_inj : Function.Injective mkM := by
      rintro ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩ heq
      have hfeq := congrArg DFunLike.coe heq
      have h1 : σ₁ = τ₁ := by
        ext g
        have hval := congrArg Fin.val (congrFun hfeq ⟨b + 12 * g.val + 1, by omega⟩)
        have hL := varMatchFun_tri (η := η) e ht'le σ₁ σ₂ M_suf ⟨b + 12 * g.val + 1, by omega⟩
          (by dsimp only [b]; omega) (by dsimp only [b]; omega)
        have hR := varMatchFun_tri (η := η) e ht'le τ₁ τ₂ M_suf ⟨b + 12 * g.val + 1, by omega⟩
          (by dsimp only [b]; omega) (by dsimp only [b]; omega)
        dsimp only at hL hR; simp only [hb_eq] at hL hR
        have hm : (b + 12 * g.val + 1 - b) % 12 = 1 := by omega
        have hd : (b + 12 * g.val + 1 - b) / 12 = g.val := by omega
        simp only [hm, hd, Fin.eta] at hL hR
        change (varMatchFun r η e t' ht'le σ₁ σ₂ M_suf _).val = (varMatchFun r η e t' ht'le τ₁ τ₂ M_suf _).val at hval
        rw [hL, hR] at hval
        have h12 := Nat.add_left_cancel (Nat.add_right_cancel hval)
        omega
      have h2 : σ₂ = τ₂ := by
        ext g
        have hval := congrArg Fin.val (congrFun hfeq ⟨b + 12 * g.val + 7, by omega⟩)
        have hL := varMatchFun_tri (η := η) e ht'le σ₁ σ₂ M_suf ⟨b + 12 * g.val + 7, by omega⟩
          (by dsimp only [b]; omega) (by dsimp only [b]; omega)
        have hR := varMatchFun_tri (η := η) e ht'le τ₁ τ₂ M_suf ⟨b + 12 * g.val + 7, by omega⟩
          (by dsimp only [b]; omega) (by dsimp only [b]; omega)
        dsimp only at hL hR; simp only [hb_eq] at hL hR
        have hm : (b + 12 * g.val + 7 - b) % 12 = 7 := by omega
        have hd : (b + 12 * g.val + 7 - b) / 12 = g.val := by omega
        simp only [hm, hd, Fin.eta] at hL hR
        change (varMatchFun r η e t' ht'le σ₁ σ₂ M_suf _).val = (varMatchFun r η e t' ht'le τ₁ τ₂ M_suf _).val at hval
        rw [hL, hR] at hval
        have h12 := Nat.add_left_cancel (Nat.add_right_cancel hval)
        omega
      rw [h1, h2]
    let M_set : Finset (Equiv.Perm (Fin n)) :=
      ((univ : Finset (Equiv.Perm (Fin t') × Equiv.Perm (Fin t')))).image mkM
    have hM_card : M_set.card = (t'.factorial) ^ 2 := by
      rw [card_image_of_injective _ hmkM_inj, card_univ, Fintype.card_prod,
        Fintype.card_perm, Fintype.card_fin, sq]
    have hY_nat : (r.factorial) ^ 4 * (t'.factorial) ^ 2 ≤ 3 * n * 2 ^ n * (familyY r η d).card := by
      rw [← hM_card]
      exact hlift M_set fun M hM => by
        rcases mem_image.mp hM with ⟨⟨σ₁, σ₂⟩, _, rfl⟩
        exact hmkM_props σ₁ σ₂
    have hY_pos : 0 < (familyY r η d).card := by
      by_contra h0
      have h0' : (familyY r η d).card = 0 := by omega
      rw [h0', mul_zero] at hY_nat
      have : 0 < (r.factorial) ^ 4 * (t'.factorial) ^ 2 := by positivity
      omega
    have hlog_nat : 4 * Real.log (r.factorial : ℝ) + 2 * Real.log (t'.factorial : ℝ) ≤
        Real.log (3 * (n : ℝ) * (2 : ℝ) ^ n) + Real.log ((familyY r η d).card : ℝ) := by
      generalize hYc : (familyY r η d).card = Yc at hY_nat hY_pos ⊢
      have hreal : ((r.factorial : ℝ) ^ 4 * (t'.factorial : ℝ) ^ 2) ≤
          (3 * (n : ℝ) * (2 : ℝ) ^ n) * (Yc : ℝ) := by exact_mod_cast hY_nat
      have h1 := Real.log_le_log (by positivity) hreal
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow] at h1
      push_cast at h1; linarith
    have hfac_r := log_factorial_ge r n (by omega)
    have hfac_t' := log_factorial_ge t' n (by omega)
    have hcoef : B_bound n d - 80000 ≤ (4 * r + 2 * t' : ℝ) := by
      unfold B_bound
      have h3D0 : 2 * r ≤ 3 * D₀ + 60000 := by
        by_cases h0 : 25 * D₀ ≤ 4 * r
        · have ht0 : t_raw = 0 := by simp [t_raw, h0]
          omega
        · have ht_def : t_raw = (25 * D₀ - 4 * r + 37) / 38 := by simp [t_raw, h0]
          omega
      have h2t' : D₀ ≤ 2 * t' + 3 := by
        have hdef : exactParams r η d = (e, t', h', s') := hpar_eq
        dsimp only [exactParams] at hdef
        split_ifs at hdef <;> (simp only [Prod.mk.injEq] at hdef; rcases hdef with ⟨_, rfl, rfl, rfl⟩; omega)
      have hn_le : (n : ℝ) ≤ 4 * (r : ℝ) + 6 := by
        have : n ≤ 4 * r + 6 := by omega
        exact_mod_cast this
      have hn_ge4 : 4 * (r : ℝ) ≤ (n : ℝ) := by
        have : 4 * r ≤ n := by omega
        exact_mod_cast this
      have hd_D0 : (D₀ : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.sub_le d e)
      have h3D0' : 2 * (r : ℝ) ≤ 3 * (D₀ : ℝ) + 60000 := by exact_mod_cast h3D0
      have h2t'' : (D₀ : ℝ) ≤ 2 * (t' : ℝ) + 3 := by exact_mod_cast h2t'
      have hmax_ge : (d : ℝ) - (n : ℝ) / 25 ≤ max (0 : ℝ) ((d : ℝ) - (n : ℝ) / 25) := le_max_right _ _
      linarith
    have hover : Real.log (3 * (n : ℝ) * (2 : ℝ) ^ n) ≤ 3 * (n : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) hnpos.ne', Real.log_pow]
      have hlog3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hlogn : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos hnpos]
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn_ge
      nlinarith
    simp only [Real.logb]
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at this; linarith
    have hlogn_le_n : Real.log n / Real.log 2 ≤ n := by
      rw [div_le_iff₀ hlog2_pos]
      have hpow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
        have hnat : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
        exact_mod_cast hnat
      have h1 := Real.log_le_log hnpos hpow
      rwa [Real.log_pow] at h1
    have hlog_tight : (B_bound n d - 80000) * (Real.log n / Real.log 2) - 18 * (n : ℝ) ≤
        Real.log ((familyY r η d).card : ℝ) / Real.log 2 := by
      have h1 : (B_bound n d - 80000) * Real.log n - 9 * (n : ℝ) ≤
          Real.log ((familyY r η d).card : ℝ) := by
        have hsum_fac : (4 * r + 2 * t' : ℝ) * Real.log n - 6 * (n : ℝ) ≤
            4 * Real.log (r.factorial : ℝ) + 2 * Real.log (t'.factorial : ℝ) := by linarith
        have hB_mul : (B_bound n d - 80000) * Real.log n ≤ (4 * r + 2 * t' : ℝ) * Real.log n :=
          mul_le_mul_of_nonneg_right hcoef hlogn_pos.le
        linarith
      have h2 := div_le_div_of_nonneg_right h1 hlog2_pos.le
      rw [sub_div, mul_div_assoc] at h2
      have h9 : 9 * (n : ℝ) / Real.log 2 ≤ 18 * (n : ℝ) := by
        rw [div_le_iff₀ hlog2_pos]; nlinarith
      linarith
    nlinarith

/-! ### 3.7 Single-Output Counting Bound and Lower Tail for `F_G` and `F_G^*` -/

/-- Logarithmic form of `Multi.Counting.single`: on a finite input domain `D`,
the number of truth tables `f : Table D` with `Fits {f} s` is at most
`2 ^ (s * log₂ n + 30 * n)` whenever `Fintype.card D + 1 + s ≤ 4 * n` and `s ≤ 2 * n`. -/
theorem counting_single_log_le {D : Type} [Fintype D] (A : Finset (Table D))
    (s n : ℕ) (hn : 4 ≤ n) (hs : s ≤ 2 * n) (hN : Fintype.card D + 1 + s ≤ 4 * n)
    (hreal : ∀ f ∈ A, Fits {f} s) (hApos : 0 < A.card) :
    Real.logb 2 (A.card : ℝ) ≤ (s : ℝ) * Real.logb 2 n + 30 * (n : ℝ) := by
  have hcnt := Multi.Counting.single A s hreal
  let N := Fintype.card D + 1 + s
  have hN1 : 1 ≤ N := by omega
  have hreal_mono : ∀ k ≤ s,
      ((3 * (N : ℝ) ^ 2) ^ k) / (k.factorial : ℝ) ≤
      ((3 * (N : ℝ) ^ 2) ^ s) / (s.factorial : ℝ) := by
    intro k hk
    suffices h : ∀ d, k + d ≤ s →
        ((3 * (N : ℝ) ^ 2) ^ k) / (k.factorial : ℝ) ≤
        ((3 * (N : ℝ) ^ 2) ^ (k + d)) / ((k + d).factorial : ℝ) by
      simpa [Nat.add_sub_of_le hk] using h (s - k) (by omega)
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      refine (ih (by omega)).trans ?_
      rw [show k + (d + 1) = (k + d) + 1 by omega, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hkd_le : ((k + d + 1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) ^ 2 := by
        have h1 : k + d + 1 ≤ N := by omega
        have h2 : N ≤ 3 * N ^ 2 := by nlinarith
        exact_mod_cast h1.trans h2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hfac_pos : (0 : ℝ) ≤ ((k + d).factorial : ℝ) := by positivity
      have hpow_pos : (0 : ℝ) ≤ (3 * (N : ℝ) ^ 2) ^ (k + d) := by positivity
      calc (3 * (N : ℝ) ^ 2) ^ (k + d) * (((k + d + 1 : ℕ) : ℝ) * ((k + d).factorial : ℝ))
          ≤ (3 * (N : ℝ) ^ 2) ^ (k + d) * ((3 * (N : ℝ) ^ 2) * ((k + d).factorial : ℝ)) := by gcongr
        _ = (3 * (N : ℝ) ^ 2) ^ (k + d) * (3 * (N : ℝ) ^ 2) * ((k + d).factorial : ℝ) := by ring
  have hA_real : (A.card : ℝ) ≤
      ((s + 1 : ℝ) * (N : ℝ)) * ((3 * (N : ℝ) ^ 2) ^ s / (s.factorial : ℝ)) := by
    have h1 : (A.card : ℝ) ≤ ∑ j ∈ range (s + 1),
        (((Fintype.card D + 1 + j) * (3 * (Fintype.card D + 1 + j) ^ 2) ^ j / j.factorial : ℕ) : ℝ) := by
      exact_mod_cast hcnt
    refine h1.trans ?_
    have h2 : ∑ j ∈ range (s + 1),
        (((Fintype.card D + 1 + j) * (3 * (Fintype.card D + 1 + j) ^ 2) ^ j / j.factorial : ℕ) : ℝ) ≤
        ∑ _j ∈ range (s + 1), (N : ℝ) * ((3 * (N : ℝ) ^ 2) ^ s / (s.factorial : ℝ)) := by
      refine sum_le_sum fun j hj => ?_
      have hjs : j ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hdiv : (((Fintype.card D + 1 + j) * (3 * (Fintype.card D + 1 + j) ^ 2) ^ j / j.factorial : ℕ) : ℝ) ≤
          (((Fintype.card D + 1 + j) * (3 * (Fintype.card D + 1 + j) ^ 2) ^ j : ℕ) : ℝ) / (j.factorial : ℝ) :=
        Nat.cast_div_le
      refine hdiv.trans ?_
      push_cast
      rw [mul_div_assoc]
      have hnj : (Fintype.card D + 1 + j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : Fintype.card D + 1 + j ≤ N)
      have h3 : (Fintype.card D + 1 + j : ℝ) * ((3 * (Fintype.card D + 1 + j : ℝ) ^ 2) ^ j / (j.factorial : ℝ)) ≤
          (N : ℝ) * ((3 * (N : ℝ) ^ 2) ^ j / (j.factorial : ℝ)) := by gcongr
      exact h3.trans (mul_le_mul_of_nonneg_left (hreal_mono j hjs) (by positivity))
    refine h2.trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast; ring_nf; exact le_rfl
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at this; linarith
  have hlogA : Real.log (A.card : ℝ) ≤ (s : ℝ) * Real.log n + 15 * (n : ℝ) := by
    have h1 := Real.log_le_log (Nat.cast_pos.mpr hApos) hA_real
    have h3N : Real.log (3 * (N : ℝ) ^ 2) = Real.log 3 + 2 * Real.log (N : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_pow, h3N] at h1
    have hN_le : (N : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hN
    have hs_le : (s : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hs
    have hlogN : Real.log (N : ℝ) ≤ Real.log 4 + Real.log n := by
      calc Real.log (N : ℝ) ≤ Real.log (4 * (n : ℝ)) := Real.log_le_log (by positivity) hN_le
        _ = Real.log 4 + Real.log n := Real.log_mul (by norm_num) hnpos.ne'
    have hlog_pre : Real.log ((s + 1 : ℝ) * (N : ℝ)) ≤ 3 * (n : ℝ) := by
      have hsn : (s + 1 : ℝ) * (N : ℝ) ≤ (3 * (n : ℝ)) * (4 * (n : ℝ)) := by
        have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      have h2 := Real.log_le_log (by positivity) hsn
      have h12 : Real.log (3 * (n : ℝ) * (4 * (n : ℝ))) = Real.log 12 + 2 * Real.log n := by
        rw [show (3 * (n : ℝ)) * (4 * (n : ℝ)) = 12 * (n : ℝ) ^ 2 by ring,
          Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
      rw [h12] at h2
      have hlog12 : Real.log 12 ≤ 4 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12 / 4)
        have h4 : Real.log 4 ≤ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [Real.log_div (by norm_num) (by norm_num)] at this; linarith
      have hlogn : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos hnpos]
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hfac := log_factorial_ge s n (by omega)
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog3 : Real.log 3 ≤ 3 / 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
      rw [Real.log_div (by norm_num) (by norm_num)] at this; linarith
    have hlog4_le : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith
    nlinarith
  rw [Real.logb, Real.logb]
  have hdiv := div_le_div_of_nonneg_right hlogA hlog2_pos.le
  rw [add_div, mul_div_assoc] at hdiv
  have h15 : 15 * (n : ℝ) / Real.log 2 ≤ 30 * (n : ℝ) := by
    rw [div_le_iff₀ hlog2_pos]; nlinarith
  linarith

/-- Lower tail for `F_G` and `F_G^*` on `familyY r η d`:
at threshold `s ≤ B(n, d) - 60082 * n / log₂ n`, the fraction of graphs in `familyY r η d`
for which either `edgeOr (label cell) G` or `maskedEdgeOr (label cell) G` has circuit size `≤ s`
is at most `2 ^ (-n)`. -/
theorem adjacent_lower_tail {r : ℕ} {η : Bool} {m d : ℕ}
    (hr : 4 ≤ r) (hd : d < (4 * r + if η then 6 else 0) / 6)
    (hm_fit : 2 * Fintype.card (GridBit m) + 1 + 2 * (4 * r + if η then 6 else 0) ≤
      4 * (4 * r + if η then 6 else 0))
    (cell : Vertex r η → Grid m) (hcell : ValidCells cell)
    (s : ℕ) (hs_le : (s : ℝ) ≤ B_bound (4 * r + if η then 6 else 0) d -
      80082 * ((4 * r + if η then 6 else 0 : ℕ) : ℝ) /
        Real.logb 2 ((4 * r + if η then 6 else 0 : ℕ) : ℝ)) :
    let Y := familyY r η d
    let Bad := Y.filter fun G =>
      Fits {edgeOr (label cell) G} s ∨ Fits {maskedEdgeOr (label cell) G} s
    (Bad.card : ℝ) ≤ (Y.card : ℝ) * (2 : ℝ) ^ (-((4 * r + if η then 6 else 0 : ℕ) : ℤ)) := by
  let n := 4 * r + if η then 6 else 0
  let Y := familyY r η d
  let Bad1 := Y.filter fun G => Fits {edgeOr (label cell) G} s
  let Bad2 := Y.filter fun G => Fits {maskedEdgeOr (label cell) G} s
  let Bad := Y.filter fun G =>
    Fits {edgeOr (label cell) G} s ∨ Fits {maskedEdgeOr (label cell) G} s
  have hBad_sub : Bad ⊆ Bad1 ∪ Bad2 := fun G hG => by
    obtain ⟨hGY, h1 | h2⟩ := mem_filter.mp hG
    · exact mem_union_left _ (mem_filter.mpr ⟨hGY, h1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hGY, h2⟩)
  have hBad_card : Bad.card ≤ Bad1.card + Bad2.card :=
    (card_le_card hBad_sub).trans (card_union_le Bad1 Bad2)
  have hn16 : 16 ≤ n := by cases η <;> simp [n] <;> omega
  have hlogb_pos : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hs_le' : (s : ℝ) ≤ B_bound n d - 80082 * (n : ℝ) / Real.logb 2 n := hs_le
  have hs_2n : s ≤ 2 * n := by
    have hB_le : B_bound n d ≤ (3 * (n : ℝ)) / 2 := by
      unfold B_bound
      have : (0 : ℝ) ≤ max 0 ((d : ℝ) - (n : ℝ) / 25) := le_max_left _ _
      linarith
    have hnonneg : (0 : ℝ) ≤ 80082 * (n : ℝ) / Real.logb 2 n := by positivity
    have hs_real : (s : ℝ) ≤ 2 * (n : ℝ) := by linarith
    exact_mod_cast hs_real
  have hsep : Sep2 (label cell) := label_sep2 hcell
  have hBad1_le : (Bad1.card : ℝ) ≤ (2 : ℝ) ^ ((s : ℝ) * Real.logb 2 n + 30 * (n : ℝ)) := by
    rcases eq_or_ne Bad1.card 0 with h0 | hpos
    · rw [h0, Nat.cast_zero]; positivity
    · let A1 : Finset (Table (GridBit m)) := Bad1.image (edgeOr (label cell))
      have hA1_card : A1.card = Bad1.card := by
        refine card_image_of_injOn fun G₁ hG₁ G₂ hG₂ heq => ?_
        have h1 := (mem_filter.mp (mem_filter.mp hG₁).1).2
        have h2 := (mem_filter.mp (mem_filter.mp hG₂).1).2
        exact edgeOr_injective hsep h1.1 h1.2.2.1 h2.1 h2.2.2.1 heq
      have hA1_pos : 0 < A1.card := by rw [hA1_card]; exact Nat.pos_of_ne_zero hpos
      have hD1 : Fintype.card (GridBit m) + 1 + s ≤ 4 * n := by omega
      have hlog := counting_single_log_le A1 s n (by omega) hs_2n hD1
        (fun f hf => by rcases mem_image.mp hf with ⟨G, hG, rfl⟩; exact (mem_filter.mp hG).2)
        hA1_pos
      rw [hA1_card] at hlog
      calc (Bad1.card : ℝ) = (2 : ℝ) ^ (Real.logb 2 (Bad1.card : ℝ)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos))).symm
        _ ≤ (2 : ℝ) ^ ((s : ℝ) * Real.logb 2 n + 30 * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
  have hBad2_le : (Bad2.card : ℝ) ≤ (2 : ℝ) ^ ((s : ℝ) * Real.logb 2 n + 30 * (n : ℝ)) := by
    rcases eq_or_ne Bad2.card 0 with h0 | hpos
    · rw [h0, Nat.cast_zero]; positivity
    · let A2 : Finset (Table (GridBit m ⊕ GridBit m)) := Bad2.image (maskedEdgeOr (label cell))
      have hA2_card : A2.card = Bad2.card := by
        refine card_image_of_injOn fun G₁ hG₁ G₂ hG₂ heq => ?_
        have h1 := (mem_filter.mp (mem_filter.mp hG₁).1).2
        have h2 := (mem_filter.mp (mem_filter.mp hG₂).1).2
        exact maskedEdgeOr_injective hsep h1.1 h1.2.2.1 h2.1 h2.2.2.1 heq
      have hA2_pos : 0 < A2.card := by rw [hA2_card]; exact Nat.pos_of_ne_zero hpos
      have hD2 : Fintype.card (GridBit m ⊕ GridBit m) + 1 + s ≤ 4 * n := by
        rw [Fintype.card_sum]; omega
      have hlog := counting_single_log_le A2 s n (by omega) hs_2n hD2
        (fun f hf => by rcases mem_image.mp hf with ⟨G, hG, rfl⟩; exact (mem_filter.mp hG).2)
        hA2_pos
      rw [hA2_card] at hlog
      calc (Bad2.card : ℝ) = (2 : ℝ) ^ (Real.logb 2 (Bad2.card : ℝ)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos))).symm
        _ ≤ (2 : ℝ) ^ ((s : ℝ) * Real.logb 2 n + 30 * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
  have hY_low := familyY_card_lower hr hd
  have hY_pos : 0 < Y.card := by
    have hprops := exactGraph_props hr (by omega : d ≤ n / 6)
    have hcov := exactGraph_cover hr (by omega : d ≤ n / 6)
    exact card_pos.mpr ⟨exactGraph hr (by omega : d ≤ n / 6),
      mem_filter.mpr ⟨mem_univ _, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2, hcov⟩⟩
  have hY_rpow : (2 : ℝ) ^ (B_bound n d * Real.logb 2 n - 80050 * (n : ℝ)) ≤ (Y.card : ℝ) := by
    calc (2 : ℝ) ^ (B_bound n d * Real.logb 2 n - 80050 * (n : ℝ))
        ≤ (2 : ℝ) ^ (Real.logb 2 (Y.card : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hY_low
      _ = (Y.card : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr hY_pos)
  have hexp_le : (s : ℝ) * Real.logb 2 n + 30 * (n : ℝ) + 1 ≤
      (B_bound n d * Real.logb 2 n - 80050 * (n : ℝ)) - (n : ℝ) := by
    have hmul : (s : ℝ) * Real.logb 2 n ≤
        (B_bound n d - 80082 * (n : ℝ) / Real.logb 2 n) * Real.logb 2 n :=
      mul_le_mul_of_nonneg_right hs_le' hlogb_pos.le
    rw [sub_mul, div_mul_cancel₀ _ hlogb_pos.ne'] at hmul
    have hn16' : (16 : ℝ) ≤ n := by exact_mod_cast hn16
    linarith
  calc (Bad.card : ℝ) ≤ (Bad1.card : ℝ) + (Bad2.card : ℝ) := by exact_mod_cast hBad_card
    _ ≤ (2 : ℝ) ^ ((s : ℝ) * Real.logb 2 n + 30 * (n : ℝ)) +
        (2 : ℝ) ^ ((s : ℝ) * Real.logb 2 n + 30 * (n : ℝ)) := add_le_add hBad1_le hBad2_le
    _ = (2 : ℝ) ^ ((s : ℝ) * Real.logb 2 n + 30 * (n : ℝ) + 1) := by
        rw [Real.rpow_add (by norm_num) ((s : ℝ) * Real.logb 2 n + 30 * (n : ℝ)) 1,
          Real.rpow_one]; ring
    _ ≤ (2 : ℝ) ^ ((B_bound n d * Real.logb 2 n - 80050 * (n : ℝ)) - (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    _ = (2 : ℝ) ^ (B_bound n d * Real.logb 2 n - 80050 * (n : ℝ)) * (2 : ℝ) ^ (-(n : ℤ)) := by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
          zpow_neg, zpow_natCast, Real.rpow_natCast]
    _ ≤ (Y.card : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by gcongr

/-! ## Section 4: Walsh–Hadamard Cheap Circuit Upper Bound & Theorem 11 Assembly -/

/-! ### 4.1 Compositional Circuit Builder -/

/-- A program extending an already-computed set of tables `U`. -/
inductive ProgFrom {D : Type} (U : Finset (Table D)) : List (Table D) → Prop
  | nil : ProgFrom U []
  | cons {l g} : ProgFrom U l → Step (U ∪ l.toFinset) g → ProgFrom U (g :: l)

/-- `FitsExt U W s` means all tables in `W` can be computed using at most `s` gates
    starting from the already-available tables `U` (plus inputs). -/
def FitsExt {D : Type} (U W : Finset (Table D)) (s : ℕ) : Prop :=
  ∃ l : List (Table D), ProgFrom U l ∧ l.length ≤ s ∧ ∀ g ∈ W, Has (U ∪ l.toFinset) g

private theorem step_of_has_sub {D : Type} {U₁ U₂ : Finset (Table D)} {g : Table D}
    (hU : ∀ u ∈ U₁, Has U₂ u) (hstep : Step U₁ g) : Step U₂ g := by
  have hhas : ∀ u, Has U₁ u → Has U₂ u := fun u hu => by
    rcases hu with hin | hmem
    · exact .inl hin
    · exact hU u hmem
  cases hstep with
  | conj a b => exact .conj (hhas _ a) (hhas _ b)
  | disj a b => exact .disj (hhas _ a) (hhas _ b)
  | inv a => exact .inv (hhas _ a)

private theorem step_mono' {D : Type} {U₁ U₂ : Finset (Table D)} (hsub : U₁ ⊆ U₂)
    {g : Table D} (hstep : Step U₁ g) : Step U₂ g :=
  step_of_has_sub (fun _ hu => .inr (hsub hu)) hstep

private theorem progFrom_mono {D : Type} {U₁ U₂ : Finset (Table D)} (hsub : U₁ ⊆ U₂)
    {l : List (Table D)} (hp : ProgFrom U₁ l) : ProgFrom U₂ l := by
  induction hp with
  | nil => exact .nil
  | @cons l g _ hstep ih =>
    exact .cons ih (step_mono' (union_subset_union_left hsub) hstep)

private theorem progFrom_to_program {D : Type} {l : List (Table D)} (hp : ProgFrom ∅ l) :
    Program l := by
  induction hp with
  | nil => exact .nil
  | @cons l g _ hstep ih =>
    rw [empty_union] at hstep
    exact .cons ih hstep

private theorem progFrom_append {D : Type} {U : Finset (Table D)} {l₁ l₂ : List (Table D)}
    (h1 : ProgFrom U l₁) (h2 : ProgFrom (U ∪ l₁.toFinset) l₂) :
    ProgFrom U (l₂ ++ l₁) := by
  induction h2 with
  | nil => exact h1
  | @cons l₂ g _ hstep ih =>
    rw [List.cons_append]
    refine .cons ih ?_
    refine step_mono' ?_ hstep
    intro x hx
    simp only [List.toFinset_append, mem_union] at hx ⊢
    tauto

private theorem progFrom_of_has_sub {D : Type} {U₁ U₂ : Finset (Table D)}
    (hU : ∀ u ∈ U₁, Has U₂ u) {l : List (Table D)} (hp : ProgFrom U₁ l) :
    ProgFrom U₂ l := by
  induction hp with
  | nil => exact .nil
  | @cons l g _ hstep ih =>
    refine .cons ih (step_of_has_sub ?_ hstep)
    intro u hu
    rcases mem_union.mp hu with h1 | h2
    · exact (hU u h1).mono subset_union_left
    · exact .inr (mem_union_right _ h2)

theorem FitsExt.refl {D : Type} {U W : Finset (Table D)} (h : ∀ g ∈ W, Has U g) :
    FitsExt U W 0 :=
  ⟨[], .nil, le_rfl, fun g hg => by simpa using h g hg⟩

theorem FitsExt.mono_len {D : Type} {U W : Finset (Table D)} {s₁ s₂ : ℕ}
    (hs : s₁ ≤ s₂) (h : FitsExt U W s₁) : FitsExt U W s₂ :=
  let ⟨l, hp, hl, hw⟩ := h; ⟨l, hp, hl.trans hs, hw⟩

theorem FitsExt.mono_base {D : Type} {U₁ U₂ W : Finset (Table D)} {s : ℕ}
    (hsub : U₁ ⊆ U₂) (h : FitsExt U₁ W s) : FitsExt U₂ W s :=
  let ⟨l, hp, hl, hw⟩ := h
  ⟨l, progFrom_mono hsub hp, hl, fun g hg => (hw g hg).mono (union_subset_union_left hsub)⟩

theorem FitsExt.mono_target {D : Type} {U W₁ W₂ : Finset (Table D)} {s : ℕ}
    (hsub : W₁ ⊆ W₂) (h : FitsExt U W₂ s) : FitsExt U W₁ s :=
  let ⟨l, hp, hl, hw⟩ := h; ⟨l, hp, hl, fun g hg => hw g (hsub hg)⟩

theorem FitsExt.trans {D : Type} {U V W : Finset (Table D)} {s₁ s₂ : ℕ}
    (h1 : FitsExt U V s₁) (h2 : FitsExt (U ∪ V) W s₂) :
    FitsExt U (V ∪ W) (s₁ + s₂) := by
  obtain ⟨l₁, hp₁, hl₁, hv₁⟩ := h1
  obtain ⟨l₂, hp₂, hl₂, hw₂⟩ := h2
  have hUV : ∀ u ∈ U ∪ V, Has (U ∪ l₁.toFinset) u := fun u hu => by
    rcases mem_union.mp hu with huU | huV
    · exact .inr (mem_union_left _ huU)
    · exact hv₁ u huV
  have hp₂' : ProgFrom (U ∪ l₁.toFinset) l₂ := progFrom_of_has_sub hUV hp₂
  refine ⟨l₂ ++ l₁, progFrom_append hp₁ hp₂', by rw [List.length_append]; omega, ?_⟩
  intro g hg
  have hsub1 : U ∪ l₁.toFinset ⊆ U ∪ (l₂ ++ l₁).toFinset := by
    intro x hx; simp only [List.toFinset_append, mem_union] at hx ⊢; tauto
  rcases mem_union.mp hg with hgV | hgW
  · exact (hv₁ g hgV).mono hsub1
  · rcases hw₂ g hgW with hin | hmem
    · exact .inl hin
    · rcases mem_union.mp hmem with hUVm | hl2m
      · exact (hUV g hUVm).mono hsub1
      · exact .inr (by simp only [List.toFinset_append, mem_union]; tauto)

theorem FitsExt.trans' {D : Type} {U V W : Finset (Table D)} {s₁ s₂ : ℕ}
    (h1 : FitsExt U V s₁) (h2 : FitsExt (U ∪ V) W s₂) :
    FitsExt U W (s₁ + s₂) :=
  (h1.trans h2).mono_target subset_union_right

theorem FitsExt.to_fits {D : Type} {W : Finset (Table D)} {s : ℕ}
    (h : FitsExt ∅ W s) : Fits W s := by
  obtain ⟨l, hp, hl, hw⟩ := h
  refine ⟨l, progFrom_to_program hp, hl, fun g hg => ?_⟩
  simpa using hw g hg

theorem FitsExt.step {D : Type} {U : Finset (Table D)} {g : Table D} (h : Step U g) :
    FitsExt U {g} 1 := by
  refine ⟨[g], .cons .nil (by simpa using h), le_rfl, ?_⟩
  intro x hx; rw [mem_singleton.mp hx]; exact .inr (by simp)

theorem FitsExt.fold_finset {D α : Type} [DecidableEq α] {U : Finset (Table D)}
    (S : Finset α) (f : α → Finset (Table D)) (c : ℕ)
    (hf : ∀ a ∈ S, ∀ U', U ⊆ U' → FitsExt U' (f a) c) :
    FitsExt U (S.biUnion f) (S.card * c) := by
  induction S using Finset.induction_on with
  | empty => simp; exact FitsExt.refl (by simp)
  | @insert a S ha ih =>
    rw [biUnion_insert, card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    have h1 := ih (fun b hb => hf b (mem_insert_of_mem hb))
    have h2 := hf a (mem_insert_self a S) (U ∪ S.biUnion f) subset_union_left
    exact ((h1.trans h2).mono_target (by rw [union_comm])).mono_len (by omega)

theorem FitsExt.fold_fin {D : Type} {U : Finset (Table D)} (n : ℕ)
    (f : Fin n → Finset (Table D)) (c : ℕ)
    (hf : ∀ i : Fin n, ∀ U', U ⊆ U' → FitsExt U' (f i) c) :
    FitsExt U (univ.biUnion f) (n * c) := by
  simpa using FitsExt.fold_finset (univ : Finset (Fin n)) f c (fun i _ => hf i)

/-- Constant False table (`guard ∧ ¬guard`). -/
def constFalse (D : Type) : Table D := fun _ _ => False

/-- Constant True table (`guard ∨ ¬guard`). -/
def constTrue (D : Type) : Table D := fun _ _ => True

/-- Bitwise XOR of two tables. -/
def xorTable {D : Type} (a b : Table D) : Table D := fun x r => a x r ≠ b x r

theorem FitsExt.constFalse {D : Type} (U : Finset (Table D)) :
    FitsExt U {AdjacentReversal.constFalse D} 2 := by
  have h1 : FitsExt U {neg (guard D)} 1 := FitsExt.step (.inv (.inl (.inl rfl)))
  have heq : AdjacentReversal.constFalse D = both (guard D) (neg (guard D)) := by
    funext b r; apply propext; simp [AdjacentReversal.constFalse, both, neg]
  have h2 : FitsExt (U ∪ {neg (guard D)}) {AdjacentReversal.constFalse D} 1 :=
    FitsExt.step (heq ▸ .conj (.inl (.inl rfl)) (.inr (mem_union_right _ (mem_singleton_self _))))
  exact h1.trans' h2

theorem FitsExt.constTrue {D : Type} (U : Finset (Table D)) :
    FitsExt U {AdjacentReversal.constTrue D} 2 := by
  have h1 : FitsExt U {neg (guard D)} 1 := FitsExt.step (.inv (.inl (.inl rfl)))
  have heq : AdjacentReversal.constTrue D = either (guard D) (neg (guard D)) := by
    funext b r; apply propext; simp [AdjacentReversal.constTrue, either, neg]; tauto
  have h2 : FitsExt (U ∪ {neg (guard D)}) {AdjacentReversal.constTrue D} 1 :=
    FitsExt.step (heq ▸ .disj (.inl (.inl rfl)) (.inr (mem_union_right _ (mem_singleton_self _))))
  exact h1.trans' h2

theorem FitsExt.xor {D : Type} {U : Finset (Table D)} {a b : Table D}
    (ha : Has U a) (hb : Has U b) :
    FitsExt U {xorTable a b} 4 := by
  have h1 : FitsExt U {both a b} 1 := FitsExt.step (.conj ha hb)
  have h2 : FitsExt (U ∪ {both a b}) {either a b} 1 :=
    FitsExt.step (.disj (ha.mono subset_union_left) (hb.mono subset_union_left))
  have h3 : FitsExt (U ∪ ({both a b} ∪ {either a b})) {neg (both a b)} 1 :=
    FitsExt.step (.inv (.inr (mem_union_right _ (mem_union_left _ (mem_singleton_self _)))))
  have heq : xorTable a b = both (either a b) (neg (both a b)) := by
    funext x r; apply propext
    simp only [xorTable, both, either, neg, ne_eq]
    by_cases h1' : a x r <;> by_cases h2' : b x r <;> simp [h1', h2']
  have h4 : FitsExt (U ∪ (({both a b} ∪ {either a b}) ∪ {neg (both a b)})) {xorTable a b} 1 :=
    FitsExt.step (heq ▸ .conj
      (.inr (mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))))
      (.inr (mem_union_right _ (mem_union_right _ (mem_singleton_self _)))))
  exact (((h1.trans h2).trans h3).trans' h4).mono_len (by omega)

/-! ### 4.2 `k`-bit Two's-Complement Arithmetic on `Table D` -/

/-- A `k`-bit word of Boolean tables. -/
abbrev Word (D : Type) (k : ℕ) := Fin k → Table D

/-- The set of `k` bit-tables of a word. -/
def wordSet {D : Type} {k : ℕ} (w : Word D k) : Finset (Table D) := univ.image w

/-- Unsigned integer value of a `k`-bit word at input `(b, r)`. -/
def wordNat {D : Type} {k : ℕ} (w : Word D k) (b : Bool) (r : Finset D) : ℕ :=
  ∑ i : Fin k, if w i b r then 2 ^ i.val else 0

/-- Modular value in `ZMod (2^k)` of a `k`-bit word at input `(b, r)`. -/
def wordZMod {D : Type} {k : ℕ} (w : Word D k) (b : Bool) (r : Finset D) : ZMod (2 ^ k) :=
  (wordNat w b r : ZMod (2 ^ k))

theorem wordNat_lt {D : Type} {k : ℕ} (w : Word D k) (b : Bool) (r : Finset D) :
    wordNat w b r < 2 ^ k := by
  induction k with
  | zero => simp [wordNat]
  | succ k ih =>
    unfold wordNat
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlt := ih (fun i => w i.castSucc)
    unfold wordNat at hlt
    dsimp only at hlt
    have hlast : (if w (Fin.last k) b r then 2 ^ k else 0) ≤ 2 ^ k := by split_ifs <;> omega
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [hpow]; omega

/-- Full-adder sum bit `a ⊕ b ⊕ c` and carry bit `(a ∧ b) ∨ (c ∧ (a ⊕ b))` in 11 gates. -/
private theorem fullAdder_fits {D : Type} {U : Finset (Table D)} {a b c : Table D}
    (ha : Has U a) (hb : Has U b) (hc : Has U c) :
    let ab := xorTable a b
    let sumBit := xorTable ab c
    let carryBit := either (both a b) (both c ab)
    FitsExt U {sumBit, carryBit} 11 := by
  intro ab sumBit carryBit
  have h1 : FitsExt U {ab} 4 := FitsExt.xor ha hb
  have h2 : FitsExt (U ∪ {ab}) {sumBit} 4 :=
    FitsExt.xor (.inr (mem_union_right _ (mem_singleton_self _))) (hc.mono subset_union_left)
  have h3 : FitsExt (U ∪ ({ab} ∪ {sumBit})) {both a b} 1 :=
    FitsExt.step (.conj (ha.mono subset_union_left) (hb.mono subset_union_left))
  have h4 : FitsExt (U ∪ (({ab} ∪ {sumBit}) ∪ {both a b})) {both c ab} 1 :=
    FitsExt.step (.conj (hc.mono subset_union_left)
      (.inr (mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_singleton_self _))))))
  have h5 : FitsExt (U ∪ ((({ab} ∪ {sumBit}) ∪ {both a b}) ∪ {both c ab})) {carryBit} 1 :=
    FitsExt.step (.disj
      (.inr (mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))))
      (.inr (mem_union_right _ (mem_union_right _ (mem_singleton_self _)))))
  exact ((((h1.trans h2).trans h3).trans h4).trans h5).mono_target (by
    intro x hx; simp only [mem_insert, mem_singleton, mem_union] at hx ⊢; tauto)

/-- Ripple-carry addition with an initial carry-in bit `cin`. -/
private theorem rippleAdd_fits {D : Type} (k : ℕ) {U : Finset (Table D)}
    (w₁ w₂ : Word D k) (cin : Table D)
    (h1 : ∀ i, Has U (w₁ i)) (h2 : ∀ i, Has U (w₂ i)) (hc : Has U cin) :
    ∃ (out : Word D k) (cout : Table D),
      FitsExt U (wordSet out ∪ {cout}) (11 * k) ∧
      ∀ b r, wordNat out b r + (if cout b r then 2 ^ k else 0) =
        wordNat w₁ b r + wordNat w₂ b r + (if cin b r then 1 else 0) := by
  induction k with
  | zero =>
    refine ⟨fun i => i.elim0, cin, ?_, fun b r => by simp [wordNat]⟩
    simpa [wordSet] using FitsExt.refl (fun g hg => by rw [mem_singleton.mp hg]; exact hc)
  | succ k ih =>
    obtain ⟨out₀, cout₀, hfit₀, hval₀⟩ := ih (fun i => w₁ i.castSucc) (fun i => w₂ i.castSucc)
      (fun i => h1 i.castSucc) (fun i => h2 i.castSucc)
    let a := w₁ (Fin.last k)
    let b := w₂ (Fin.last k)
    let sumBit := xorTable (xorTable a b) cout₀
    let carryBit := either (both a b) (both cout₀ (xorTable a b))
    have hstep : FitsExt (U ∪ (wordSet out₀ ∪ {cout₀})) {sumBit, carryBit} 11 :=
      fullAdder_fits ((h1 (Fin.last k)).mono subset_union_left)
        ((h2 (Fin.last k)).mono subset_union_left)
        (.inr (mem_union_right _ (mem_union_right _ (mem_singleton_self _))))
    let out : Word D (k + 1) := Fin.snoc out₀ sumBit
    refine ⟨out, carryBit, ?_, ?_⟩
    · refine ((hfit₀.trans hstep).mono_target ?_).mono_len (by omega)
      intro x hx
      simp only [wordSet, mem_union, mem_image, mem_univ, true_and, mem_insert, mem_singleton] at hx ⊢
      rcases hx with ⟨i, rfl⟩ | rfl
      · refine Fin.lastCases ?_ ?_ i
        · right; left; simp [out]
        · intro j; left; left; exact ⟨j, by simp [out]⟩
      · right; right; rfl
    · intro bg rg
      have h0 := hval₀ bg rg
      have hwn : wordNat out bg rg = wordNat out₀ bg rg + if sumBit bg rg then 2 ^ k else 0 := by
        unfold wordNat; rw [Fin.sum_univ_castSucc]; simp [out]
      have hw1 : wordNat w₁ bg rg = wordNat (fun i => w₁ i.castSucc) bg rg + if a bg rg then 2 ^ k else 0 := by
        unfold wordNat; rw [Fin.sum_univ_castSucc]; rfl
      have hw2 : wordNat w₂ bg rg = wordNat (fun i => w₂ i.castSucc) bg rg + if b bg rg then 2 ^ k else 0 := by
        unfold wordNat; rw [Fin.sum_univ_castSucc]; rfl
      have hbit : (if sumBit bg rg then 1 else 0) + 2 * (if carryBit bg rg then 1 else 0) =
          (if a bg rg then 1 else 0) + (if b bg rg then 1 else 0) + (if cout₀ bg rg then 1 else 0) := by
        simp only [sumBit, carryBit, xorTable, either, both, ne_eq]
        by_cases ha' : a bg rg <;> by_cases hb' : b bg rg <;> by_cases hc' : cout₀ bg rg <;>
          simp [ha', hb', hc']
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [hwn, hw1, hw2, hpow]
      have hmul : (if sumBit bg rg then 2 ^ k else 0) + (if carryBit bg rg then 2 * 2 ^ k else 0) =
          (if a bg rg then 2 ^ k else 0) + (if b bg rg then 2 ^ k else 0) +
          (if cout₀ bg rg then 2 ^ k else 0) := by
        have h1' : ∀ p : Prop, [Decidable p] → (if p then 1 else 0) * 2 ^ k = if p then 2 ^ k else 0 := by
          intro p _; split_ifs <;> simp
        have h2' : ∀ p : Prop, [Decidable p] → 2 * (if p then 1 else 0) * 2 ^ k = if p then 2 * 2 ^ k else 0 := by
          intro p _; split_ifs <;> ring
        have := congrArg (· * 2 ^ k) hbit
        simp only [add_mul, h1', h2'] at this
        exact this
      linarith

/-- `k`-bit addition modulo `2^k` in `11*k + 2` gates. -/
theorem addWord_fits {D : Type} {k : ℕ} {U : Finset (Table D)} (w₁ w₂ : Word D k)
    (h1 : ∀ i, Has U (w₁ i)) (h2 : ∀ i, Has U (w₂ i)) :
    ∃ out : Word D k, FitsExt U (wordSet out) (11 * k + 2) ∧
      ∀ b r, wordZMod out b r = wordZMod w₁ b r + wordZMod w₂ b r := by
  have h0 : FitsExt U {constFalse D} 2 := FitsExt.constFalse U
  obtain ⟨out, cout, hfit, hval⟩ := rippleAdd_fits k w₁ w₂ (constFalse D)
    (fun i => (h1 i).mono subset_union_left) (fun i => (h2 i).mono subset_union_left)
    (.inr (mem_union_right _ (mem_singleton_self _)))
  refine ⟨out, ((h0.trans' hfit).mono_target subset_union_left).mono_len (by omega), fun b r => ?_⟩
  have hv := hval b r
  simp only [constFalse, ↓reduceIte, add_zero] at hv
  simp only [wordZMod, ← Nat.cast_add, ← hv]
  rw [Nat.cast_add]
  split_ifs
  · simp
  · simp

/-- `k`-bit subtraction modulo `2^k` (`w₁ - w₂ = w₁ + ~w₂ + 1`) in `12*k + 2` gates. -/
theorem subWord_fits {D : Type} {k : ℕ} {U : Finset (Table D)} (w₁ w₂ : Word D k)
    (h1 : ∀ i, Has U (w₁ i)) (h2 : ∀ i, Has U (w₂ i)) :
    ∃ out : Word D k, FitsExt U (wordSet out) (12 * k + 2) ∧
      ∀ b r, wordZMod out b r = wordZMod w₁ b r - wordZMod w₂ b r := by
  let nw₂ : Word D k := fun i => neg (w₂ i)
  have hinv : FitsExt U (wordSet nw₂) k := by
    have h := FitsExt.fold_fin k (fun i => {nw₂ i}) 1 fun i U' hU' =>
      FitsExt.step (.inv ((h2 i).mono hU'))
    refine (h.mono_target ?_).mono_len (by omega)
    intro x hx; rcases mem_image.mp hx with ⟨i, _, rfl⟩
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_singleton_self _⟩
  have h1bit : FitsExt (U ∪ wordSet nw₂) {constTrue D} 2 := FitsExt.constTrue _
  obtain ⟨out, cout, hfit, hval⟩ := rippleAdd_fits k w₁ nw₂ (constTrue D)
    (fun i => (h1 i).mono (subset_union_left.trans subset_union_left))
    (fun i => .inr (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))))
    (.inr (mem_union_right _ (mem_singleton_self _)))
  have hfit' : FitsExt (U ∪ (wordSet nw₂ ∪ {constTrue D})) (wordSet out ∪ {cout}) (11 * k) :=
    hfit.mono_base (by intro x hx; simp only [mem_union] at hx ⊢; tauto)
  refine ⟨out, (((hinv.trans h1bit).trans' hfit').mono_target subset_union_left).mono_len (by omega),
    fun b r => ?_⟩
  have hcomp : wordNat nw₂ b r + wordNat w₂ b r + 1 = 2 ^ k := by
    have hsum : wordNat nw₂ b r + wordNat w₂ b r = ∑ i : Fin k, 2 ^ i.val := by
      unfold wordNat; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [nw₂, neg]; by_cases h : w₂ i b r <;> simp [h]
    have hgeom : ∀ n : ℕ, ∑ i : Fin n, 2 ^ i.val + 1 = 2 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        omega
    have := hgeom k; omega
  have hv := hval b r
  simp only [constTrue, ↓reduceIte] at hv
  have hadd : wordNat out b r + wordNat w₂ b r + (if cout b r then 2 ^ k else 0) =
      wordNat w₁ b r + 2 ^ k := by omega
  have hzm := congrArg (Nat.cast (R := ZMod (2 ^ k))) hadd
  simp only [Nat.cast_add, ZMod.natCast_self, add_zero] at hzm
  have hcout0 : ((if cout b r then 2 ^ k else 0 : ℕ) : ZMod (2 ^ k)) = 0 := by
    split_ifs <;> simp
  rw [hcout0, add_zero] at hzm
  exact eq_sub_of_add_eq hzm

/-- Bit-to-word embedding (`0` or `1` as a `k`-bit word) in `2` gates. -/
theorem bitToWord_fits {D : Type} {k : ℕ} (hk : 1 ≤ k) {U : Finset (Table D)} (t : Table D)
    (ht : Has U t) :
    ∃ out : Word D k, FitsExt U (wordSet out) 2 ∧
      ∀ b r, wordNat out b r = if t b r then 1 else 0 := by
  let out : Word D k := fun i => if i.val = 0 then t else constFalse D
  refine ⟨out, ?_, fun b r => ?_⟩
  · obtain ⟨l, hp, hl, hmem⟩ := FitsExt.constFalse U
    refine ⟨l, hp, hl, fun g hg => ?_⟩
    rcases mem_image.mp hg with ⟨i, _, rfl⟩
    simp only [out]
    split_ifs
    · exact ht.mono subset_union_left
    · exact hmem _ (mem_singleton_self _)
  · unfold wordNat
    rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
    · simp [out]
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [out, hne, constFalse]
    · intro h; exact (h (mem_univ _)).elim

/-- Zero word in `2` gates. -/
theorem zeroWord_fits {D : Type} (k : ℕ) (U : Finset (Table D)) :
    ∃ out : Word D k, FitsExt U (wordSet out) 2 ∧ ∀ b r, wordNat out b r = 0 := by
  refine ⟨fun _ => constFalse D, (FitsExt.constFalse U).mono_target ?_, fun b r => by simp [wordNat, constFalse]⟩
  intro x hx; rcases mem_image.mp hx with ⟨_, _, rfl⟩; exact mem_singleton_self _

/-- Right shift by `s` bits in `2` gates: `wordNat out = wordNat w / 2^s`. -/
theorem shrWord_fits {D : Type} {k : ℕ} {U : Finset (Table D)} (w : Word D k)
    (hw : ∀ i, Has U (w i)) (s : ℕ) :
    ∃ out : Word D k, FitsExt U (wordSet out) 2 ∧
      ∀ b r, wordNat out b r = wordNat w b r / 2 ^ s := by
  let out : Word D k := fun i => if h : i.val + s < k then w ⟨i.val + s, h⟩ else constFalse D
  refine ⟨out, ?_, fun b r => ?_⟩
  · have h0 := FitsExt.constFalse U
    obtain ⟨l, hp, hl, hmem⟩ := h0
    refine ⟨l, hp, hl, fun g hg => ?_⟩
    rcases mem_image.mp hg with ⟨i, _, rfl⟩
    simp only [out]
    split_ifs
    · exact (hw _).mono subset_union_left
    · exact hmem _ (mem_singleton_self _)
  · have hstep : ∀ (n : ℕ) (v : Word D n),
        wordNat (fun i : Fin n => if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else constFalse D) b r =
        wordNat v b r / 2 := by
      intro n v
      cases n with
      | zero => simp [wordNat]
      | succ n =>
        unfold wordNat
        have hL : ∑ i : Fin (n + 1), (if (if h : i.val + 1 < n + 1 then v ⟨i.val + 1, h⟩ else constFalse D) b r then 2 ^ i.val else 0) =
            ∑ i : Fin n, if v i.succ b r then 2 ^ i.val else 0 := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, Nat.add_lt_add_iff_right, Fin.isLt, ↓reduceDIte,
            lt_self_iff_false, constFalse, ↓reduceIte, add_zero]
          rfl
        have hR : ∑ i : Fin (n + 1), (if v i b r then 2 ^ i.val else 0) =
            (if v 0 b r then 1 else 0) + 2 * ∑ i : Fin n, if v i.succ b r then 2 ^ i.val else 0 := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, pow_zero, Fin.val_succ]
          congr 1
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
        rw [hL, hR]
        split_ifs <;> omega
    clear hw
    induction s generalizing w with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      unfold wordNat; refine Finset.sum_congr rfl fun i _ => ?_
      simp [out]
    | succ s ih =>
      let w1 : Word D k := fun i => if h : i.val + 1 < k then w ⟨i.val + 1, h⟩ else constFalse D
      have heq : out = (fun i : Fin k => if h : i.val + s < k then w1 ⟨i.val + s, h⟩ else constFalse D) := by
        funext i; simp only [out, w1]
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [heq, ih w1, hstep k w, Nat.div_div_eq_div_mul, pow_succ']

/-- `k`-bit schoolbook multiplication modulo `2^k` in `k * (12 * k + 4) + 2` gates. -/
theorem mulWord_fits {D : Type} {k : ℕ} {U : Finset (Table D)} (w₁ w₂ : Word D k)
    (h1 : ∀ i, Has U (w₁ i)) (h2 : ∀ i, Has U (w₂ i)) :
    ∃ out : Word D k, FitsExt U (wordSet out) (k * (12 * k + 4) + 2) ∧
      ∀ b r, wordZMod out b r = wordZMod w₁ b r * wordZMod w₂ b r := by
  have hprefix : ∀ (m : ℕ) (hm : m ≤ k),
      ∃ acc : Word D k, FitsExt U (wordSet acc) (m * (12 * k + 4) + 2) ∧
        ∀ b r, wordZMod acc b r =
          wordZMod w₁ b r * ∑ i : Fin m, if w₂ ⟨i.val, by omega⟩ b r then (2 ^ i.val : ZMod (2 ^ k)) else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨z, hz, hzv⟩ := zeroWord_fits k U
      exact ⟨z, hz.mono_len (by omega), fun b r => by simp [wordZMod, hzv]⟩
    | succ m ih =>
      intro hm
      obtain ⟨acc, hacc, haccv⟩ := ih (by omega)
      -- Form shifted-and-masked partial product `p_j = if j ≥ m then w₁ (j - m) ∧ w₂ m else False`
      let pp : Word D k := fun j =>
        if h : m ≤ j.val then both (w₁ ⟨j.val - m, by omega⟩) (w₂ ⟨m, by omega⟩) else constFalse D
      have hpp_fit : FitsExt (U ∪ wordSet acc) (wordSet pp) (k + 2) := by
        have hcf := FitsExt.constFalse (U ∪ wordSet acc)
        have hand : FitsExt ((U ∪ wordSet acc) ∪ {constFalse D}) (wordSet pp) k := by
          have h := FitsExt.fold_fin (U := (U ∪ wordSet acc) ∪ {constFalse D}) k (fun j => {pp j}) 1
            fun j U' hU' => by
              simp only [pp]
              split_ifs
              · exact FitsExt.step (.conj ((h1 _).mono (subset_union_left.trans (subset_union_left.trans hU')))
                  ((h2 _).mono (subset_union_left.trans (subset_union_left.trans hU'))))
              · exact (FitsExt.refl fun g hg => by
                  rw [mem_singleton.mp hg]
                  exact .inr (hU' (mem_union_right _ (mem_singleton_self _)))).mono_len (by omega)
          refine (h.mono_target ?_).mono_len (by omega)
          intro x hx; rcases mem_image.mp hx with ⟨j, _, rfl⟩
          exact mem_biUnion.mpr ⟨j, mem_univ j, mem_singleton_self _⟩
        exact (hcf.trans' hand).mono_len (by omega)
      have hpp_val : ∀ b r, wordZMod pp b r =
          wordZMod w₁ b r * (if w₂ ⟨m, by omega⟩ b r then (2 ^ m : ZMod (2 ^ k)) else 0) := by
        intro b r
        by_cases hbm : w₂ ⟨m, by omega⟩ b r
        · simp only [hbm, ↓reduceIte, wordZMod, wordNat, Nat.cast_sum]
          rw [Finset.sum_mul]
          -- Split sum over `j : Fin k` into `j < m` (0) and `m ≤ j`
          have hsplit : ∑ j : Fin k, ((if pp j b r then 2 ^ j.val else 0 : ℕ) : ZMod (2 ^ k)) =
              ∑ j : Fin k, ((if w₁ j b r then 2 ^ j.val else 0 : ℕ) : ZMod (2 ^ k)) * (2 ^ m : ZMod (2 ^ k)) := by
            have hL : ∑ j : Fin k, ((if pp j b r then 2 ^ j.val else 0 : ℕ) : ZMod (2 ^ k)) =
                ∑ i : Fin (k - m), ((if w₁ ⟨i.val, by omega⟩ b r then 2 ^ (i.val + m) else 0 : ℕ) : ZMod (2 ^ k)) := by
              rw [← Finset.sum_filter_add_sum_filter_not univ (fun j : Fin k => m ≤ j.val)]
              have h0 : ∑ j ∈ univ.filter (fun j : Fin k => ¬ m ≤ j.val),
                  ((if pp j b r then 2 ^ j.val else 0 : ℕ) : ZMod (2 ^ k)) = 0 :=
                Finset.sum_eq_zero fun j hj => by
                  have hlt := (mem_filter.mp hj).2; simp [pp, hlt, constFalse]
              rw [h0, add_zero]
              refine Finset.sum_bij (fun j hj => ⟨j.val - m, by have := (mem_filter.mp hj).2; omega⟩)
                (fun _ _ => mem_univ _)
                (fun j₁ h₁ j₂ h₂ heq => by
                  have := (mem_filter.mp h₁).2; have := (mem_filter.mp h₂).2
                  have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega))
                (fun i _ => ⟨⟨i.val + m, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩,
                  Fin.ext (by dsimp only; omega)⟩)
                (fun j hj => by
                  have hge : m ≤ j.val := (mem_filter.mp hj).2
                  simp only [pp, dite_eq_left hge, both, hbm, and_true]
                  have heq : j.val - m + m = j.val := Nat.sub_add_cancel hge
                  rw [heq])
            have hR : ∑ j : Fin k, ((if w₁ j b r then 2 ^ j.val else 0 : ℕ) : ZMod (2 ^ k)) * (2 ^ m : ZMod (2 ^ k)) =
                ∑ i : Fin (k - m), ((if w₁ ⟨i.val, by omega⟩ b r then 2 ^ (i.val + m) else 0 : ℕ) : ZMod (2 ^ k)) := by
              rw [← Finset.sum_filter_add_sum_filter_not univ (fun j : Fin k => j.val < k - m)]
              have h0 : ∑ j ∈ univ.filter (fun j : Fin k => ¬ j.val < k - m),
                  ((if w₁ j b r then 2 ^ j.val else 0 : ℕ) : ZMod (2 ^ k)) * (2 ^ m : ZMod (2 ^ k)) = 0 :=
                Finset.sum_eq_zero fun j hj => by
                  have hge := (mem_filter.mp hj).2
                  split_ifs
                  · rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
                    have hdvd : (2 ^ k : ℕ) ∣ 2 ^ (j.val + m) := Nat.pow_dvd_pow 2 (by omega)
                    have : ((2 ^ (j.val + m) : ℕ) : ZMod (2 ^ k)) = 0 :=
                      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
                    simpa using this
                  · simp
              rw [h0, add_zero]
              refine Finset.sum_bij (fun j hj => ⟨j.val, (mem_filter.mp hj).2⟩)
                (fun _ _ => mem_univ _)
                (fun j₁ _ j₂ _ heq => Fin.ext (congrArg (fun x : Fin (k - m) => x.val) heq))
                (fun i _ => ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩,
                  Fin.ext rfl⟩)
                (fun j _ => by
                  split_ifs
                  · rw [pow_add]; push_cast; ring
                  · simp)
            rw [hL, hR]
          exact hsplit
        · simp only [hbm, ↓reduceIte, mul_zero, wordZMod, wordNat]
          have h0 : ∑ j : Fin k, (if pp j b r then 2 ^ j.val else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by
              have hfalse : ¬ pp j b r := by
                simp only [pp]
                split_ifs
                · simp [both, hbm]
                · simp [constFalse]
              simp [hfalse]
          rw [h0]; simp
      obtain ⟨acc', hadd, haddv⟩ := addWord_fits (U := (U ∪ wordSet acc) ∪ wordSet pp) acc pp
        (fun i => .inr (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))))
        (fun i => .inr (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
      have hadd' : FitsExt (U ∪ (wordSet acc ∪ wordSet pp)) (wordSet acc') (11 * k + 2) :=
        hadd.mono_base (by intro x hx; simp only [mem_union] at hx ⊢; tauto)
      refine ⟨acc', (((hacc.trans hpp_fit).trans' hadd').mono_len (by ring_nf; omega)), fun b r => ?_⟩
      rw [haddv, haccv, hpp_val, Fin.sum_univ_castSucc, mul_add]
      rfl
  obtain ⟨out, hfit, hval⟩ := hprefix k le_rfl
  refine ⟨out, hfit, fun b r => ?_⟩
  rw [hval]
  congr 1
  simp only [wordZMod, wordNat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- Nonzero test `wordNat w ≠ 0` (OR of all `k` bits) in `k + 2` gates. -/
theorem wordNonZero_fits {D : Type} {k : ℕ} {U : Finset (Table D)} (w : Word D k)
    (hw : ∀ i, Has U (w i)) :
    ∃ out : Table D, FitsExt U {out} (k + 2) ∧
      ∀ b r, out b r ↔ wordNat w b r ≠ 0 := by
  have hprefix : ∀ (m : ℕ) (hm : m ≤ k),
      ∃ t : Table D, FitsExt U {t} (m + 2) ∧
        ∀ b r, t b r ↔ ∃ i : Fin m, w ⟨i.val, by omega⟩ b r := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨constFalse D, FitsExt.constFalse U, fun _ _ => by simp [constFalse]⟩
    | succ m ih =>
      intro hm
      obtain ⟨t, ht, htv⟩ := ih (by omega)
      let t' := either t (w ⟨m, by omega⟩)
      have hstep : FitsExt (U ∪ {t}) {t'} 1 :=
        FitsExt.step (.disj (.inr (mem_union_right _ (mem_singleton_self _)))
          ((hw _).mono subset_union_left))
      refine ⟨t', (ht.trans' hstep).mono_len (by omega), fun b r => ?_⟩
      simp only [t', either, htv]
      constructor
      · rintro (⟨i, hi⟩ | hm')
        · exact ⟨i.castSucc, hi⟩
        · exact ⟨Fin.last m, hm'⟩
      · rintro ⟨i, hi⟩
        refine Fin.lastCases ?_ ?_ i hi
        · intro h; exact .inr h
        · intro j h; exact .inl ⟨j, h⟩
  obtain ⟨out, hfit, hout⟩ := hprefix k le_rfl
  refine ⟨out, hfit, fun b r => ?_⟩
  rw [hout]
  constructor
  · rintro ⟨i, hi⟩
    have hpos : 0 < wordNat w b r := by
      unfold wordNat
      calc 0 < 2 ^ i.val := by positivity
        _ = (if w i b r then 2 ^ i.val else 0) := by simp [hi]
        _ ≤ ∑ j : Fin k, if w j b r then 2 ^ j.val else 0 :=
          Finset.single_le_sum (f := fun j : Fin k => if w j b r then 2 ^ j.val else 0)
            (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  · intro hne
    by_contra hall; push Not at hall
    have h0 : wordNat w b r = 0 := Finset.sum_eq_zero fun i _ => by simp [hall i]
    exact hne h0

/-! ### 4.3 Walsh–Hadamard Transform (WHT) & Triple XOR Count Circuit -/

/-- Bitwise XOR on `Fin (2 ^ b)`. -/
def xor2 {b : ℕ} (x y : Fin (2 ^ b)) : Fin (2 ^ b) :=
  ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩

@[simp] theorem xor2_val {b : ℕ} (x y : Fin (2 ^ b)) : (xor2 x y).val = x.val ^^^ y.val := rfl

theorem xor2_comm {b : ℕ} (x y : Fin (2 ^ b)) : xor2 x y = xor2 y x :=
  Fin.ext (Nat.xor_comm x.val y.val)

theorem xor2_assoc {b : ℕ} (x y z : Fin (2 ^ b)) : xor2 (xor2 x y) z = xor2 x (xor2 y z) :=
  Fin.ext (Nat.xor_assoc x.val y.val z.val)

theorem xor2_self {b : ℕ} (x : Fin (2 ^ b)) : (xor2 x x).val = 0 := Nat.xor_self x.val

/-- Walsh–Hadamard sign `(-1)^(x · y)` on `Fin (2 ^ b)`. -/
def whtSign {b : ℕ} (x y : Fin (2 ^ b)) : ℤ :=
  ∏ i : Fin b, if x.val.testBit i.val && y.val.testBit i.val then (-1 : ℤ) else 1

theorem whtSign_xor_right {b : ℕ} (x y₁ y₂ : Fin (2 ^ b)) :
    whtSign x (xor2 y₁ y₂) = whtSign x y₁ * whtSign x y₂ := by
  unfold whtSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [xor2_val, Nat.testBit_xor]
  cases x.val.testBit i.val <;> cases y₁.val.testBit i.val <;> cases y₂.val.testBit i.val <;> rfl

theorem sum_whtSign {b : ℕ} (y : Fin (2 ^ b)) :
    ∑ x : Fin (2 ^ b), whtSign x y = if y.val = 0 then (2 ^ b : ℤ) else 0 := by
  induction b with
  | zero =>
    simp [whtSign]
  | succ b ih =>
    -- Split `x : Fin (2^(b+1))` into low `b` bits `x₀ : Fin (2^b)` and high bit `hi : Bool`.
    let e : Fin (2 ^ b) × Bool ≃ Fin (2 ^ (b + 1)) :=
      { toFun := fun p => ⟨p.1.val + if p.2 then 2 ^ b else 0, by
          have h1 := p.1.isLt; have hpow : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by ring
          split_ifs <;> omega⟩
        invFun := fun x => (⟨x.val % 2 ^ b, Nat.mod_lt _ (by positivity)⟩, decide (2 ^ b ≤ x.val))
        left_inv := fun ⟨x₀, hi⟩ => by
          have hlt := x₀.isLt
          cases hi <;> simp only [Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, add_zero]
          · exact ⟨Fin.ext (Nat.mod_eq_of_lt hlt), decide_eq_false (by omega)⟩
          · exact ⟨Fin.ext (by dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]), decide_eq_true (by omega)⟩
        right_inv := fun x => by
          apply Fin.ext; dsimp only
          have hlt := x.isLt; have hpow : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by ring
          by_cases h : 2 ^ b ≤ x.val
          · simp only [decide_eq_true h, ↓reduceIte]
            have : x.val % 2 ^ b = x.val - 2 ^ b := by
              rw [show x.val = (x.val - 2 ^ b) + 2 ^ b by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
              omega
            omega
          · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, add_zero]
            exact Nat.mod_eq_of_lt (by omega) }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    let y₀ : Fin (2 ^ b) := ⟨y.val % 2 ^ b, Nat.mod_lt _ (by positivity)⟩
    have hsplit : ∀ (x₀ : Fin (2 ^ b)) (hi : Bool),
        whtSign (e (x₀, hi)) y =
          whtSign x₀ y₀ * (if hi && y.val.testBit b then (-1 : ℤ) else 1) := by
      intro x₀ hi
      unfold whtSign
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        have hlt_b : i.val < b := i.isLt
        have hxbit : (e (x₀, hi)).val.testBit i.val = x₀.val.testBit i.val := by
          dsimp only [e, Equiv.coe_fn_mk]
          cases hi
          · simp
          · simp only [↓reduceIte]
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have hdvd : 2 ^ i.val ∣ 2 ^ b := Nat.pow_dvd_pow 2 hlt_b.le
            have hq : (x₀.val + 2 ^ b) / 2 ^ i.val = x₀.val / 2 ^ i.val + 2 ^ (b - i.val) := by
              rw [Nat.add_div_of_dvd_left hdvd, Nat.pow_div hlt_b.le (by norm_num)]
            have heven : 2 ∣ 2 ^ (b - i.val) := dvd_pow_self 2 (by omega)
            rw [hq, Nat.add_mod, Nat.mod_eq_zero_of_dvd heven, add_zero, Nat.mod_mod]
        have hybit : y.val.testBit i.val = y₀.val.testBit i.val := by
          dsimp only [y₀]; rw [Nat.testBit_mod_two_pow]; simp [hlt_b]
        simp only [Fin.val_castSucc, hxbit, hybit]
      · have hhib : (e (x₀, hi)).val.testBit b = hi := by
          dsimp only [e, Equiv.coe_fn_mk]
          have hxlt := x₀.isLt
          rw [Nat.testBit_eq_decide_div_mod_eq]
          cases hi
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.div_eq_of_lt hxlt]; decide
          · simp only [↓reduceIte]
            rw [Nat.add_div_right _ (by positivity : 0 < 2 ^ b), Nat.div_eq_of_lt hxlt]; decide
        simp only [Fin.val_last, hhib]
    simp only [hsplit, Fintype.sum_bool, Bool.true_and, Bool.false_and, ← mul_add]
    rw [← Finset.sum_mul, ih y₀]
    have hy_bit : y.val.testBit b = decide (2 ^ b ≤ y.val) := by
      have hlt := y.isLt; have hpow : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by ring
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases h : 2 ^ b ≤ y.val
      · simp only [decide_eq_true h]
        have hq : y.val / 2 ^ b = 1 := by
          have h1 : 1 ≤ y.val / 2 ^ b := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
          have h2 : y.val / 2 ^ b < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
          omega
        rw [hq]; decide
      · simp only [decide_eq_false h, Nat.div_eq_of_lt (by omega : y.val < 2 ^ b)]; decide
    rw [hy_bit]
    by_cases hhi : 2 ^ b ≤ y.val
    · simp only [decide_eq_true hhi, ↓reduceIte]
      have hpos2 : 0 < 2 ^ b := Nat.two_pow_pos b
      have hne0 : y.val ≠ 0 := by omega
      simp [hne0]
    · simp only [decide_eq_false hhi, Bool.false_eq_true, ↓reduceIte]
      have hy0_eq : y₀.val = y.val := Nat.mod_eq_of_lt (by omega)
      rw [hy0_eq]
      split_ifs <;> ring

/-- Walsh–Hadamard transform on `Fin (2 ^ b) → ℤ`. -/
def whtInt {b : ℕ} (f : Fin (2 ^ b) → ℤ) (x : Fin (2 ^ b)) : ℤ :=
  ∑ y : Fin (2 ^ b), whtSign x y * f y

/-- Exact Walsh–Hadamard triple-XOR convolution identity over `ℤ`. -/
theorem whtInt_triple_sum {b : ℕ} (f g h : Fin (2 ^ b) → ℤ) :
    ∑ x : Fin (2 ^ b), whtInt f x * whtInt g x * whtInt h x =
      (2 ^ b : ℤ) * ∑ a : Fin (2 ^ b), ∑ c : Fin (2 ^ b), f a * g c * h (xor2 a c) := by
  have hexp : ∀ x : Fin (2 ^ b),
      whtInt f x * whtInt g x * whtInt h x =
      ∑ a : Fin (2 ^ b), ∑ c : Fin (2 ^ b), ∑ d : Fin (2 ^ b),
        whtSign x (xor2 (xor2 a c) d) * (f a * g c * h d) := by
    intro x
    simp only [whtInt]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    conv_lhs => arg 2; ext d; rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [whtSign_xor_right, whtSign_xor_right]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; arg 2; ext c; rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hinner : ∑ d : Fin (2 ^ b), ∑ x : Fin (2 ^ b), whtSign x (xor2 (xor2 a c) d) * (f a * g c * h d) =
      (2 ^ b : ℤ) * (f a * g c * h (xor2 a c)) := by
    simp_rw [← Finset.sum_mul, sum_whtSign]
    rw [Finset.sum_eq_single (xor2 a c)]
    · rw [ite_eq_left (xor2_self _)]
    · intro d _ hne
      have hnz : (xor2 (xor2 a c) d).val ≠ 0 := by
        intro h0
        apply hne
        apply Fin.ext
        have := congrArg ((xor2 a c).val ^^^ ·) h0
        simp only [xor2_val, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at this
        exact this
      rw [ite_eq_right hnz, zero_mul]
    · intro hmem; exact (hmem (mem_univ _)).elim
  exact hinner

/-- One butterfly stage of the fast WHT at bit position `s < b` in `ZMod (2^k)`. -/
def whtStage {b k : ℕ} (s : ℕ) (hs : s < b) (F : Fin (2 ^ b) → ZMod (2 ^ k))
    (x : Fin (2 ^ b)) : ZMod (2 ^ k) :=
  let partner : Fin (2 ^ b) := xor2 x ⟨2 ^ s, Nat.pow_lt_pow_right (by norm_num) hs⟩
  if x.val.testBit s then F partner - F x else F x + F partner

/-- Partial WHT after `s ≤ b` stages: transforms the low `s` bits while fixing bits `≥ s`. -/
def whtPartial {b k : ℕ} (s : ℕ) (f : Fin (2 ^ b) → ZMod (2 ^ k)) (x : Fin (2 ^ b)) : ZMod (2 ^ k) :=
  ∑ y ∈ univ.filter (fun y : Fin (2 ^ b) => ∀ i : Fin b, s ≤ i.val → y.val.testBit i.val = x.val.testBit i.val),
    (∏ i : Fin s, if x.val.testBit i.val && y.val.testBit i.val then (-1 : ZMod (2 ^ k)) else 1) * f y

private theorem fin_ext_testBit {b : ℕ} {x y : Fin (2 ^ b)}
    (h : ∀ i : Fin b, x.val.testBit i.val = y.val.testBit i.val) : x = y := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < b
  · exact h ⟨i, hi⟩
  · have hx : x.val < 2 ^ i := lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hy : y.val < 2 ^ i := lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow hx, Nat.testBit_lt_two_pow hy]

private theorem whtPartial_zero {b k : ℕ} (f : Fin (2 ^ b) → ZMod (2 ^ k)) (x : Fin (2 ^ b)) :
    whtPartial 0 f x = f x := by
  unfold whtPartial
  rw [Finset.sum_eq_single x]
  · simp
  · intro y hy hne
    have hall := (mem_filter.mp hy).2
    exact (hne (fin_ext_testBit fun i => hall i (Nat.zero_le _))).elim
  · intro hx; exact (hx (mem_filter.mpr ⟨mem_univ x, fun _ _ => rfl⟩)).elim

private theorem whtPartial_full {b k : ℕ} (f : Fin (2 ^ b) → ℤ) (x : Fin (2 ^ b)) :
    whtPartial b (fun y => (f y : ZMod (2 ^ k))) x = (whtInt f x : ZMod (2 ^ k)) := by
  unfold whtPartial whtInt
  have hfilt : univ.filter (fun y : Fin (2 ^ b) => ∀ i : Fin b, b ≤ i.val → y.val.testBit i.val = x.val.testBit i.val) = univ := by
    ext y; simp only [mem_filter, mem_univ, true_and, iff_true]
    intro i hi; exact absurd hi (not_le_of_gt i.isLt)
  rw [hfilt, Int.cast_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Int.cast_mul]; congr 1
  unfold whtSign
  rw [Int.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

private theorem whtPartial_succ {b k : ℕ} (s : ℕ) (hs : s < b) (f : Fin (2 ^ b) → ZMod (2 ^ k))
    (x : Fin (2 ^ b)) :
    whtPartial (s + 1) f x = whtStage s hs (whtPartial s f) x := by
  let p : Fin (2 ^ b) := xor2 x ⟨2 ^ s, Nat.pow_lt_pow_right (by norm_num) hs⟩
  have hp_bit : ∀ i : Fin b, p.val.testBit i.val =
      if i.val = s then !x.val.testBit s else x.val.testBit i.val := by
    intro i
    simp only [p, xor2_val, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases h : s = i.val
    · subst h; simp
    · have h' : i.val ≠ s := Ne.symm h
      simp [h, h']
  let S (z : Fin (2 ^ b)) : Finset (Fin (2 ^ b)) :=
    univ.filter fun y => ∀ i : Fin b, s ≤ i.val → y.val.testBit i.val = z.val.testBit i.val
  let S1 : Finset (Fin (2 ^ b)) :=
    univ.filter fun y => ∀ i : Fin b, s + 1 ≤ i.val → y.val.testBit i.val = x.val.testBit i.val
  have hdisj : Disjoint (S x) (S p) := disjoint_left.mpr fun y hyx hyp => by
    have h1 := (mem_filter.mp hyx).2 ⟨s, hs⟩ le_rfl
    have h2 := (mem_filter.mp hyp).2 ⟨s, hs⟩ le_rfl
    rw [hp_bit ⟨s, hs⟩, ite_eq_left rfl] at h2
    rw [h1] at h2
    cases hx : x.val.testBit s <;> simp [hx] at h2
  have hunion : S1 = S x ∪ S p := by
    ext y; simp only [S1, S, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · intro hy
      by_cases hbs : y.val.testBit s = x.val.testBit s
      · left; intro i hi
        by_cases heq : i.val = s
        · rw [heq]; exact hbs
        · exact hy i (by omega)
      · right; intro i hi
        rw [hp_bit i]
        by_cases heq : i.val = s
        · rw [ite_eq_left heq, heq]
          cases h1 : y.val.testBit s <;> cases h2 : x.val.testBit s <;> simp_all
        · rw [ite_eq_right heq]; exact hy i (by omega)
    · rintro (hy | hy) i hi
      · exact hy i (by omega)
      · have := hy i (by omega); rw [hp_bit i, ite_eq_right (by omega)] at this; exact this
  have hterm_x : ∀ y ∈ S x,
      (∏ i : Fin (s + 1), if x.val.testBit i.val && y.val.testBit i.val then (-1 : ZMod (2 ^ k)) else 1) =
      (if x.val.testBit s then (-1 : ZMod (2 ^ k)) else 1) *
      (∏ i : Fin s, if x.val.testBit i.val && y.val.testBit i.val then (-1 : ZMod (2 ^ k)) else 1) := by
    intro y hy
    rw [Fin.prod_univ_castSucc, mul_comm]
    have hbs := (mem_filter.mp hy).2 ⟨s, hs⟩ le_rfl
    simp only [Fin.val_last, Fin.val_castSucc, hbs, Bool.and_self]
  have hterm_p : ∀ y ∈ S p,
      (∏ i : Fin (s + 1), if x.val.testBit i.val && y.val.testBit i.val then (-1 : ZMod (2 ^ k)) else 1) =
      (∏ i : Fin s, if p.val.testBit i.val && y.val.testBit i.val then (-1 : ZMod (2 ^ k)) else 1) := by
    intro y hy
    rw [Fin.prod_univ_castSucc]
    have hbs := (mem_filter.mp hy).2 ⟨s, hs⟩ le_rfl
    rw [hp_bit ⟨s, hs⟩, ite_eq_left rfl] at hbs
    have hlast : (if x.val.testBit s && y.val.testBit s then (-1 : ZMod (2 ^ k)) else 1) = 1 := by
      rw [hbs]; cases x.val.testBit s <;> simp
    rw [Fin.val_last, hlast, mul_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : p.val.testBit i.val = x.val.testBit i.val := by
      have := hp_bit ⟨i.val, by omega⟩; simp only [ite_eq_right (by omega : i.val ≠ s)] at this; exact this
    simp only [Fin.val_castSucc, hi]
  unfold whtPartial whtStage
  change ∑ y ∈ S1, _ = _
  rw [hunion, Finset.sum_union hdisj]
  have hSx : ∑ y ∈ S x, (∏ i : Fin (s + 1), if x.val.testBit i.val && y.val.testBit i.val then (-1 : ZMod (2 ^ k)) else 1) * f y =
      (if x.val.testBit s then (-1 : ZMod (2 ^ k)) else 1) * whtPartial s f x := by
    unfold whtPartial; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => by rw [hterm_x y hy, mul_assoc]
  have hSp : ∑ y ∈ S p, (∏ i : Fin (s + 1), if x.val.testBit i.val && y.val.testBit i.val then (-1 : ZMod (2 ^ k)) else 1) * f y =
      whtPartial s f p := by
    unfold whtPartial
    refine Finset.sum_congr rfl fun y hy => by rw [hterm_p y hy]
  rw [hSx, hSp]
  cases hx : x.val.testBit s
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; rfl
  · simp only [↓reduceIte, neg_one_mul, sub_eq_add_neg, add_comm]; rfl

/-- Fast WHT butterfly circuit on `2^b` `k`-bit words: costs `b * 2^b * (12*k + 2)` gates. -/
theorem wht_fits {D : Type} {b k : ℕ} {U : Finset (Table D)}
    (arr : Fin (2 ^ b) → Word D k)
    (harr : ∀ x i, Has U (arr x i)) :
    ∃ out : Fin (2 ^ b) → Word D k,
      FitsExt U (univ.biUnion fun x => wordSet (out x)) (b * 2 ^ b * (12 * k + 2)) ∧
      ∀ x bg rg, wordZMod (out x) bg rg =
        whtPartial b (fun y => wordZMod (arr y) bg rg) x := by
  have hstage : ∀ (s : ℕ) (hs : s ≤ b),
      ∃ cur : Fin (2 ^ b) → Word D k,
        FitsExt U (univ.biUnion fun x => wordSet (cur x)) (s * 2 ^ b * (12 * k + 2)) ∧
        ∀ x bg rg, wordZMod (cur x) bg rg =
          whtPartial s (fun y => wordZMod (arr y) bg rg) x := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨arr, (FitsExt.refl fun g hg => ?_).mono_len (Nat.zero_le _),
        fun x bg rg => (whtPartial_zero (fun y => wordZMod (arr y) bg rg) x).symm⟩
      rcases mem_biUnion.mp hg with ⟨x, _, hgx⟩
      rcases mem_image.mp hgx with ⟨i, _, rfl⟩
      exact harr x i
    | succ s ih =>
      intro hs
      obtain ⟨cur, hcur_fit, hcur_val⟩ := ih (by omega)
      let U1 := U ∪ univ.biUnion fun x => wordSet (cur x)
      have hcur_has : ∀ x i, Has U1 (cur x i) := fun x i =>
        .inr (mem_union_right _ (mem_biUnion.mpr ⟨x, mem_univ x, mem_image_of_mem _ (mem_univ i)⟩))
      have hnext_ex : ∀ x : Fin (2 ^ b),
          ∃ w : Word D k, FitsExt U1 (wordSet w) (12 * k + 2) ∧
            ∀ bg rg, wordZMod w bg rg = whtStage s (by omega) (fun y => wordZMod (cur y) bg rg) x := by
        intro x
        let partner : Fin (2 ^ b) := xor2 x ⟨2 ^ s, Nat.pow_lt_pow_right (by norm_num) (by omega)⟩
        by_cases hb : x.val.testBit s
        · obtain ⟨w, hwf, hwv⟩ := subWord_fits (U := U1) (cur partner) (cur x)
            (hcur_has partner) (hcur_has x)
          exact ⟨w, hwf, fun bg rg => by simp only [whtStage, hb, ↓reduceIte]; exact hwv bg rg⟩
        · obtain ⟨w, hwf, hwv⟩ := addWord_fits (U := U1) (cur x) (cur partner)
            (hcur_has x) (hcur_has partner)
          exact ⟨w, hwf.mono_len (by omega), fun bg rg => by simp only [whtStage, hb, Bool.false_eq_true, ↓reduceIte]; exact hwv bg rg⟩
      choose nxt hnxt_fit hnxt_val using hnext_ex
      have hstep_fit : FitsExt U1 (univ.biUnion fun x => wordSet (nxt x)) (2 ^ b * (12 * k + 2)) :=
        FitsExt.fold_fin (2 ^ b) (fun x => wordSet (nxt x)) (12 * k + 2)
          fun x U' hU' => (hnxt_fit x).mono_base hU'
      refine ⟨nxt, (hcur_fit.trans' hstep_fit).mono_len (le_of_eq (by ring)), fun x bg rg => ?_⟩
      rw [hnxt_val, whtPartial_succ s (by omega)]
      simp only [whtStage, hcur_val]
  exact hstage b le_rfl

/-- Triple XOR count circuit via WHT:
    given Boolean arrays `f, g, h : Fin (2^b) → Table D` in `U`, and `3*b + 1 ≤ k`,
    computes a `k`-bit word whose unsigned value is `∑ a c, [f a ∧ g c ∧ h (a ⊕ c)]`,
    in at most `2^b * (24*k^2 + (36*b + 19)*k + 6*b + 12) + 8` gates. -/
theorem tripleXorCount_fits {D : Type} {b k : ℕ} (hk : 3 * b + 1 ≤ k)
    {U : Finset (Table D)} (f g h : Fin (2 ^ b) → Table D)
    (hf : ∀ x, Has U (f x)) (hg : ∀ x, Has U (g x)) (hh : ∀ x, Has U (h x)) :
    ∃ out : Word D k,
      FitsExt U (wordSet out) (2 ^ b * (24 * k ^ 2 + (36 * b + 19) * k + 6 * b + 12) + 8) ∧
      ∀ bg rg, wordNat out bg rg =
        ∑ a : Fin (2 ^ b), ∑ c : Fin (2 ^ b),
          if f a bg rg ∧ g c bg rg ∧ h (xor2 a c) bg rg then 1 else 0 := by
  have hk1 : 1 ≤ k := by omega
  -- Step 1: Convert `f, g, h` to `k`-bit words using a single shared `constFalse` (2 gates)
  have hcf := FitsExt.constFalse U
  let U0 := U ∪ {constFalse D}
  let toW (arr : Fin (2 ^ b) → Table D) (x : Fin (2 ^ b)) : Word D k :=
    fun i => if i.val = 0 then arr x else constFalse D
  have htoW_has : ∀ arr, (∀ x, Has U (arr x)) → ∀ x i, Has U0 (toW arr x i) := by
    intro arr harr x i; simp only [toW]; split_ifs
    · exact (harr x).mono subset_union_left
    · exact .inr (mem_union_right _ (mem_singleton_self _))
  have htoW_val : ∀ arr x bg rg, wordZMod (toW arr x) bg rg =
      ((if arr x bg rg then (1 : ℤ) else 0) : ZMod (2 ^ k)) := by
    intro arr x bg rg
    have hnat : wordNat (toW arr x) bg rg = if arr x bg rg then 1 else 0 := by
      unfold wordNat
      rw [Finset.sum_eq_single (⟨0, hk1⟩ : Fin k)]
      · simp [toW]
      · intro i _ hi; have hne : i.val ≠ 0 := fun h' => hi (Fin.ext h'); simp [toW, hne, constFalse]
      · intro hm; exact (hm (mem_univ _)).elim
    simp only [wordZMod, hnat]; split_ifs <;> simp
  -- Step 2: Three WHTs on `toW f`, `toW g`, `toW h`
  obtain ⟨wf, hwf_fit, hwf_val⟩ := wht_fits (U := U0) (toW f) (htoW_has f hf)
  let Vf := univ.biUnion fun x => wordSet (wf x)
  obtain ⟨wg, hwg_fit, hwg_val⟩ := wht_fits (U := U0 ∪ Vf) (toW g)
    (fun x i => (htoW_has g hg x i).mono subset_union_left)
  let Vg := univ.biUnion fun x => wordSet (wg x)
  obtain ⟨wh, hwh_fit, hwh_val⟩ := wht_fits (U := (U0 ∪ Vf) ∪ Vg) (toW h)
    (fun x i => (htoW_has h hh x i).mono (subset_union_left.trans subset_union_left))
  let Vh := univ.biUnion fun x => wordSet (wh x)
  have h3wht : FitsExt U0 (Vf ∪ Vg ∪ Vh) (3 * (b * 2 ^ b * (12 * k + 2))) := by
    have h12 := hwf_fit.trans hwg_fit
    have h12' : FitsExt (U0 ∪ (Vf ∪ Vg)) Vh (b * 2 ^ b * (12 * k + 2)) :=
      hwh_fit.mono_base (by intro x hx; simp only [mem_union] at hx ⊢; tauto)
    exact ((h12.trans h12').mono_target (by intro x hx; simp only [mem_union] at hx ⊢; tauto)).mono_len (le_of_eq (by ring))
  let U1 := U0 ∪ (Vf ∪ Vg ∪ Vh)
  -- Step 3: Pointwise triple products `p x = wf x * wg x * wh x`
  have hprod_ex : ∀ x : Fin (2 ^ b),
      ∃ p : Word D k, FitsExt U1 (wordSet p) (2 * (k * (12 * k + 4) + 2)) ∧
        ∀ bg rg, wordZMod p bg rg = wordZMod (wf x) bg rg * wordZMod (wg x) bg rg * wordZMod (wh x) bg rg := by
    intro x
    have hfx : ∀ i, Has U1 (wf x i) := fun i =>
      .inr (mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨x, mem_univ x, mem_image_of_mem _ (mem_univ i)⟩))))
    have hgx : ∀ i, Has U1 (wg x i) := fun i =>
      .inr (mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨x, mem_univ x, mem_image_of_mem _ (mem_univ i)⟩))))
    have hhx : ∀ i, Has U1 (wh x i) := fun i =>
      .inr (mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨x, mem_univ x, mem_image_of_mem _ (mem_univ i)⟩)))
    obtain ⟨fg, hfg_fit, hfg_val⟩ := mulWord_fits (U := U1) (wf x) (wg x) hfx hgx
    obtain ⟨fgh, hfgh_fit, hfgh_val⟩ := mulWord_fits (U := U1 ∪ wordSet fg) fg (wh x)
      (fun i => .inr (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
      (fun i => (hhx i).mono subset_union_left)
    exact ⟨fgh, (hfg_fit.trans' hfgh_fit).mono_len (by omega), fun bg rg => by rw [hfgh_val, hfg_val]⟩
  choose prod hprod_fit hprod_val using hprod_ex
  have hall_prod : FitsExt U1 (univ.biUnion fun x => wordSet (prod x))
      (2 ^ b * (2 * (k * (12 * k + 4) + 2))) :=
    FitsExt.fold_fin (2 ^ b) (fun x => wordSet (prod x)) (2 * (k * (12 * k + 4) + 2))
      fun x U' hU' => (hprod_fit x).mono_base hU'
  let Vp := univ.biUnion fun x => wordSet (prod x)
  let U2 := U1 ∪ Vp
  -- Step 4: Sum all `2^b` triple products in `ZMod (2^k)`
  have hsum_prefix : ∀ (m : ℕ) (hm : m ≤ 2 ^ b),
      ∃ acc : Word D k, FitsExt U2 (wordSet acc) (m * (11 * k + 2) + 2) ∧
        ∀ bg rg, wordZMod acc bg rg = ∑ i : Fin m, wordZMod (prod ⟨i.val, by omega⟩) bg rg := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨z, hzf, hzv⟩ := zeroWord_fits k U2
      exact ⟨z, hzf.mono_len (by omega), fun bg rg => by simp [wordZMod, hzv]⟩
    | succ m ih =>
      intro hm
      obtain ⟨acc, hacc_fit, hacc_val⟩ := ih (by omega)
      obtain ⟨acc', hadd_fit, hadd_val⟩ := addWord_fits (U := U2 ∪ wordSet acc) acc (prod ⟨m, by omega⟩)
        (fun i => .inr (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
        (fun i => .inr (mem_union_left _ (mem_union_right _
          (mem_biUnion.mpr ⟨⟨m, by omega⟩, mem_univ _, mem_image_of_mem _ (mem_univ i)⟩))))
      refine ⟨acc', (hacc_fit.trans' hadd_fit).mono_len (by ring_nf; omega), fun bg rg => ?_⟩
      rw [hadd_val, hacc_val, Fin.sum_univ_castSucc]; rfl
  obtain ⟨tot, htot_fit, htot_val⟩ := hsum_prefix (2 ^ b) le_rfl
  -- Step 5: Right shift by `b` bits (2 gates)
  obtain ⟨out, hshr_fit, hshr_val⟩ := shrWord_fits (U := U2 ∪ wordSet tot) tot
    (fun i => .inr (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))) b
  have hfull_fit : FitsExt U (wordSet out)
      (2 ^ b * (24 * k ^ 2 + (36 * b + 19) * k + 6 * b + 12) + 8) := by
    have htail : FitsExt (U0 ∪ ((Vf ∪ Vg ∪ Vh) ∪ Vp)) (wordSet out) (2 ^ b * (11 * k + 2) + 2 + 2) :=
      (htot_fit.trans' hshr_fit).mono_base (by intro x hx; simp only [U2, U1, mem_union] at hx ⊢; tauto)
    have h1 := hcf.trans' ((h3wht.trans hall_prod).trans' htail)
    refine h1.mono_len ?_
    have heq : 2 + (3 * (b * 2 ^ b * (12 * k + 2)) + 2 ^ b * (2 * (k * (12 * k + 4) + 2)) +
        (2 ^ b * (11 * k + 2) + 2 + 2)) =
        2 ^ b * (24 * k ^ 2 + (36 * b + 19) * k + 6 * b + 6) + 6 := by ring
    rw [heq]
    have hle : 2 ^ b * (24 * k ^ 2 + (36 * b + 19) * k + 6 * b + 6) ≤
        2 ^ b * (24 * k ^ 2 + (36 * b + 19) * k + 6 * b + 12) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  refine ⟨out, hfull_fit, fun bg rg => ?_⟩
  -- Prove exact integer equality via `whtInt_triple_sum` and `2^b * count < 2^k`
  let fi : Fin (2 ^ b) → ℤ := fun x => if f x bg rg then 1 else 0
  let gi : Fin (2 ^ b) → ℤ := fun x => if g x bg rg then 1 else 0
  let hi : Fin (2 ^ b) → ℤ := fun x => if h x bg rg then 1 else 0
  let cnt : ℕ := ∑ a : Fin (2 ^ b), ∑ c : Fin (2 ^ b),
    if f a bg rg ∧ g c bg rg ∧ h (xor2 a c) bg rg then 1 else 0
  have hcnt_le : cnt ≤ 2 ^ b * 2 ^ b := by
    calc cnt ≤ ∑ _a : Fin (2 ^ b), ∑ _c : Fin (2 ^ b), (1 : ℕ) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => by split_ifs <;> omega
      _ = 2 ^ b * 2 ^ b := by simp
  have hmul_lt : 2 ^ b * cnt < 2 ^ k := by
    calc 2 ^ b * cnt ≤ 2 ^ b * (2 ^ b * 2 ^ b) := Nat.mul_le_mul_left _ hcnt_le
      _ = 2 ^ (3 * b) := by rw [← pow_add, ← pow_add]; ring_nf
      _ < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have htot_zmod : wordZMod tot bg rg = ((2 ^ b * cnt : ℕ) : ZMod (2 ^ k)) := by
    rw [htot_val]
    have hfi : (fun y => if f y bg rg then ((1 : ℤ) : ZMod (2 ^ k)) else 0) =
        fun y => (fi y : ZMod (2 ^ k)) := funext fun y => by simp only [fi]; split_ifs <;> simp
    have hgi : (fun y => if g y bg rg then ((1 : ℤ) : ZMod (2 ^ k)) else 0) =
        fun y => (gi y : ZMod (2 ^ k)) := funext fun y => by simp only [gi]; split_ifs <;> simp
    have hhi : (fun y => if h y bg rg then ((1 : ℤ) : ZMod (2 ^ k)) else 0) =
        fun y => (hi y : ZMod (2 ^ k)) := funext fun y => by simp only [hi]; split_ifs <;> simp
    have hconv : ∑ i : Fin (2 ^ b), wordZMod (prod i) bg rg =
        ((∑ x : Fin (2 ^ b), whtInt fi x * whtInt gi x * whtInt hi x : ℤ) : ZMod (2 ^ k)) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hprod_val, hwf_val, hwg_val, hwh_val]
      simp only [htoW_val, Int.cast_mul, hfi, hgi, hhi]
      rw [whtPartial_full fi, whtPartial_full gi, whtPartial_full hi]
    rw [hconv, whtInt_triple_sum]
    have hcnt_int : (∑ a : Fin (2 ^ b), ∑ c : Fin (2 ^ b), fi a * gi c * hi (xor2 a c)) = (cnt : ℤ) := by
      simp only [cnt, Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      simp only [fi, gi, hi]
      by_cases h1 : f a bg rg <;> by_cases h2 : g c bg rg <;> by_cases h3 : h (xor2 a c) bg rg <;>
        simp [h1, h2, h3]
    rw [hcnt_int]; push_cast; rfl
  have htot_nat : wordNat tot bg rg = 2 ^ b * cnt := by
    have hlt1 := wordNat_lt tot bg rg
    have hmod : wordNat tot bg rg % 2 ^ k = (2 ^ b * cnt) % 2 ^ k := by
      have := congrArg ZMod.val htot_zmod
      simpa only [wordZMod, ZMod.val_natCast] using this
    rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hmul_lt] at hmod
  rw [hshr_val, htot_nat, Nat.mul_div_cancel_left _ (by positivity : 0 < 2 ^ b)]

/-! ### 4.4 Finite-Field Square Ordering, Quadtree Decomposition & `cheapCells` -/

private theorem bitsToFin_testBit (n : ℕ) (w : Fin n → ZMod 2) (k : ℕ) :
    (∑ j : Fin n, if w j = 1 then 2 ^ j.val else 0).testBit k =
    if h : k < n then decide (w ⟨k, h⟩ = 1) else false := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlt : (∑ j : Fin n, if w j.castSucc = 1 then 2 ^ j.val else 0) < 2 ^ n := by
      clear ih
      induction n with
      | zero => simp
      | succ n' ihn =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
        have h1 := ihn (fun j => w j.castSucc)
        have h2 : (if w (Fin.last n').castSucc = 1 then 2 ^ n' else 0) ≤ 2 ^ n' := by
          split_ifs <;> omega
        have hpow : 2 ^ (n' + 1) = 2 ^ n' + 2 ^ n' := by ring
        rw [hpow]; omega
    by_cases hkn : k < n
    · rw [dite_eq_left (by omega : k < n + 1)]
      by_cases hlast : w (Fin.last n) = 1
      · rw [ite_eq_left hlast]
        have hbit_add : ∀ a : ℕ, (a + 2 ^ n).testBit k = a.testBit k := by
          intro a
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdvd : 2 ^ k ∣ 2 ^ n := Nat.pow_dvd_pow 2 hkn.le
          have hq : (a + 2 ^ n) / 2 ^ k = a / 2 ^ k + 2 ^ (n - k) := by
            rw [Nat.add_div_of_dvd_left hdvd, Nat.pow_div hkn.le (by norm_num)]
          have hev : 2 ∣ 2 ^ (n - k) := dvd_pow_self 2 (by omega)
          rw [hq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hev, add_zero, Nat.mod_mod]
        rw [hbit_add, ih, dite_eq_left hkn]; rfl
      · rw [ite_eq_right hlast, add_zero, ih, dite_eq_left hkn]; rfl
    · by_cases hkeq : k = n
      · subst hkeq
        rw [dite_eq_left (Nat.lt_succ_self k)]
        have hlast_eq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
        rw [hlast_eq]
        by_cases hlast : w (Fin.last k) = 1
        · rw [ite_eq_left hlast, Nat.testBit_eq_decide_div_mod_eq,
            Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlt, decide_eq_true hlast]
          decide
        · rw [ite_eq_right hlast, add_zero, Nat.testBit_lt_two_pow hlt, decide_eq_false hlast]
      · rw [dite_eq_right (by omega : ¬ k < n + 1)]
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        have htot : (∑ j : Fin n, if w j.castSucc = 1 then 2 ^ j.val else 0) +
            (if w (Fin.last n) = 1 then 2 ^ n else 0) < 2 ^ k := by
          have hle : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          split_ifs <;> omega
        exact Nat.testBit_lt_two_pow htot

/-- Binary encoding `(Fin b → ZMod 2) ≃ Fin (2^b)` sending addition in `ZMod 2` to bitwise `xor2`. -/
private def bitsToFin (b : ℕ) : (Fin b → ZMod 2) ≃ Fin (2 ^ b) where
  toFun v := ⟨∑ i : Fin b, if v i = 1 then 2 ^ i.val else 0, by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have h1 := ih (fun i => v i.castSucc)
      have h2 : (if v (Fin.last b) = 1 then 2 ^ b else 0) ≤ 2 ^ b := by split_ifs <;> omega
      have hpow : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by ring
      rw [hpow]; omega⟩
  invFun x i := if x.val.testBit i.val then 1 else 0
  left_inv v := by
    funext i; dsimp only
    rw [bitsToFin_testBit b v i.val, dite_eq_left i.isLt]
    have hdec : ∀ x : ZMod 2, (if decide (x = 1) = true then (1 : ZMod 2) else 0) = x := by decide
    exact hdec (v i)
  right_inv x := by
    apply Fin.ext; dsimp only
    apply Nat.eq_of_testBit_eq
    intro k
    rw [bitsToFin_testBit]
    by_cases hkb : k < b
    · rw [dite_eq_left hkb]; cases hx : x.val.testBit k <;> simp
    · rw [dite_eq_right hkb]
      have hlt : x.val < 2 ^ k := lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow hlt]

private theorem bitsToFin_add {b : ℕ} (u v : Fin b → ZMod 2) :
    bitsToFin b (u + v) = xor2 (bitsToFin b u) (bitsToFin b v) := by
  apply (bitsToFin b).symm.injective
  rw [Equiv.symm_apply_apply]
  funext i
  have hu : (bitsToFin b u).val.testBit i.val = decide (u i = 1) := by
    change (∑ j : Fin b, if u j = 1 then 2 ^ j.val else 0).testBit i.val = _
    rw [bitsToFin_testBit, dite_eq_left i.isLt]
  have hv : (bitsToFin b v).val.testBit i.val = decide (v i = 1) := by
    change (∑ j : Fin b, if v j = 1 then 2 ^ j.val else 0).testBit i.val = _
    rw [bitsToFin_testBit, dite_eq_left i.isLt]
  change (u i + v i : ZMod 2) = if ((xor2 (bitsToFin b u) (bitsToFin b v)).val).testBit i.val then 1 else 0
  rw [xor2_val, Nat.testBit_xor, hu, hv]
  have hdec : ∀ a c : ZMod 2, a + c = if (decide (a = 1) ^^ decide (c = 1)) = true then 1 else 0 := by decide
  exact hdec (u i) (v i)

private theorem bitsToFin_zero (b : ℕ) : (bitsToFin b 0).val = 0 := by
  simp [bitsToFin]

/-- Finite-field structure on `Fin (4^j)` (for `j ≥ 1`) via `GaloisField 2 (2 * j)`:
    provides a bijection `toFin : GaloisField 2 (2*j) ≃ Fin (4^j)` respecting XOR,
    a multiplicative generator `γ`, and the finite-field square ordering `Fin (4^j * 4^j) ≃ Fin (4^j) × Fin (4^j)`. -/
structure FFSquare (j : ℕ) where
  mulγ : Fin (4 ^ j) → Fin (4 ^ j)
  order : Fin (4 ^ j * 4 ^ j) ≃ Fin (4 ^ j) × Fin (4 ^ j)
  mulγ_xor : ∀ a b, mulγ (xorFin a b) = xorFin (mulγ a) (mulγ b)
  run_step : ∀ (p : Fin (4 ^ j * 4 ^ j))
    (hp : p.val < 4 ^ j * (4 ^ j - 1)),
    p.val % (4 ^ j - 1) + 1 < 4 ^ j - 1 →
    order ⟨p.val + 1, by
      have h4pos : 0 < 4 ^ j := by positivity
      have hmul : 4 ^ j * (4 ^ j - 1) + 4 ^ j = 4 ^ j * 4 ^ j := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel h4pos]
      omega⟩ = (mulγ (order p).1, mulγ (order p).2)
  mod3_of_fst : ∃ f3 : Fin (4 ^ j) → Fin 3, ∀ p : Fin (4 ^ j * 4 ^ j),
    p.val < 4 ^ j * (4 ^ j - 1) → (f3 (order p).1).val = p.val % 3
  run_end_of_fst : ∃ isEnd : Fin (4 ^ j) → Bool, ∀ p : Fin (4 ^ j * 4 ^ j),
    p.val < 4 ^ j * (4 ^ j - 1) →
    (isEnd (order p).1 = true ↔ p.val % (4 ^ j - 1) + 1 = 4 ^ j - 1)
  zero_row_iff : ∀ p : Fin (4 ^ j * 4 ^ j),
    (order p).1.val = 0 ↔ 4 ^ j * (4 ^ j - 1) ≤ p.val

/-- Existence of the finite-field square ordering for every `j ≥ 1`. -/
theorem exists_ffSquare {j : ℕ} (hj : 1 ≤ j) : Nonempty (FFSquare j) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 (2 * j)
  have : Fintype F := Fintype.ofFinite F
  have h2j_ne : 2 * j ≠ 0 := by omega
  have hcardF : Fintype.card F = 2 ^ (2 * j) :=
    (Nat.card_eq_fintype_card (α := F)).symm.trans (GaloisField.card 2 (2 * j) h2j_ne)
  have hcardF4 : Fintype.card F = 4 ^ j := by rw [hcardF, ← four_pow_eq_two_pow]
  have hfr : Module.finrank (ZMod 2) F = 2 * j := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [ZMod.card, hcardF] at h1
    exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2) h1).symm
  let B := (Module.finBasis (ZMod 2) F).reindex (finCongr hfr)
  let eAdd : F ≃+ (Fin (2 * j) → ZMod 2) := B.equivFun
  let eFin2 : Fin (2 ^ (2 * j)) ≃ Fin (4 ^ j) := finCongr (four_pow_eq_two_pow j).symm
  let eF : F ≃ Fin (4 ^ j) := eAdd.toEquiv.trans ((bitsToFin (2 * j)).trans eFin2)
  have heF_zero : (eF 0).val = 0 := by
    simp only [eF, Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
      map_zero, eFin2, finCongr_apply, Fin.val_cast, bitsToFin_zero]
  have heF_add : ∀ x y : F, eF (x + y) = xorFin (eF x) (eF y) := by
    intro x y
    apply Fin.ext
    simp only [eF, Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
      map_add, bitsToFin_add, eFin2, finCongr_apply, Fin.val_cast, xor2_val, xorFin_val]
  -- Multiplicative generator `γ` of `Fˣ`
  have hcardU : Fintype.card Fˣ = 4 ^ j - 1 := by
    rw [Fintype.card_units, hcardF4]
  have h4j_ge : 4 ≤ 4 ^ j := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have hm_pos : 0 < 4 ^ j - 1 := by omega
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf γ = 4 ^ j - 1 := by
    rw [← hcardU, ← Nat.card_eq_fintype_card]; exact orderOf_eq_card_of_forall_mem_zpowers hγ
  -- Bijection `powEquiv : Fin (4^j - 1) ≃ Fˣ` given by `i ↦ γ ^ i`
  have hpow_inj : Function.Injective (fun i : Fin (4 ^ j - 1) => γ ^ i.val) := by
    intro i₁ i₂ heq
    have hmod : i₁.val ≡ i₂.val [MOD orderOf γ] := pow_eq_pow_iff_modEq.mp heq
    rw [hord, Nat.ModEq, Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at hmod
    exact Fin.ext hmod
  let powEquiv : Fin (4 ^ j - 1) ≃ Fˣ :=
    Equiv.ofBijective (fun i : Fin (4 ^ j - 1) => γ ^ i.val)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hpow_inj, by rw [Fintype.card_fin, hcardU]⟩)
  -- `mulγ : Fin (4^j) → Fin (4^j)`
  let mulγ : Fin (4 ^ j) → Fin (4 ^ j) := fun a => eF ((γ : F) * eF.symm a)
  have hmulγ_xor : ∀ a b, mulγ (xorFin a b) = xorFin (mulγ a) (mulγ b) := by
    intro a b
    have h1 : eF.symm (xorFin a b) = eF.symm a + eF.symm b := by
      apply eF.injective; rw [Equiv.apply_symm_apply, heF_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp only [mulγ, h1, mul_add, heF_add]
  -- Construct `order : Fin (4^j * 4^j) ≃ Fin (4^j) × Fin (4^j)`
  let L := 4 ^ j
  let M := 4 ^ j - 1
  have hLM : L * M + L = L * L := by
    have : M + 1 = L := by omega
    calc L * M + L = L * (M + 1) := by ring
      _ = L * L := by rw [this]
  let toPair (p : Fin (L * L)) : Fin L × Fin L :=
    if h : p.val < L * M then
      let z : F := eF.symm ⟨p.val / M, (Nat.div_lt_iff_lt_mul hm_pos).mpr h⟩
      let g : F := (powEquiv ⟨p.val % M, Nat.mod_lt _ hm_pos⟩ : F)
      (eF g, eF (z * g))
    else
      (⟨0, by positivity⟩, ⟨p.val - L * M, by omega⟩)
  have htoPair_inj : Function.Injective toPair := by
    intro p₁ p₂ heq
    by_cases h1 : p₁.val < L * M <;> by_cases h2 : p₂.val < L * M
    · simp only [toPair, dite_eq_left h1, dite_eq_left h2, Prod.mk.injEq] at heq
      have hg_eq : (powEquiv ⟨p₁.val % M, Nat.mod_lt _ hm_pos⟩ : F) =
          (powEquiv ⟨p₂.val % M, Nat.mod_lt _ hm_pos⟩ : F) := eF.injective heq.1
      have hg_u : powEquiv ⟨p₁.val % M, Nat.mod_lt _ hm_pos⟩ =
          powEquiv ⟨p₂.val % M, Nat.mod_lt _ hm_pos⟩ := Units.ext hg_eq
      have hmod : p₁.val % M = p₂.val % M := congrArg Fin.val (powEquiv.injective hg_u)
      have hzg : eF.symm ⟨p₁.val / M, (Nat.div_lt_iff_lt_mul hm_pos).mpr h1⟩ *
            (powEquiv ⟨p₁.val % M, Nat.mod_lt _ hm_pos⟩ : F) =
          eF.symm ⟨p₂.val / M, (Nat.div_lt_iff_lt_mul hm_pos).mpr h2⟩ *
            (powEquiv ⟨p₂.val % M, Nat.mod_lt _ hm_pos⟩ : F) := eF.injective heq.2
      rw [hg_eq] at hzg
      have hz_eq := mul_right_cancel₀ (Units.ne_zero _) hzg
      have hdiv : p₁.val / M = p₂.val / M := congrArg Fin.val (eF.symm.injective hz_eq)
      apply Fin.ext
      have d1 := Nat.div_add_mod p₁.val M
      have d2 := Nat.div_add_mod p₂.val M
      rw [hdiv, hmod] at d1; linarith
    · simp only [toPair, dite_eq_left h1, dite_eq_right h2, Prod.mk.injEq] at heq
      have h0 : (eF (powEquiv ⟨p₁.val % M, Nat.mod_lt _ hm_pos⟩ : F)).val = 0 := congrArg Fin.val heq.1
      have h0' : (powEquiv ⟨p₁.val % M, Nat.mod_lt _ hm_pos⟩ : F) = 0 :=
        eF.injective (Fin.ext (h0.trans heF_zero.symm))
      exact (Units.ne_zero _ h0').elim
    · simp only [toPair, dite_eq_right h1, dite_eq_left h2, Prod.mk.injEq] at heq
      have h0 : (eF (powEquiv ⟨p₂.val % M, Nat.mod_lt _ hm_pos⟩ : F)).val = 0 := (congrArg Fin.val heq.1).symm
      have h0' : (powEquiv ⟨p₂.val % M, Nat.mod_lt _ hm_pos⟩ : F) = 0 :=
        eF.injective (Fin.ext (h0.trans heF_zero.symm))
      exact (Units.ne_zero _ h0').elim
    · simp only [toPair, dite_eq_right h1, dite_eq_right h2, Prod.mk.injEq] at heq
      have hv := congrArg Fin.val heq.2; dsimp only at hv
      exact Fin.ext (by omega)
  let order : Fin (L * L) ≃ Fin L × Fin L :=
    Equiv.ofBijective toPair ((Fintype.bijective_iff_injective_and_card _).mpr ⟨htoPair_inj, by simp⟩)
  have h3dvd : 3 ∣ M := by
    have h4mod : ∀ n : ℕ, 4 ^ n % 3 = 1 := by
      intro n; induction n with
      | zero => simp
      | succ n ihn => rw [pow_succ]; omega
    have := h4mod j; dsimp only [M]; omega
  refine ⟨⟨mulγ, order, hmulγ_xor, ?_, ?_, ?_, ?_⟩⟩
  · -- `run_step`
    intro p hp hmod
    have hpL : p.val < L * M := hp
    have hp1 : p.val + 1 < L * M := by
      have hd := Nat.div_add_mod p.val M
      have hq : p.val / M < L := (Nat.div_lt_iff_lt_mul hm_pos).mpr hpL
      have hle : (p.val / M + 1) * M ≤ L * M := Nat.mul_le_mul_right M (by omega)
      nlinarith
    have hdiv1 : (p.val + 1) / M = p.val / M := by
      have hd := Nat.div_add_mod p.val M
      have h1 : (p.val / M) * M ≤ p.val + 1 := by
        have := Nat.div_mul_le_self p.val M; omega
      have h2 : p.val + 1 < (p.val / M + 1) * M := by nlinarith
      have hge := (Nat.le_div_iff_mul_le hm_pos).mpr h1
      have hlt := (Nat.div_lt_iff_lt_mul hm_pos).mpr h2
      exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hge
    have hmod1 : (p.val + 1) % M = p.val % M + 1 := by
      have hd := Nat.div_add_mod p.val M
      have hd1 := Nat.div_add_mod (p.val + 1) M
      rw [hdiv1] at hd1; linarith
    change toPair ⟨p.val + 1, _⟩ = (mulγ (toPair p).1, mulγ (toPair p).2)
    simp only [toPair, dite_eq_left hpL, dite_eq_left hp1, mulγ, Equiv.symm_apply_apply]
    have hpow1 : (powEquiv ⟨(p.val + 1) % M, Nat.mod_lt _ hm_pos⟩ : F) =
        (γ : F) * (powEquiv ⟨p.val % M, Nat.mod_lt _ hm_pos⟩ : F) := by
      simp only [powEquiv, Equiv.ofBijective_apply, hmod1, pow_succ', Units.val_mul]
    have hzeq : (⟨(p.val + 1) / M, (Nat.div_lt_iff_lt_mul hm_pos).mpr hp1⟩ : Fin L) =
        ⟨p.val / M, (Nat.div_lt_iff_lt_mul hm_pos).mpr hpL⟩ := Fin.ext hdiv1
    refine Prod.ext ?_ ?_
    · rw [hpow1]
    · rw [hpow1, hzeq]; congr 1; ring
  · -- `mod3_of_fst`
    let f3 : Fin L → Fin 3 := fun a =>
      if h : eF.symm a ≠ 0 then ⟨(powEquiv.symm (Units.mk0 _ h)).val % 3, Nat.mod_lt _ (by norm_num)⟩
      else 0
    refine ⟨f3, fun p hp => ?_⟩
    have hpL : p.val < L * M := hp
    have hfst : (order p).1 = eF (powEquiv ⟨p.val % M, Nat.mod_lt _ hm_pos⟩ : F) := by
      change (toPair p).1 = _; simp only [toPair, dite_eq_left hpL]
    rw [hfst]
    have hne : eF.symm (eF (powEquiv ⟨p.val % M, Nat.mod_lt _ hm_pos⟩ : F)) ≠ 0 := by
      rw [Equiv.symm_apply_apply]; exact Units.ne_zero _
    simp only [f3, dite_eq_left hne]
    have hu : Units.mk0 _ hne = powEquiv ⟨p.val % M, Nat.mod_lt _ hm_pos⟩ := by
      apply Units.ext; simp
    rw [hu, Equiv.symm_apply_apply]
    dsimp only
    obtain ⟨q3, hq3⟩ := h3dvd
    have hd := Nat.div_add_mod p.val M
    have h3 : p.val = 3 * (q3 * (p.val / M)) + p.val % M := by
      calc p.val = M * (p.val / M) + p.val % M := hd.symm
        _ = 3 * (q3 * (p.val / M)) + p.val % M := by rw [hq3, mul_assoc]
    conv_rhs => rw [h3, Nat.mul_add_mod]
  · -- `run_end_of_fst`
    let isEnd : Fin L → Bool := fun a =>
      if h : eF.symm a ≠ 0 then decide ((powEquiv.symm (Units.mk0 _ h)).val + 1 = M) else false
    refine ⟨isEnd, fun p hp => ?_⟩
    have hpL : p.val < L * M := hp
    have hfst : (order p).1 = eF (powEquiv ⟨p.val % M, Nat.mod_lt _ hm_pos⟩ : F) := by
      change (toPair p).1 = _; simp only [toPair, dite_eq_left hpL]
    rw [hfst]
    have hne : eF.symm (eF (powEquiv ⟨p.val % M, Nat.mod_lt _ hm_pos⟩ : F)) ≠ 0 := by
      rw [Equiv.symm_apply_apply]; exact Units.ne_zero _
    simp only [isEnd, dite_eq_left hne]
    have hu : Units.mk0 _ hne = powEquiv ⟨p.val % M, Nat.mod_lt _ hm_pos⟩ := by
      apply Units.ext; simp
    rw [hu, Equiv.symm_apply_apply]
    simp; rfl
  · -- `zero_row_iff`
    intro p
    change (toPair p).1.val = 0 ↔ L * M ≤ p.val
    by_cases hp : p.val < L * M
    · simp only [toPair, dite_eq_left hp]
      constructor
      · intro h0
        have h0' : (powEquiv ⟨p.val % M, Nat.mod_lt _ hm_pos⟩ : F) = 0 :=
          eF.injective (Fin.ext (h0.trans heF_zero.symm))
        exact (Units.ne_zero _ h0').elim
      · intro hge; omega
    · simp only [toPair, dite_eq_right hp]
      exact ⟨fun _ => by omega, fun _ => trivial⟩

/-- Recursive base-16 quadtree bijection `Fin (4^m * 4^m) ≃ Grid m`. -/
def quadOrder : (m : ℕ) → Fin (4 ^ m * 4 ^ m) ≃ Grid m
  | 0 =>
    { toFun := fun _ => (⟨0, by norm_num⟩, ⟨0, by norm_num⟩)
      invFun := fun _ => ⟨0, by norm_num⟩
      left_inv := fun p => Fin.ext (by omega)
      right_inv := fun ⟨a, b⟩ => Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)) }
  | m + 1 =>
    let ih := quadOrder m
    let S := 4 ^ m * 4 ^ m
    have hS_pos : 0 < S := by positivity
    have h16 : 4 ^ (m + 1) * 4 ^ (m + 1) = 16 * S := by dsimp only [S]; ring
      { toFun := fun p =>
          let q := p.val / S
          let rem := p.val % S
          let (ax, ay) := ih ⟨rem, Nat.mod_lt _ hS_pos⟩
          (⟨(q / 4) * 4 ^ m + ax.val, by
            have hplt : p.val < 16 * S := p.isLt.trans_eq h16
            have hq16 : q < 16 := (Nat.div_lt_iff_lt_mul hS_pos).mpr (by linarith)
            have hq4 : q / 4 < 4 := by omega
            have hax := ax.isLt; rw [pow_succ']; nlinarith⟩,
           ⟨(q % 4) * 4 ^ m + ay.val, by
            have hay := ay.isLt; have hm4 : q % 4 < 4 := Nat.mod_lt _ (by norm_num)
            rw [pow_succ']; nlinarith⟩)
        invFun := fun ⟨x, y⟩ =>
          let qx := x.val / 4 ^ m
          let qy := y.val / 4 ^ m
          let rem := ih.symm (⟨x.val % 4 ^ m, Nat.mod_lt _ (by positivity)⟩,
                              ⟨y.val % 4 ^ m, Nat.mod_lt _ (by positivity)⟩)
          ⟨(4 * qx + qy) * S + rem.val, by
            have hxlt : x.val < 4 * 4 ^ m := x.isLt.trans_eq (pow_succ' 4 m)
            have hylt : y.val < 4 * 4 ^ m := y.isLt.trans_eq (pow_succ' 4 m)
            have hqx : qx < 4 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hxlt
            have hqy : qy < 4 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hylt
            have h4' : 4 * qx + qy + 1 ≤ 16 := by omega
            have hremS : rem.val < S := rem.isLt
            rw [h16]; nlinarith⟩
        left_inv := fun p => by
          apply Fin.ext; dsimp only
          have hplt : p.val < 16 * S := p.isLt.trans_eq h16
          have hq16 : p.val / S < 16 := (Nat.div_lt_iff_lt_mul hS_pos).mpr hplt
          have hax := (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).1.isLt
          have hay := (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).2.isLt
          have h4m : 0 < 4 ^ m := by positivity
          have hxdiv : ((p.val / S / 4) * 4 ^ m + (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).1.val) / 4 ^ m = p.val / S / 4 := by
            rw [mul_comm (p.val / S / 4), Nat.mul_add_div h4m, Nat.div_eq_of_lt hax, add_zero]
          have hydiv : ((p.val / S % 4) * 4 ^ m + (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).2.val) / 4 ^ m = p.val / S % 4 := by
            rw [mul_comm (p.val / S % 4), Nat.mul_add_div h4m, Nat.div_eq_of_lt hay, add_zero]
          have hxmod : ((p.val / S / 4) * 4 ^ m + (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).1.val) % 4 ^ m =
              (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).1.val := by
            rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hax]
          have hymod : ((p.val / S % 4) * 4 ^ m + (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).2.val) % 4 ^ m =
              (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).2.val := by
            rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hay]
          have hrem_inv : (ih.symm
              (⟨((p.val / S / 4) * 4 ^ m + (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).1.val) % 4 ^ m,
                Nat.mod_lt _ h4m⟩,
               ⟨((p.val / S % 4) * 4 ^ m + (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).2.val) % 4 ^ m,
                Nat.mod_lt _ h4m⟩)).val = p.val % S := by
            have hpair : ((⟨((p.val / S / 4) * 4 ^ m + (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).1.val) % 4 ^ m,
                Nat.mod_lt _ h4m⟩,
                ⟨((p.val / S % 4) * 4 ^ m + (ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩).2.val) % 4 ^ m,
                Nat.mod_lt _ h4m⟩) : Grid m) = ih ⟨p.val % S, Nat.mod_lt _ hS_pos⟩ :=
              Prod.ext (Fin.ext hxmod) (Fin.ext hymod)
            rw [hpair, Equiv.symm_apply_apply]
          rw [hxdiv, hydiv, hrem_inv]
          have hdm4 := Nat.div_add_mod (p.val / S) 4
          have hdmS := Nat.div_add_mod p.val S
          nlinarith
        right_inv := fun ⟨x, y⟩ => by
          apply Prod.ext <;> apply Fin.ext <;> dsimp only
          · set rem := ih.symm (⟨x.val % 4 ^ m, Nat.mod_lt _ (by positivity)⟩,
                                ⟨y.val % 4 ^ m, Nat.mod_lt _ (by positivity)⟩)
            have hylt : y.val < 4 * 4 ^ m := y.isLt.trans_eq (pow_succ' 4 m)
            have hqy : y.val / 4 ^ m < 4 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hylt
            have hqdiv : ((4 * (x.val / 4 ^ m) + y.val / 4 ^ m) * S + rem.val) / S =
                4 * (x.val / 4 ^ m) + y.val / 4 ^ m := by
              rw [mul_comm _ S, Nat.mul_add_div hS_pos, Nat.div_eq_of_lt rem.isLt, add_zero]
            have hqmod : ((4 * (x.val / 4 ^ m) + y.val / 4 ^ m) * S + rem.val) % S = rem.val := by
              rw [Nat.mul_add_mod', Nat.mod_eq_of_lt rem.isLt]
            have hrem_eq : (⟨((4 * (x.val / 4 ^ m) + y.val / 4 ^ m) * S + rem.val) % S,
                Nat.mod_lt _ hS_pos⟩ : Fin S) = rem := Fin.ext hqmod
            rw [hqdiv, hrem_eq, Equiv.apply_symm_apply]
            dsimp only
            have hxdiv4 : (4 * (x.val / 4 ^ m) + y.val / 4 ^ m) / 4 = x.val / 4 ^ m := by
              rw [Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hqy, add_zero]
            rw [hxdiv4, mul_comm, Nat.div_add_mod]
          · set rem := ih.symm (⟨x.val % 4 ^ m, Nat.mod_lt _ (by positivity)⟩,
                                ⟨y.val % 4 ^ m, Nat.mod_lt _ (by positivity)⟩)
            have hylt : y.val < 4 * 4 ^ m := y.isLt.trans_eq (pow_succ' 4 m)
            have hqy : y.val / 4 ^ m < 4 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hylt
            have hqdiv : ((4 * (x.val / 4 ^ m) + y.val / 4 ^ m) * S + rem.val) / S =
                4 * (x.val / 4 ^ m) + y.val / 4 ^ m := by
              rw [mul_comm _ S, Nat.mul_add_div hS_pos, Nat.div_eq_of_lt rem.isLt, add_zero]
            have hqmod : ((4 * (x.val / 4 ^ m) + y.val / 4 ^ m) * S + rem.val) % S = rem.val := by
              rw [Nat.mul_add_mod', Nat.mod_eq_of_lt rem.isLt]
            have hrem_eq : (⟨((4 * (x.val / 4 ^ m) + y.val / 4 ^ m) * S + rem.val) % S,
                Nat.mod_lt _ hS_pos⟩ : Fin S) = rem := Fin.ext hqmod
            rw [hqdiv, hrem_eq, Equiv.apply_symm_apply]
            dsimp only
            have hymod4 : (4 * (x.val / 4 ^ m) + y.val / 4 ^ m) % 4 = y.val / 4 ^ m := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hqy]
            rw [hymod4, mul_comm, Nat.div_add_mod] }

/-- Aligned square decomposition property of `quadOrder`:
    for `j ≤ m` and `q < 16^(m - j)` and `rem < 16^j`, the high bits `(hx, hy) = quadOrder (m - j) q`
    are fixed and the low `2*j` bits are `quadOrder j rem`. -/
theorem quadOrder_aligned (m j : ℕ) (hj : j ≤ m)
    (q : Fin (4 ^ (m - j) * 4 ^ (m - j))) (rem : Fin (4 ^ j * 4 ^ j)) :
    let hx := (quadOrder (m - j) q).1.val
    let hy := (quadOrder (m - j) q).2.val
    let ax := (quadOrder j rem).1.val
    let ay := (quadOrder j rem).2.val
    have hmul : 4 ^ (m - j) * 4 ^ (m - j) * (4 ^ j * 4 ^ j) = 4 ^ m * 4 ^ m := by
      have : m - j + j = m := Nat.sub_add_cancel hj
      calc 4 ^ (m - j) * 4 ^ (m - j) * (4 ^ j * 4 ^ j)
          = (4 ^ (m - j) * 4 ^ j) * (4 ^ (m - j) * 4 ^ j) := by ring
        _ = 4 ^ (m - j + j) * 4 ^ (m - j + j) := by rw [← pow_add]
        _ = 4 ^ m * 4 ^ m := by rw [this]
    have hlt : q.val * (4 ^ j * 4 ^ j) + rem.val < 4 ^ m * 4 ^ m := by
      have hq := q.isLt; have hr := rem.isLt; nlinarith
    (quadOrder m ⟨q.val * (4 ^ j * 4 ^ j) + rem.val, hlt⟩).1.val = hx * 4 ^ j + ax ∧
    (quadOrder m ⟨q.val * (4 ^ j * 4 ^ j) + rem.val, hlt⟩).2.val = hy * 4 ^ j + ay := by
  induction m generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    simp [quadOrder]
  | succ m ih =>
    by_cases hjm : j = m + 1
    · subst hjm
      have hq1 : 4 ^ (m + 1 - (m + 1)) * 4 ^ (m + 1 - (m + 1)) = 1 := by simp
      have hq0 : q.val = 0 := by have := q.isLt; omega
      have hsub0 : m + 1 - (m + 1) = 0 := Nat.sub_self _
      have hzero : (quadOrder (m + 1 - (m + 1)) q).1.val = 0 ∧ (quadOrder (m + 1 - (m + 1)) q).2.val = 0 := by
        have : ∀ (k : ℕ) (hk : k = 0) (x : Fin (4 ^ k * 4 ^ k)), (quadOrder k x).1.val = 0 ∧ (quadOrder k x).2.val = 0 := by
          intro k hk x; subst hk; exact ⟨by simp [quadOrder], by simp [quadOrder]⟩
        exact this _ hsub0 q
      have harg : (⟨q.val * (4 ^ (m + 1) * 4 ^ (m + 1)) + rem.val, by
          have := rem.isLt; rw [hq0, zero_mul, zero_add]; exact this⟩ : Fin (4 ^ (m + 1) * 4 ^ (m + 1))) = rem :=
        Fin.ext (by simp [hq0])
      dsimp only
      rw [hzero.1, hzero.2, zero_mul, zero_add, harg]
      exact ⟨rfl, by simp⟩
    · have hjle : j ≤ m := by omega
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      let S := 4 ^ m * 4 ^ m
      let Sj := 4 ^ j * 4 ^ j
      let S1 := 4 ^ (m - j) * 4 ^ (m - j)
      have hS_eq : S = S1 * Sj := by
        dsimp only [S, S1, Sj]
        have : m - j + j = m := Nat.sub_add_cancel hjle
        calc 4 ^ m * 4 ^ m = 4 ^ (m - j + j) * 4 ^ (m - j + j) := by rw [this]
          _ = (4 ^ (m - j) * 4 ^ j) * (4 ^ (m - j) * 4 ^ j) := by rw [pow_add]
          _ = 4 ^ (m - j) * 4 ^ (m - j) * (4 ^ j * 4 ^ j) := by ring
      have hS_pos : 0 < S := by positivity
      have hS1_pos : 0 < S1 := by positivity
      have hSj_pos : 0 < Sj := by positivity
      let q_hi := q.val / S1
      let q_lo : Fin S1 := ⟨q.val % S1, Nat.mod_lt _ hS1_pos⟩
      have hq_eq : q.val = S1 * q_hi + q_lo.val := (Nat.div_add_mod q.val S1).symm
      have hdiv : (q.val * Sj + rem.val) / S = q_hi := by
        have h1 : q_hi * S ≤ q.val * Sj + rem.val := by
          rw [hq_eq, hS_eq]; nlinarith
        have h2 : q.val * Sj + rem.val < (q_hi + 1) * S := by
          have hr : rem.val < Sj := rem.isLt
          have hql : q_lo.val + 1 ≤ S1 := q_lo.isLt
          rw [hq_eq, hS_eq]; nlinarith
        have hge := (Nat.le_div_iff_mul_le hS_pos).mpr h1
        have hlt := (Nat.div_lt_iff_lt_mul hS_pos).mpr h2
        omega
      have hmod : (q.val * Sj + rem.val) % S = q_lo.val * Sj + rem.val := by
        have hdm := Nat.div_add_mod (q.val * Sj + rem.val) S
        rw [hdiv] at hdm
        have hSq : S * q_hi = S1 * Sj * q_hi := by rw [hS_eq]
        have hqmul : q.val * Sj = (S1 * q_hi + q_lo.val) * Sj := by rw [hq_eq]
        nlinarith
      have hih := ih j hjle q_lo rem
      dsimp only at hih
      have hq_quad : (quadOrder (m + 1 - j) q).1.val = (q_hi / 4) * 4 ^ (m - j) + (quadOrder (m - j) q_lo).1.val ∧
          (quadOrder (m + 1 - j) q).2.val = (q_hi % 4) * 4 ^ (m - j) + (quadOrder (m - j) q_lo).2.val := by
        have hcast : ∀ (n : ℕ) (hn : n = (m - j) + 1) (x : Fin (4 ^ n * 4 ^ n)),
            (quadOrder n x).1.val = ((x.val / S1) / 4) * 4 ^ (m - j) + (quadOrder (m - j) ⟨x.val % S1, Nat.mod_lt _ hS1_pos⟩).1.val ∧
            (quadOrder n x).2.val = ((x.val / S1) % 4) * 4 ^ (m - j) + (quadOrder (m - j) ⟨x.val % S1, Nat.mod_lt _ hS1_pos⟩).2.val := by
          intro n hn x; subst hn; exact ⟨by simp [quadOrder, S1], by simp [quadOrder, S1]⟩
        exact hcast (m + 1 - j) hsub q
      have hpow_m : 4 ^ m = 4 ^ (m - j) * 4 ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjle]
      dsimp only [quadOrder, Equiv.coe_fn_mk]
      have hrem_eq : (⟨(q.val * Sj + rem.val) % S, Nat.mod_lt _ hS_pos⟩ : Fin S) =
          ⟨q_lo.val * Sj + rem.val, by
            have hql : q_lo.val + 1 ≤ S1 := q_lo.isLt
            have hr : rem.val < Sj := rem.isLt
            rw [hS_eq]; nlinarith⟩ := Fin.ext hmod
      rw [hdiv, hrem_eq, hih.1, hih.2, hq_quad.1, hq_quad.2, hpow_m]
      exact ⟨by ring, by ring⟩

/-- XOR of high-and-low split coordinates equals high-XOR concatenated with low-XOR! -/
theorem xorFin_aligned (m j : ℕ) (hj : j ≤ m)
    (hx hy : Fin (4 ^ (m - j))) (ax ay : Fin (4 ^ j)) :
    let x : Fin (4 ^ m) := ⟨hx.val * 4 ^ j + ax.val, by
      have := hx.isLt; have := ax.isLt
      have : 4 ^ (m - j) * 4 ^ j = 4 ^ m := by rw [← pow_add, Nat.sub_add_cancel hj]
      nlinarith⟩
    let y : Fin (4 ^ m) := ⟨hy.val * 4 ^ j + ay.val, by
      have := hy.isLt; have := ay.isLt
      have : 4 ^ (m - j) * 4 ^ j = 4 ^ m := by rw [← pow_add, Nat.sub_add_cancel hj]
      nlinarith⟩
    (xorFin x y).val = (xorFin hx hy).val * 4 ^ j + (xorFin ax ay).val := by
  dsimp only [xorFin_val]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  have hshift : ∀ a b : ℕ, b < 2 ^ (2 * j) →
      (a * 4 ^ j + b).testBit k = if k < 2 * j then b.testBit k else a.testBit (k - 2 * j) := by
    intro a b hb
    rw [four_pow_eq_two_pow]
    by_cases hk : k < 2 * j
    · rw [ite_eq_left hk, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hdvd : 2 ^ k ∣ 2 ^ (2 * j) := Nat.pow_dvd_pow 2 hk.le
      have hq : (a * 2 ^ (2 * j) + b) / 2 ^ k = a * 2 ^ (2 * j - k) + b / 2 ^ k := by
        rw [Nat.add_comm, Nat.add_div_of_dvd_left (dvd_mul_of_dvd_right hdvd a),
          Nat.mul_div_assoc a hdvd, Nat.pow_div hk.le (by norm_num), add_comm]
      have hev : 2 ∣ a * 2 ^ (2 * j - k) := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) a
      rw [hq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hev, zero_add, Nat.mod_mod]
    · rw [ite_eq_right hk, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ k = 2 ^ (2 * j) * 2 ^ (k - 2 * j) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hpow, ← Nat.div_div_eq_div_mul, mul_comm a (2 ^ (2 * j)),
        Nat.mul_add_div (Nat.two_pow_pos (2 * j)), Nat.div_eq_of_lt hb, add_zero]
  have hax : ax.val < 2 ^ (2 * j) := ax.isLt.trans_eq (four_pow_eq_two_pow j)
  have hay : ay.val < 2 ^ (2 * j) := ay.isLt.trans_eq (four_pow_eq_two_pow j)
  have hxor_lt : ax.val ^^^ ay.val < 2 ^ (2 * j) := Nat.xor_lt_two_pow hax hay
  rw [hshift _ _ hax, hshift _ _ hay, hshift _ _ hxor_lt]
  by_cases hk : k < 2 * j
  · simp [hk, Nat.testBit_xor]
  · simp [hk, Nat.testBit_xor]

/-- Decomposition of any interval `[lo, hi) ⊆ [0, 16^m)` into disjoint aligned quadtree squares
    `(j, q)` with at most 30 squares at each scale `j ≤ m`. -/
theorem interval_quad_decomp : ∀ (m lo hi : ℕ), lo ≤ hi → hi ≤ 4 ^ m * 4 ^ m →
    ∃ sqs : Finset (Σ j : Fin (m + 1), Fin (4 ^ (m - j.val) * 4 ^ (m - j.val))),
      (∀ s₁ ∈ sqs, ∀ s₂ ∈ sqs, s₁ ≠ s₂ →
        Disjoint (Ico (s₁.2.val * (4 ^ s₁.1.val * 4 ^ s₁.1.val))
                      ((s₁.2.val + 1) * (4 ^ s₁.1.val * 4 ^ s₁.1.val)))
                 (Ico (s₂.2.val * (4 ^ s₂.1.val * 4 ^ s₂.1.val))
                      ((s₂.2.val + 1) * (4 ^ s₂.1.val * 4 ^ s₂.1.val)))) ∧
      (sqs.biUnion fun s => Ico (s.2.val * (4 ^ s.1.val * 4 ^ s.1.val))
                                ((s.2.val + 1) * (4 ^ s.1.val * 4 ^ s.1.val))) = Ico lo hi ∧
      (∀ j : Fin (m + 1), #{s ∈ sqs | s.1 = j} ≤ 30) := by
  intro m
  induction m with
  | zero =>
    intro lo hi hlo hhi
    by_cases hlt : lo < hi
    · have h0 : lo = 0 := by omega
      have h1 : hi = 1 := by omega
      subst h0; subst h1
      let sq0 : Σ j : Fin 1, Fin (4 ^ (0 - j.val) * 4 ^ (0 - j.val)) := ⟨⟨0, by omega⟩, ⟨0, by norm_num⟩⟩
      refine ⟨{sq0}, ?_, ?_, ?_⟩
      · intro s₁ h₁ s₂ h₂ hne; rw [mem_singleton.mp h₁, mem_singleton.mp h₂] at hne; exact (hne rfl).elim
      · simp [sq0]
      · intro j; calc _ ≤ ({sq0} : Finset _).card := card_filter_le _ _
          _ ≤ 30 := by simp
    · have heq : lo = hi := by omega
      subst heq
      exact ⟨∅, by simp, by simp, by simp⟩
  | succ m ih =>
    intro lo hi hlo hhi
    have h16 : 4 ^ (m + 1) * 4 ^ (m + 1) = 16 * (4 ^ m * 4 ^ m) := by ring
    have hhi16 : hi ≤ 16 * (4 ^ m * 4 ^ m) := by omega
    let liftSq : (Σ j : Fin (m + 1), Fin (4 ^ (m - j.val) * 4 ^ (m - j.val))) →
        (Σ j : Fin (m + 2), Fin (4 ^ (m + 1 - j.val) * 4 ^ (m + 1 - j.val))) :=
      fun ⟨j, q⟩ => ⟨⟨j.val + 1, by omega⟩, ⟨q.val, by
        have : m + 1 - (j.val + 1) = m - j.val := by omega
        rw [this]; exact q.isLt⟩⟩
    have hlift_inj : Function.Injective liftSq := by
      rintro ⟨j₁, q₁⟩ ⟨j₂, q₂⟩ heq
      have hj : j₁ = j₂ := Fin.ext (by have := congrArg (fun s => s.1.val) heq; dsimp only [liftSq] at this; omega)
      subst hj
      have hq : q₁ = q₂ := Fin.ext (by have := congrArg (fun s => s.2.val) heq; exact this)
      rw [hq]
    have hlift_ico : ∀ s,
        Ico ((liftSq s).2.val * (4 ^ (liftSq s).1.val * 4 ^ (liftSq s).1.val))
            (((liftSq s).2.val + 1) * (4 ^ (liftSq s).1.val * 4 ^ (liftSq s).1.val)) =
        Ico (16 * (s.2.val * (4 ^ s.1.val * 4 ^ s.1.val)))
            (16 * ((s.2.val + 1) * (4 ^ s.1.val * 4 ^ s.1.val))) := by
      intro ⟨j, q⟩; dsimp only [liftSq]
      congr 1 <;> (rw [pow_succ]; ring)
    have hpow0 : 4 ^ (m + 1 - 0) * 4 ^ (m + 1 - 0) = 16 * (4 ^ m * 4 ^ m) := by
      simp only [Nat.sub_zero, pow_succ]; ring
    by_cases hsame : lo / 16 = hi / 16
    · -- Entire interval lies within one block of 16: at most 15 unit squares (j = 0)
      let U : Finset (Σ j : Fin (m + 2), Fin (4 ^ (m + 1 - j.val) * 4 ^ (m + 1 - j.val))) :=
        (Ico lo hi).attach.image fun ⟨x, hx⟩ =>
          ⟨⟨0, by omega⟩, ⟨x, by have := (mem_Ico.mp hx).2; dsimp only; omega⟩⟩
      refine ⟨U, ?_, ?_, ?_⟩
      · intro s₁ h₁ s₂ h₂ hne
        rcases mem_image.mp h₁ with ⟨⟨x₁, hx₁⟩, _, rfl⟩
        rcases mem_image.mp h₂ with ⟨⟨x₂, hx₂⟩, _, rfl⟩
        have hne' : x₁ ≠ x₂ := fun h => hne (by subst h; rfl)
        simp only [pow_zero, mul_one, Nat.Ico_succ_singleton, disjoint_singleton_left, mem_singleton]
        exact hne'
      · ext y
        simp only [U, mem_biUnion, mem_image, mem_attach, true_and, Subtype.exists, mem_Ico]
        constructor
        · rintro ⟨_, ⟨x, ⟨hx1, hx2⟩, rfl⟩, hy1, hy2⟩
          simp only [pow_zero, mul_one] at hy1 hy2; omega
        · intro ⟨hy1, hy2⟩
          exact ⟨_, ⟨y, ⟨hy1, hy2⟩, rfl⟩, by simp, by simp⟩
      · intro j
        by_cases hj0 : j.val = 0
        · calc #{s ∈ U | s.1 = j} ≤ U.card := card_filter_le _ _
            _ ≤ (Ico lo hi).attach.card := card_image_le
            _ = hi - lo := by rw [card_attach, Nat.card_Ico]
            _ ≤ 30 := by omega
        · have h0 : {s ∈ U | s.1 = j} = ∅ := by
            ext s; simp only [mem_filter, U, mem_image, mem_attach, true_and, Subtype.exists, notMem_empty, iff_false, not_and]
            rintro ⟨x, _, rfl⟩ heq; exact hj0 (congrArg Fin.val heq).symm
          rw [h0, card_empty]; omega
    · -- `lo / 16 < hi / 16`: strip prefix `[lo, lo16)` (≤ 15 unit sqs), suffix `[hi16, hi)` (≤ 15 unit sqs),
      -- and recurse on `[lo_q, hi_q)` at scale `m`.
      let lo_q := (lo + 15) / 16
      let hi_q := hi / 16
      have hlo_q : lo_q ≤ hi_q := by omega
      have hhi_q : hi_q ≤ 4 ^ m * 4 ^ m := by omega
      obtain ⟨sqs₀, hdisj₀, hunion₀, hcnt₀⟩ := ih lo_q hi_q hlo_q hhi_q
      let pre := Ico lo (16 * lo_q)
      let suf := Ico (16 * hi_q) hi
      let U0 : Finset (Σ j : Fin (m + 2), Fin (4 ^ (m + 1 - j.val) * 4 ^ (m + 1 - j.val))) :=
        (pre ∪ suf).attach.image fun ⟨x, hx⟩ =>
          ⟨⟨0, by omega⟩, ⟨x, by
            rcases mem_union.mp hx with h | h <;> (have := (mem_Ico.mp h).2; dsimp only; omega)⟩⟩
      let S_mid := sqs₀.image liftSq
      refine ⟨U0 ∪ S_mid, ?_, ?_, ?_⟩
      · intro s₁ h₁ s₂ h₂ hne
        have hmid_range : ∀ s ∈ S_mid,
            Ico (s.2.val * (4 ^ s.1.val * 4 ^ s.1.val))
                ((s.2.val + 1) * (4 ^ s.1.val * 4 ^ s.1.val)) ⊆ Ico (16 * lo_q) (16 * hi_q) := by
          intro s hs
          rcases mem_image.mp hs with ⟨t, ht, rfl⟩
          rw [hlift_ico]
          intro y hy
          have hmem : y / 16 ∈ Ico (t.2.val * (4 ^ t.1.val * 4 ^ t.1.val))
              ((t.2.val + 1) * (4 ^ t.1.val * 4 ^ t.1.val)) := by
            rw [mem_Ico] at hy ⊢; omega
          have hmem' : y / 16 ∈ Ico lo_q hi_q := by
            rw [← hunion₀]; exact mem_biUnion.mpr ⟨t, ht, hmem⟩
          rw [mem_Ico] at hmem' ⊢; omega
        rcases mem_union.mp h₁ with h1U | h1M <;> rcases mem_union.mp h₂ with h2U | h2M
        · rcases mem_image.mp h1U with ⟨⟨x₁, _⟩, _, rfl⟩
          rcases mem_image.mp h2U with ⟨⟨x₂, _⟩, _, rfl⟩
          have hne' : x₁ ≠ x₂ := fun h => hne (by subst h; rfl)
          simp only [pow_zero, mul_one, Nat.Ico_succ_singleton, disjoint_singleton_left, mem_singleton]
          exact hne'
        · rcases mem_image.mp h1U with ⟨⟨x₁, hx₁⟩, _, rfl⟩
          simp only [pow_zero, mul_one, Nat.Ico_succ_singleton, disjoint_singleton_left]
          intro hx1m
          have := mem_Ico.mp (hmid_range s₂ h2M hx1m)
          rcases mem_union.mp hx₁ with h | h <;> (have := mem_Ico.mp h; omega)
        · rcases mem_image.mp h2U with ⟨⟨x₂, hx₂⟩, _, rfl⟩
          simp only [pow_zero, mul_one, Nat.Ico_succ_singleton, disjoint_singleton_right]
          intro hx2m
          have := mem_Ico.mp (hmid_range s₁ h1M hx2m)
          rcases mem_union.mp hx₂ with h | h <;> (have := mem_Ico.mp h; omega)
        · rcases mem_image.mp h1M with ⟨t₁, ht₁, rfl⟩
          rcases mem_image.mp h2M with ⟨t₂, ht₂, rfl⟩
          have htne : t₁ ≠ t₂ := fun h => hne (by rw [h])
          rw [hlift_ico, hlift_ico]
          refine disjoint_left.mpr fun y hy1 hy2 => ?_
          rw [mem_Ico] at hy1 hy2
          exact disjoint_left.mp (hdisj₀ t₁ ht₁ t₂ ht₂ htne)
            (mem_Ico.mpr (by omega) : y / 16 ∈ _) (mem_Ico.mpr (by omega) : y / 16 ∈ _)
      · ext y
        simp only [mem_biUnion, mem_union, mem_Ico]
        constructor
        · rintro ⟨s, hsU | hsM, hy1, hy2⟩
          · rcases mem_image.mp hsU with ⟨⟨x, hx⟩, _, rfl⟩
            simp only [pow_zero, mul_one] at hy1 hy2
            rcases mem_union.mp hx with h | h <;> (have := mem_Ico.mp h; omega)
          · rcases mem_image.mp hsM with ⟨t, ht, rfl⟩
            have hsub : y ∈ Ico (16 * (t.2.val * (4 ^ t.1.val * 4 ^ t.1.val)))
                (16 * ((t.2.val + 1) * (4 ^ t.1.val * 4 ^ t.1.val))) := by
              rw [← hlift_ico]; exact mem_Ico.mpr ⟨hy1, hy2⟩
            have hdiv : y / 16 ∈ Ico lo_q hi_q := by
              rw [← hunion₀]
              exact mem_biUnion.mpr ⟨t, ht, mem_Ico.mpr (by have := mem_Ico.mp hsub; omega)⟩
            have := mem_Ico.mp hdiv; omega
        · intro ⟨hy1, hy2⟩
          by_cases hpre : y < 16 * lo_q
          · refine ⟨⟨⟨0, by omega⟩, ⟨y, by dsimp only; omega⟩⟩, .inl ?_, by simp, by simp⟩
            exact mem_image.mpr ⟨⟨y, mem_union_left _ (mem_Ico.mpr ⟨hy1, hpre⟩)⟩, mem_attach _ _, rfl⟩
          · by_cases hsuf : 16 * hi_q ≤ y
            · refine ⟨⟨⟨0, by omega⟩, ⟨y, by dsimp only; omega⟩⟩, .inl ?_, by simp, by simp⟩
              exact mem_image.mpr ⟨⟨y, mem_union_right _ (mem_Ico.mpr ⟨hsuf, hy2⟩)⟩, mem_attach _ _, rfl⟩
            · have hqmem : y / 16 ∈ Ico lo_q hi_q := mem_Ico.mpr (by omega)
              rw [← hunion₀] at hqmem
              rcases mem_biUnion.mp hqmem with ⟨t, ht, hyt⟩
              refine ⟨liftSq t, .inr (mem_image_of_mem _ ht), ?_⟩
              rw [← mem_Ico, hlift_ico, mem_Ico]
              have := mem_Ico.mp hyt; omega
      · intro j
        by_cases hj0 : j.val = 0
        · have hsub : {s ∈ U0 ∪ S_mid | s.1 = j} ⊆ U0 := fun s hs => by
            obtain ⟨hmem, hsj⟩ := mem_filter.mp hs
            rcases mem_union.mp hmem with hU | hM
            · exact hU
            · rcases mem_image.mp hM with ⟨t, _, rfl⟩
              have := congrArg Fin.val hsj; dsimp only [liftSq] at this; omega
          calc #{s ∈ U0 ∪ S_mid | s.1 = j} ≤ U0.card := card_le_card hsub
            _ ≤ (pre ∪ suf).attach.card := card_image_le
            _ = (pre ∪ suf).card := card_attach
            _ ≤ pre.card + suf.card := card_union_le pre suf
            _ = (16 * lo_q - lo) + (hi - 16 * hi_q) := by rw [Nat.card_Ico, Nat.card_Ico]
            _ ≤ 30 := by omega
        · let j' : Fin (m + 1) := ⟨j.val - 1, by omega⟩
          have hsub : {s ∈ U0 ∪ S_mid | s.1 = j} ⊆ ({t ∈ sqs₀ | t.1 = j'}).image liftSq := by
            intro s hs
            obtain ⟨hmem, hsj⟩ := mem_filter.mp hs
            rcases mem_union.mp hmem with hU | hM
            · rcases mem_image.mp hU with ⟨⟨_, _⟩, _, rfl⟩
              have := congrArg Fin.val hsj; dsimp only at this; omega
            · rcases mem_image.mp hM with ⟨t, ht, rfl⟩
              refine mem_image.mpr ⟨t, mem_filter.mpr ⟨ht, Fin.ext ?_⟩, rfl⟩
              have := congrArg Fin.val hsj; dsimp only [liftSq, j'] at this ⊢; omega
          exact ((card_le_card hsub).trans card_image_le).trans (hcnt₀ j')

/-- Existence of a fixed cell assignment `cheapCells : Vertex r η → Grid m` (independent of `d`)
    that agrees with `quadOrder m` on all but at most `4 * 4^m` ordinary blocks, is valid
    (`ValidCells`), and includes the first two rows and columns (so every inner name occurs in at
    least 2 vertices of each colour). -/
theorem exists_cheapCells {r m : ℕ} {η : Bool}
    (hm : 2 ≤ m) (hr_lo : 4 * 4 ^ m ≤ r) (hr_hi : r + 6 ≤ 4 ^ m * 4 ^ m) :
    ∃ cell : Vertex r η → Grid m,
      ValidCells cell ∧
      (∀ (c : Fin 4) (t : Fin 3) (x : Fin (4 ^ m)),
        2 ≤ #{v : Vertex r η | colour v = c ∧ gridCoord cell t v = x}) ∧
      (∀ (p : Fin r) (c : Fin 4), cell (.inl (p, c)) = cell (.inl (p, 0))) ∧
      #{p : Fin r | cell (.inl (p, 0)) ≠ quadOrder m ⟨p.val, by omega⟩} ≤ 4 * 4 ^ m := by
  let q := 4 ^ m
  have hq4 : 4 ≤ q := by
    calc 4 ≤ 4 ^ 2 := by norm_num
      _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  let R2C : Finset (Grid m) := univ.filter fun g => g.1.val < 2 ∨ g.2.val < 2
  have hR2C_card : R2C.card ≤ 4 * q := by
    let rows := univ.filter fun g : Grid m => g.1.val < 2
    let cols := univ.filter fun g : Grid m => g.2.val < 2
    have hsub : R2C ⊆ rows ∪ cols := fun g hg => by
      rcases (mem_filter.mp hg).2 with h1 | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2⟩)
    have hrows : rows.card = 2 * q := by
      have hbij : rows.card = (univ : Finset (Fin 2 × Fin q)).card := by
        refine card_bij (fun g hg => (⟨g.1.val, (mem_filter.mp hg).2⟩, g.2))
          (fun _ _ => mem_univ _)
          (fun g₁ _ g₂ _ heq => by
            simp only [Prod.mk.injEq] at heq
            exact Prod.ext (Fin.ext (congrArg (fun x : Fin 2 => x.val) heq.1)) heq.2)
          (fun ⟨i, y⟩ _ => ⟨(⟨i.val, by omega⟩, y), mem_filter.mpr ⟨mem_univ _, i.isLt⟩, rfl⟩)
      simpa [q] using hbij
    have hcols : cols.card = 2 * q := by
      have hbij : cols.card = (univ : Finset (Fin q × Fin 2)).card := by
        refine card_bij (fun g hg => (g.1, ⟨g.2.val, (mem_filter.mp hg).2⟩))
          (fun _ _ => mem_univ _)
          (fun g₁ _ g₂ _ heq => by
            simp only [Prod.mk.injEq] at heq
            exact Prod.ext heq.1 (Fin.ext (congrArg (fun x : Fin 2 => x.val) heq.2)))
          (fun ⟨x, j⟩ _ => ⟨(x, ⟨j.val, by omega⟩), mem_filter.mpr ⟨mem_univ _, j.isLt⟩, rfl⟩)
      rw [hbij, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
    calc R2C.card ≤ (rows ∪ cols).card := card_le_card hsub
      _ ≤ rows.card + cols.card := card_union_le rows cols
      _ = 4 * q := by rw [hrows, hcols]; ring
  let initCells : Finset (Grid m) := univ.image fun p : Fin r => quadOrder m ⟨p.val, by omega⟩
  have hinit_card : initCells.card = r := by
    dsimp only [initCells]
    rw [card_image_of_injective univ (f := fun p : Fin r => quadOrder m ⟨p.val, by omega⟩)
        (fun p₁ p₂ h => Fin.ext (congrArg (fun x : Fin (4 ^ m * 4 ^ m) => x.val) ((quadOrder m).injective h))),
      card_univ, Fintype.card_fin]
  let missing : Finset (Grid m) := R2C \ initCells
  let expendable : Finset (Grid m) := initCells \ R2C
  have hmiss_le : missing.card ≤ expendable.card := by
    have h1 : missing.card + (R2C ∩ initCells).card = R2C.card := card_sdiff_add_card_inter R2C initCells
    have h2 : expendable.card + (R2C ∩ initCells).card = initCells.card := by
      rw [inter_comm]; exact card_sdiff_add_card_inter initCells R2C
    omega
  obtain ⟨drop, hdrop_sub, hdrop_card⟩ := exists_subset_card_eq hmiss_le
  -- Bijection `swap : drop ≃ missing` (using `Finset.equivOfCardEq`)
  let swap : {g // g ∈ drop} ≃ {g // g ∈ missing} :=
    Fintype.equivOfCardEq (by simp [hdrop_card])
  -- Define `ordCell : Fin r → Grid m` replacing `drop` by `missing`
  let ordCell (p : Fin r) : Grid m :=
    let g := quadOrder m ⟨p.val, by omega⟩
    if h : g ∈ drop then (swap ⟨g, h⟩).val else g
  have hord_inj : Function.Injective ordCell := by
    intro p₁ p₂ heq
    set g₁ := quadOrder m ⟨p₁.val, by omega⟩
    set g₂ := quadOrder m ⟨p₂.val, by omega⟩
    have hg1 : g₁ ∈ initCells := mem_image_of_mem _ (mem_univ p₁)
    have hg2 : g₂ ∈ initCells := mem_image_of_mem _ (mem_univ p₂)
    dsimp only [ordCell] at heq
    by_cases h1 : g₁ ∈ drop <;> by_cases h2 : g₂ ∈ drop
    · rw [dite_eq_left h1, dite_eq_left h2] at heq
      have hsub := swap.injective (Subtype.ext heq)
      exact Fin.ext (congrArg (fun x : Fin (4 ^ m * 4 ^ m) => x.val) ((quadOrder m).injective (congrArg Subtype.val hsub)))
    · rw [dite_eq_left h1, dite_eq_right h2] at heq
      have hmem := (swap ⟨g₁, h1⟩).2
      rw [heq] at hmem
      exact ((mem_sdiff.mp hmem).2 hg2).elim
    · rw [dite_eq_right h1, dite_eq_left h2] at heq
      have hmem := (swap ⟨g₂, h2⟩).2
      rw [← heq] at hmem
      exact ((mem_sdiff.mp hmem).2 hg1).elim
    · rw [dite_eq_right h1, dite_eq_right h2] at heq
      exact Fin.ext (congrArg (fun x : Fin (4 ^ m * 4 ^ m) => x.val) ((quadOrder m).injective heq))
  have hR2C_sub : R2C ⊆ univ.image ordCell := by
    intro g hg
    by_cases hgi : g ∈ initCells
    · rcases mem_image.mp hgi with ⟨p, _, rfl⟩
      have hndrop : quadOrder m ⟨p.val, by omega⟩ ∉ drop := fun hd =>
        (mem_sdiff.mp (hdrop_sub hd)).2 hg
      exact mem_image.mpr ⟨p, mem_univ p, by simp [ordCell, hndrop]⟩
    · have hgm : g ∈ missing := mem_sdiff.mpr ⟨hg, hgi⟩
      let d := (swap.symm ⟨g, hgm⟩).val
      have hd_drop : d ∈ drop := (swap.symm ⟨g, hgm⟩).2
      have hd_init : d ∈ initCells := (mem_sdiff.mp (hdrop_sub hd_drop)).1
      rcases mem_image.mp hd_init with ⟨p, _, hp⟩
      refine mem_image.mpr ⟨p, mem_univ p, ?_⟩
      simp only [ordCell]
      have hp' : quadOrder m ⟨p.val, by omega⟩ ∈ drop := hp ▸ hd_drop
      rw [dite_eq_left hp']
      have hsub : (⟨quadOrder m ⟨p.val, by omega⟩, hp'⟩ : {x // x ∈ drop}) = swap.symm ⟨g, hgm⟩ :=
        Subtype.ext hp
      rw [hsub, Equiv.apply_symm_apply]
  -- Pick 6 unused cells for the optional 6 extra vertices
  let usedCells : Finset (Grid m) := univ.image ordCell
  have hused_card : usedCells.card = r := by
    rw [card_image_of_injective _ hord_inj, card_univ, Fintype.card_fin]
  have hunused_ge : 6 ≤ (univ \ usedCells).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_prod, Fintype.card_fin, hused_card]
    omega
  obtain ⟨extraSet, hextra_sub, hextra_card⟩ := exists_subset_card_eq hunused_ge
  let extraEquiv : Fin 6 ≃ {g // g ∈ extraSet} :=
    Fintype.equivOfCardEq (by simp [hextra_card])
  let cell : Vertex r η → Grid m
    | .inl (p, _) => ordCell p
    | .inr k => (extraEquiv ⟨k.val, by cases η <;> (have := k.isLt; simp_all)⟩).val
  refine ⟨cell, ?_, ?_, fun p c => rfl, ?_⟩
  · -- `ValidCells cell`
    intro u v hcol hcell
    cases u with
    | inl pu =>
      cases v with
      | inl pv =>
        have hp : pu.1 = pv.1 := hord_inj hcell
        have hc : pu.2 = pv.2 := hcol
        rw [Prod.ext hp hc]
      | inr kv =>
        exfalso
        have hkv6 : kv.val < 6 := by cases η <;> (have := kv.isLt; simp_all)
        have hmem1 : ordCell pu.1 ∈ usedCells := mem_image_of_mem _ (mem_univ _)
        have hmem2 : (extraEquiv ⟨kv.val, hkv6⟩).val ∈ univ \ usedCells := hextra_sub (extraEquiv ⟨kv.val, hkv6⟩).2
        dsimp only [cell] at hcell
        rw [← hcell] at hmem2
        exact (mem_sdiff.mp hmem2).2 hmem1
    | inr ku =>
      cases v with
      | inl pv =>
        exfalso
        have hku6 : ku.val < 6 := by cases η <;> (have := ku.isLt; simp_all)
        have hmem1 : ordCell pv.1 ∈ usedCells := mem_image_of_mem _ (mem_univ _)
        have hmem2 : (extraEquiv ⟨ku.val, hku6⟩).val ∈ univ \ usedCells := hextra_sub (extraEquiv ⟨ku.val, hku6⟩).2
        dsimp only [cell] at hcell
        rw [hcell] at hmem2
        exact (mem_sdiff.mp hmem2).2 hmem1
      | inr kv =>
        have heq := extraEquiv.injective (Subtype.ext hcell)
        have hval := congrArg Fin.val heq; dsimp only at hval
        exact congrArg Sum.inr (Fin.ext hval)
  · -- Every inner name occurs in ≥ 2 vertices of each colour `c` (from the two full rows & columns)
    intro c t x
    have hq2 : 2 ≤ 4 ^ m := by omega
    let g₁ : Grid m :=
      if t = 0 then (x, ⟨0, by omega⟩)
      else if t = 1 then (⟨0, by omega⟩, x)
      else (⟨0, by omega⟩, x)
    let g₂ : Grid m :=
      if t = 0 then (x, ⟨1, by omega⟩)
      else if t = 1 then (⟨1, by omega⟩, x)
      else (⟨1, by omega⟩, xorFin ⟨1, by omega⟩ x)
    have hg1_mem : g₁ ∈ R2C := by
      fin_cases t <;> simp [g₁, R2C]
    have hg2_mem : g₂ ∈ R2C := by
      fin_cases t <;> simp [g₂, R2C]
    have hg_ne : g₁ ≠ g₂ := by
      intro heq
      have h1 := congrArg (fun p : Grid m => p.1.val) heq
      have h2 := congrArg (fun p : Grid m => p.2.val) heq
      fin_cases t <;> simp [g₁, g₂] at h1 h2
    obtain ⟨p₁, _, hp₁⟩ := mem_image.mp (hR2C_sub hg1_mem)
    obtain ⟨p₂, _, hp₂⟩ := mem_image.mp (hR2C_sub hg2_mem)
    have hp_ne : p₁ ≠ p₂ := fun h => hg_ne (by rw [← hp₁, ← hp₂, h])
    let v₁ : Vertex r η := .inl (p₁, c)
    let v₂ : Vertex r η := .inl (p₂, c)
    have hv_ne : v₁ ≠ v₂ := fun h => hp_ne (by injection h with h'; exact congrArg Prod.fst h')
    have hcoord : ∀ (p : Fin r) (g : Grid m), ordCell p = g →
        (t = 0 → g.1 = x) → (t = 1 → g.2 = x) → (t = 2 → xorFin g.1 g.2 = x) →
        gridCoord cell t (.inl (p, c)) = x := by
      intro p g hpg h0 h1 h2
      fin_cases t
      · simp [gridCoord, cell, hpg, h0 rfl]
      · simp [gridCoord, cell, hpg, h1 rfl]
      · simp [gridCoord, cell, hpg, h2 rfl]
    have hv1_mem : v₁ ∈ univ.filter fun v : Vertex r η => colour v = c ∧ gridCoord cell t v = x := by
      refine mem_filter.mpr ⟨mem_univ _, rfl, hcoord p₁ g₁ hp₁ ?_ ?_ ?_⟩
      · intro h; simp [g₁, h]
      · intro h; simp [g₁, h]
      · intro h; simp only [g₁, h, Fin.reduceEq, ↓reduceIte]; apply Fin.ext; simp
    have hv2_mem : v₂ ∈ univ.filter fun v : Vertex r η => colour v = c ∧ gridCoord cell t v = x := by
      refine mem_filter.mpr ⟨mem_univ _, rfl, hcoord p₂ g₂ hp₂ ?_ ?_ ?_⟩
      · intro h; simp [g₂, h]
      · intro h; simp [g₂, h]
      · intro h; simp only [g₂, h, Fin.reduceEq, ↓reduceIte]
        rw [← xorFin_assoc]; apply Fin.ext; simp
    calc 2 = ({v₁, v₂} : Finset (Vertex r η)).card := (card_pair hv_ne).symm
      _ ≤ _ := card_le_card (insert_subset_iff.mpr ⟨hv1_mem, singleton_subset_iff.mpr hv2_mem⟩)
  · -- At most `4 * 4^m` displaced ordinary blocks
    let disp : Finset (Fin r) := univ.filter fun p : Fin r => ordCell p ≠ quadOrder m ⟨p.val, by omega⟩
    have hsub : disp.image (fun p : Fin r => quadOrder m ⟨p.val, by omega⟩) ⊆ drop := by
      intro g hg
      rcases mem_image.mp hg with ⟨p, hp, rfl⟩
      have hne := (mem_filter.mp hp).2
      by_contra hnd
      exact hne (by simp [ordCell, hnd])
    have hinj : Function.Injective (fun p : Fin r => quadOrder m ⟨p.val, by omega⟩) :=
      fun p₁ p₂ h => Fin.ext (congrArg (fun x : Fin (4 ^ m * 4 ^ m) => x.val) ((quadOrder m).injective h))
    calc disp.card
        = (disp.image (fun p : Fin r => quadOrder m ⟨p.val, by omega⟩)).card :=
          (card_image_of_injective _ hinj).symm
      _ ≤ drop.card := card_le_card hsub
      _ = missing.card := hdrop_card
      _ ≤ R2C.card := card_le_card sdiff_subset
      _ ≤ 4 * q := hR2C_card

/-! ### 4.5 Cheap Circuit Upper Bound for `exactGraph` & Theorem 11 Assembly -/

/-- All 12 inner dictionaries (containing every `mono (innerLabel m c t x)`) can be computed
    from scratch in at most `6144 * 4^m` gates. -/
theorem allInnerDicts_fits {m : ℕ} (hm : 1 ≤ m) :
    ∃ U : Finset (Table (GridBit m)),
      FitsExt ∅ U (6144 * 4 ^ m) ∧
      ∀ (c : Fin 4) (t : Fin 3) (x : Fin (4 ^ m)), Has U (mono (innerLabel m c t x)) := by
  have hspec := innerDict_spec hm
  have hD := hspec.1
  have hcard := hspec.2
  let emb (c : Fin 4) (t : Fin 3) : CodeBit (4 ^ m) → GridBit m := fun b => (c, t, b)
  have hemb_inj (c : Fin 4) (t : Fin 3) : Function.Injective (emb c t) := by
    intro _ _ h; injection h with _ h'; injection h'
  let A : Finset (Finset (GridBit m)) :=
    (univ : Finset (Fin 4 × Fin 3)).biUnion fun ct => innerDict m ct.1 ct.2
  have hA_card : A.card ≤ 6144 * 4 ^ m := by
    calc A.card ≤ (univ : Finset (Fin 4 × Fin 3)).card * (512 * 4 ^ m) :=
          card_biUnion_le_card_mul _ _ _ fun ct _ => card_image_le.trans hcard
      _ = 6144 * 4 ^ m := by simp; ring
  have hA_split : ∀ a ∈ A, ∃ b d, b ∪ d = a ∧ b.card < a.card ∧ d.card < a.card ∧
      (b.card ≤ 1 ∨ b ∈ A) ∧ (d.card ≤ 1 ∨ d ∈ A) := by
    intro a ha
    simp only [A, mem_biUnion, mem_univ, true_and, innerDict, mem_image] at ha
    rcases ha with ⟨⟨c, t⟩, s, hs, rfl⟩
    obtain ⟨b, d, hbd, hb, hd, hbm, hdm⟩ := hD.split s hs
    have hmem_s : ∀ x, x ∈ s ↔ x ∈ b ∨ x ∈ d := fun x => by
      rw [← hbd]
      let _ : DecidableEq (CodeBit (4 ^ m)) := fun x y => Classical.propDecidable (x = y)
      exact mem_union
    refine ⟨b.image (emb c t), d.image (emb c t), ?_, ?_, ?_, ?_, ?_⟩
    · ext z; simp only [mem_union, mem_image]
      constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact ⟨x, (hmem_s x).mpr (.inl hx), rfl⟩
        · exact ⟨x, (hmem_s x).mpr (.inr hx), rfl⟩
      · rintro ⟨x, hx, rfl⟩
        rcases (hmem_s x).mp hx with hxb | hxd
        · exact .inl ⟨x, hxb, rfl⟩
        · exact .inr ⟨x, hxd, rfl⟩
    · rw [card_image_of_injective _ (hemb_inj c t), card_image_of_injective _ (hemb_inj c t)]; exact hb
    · rw [card_image_of_injective _ (hemb_inj c t), card_image_of_injective _ (hemb_inj c t)]; exact hd
    · rcases hbm with h1 | h2
      · left; rw [card_image_of_injective _ (hemb_inj c t)]; exact h1
      · right; exact mem_biUnion.mpr ⟨(c, t), mem_univ _, mem_image_of_mem _ h2⟩
    · rcases hdm with h1 | h2
      · left; rw [card_image_of_injective _ (hemb_inj c t)]; exact h1
      · right; exact mem_biUnion.mpr ⟨(c, t), mem_univ _, mem_image_of_mem _ h2⟩
  have hsched : ∀ B : Finset (Finset (GridBit m)),
      (∀ a ∈ B, ∃ b d, b ∪ d = a ∧ b.card < a.card ∧ d.card < a.card ∧
        (b.card ≤ 1 ∨ b ∈ B) ∧ (d.card ≤ 1 ∨ d ∈ B)) →
      ∃ l : List (Table (GridBit m)), ProgFrom ∅ l ∧ l.length ≤ B.card ∧
        ∀ a ∈ B, a.Nonempty → mono a ∈ l.toFinset := by
    intro B
    induction hcardB : B.card using Nat.strong_induction_on generalizing B with
    | _ k ih =>
      intro hsp
      by_cases hBe : B.Nonempty
      · obtain ⟨a, haB, hmax⟩ := B.exists_max_image Finset.card hBe
        obtain ⟨b, d, hbd, hb, hd, hbm, hdm⟩ := hsp a haB
        have ha_ne : a.Nonempty := card_pos.mp (by omega)
        have hB' : (B.erase a).card < k := by rw [← hcardB]; exact card_erase_lt_of_mem haB
        have hsp' : ∀ x ∈ B.erase a, ∃ b' d', b' ∪ d' = x ∧ b'.card < x.card ∧ d'.card < x.card ∧
            (b'.card ≤ 1 ∨ b' ∈ B.erase a) ∧ (d'.card ≤ 1 ∨ d' ∈ B.erase a) := by
          intro x hx
          obtain ⟨hxne, hxB⟩ := mem_erase.mp hx
          obtain ⟨b', d', h1, h2, h3, h4, h5⟩ := hsp x hxB
          have hxa : x.card ≤ a.card := hmax x hxB
          refine ⟨b', d', h1, h2, h3, ?_, ?_⟩
          · rcases h4 with h4 | h4
            · exact .inl h4
            · exact .inr (mem_erase.mpr ⟨fun heq => by subst heq; omega, h4⟩)
          · rcases h5 with h5 | h5
            · exact .inl h5
            · exact .inr (mem_erase.mpr ⟨fun heq => by subst heq; omega, h5⟩)
        obtain ⟨l, hl, llen, hmem⟩ := ih _ hB' (B.erase a) rfl hsp'
        have has_part : ∀ s : Finset (GridBit m), s.Nonempty → s.card < a.card →
            (s.card ≤ 1 ∨ s ∈ B) → Has (∅ ∪ l.toFinset) (mono s) := by
          intro s hne hlt hs
          rcases hs with h1 | hB
          · obtain ⟨x, rfl⟩ := card_eq_one.mp (le_antisymm h1 (card_pos.mpr hne))
            exact .inl (.inr ⟨x, rfl⟩)
          · exact .inr (mem_union_right _ (hmem s (mem_erase.mpr ⟨fun h => by subst h; omega, hB⟩) hne))
        have hstep : Step (∅ ∪ l.toFinset) (mono a) := by
          by_cases hbe : b.Nonempty
          · by_cases hde : d.Nonempty
            · have heq : mono a = both (mono b) (mono d) := by
                funext bg rg; apply propext; simp only [both, mono, ← hbd, union_subset_iff]
              rw [heq]; exact .conj (has_part b hbe hb hbm) (has_part d hde hd hdm)
            · have hd0 : d = ∅ := not_nonempty_iff_eq_empty.mp hde
              subst hd0; rw [union_empty] at hbd; subst hbd; omega
          · have hb0 : b = ∅ := not_nonempty_iff_eq_empty.mp hbe
            subst hb0; rw [empty_union] at hbd; subst hbd; omega
        refine ⟨mono a :: l, .cons hl hstep, ?_, ?_⟩
        · rw [List.length_cons]
          have hcard1 := card_erase_add_one haB
          omega
        · intro x hx hne
          rw [List.toFinset_cons, mem_insert]
          by_cases hxa : x = a
          · exact .inl (hxa ▸ rfl)
          · exact .inr (hmem x (mem_erase.mpr ⟨hxa, hx⟩) hne)
      · exact ⟨[], .nil, by simp, fun _ h => (hBe ⟨_, h⟩).elim⟩
  obtain ⟨l, hl, llen, hmem⟩ := hsched A hA_split
  refine ⟨l.toFinset, ⟨l, hl, llen.trans hA_card, fun g hg => .inr (mem_union_right _ hg)⟩, ?_⟩
  intro c t x
  have hcode_mem : code (4 ^ m) x ∈ dictionary (code (4 ^ m)) 128 := by
    have hge := code_card_ge x
    rcases hD.complete x with h1 | h2
    · omega
    · exact h2
  have hinA : innerLabel m c t x ∈ A :=
    mem_biUnion.mpr ⟨(c, t), mem_univ _, mem_image_of_mem _ hcode_mem⟩
  have hne : (innerLabel m c t x).Nonempty := card_pos.mp (by have := innerLabel_card_ge c t x; omega)
  exact .inr (hmem _ hinA hne)

/-- Indicator table of a single edge `e` under cell assignment `cell`. -/
def edgeInd {r m : ℕ} {η : Bool} (cell : Vertex r η → Grid m) (e : Finset (Vertex r η)) :
    Table (GridBit m) :=
  fun _ rg => e.biUnion (label cell) ⊆ rg

/-- Computing `edgeInd cell e` for a 2-element edge from `U_inner` takes at most `5` AND gates. -/
theorem edgeInd_fits {r m : ℕ} {η : Bool} {U : Finset (Table (GridBit m))}
    (hU : ∀ (c : Fin 4) (t : Fin 3) (x : Fin (4 ^ m)), Has U (mono (innerLabel m c t x)))
    (cell : Vertex r η → Grid m) (e : Finset (Vertex r η)) (he : e.card = 2) :
    FitsExt U {edgeInd cell e} 5 := by
  obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp he
  have hver : ∀ w : Vertex r η, FitsExt U {mono (label cell w)} 2 := by
    intro w
    have h1 : FitsExt U {mono (pqLabel cell w)} 1 := by
      have heq : mono (pqLabel cell w) =
          both (mono (innerLabel m (colour w) 0 (cell w).1))
               (mono (innerLabel m (colour w) 1 (cell w).2)) := by
        funext bg rg; apply propext; simp only [both, mono, pqLabel, union_subset_iff]
      exact FitsExt.step (heq ▸ .conj (hU _ 0 _) (hU _ 1 _))
    have h2 : FitsExt (U ∪ {mono (pqLabel cell w)}) {mono (label cell w)} 1 := by
      have heq : mono (label cell w) =
          both (mono (pqLabel cell w))
               (mono (innerLabel m (colour w) 2 (xorFin (cell w).1 (cell w).2))) := by
        funext bg rg; apply propext; simp only [both, mono, label, pqLabel, union_subset_iff]
      exact FitsExt.step (heq ▸ .conj (.inr (mem_union_right _ (mem_singleton_self _)))
        ((hU _ 2 _).mono subset_union_left))
    exact FitsExt.trans' h1 h2
  have hu := hver u
  have hv := (hver v).mono_base (subset_union_left : U ⊆ U ∪ {mono (label cell u)})
  have huv := FitsExt.trans hu hv
  have hedge : FitsExt (U ∪ ({mono (label cell u)} ∪ {mono (label cell v)})) {edgeInd cell {u, v}} 1 := by
    have heq : edgeInd cell {u, v} = both (mono (label cell u)) (mono (label cell v)) := by
      funext bg rg; apply propext
      simp only [edgeInd, both, mono, biUnion_insert, singleton_biUnion, union_subset_iff]
    exact FitsExt.step (heq ▸ .conj
      (.inr (mem_union_right _ (mem_union_left _ (mem_singleton_self _))))
      (.inr (mem_union_right _ (mem_union_right _ (mem_singleton_self _)))))
  exact (FitsExt.trans' huv hedge).mono_len (by omega)

/-- Adding or subtracting the sum of `edgeInd cell e` over a set `S` of 2-element edges into a
    `k`-bit accumulator costs `S.card * (12 * k + 9)` gates. -/
theorem accumEdgeSet_fits {r m k : ℕ} {η : Bool} (hk : 1 ≤ k) {U : Finset (Table (GridBit m))}
    (hU : ∀ (c : Fin 4) (t : Fin 3) (x : Fin (4 ^ m)), Has U (mono (innerLabel m c t x)))
    (cell : Vertex r η → Grid m) (S : Finset (Finset (Vertex r η)))
    (hS : ∀ e ∈ S, e.card = 2) (isAdd : Bool) (acc : Word (GridBit m) k)
    (hacc : ∀ i, Has U (acc i)) :
    ∃ out : Word (GridBit m) k,
      FitsExt U (wordSet out) (S.card * (12 * k + 9)) ∧
      ∀ bg rg, wordZMod out bg rg = wordZMod acc bg rg +
        (if isAdd then (1 : ZMod (2 ^ k)) else -1) *
          ∑ e ∈ S, if edgeInd cell e bg rg then (1 : ZMod (2 ^ k)) else 0 := by
  induction S using Finset.induction_on generalizing acc U with
  | empty =>
    exact ⟨acc, (FitsExt.refl (fun g hg => by
      rcases mem_image.mp hg with ⟨i, _, rfl⟩; exact hacc i)).mono_len (by simp), fun bg rg => by simp⟩
  | @insert e S heS ih =>
    have he2 : e.card = 2 := hS e (mem_insert_self _ _)
    have hS' : ∀ e' ∈ S, e'.card = 2 := fun e' he' => hS e' (mem_insert_of_mem he')
    obtain ⟨w1, hw1_fit, hw1_val⟩ := ih hU hS' acc hacc
    have hU1 : ∀ c t x, Has (U ∪ wordSet w1) (mono (innerLabel m c t x)) :=
      fun c t x => (hU c t x).mono subset_union_left
    have he_fit := edgeInd_fits hU1 cell e he2
    obtain ⟨bw, hbw_fit, hbw_val⟩ := bitToWord_fits hk
      (U := U ∪ (wordSet w1 ∪ {edgeInd cell e}))
      (edgeInd cell e) (.inr (mem_union_right _ (mem_union_right _ (mem_singleton_self _))))
    have hstep1 := FitsExt.trans hw1_fit he_fit
    have hstep2 := FitsExt.trans hstep1 hbw_fit
    have h_w1 : ∀ i, Has (U ∪ (wordSet w1 ∪ {edgeInd cell e} ∪ wordSet bw)) (w1 i) := fun i =>
      .inr (mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))))
    have h_bw : ∀ i, Has (U ∪ (wordSet w1 ∪ {edgeInd cell e} ∪ wordSet bw)) (bw i) := fun i =>
      .inr (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
    cases isAdd with
    | true =>
      obtain ⟨out, hout_fit, hout_val⟩ := addWord_fits w1 bw h_w1 h_bw
      refine ⟨out, (FitsExt.trans' hstep2 hout_fit).mono_len ?_, fun bg rg => ?_⟩
      · rw [card_insert_of_notMem heS]; ring_nf; omega
      · rw [hout_val, hw1_val]; simp only [wordZMod, hbw_val, sum_insert heS]
        by_cases he' : edgeInd cell e bg rg
        · simp [he']; ring
        · simp [he']
    | false =>
      obtain ⟨out, hout_fit, hout_val⟩ := subWord_fits w1 bw h_w1 h_bw
      refine ⟨out, (FitsExt.trans' hstep2 hout_fit).mono_len ?_, fun bg rg => ?_⟩
      · rw [card_insert_of_notMem heS]; ring_nf; omega
      · rw [hout_val, hw1_val]; simp only [wordZMod, hbw_val, sum_insert heS]
        by_cases he' : edgeInd cell e bg rg
        · simp [he']; ring
        · simp [he']

/-- One bulk description on an aligned square `(j, hx, hy)` (`1 ≤ j ≤ m`) via `tripleXorCount_fits`:
    computes the exact `k`-bit count of active `(a, b) ∈ Fin (4^j) × Fin (4^j)` pairs. -/
theorem bulkDesc_fits {m j k : ℕ} (_hj1 : 1 ≤ j) (hjm : j ≤ m) (hk : 6 * j + 1 ≤ k)
    {U : Finset (Table (GridBit m))}
    (hU : ∀ (c : Fin 4) (t : Fin 3) (x : Fin (4 ^ m)), Has U (mono (innerLabel m c t x)))
    (hx hy : Fin (4 ^ (m - j))) (ff : FFSquare j)
    (c₁ c₂ : Fin 4) (isNext : Bool) (maskA : Fin (4 ^ j) → Bool) :
    ∃ out : Word (GridBit m) k,
      FitsExt U (wordSet out) (4 ^ j * (24 * k ^ 2 + (72 * j + 19) * k + 12 * j + 15) + 10) ∧
      ∀ bg rg, wordNat out bg rg =
        #{ab : Fin (4 ^ j) × Fin (4 ^ j) |
          maskA ab.1 = true ∧
          let x₁ : Fin (4 ^ m) := ⟨hx.val * 4 ^ j + ab.1.val, by
            have h1 : hx.val + 1 ≤ 4 ^ (m - j) := hx.isLt
            have h2 := ab.1.isLt
            have hp : 4 ^ (m - j) * 4 ^ j = 4 ^ m := by rw [← pow_add, Nat.sub_add_cancel hjm]
            nlinarith⟩
          let y₁ : Fin (4 ^ m) := ⟨hy.val * 4 ^ j + ab.2.val, by
            have h1 : hy.val + 1 ≤ 4 ^ (m - j) := hy.isLt
            have h2 := ab.2.isLt
            have hp : 4 ^ (m - j) * 4 ^ j = 4 ^ m := by rw [← pow_add, Nat.sub_add_cancel hjm]
            nlinarith⟩
          let x₂ : Fin (4 ^ m) := if isNext then ⟨hx.val * 4 ^ j + (ff.mulγ ab.1).val, by
            have h1 : hx.val + 1 ≤ 4 ^ (m - j) := hx.isLt
            have h2 := (ff.mulγ ab.1).isLt
            have hp : 4 ^ (m - j) * 4 ^ j = 4 ^ m := by rw [← pow_add, Nat.sub_add_cancel hjm]
            nlinarith⟩ else x₁
          let y₂ : Fin (4 ^ m) := if isNext then ⟨hy.val * 4 ^ j + (ff.mulγ ab.2).val, by
            have h1 : hy.val + 1 ≤ 4 ^ (m - j) := hy.isLt
            have h2 := (ff.mulγ ab.2).isLt
            have hp : 4 ^ (m - j) * 4 ^ j = 4 ^ m := by rw [← pow_add, Nat.sub_add_cancel hjm]
            nlinarith⟩ else y₁
          innerLabel m c₁ 0 x₁ ∪ innerLabel m c₁ 1 y₁ ∪ innerLabel m c₁ 2 (xorFin x₁ y₁) ⊆ rg ∧
          innerLabel m c₂ 0 x₂ ∪ innerLabel m c₂ 1 y₂ ∪ innerLabel m c₂ 2 (xorFin x₂ y₂) ⊆ rg} := by
  have hp : 4 ^ (m - j) * 4 ^ j = 4 ^ m := by rw [← pow_add, Nat.sub_add_cancel hjm]
  let xOf (a : Fin (4 ^ j)) : Fin (4 ^ m) :=
    ⟨hx.val * 4 ^ j + a.val, by have h1 : hx.val + 1 ≤ 4 ^ (m - j) := hx.isLt; have := a.isLt; nlinarith⟩
  let yOf (b : Fin (4 ^ j)) : Fin (4 ^ m) :=
    ⟨hy.val * 4 ^ j + b.val, by have h1 : hy.val + 1 ≤ 4 ^ (m - j) := hy.isLt; have := b.isLt; nlinarith⟩
  let hz : Fin (4 ^ (m - j)) := xorFin hx hy
  let zOf (c : Fin (4 ^ j)) : Fin (4 ^ m) :=
    ⟨hz.val * 4 ^ j + c.val, by have h1 : hz.val + 1 ≤ 4 ^ (m - j) := hz.isLt; have := c.isLt; nlinarith⟩
  have hxor_xy : ∀ a b : Fin (4 ^ j), xorFin (xOf a) (yOf b) = zOf (xorFin a b) := fun a b => by
    apply Fin.ext
    simpa only [xOf, yOf, zOf, hz] using xorFin_aligned m j hjm hx hy a b
  let e24 : Fin (2 ^ (2 * j)) ≃ Fin (4 ^ j) := finCongr (four_pow_eq_two_pow j).symm
  let f (i : Fin (2 ^ (2 * j))) : Table (GridBit m) :=
    let a := e24 i
    if maskA a then
      both (mono (innerLabel m c₁ 0 (xOf a)))
           (mono (innerLabel m c₂ 0 (xOf (if isNext then ff.mulγ a else a))))
    else constFalse (GridBit m)
  let g (i : Fin (2 ^ (2 * j))) : Table (GridBit m) :=
    let b := e24 i
    both (mono (innerLabel m c₁ 1 (yOf b)))
         (mono (innerLabel m c₂ 1 (yOf (if isNext then ff.mulγ b else b))))
  let h (i : Fin (2 ^ (2 * j))) : Table (GridBit m) :=
    let c := e24 i
    both (mono (innerLabel m c₁ 2 (zOf c)))
         (mono (innerLabel m c₂ 2 (zOf (if isNext then ff.mulγ c else c))))
  -- Build `constFalse` and all `f, g, h` tables in `3 * 4^j + 2` gates
  have hcf : FitsExt U {constFalse (GridBit m)} 2 := FitsExt.constFalse U
  let U0 := U ∪ {constFalse (GridBit m)}
  have hU0 : ∀ c t x, Has U0 (mono (innerLabel m c t x)) := fun c t x => (hU c t x).mono subset_union_left
  have hU0_cf : Has U0 (constFalse (GridBit m)) := .inr (mem_union_right _ (mem_singleton_self _))
  have hbi : ∀ (F : Fin (2 ^ (2 * j)) → Table (GridBit m)),
      (univ : Finset (Fin (2 ^ (2 * j)))).biUnion (fun i => {F i}) = univ.image F := fun F => by
    ext x; simp only [mem_biUnion, mem_univ, true_and, mem_singleton, mem_image, eq_comm]
  have hf_fit : FitsExt U0 (univ.image f) (2 ^ (2 * j)) := by
    have hfold := FitsExt.fold_finset (U := U0) (univ : Finset (Fin (2 ^ (2 * j)))) (fun i => {f i}) 1
      (fun i _ U' hsub => by
        by_cases hmA : maskA (e24 i) = true
        · have hfeq : f i = both (mono (innerLabel m c₁ 0 (xOf (e24 i))))
              (mono (innerLabel m c₂ 0 (xOf (if isNext then ff.mulγ (e24 i) else e24 i)))) := by
            dsimp only [f]; rw [ite_eq_left hmA]
          exact FitsExt.step (hfeq ▸ .conj ((hU0 _ 0 _).mono hsub) ((hU0 _ 0 _).mono hsub))
        · have hfeq : f i = constFalse (GridBit m) := by dsimp only [f]; rw [ite_eq_right hmA]
          exact (FitsExt.refl (fun x hx => by
            rw [mem_singleton.mp hx, hfeq]; exact hU0_cf.mono hsub)).mono_len (by omega))
    rw [hbi, card_univ, Fintype.card_fin, mul_one] at hfold; exact hfold
  have hg_fit : FitsExt U0 (univ.image g) (2 ^ (2 * j)) := by
    have hfold := FitsExt.fold_finset (U := U0) (univ : Finset (Fin (2 ^ (2 * j)))) (fun i => {g i}) 1
      (fun i _ U' hsub => FitsExt.step (.conj ((hU0 _ 1 _).mono hsub) ((hU0 _ 1 _).mono hsub)))
    rw [hbi, card_univ, Fintype.card_fin, mul_one] at hfold; exact hfold
  have hh_fit : FitsExt U0 (univ.image h) (2 ^ (2 * j)) := by
    have hfold := FitsExt.fold_finset (U := U0) (univ : Finset (Fin (2 ^ (2 * j)))) (fun i => {h i}) 1
      (fun i _ U' hsub => FitsExt.step (.conj ((hU0 _ 2 _).mono hsub) ((hU0 _ 2 _).mono hsub)))
    rw [hbi, card_univ, Fintype.card_fin, mul_one] at hfold; exact hfold
  have hprep : FitsExt U (univ.image f ∪ univ.image g ∪ univ.image h) (3 * 4 ^ j + 2) := by
    have h1 := FitsExt.trans hcf hf_fit
    have h2 := FitsExt.trans h1 (hg_fit.mono_base (by
      intro x hx; rcases mem_union.mp hx with hxU | hxC
      · exact mem_union_left _ hxU
      · exact mem_union_right _ (mem_union_left _ hxC)))
    have h3 := FitsExt.trans h2 (hh_fit.mono_base (by
      intro x hx; rcases mem_union.mp hx with hxU | hxC
      · exact mem_union_left _ hxU
      · exact mem_union_right _ (mem_union_left _ (mem_union_left _ hxC))))
    refine (h3.mono_target ?_).mono_len ?_
    · intro x hx
      rcases mem_union.mp hx with hfg | hh'
      · rcases mem_union.mp hfg with hf' | hg'
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hf'))
        · exact mem_union_left _ (mem_union_right _ hg')
      · exact mem_union_right _ hh'
    · have h42 : 2 ^ (2 * j) = 4 ^ j := (four_pow_eq_two_pow j).symm
      omega
  let U1 := U ∪ (univ.image f ∪ univ.image g ∪ univ.image h)
  have hf1 : ∀ i, Has U1 (f i) := fun i =>
    .inr (mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))))
  have hg1 : ∀ i, Has U1 (g i) := fun i =>
    .inr (mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))))
  have hh1 : ∀ i, Has U1 (h i) := fun i =>
    .inr (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
  obtain ⟨out, hout_fit, hout_val⟩ := tripleXorCount_fits (b := 2 * j) (k := k) (by omega) f g h hf1 hg1 hh1
  refine ⟨out, (FitsExt.trans' hprep hout_fit).mono_len ?_, fun bg rg => ?_⟩
  · have h42 : 2 ^ (2 * j) = 4 ^ j := (four_pow_eq_two_pow j).symm
    rw [h42]
    have heq : 3 * 4 ^ j + 2 + (4 ^ j * (24 * k ^ 2 + (36 * (2 * j) + 19) * k + 6 * (2 * j) + 12) + 8) =
        4 ^ j * (24 * k ^ 2 + (72 * j + 19) * k + 12 * j + 15) + 10 := by ring
    omega
  · rw [hout_val, ← Fintype.sum_prod_type', ← card_filter]
    have h4j_ne : 0 < 4 ^ j := by positivity
    -- Bijection between `(Fin (2^(2*j)) × Fin (2^(2*j)))` and `(Fin (4^j) × Fin (4^j))` via `e24`
    refine card_bij (fun (p : Fin (2 ^ (2 * j)) × Fin (2 ^ (2 * j))) _ => (e24 p.1, e24 p.2)) ?_ ?_ ?_
    · rintro ⟨i₁, i₂⟩ hp
      obtain ⟨_, hf_t, hg_t, hh_t⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have he_xor : e24 (xor2 i₁ i₂) = xorFin (e24 i₁) (e24 i₂) := by
        apply Fin.ext; simp [e24, xor2_val, xorFin_val]
      have hmask : maskA (e24 i₁) = true := by
        by_contra hfl
        have hfl' : maskA (e24 i₁) = false := Bool.eq_false_iff.mpr hfl
        simp [f, hfl', constFalse] at hf_t
      dsimp only [f] at hf_t; rw [ite_eq_left hmask] at hf_t
      simp only [both, mono] at hf_t
      simp only [g, both, mono] at hg_t
      simp only [h, he_xor, both, mono] at hh_t
      refine ⟨hmask, ?_, ?_⟩
      · rw [union_subset_iff, union_subset_iff, hxor_xy]
        exact ⟨⟨hf_t.1, hg_t.1⟩, hh_t.1⟩
      · cases isNext
        · simp only [Bool.false_eq_true, ↓reduceIte] at hf_t hg_t hh_t ⊢
          rw [union_subset_iff, union_subset_iff, hxor_xy]
          exact ⟨⟨hf_t.2, hg_t.2⟩, hh_t.2⟩
        · simp only [↓reduceIte] at hf_t hg_t hh_t ⊢
          rw [union_subset_iff, union_subset_iff, hxor_xy, ← ff.mulγ_xor]
          exact ⟨⟨hf_t.2, hg_t.2⟩, hh_t.2⟩
    · rintro ⟨i₁, i₂⟩ _ ⟨j₁, j₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (e24.injective heq.1) (e24.injective heq.2)
    · rintro ⟨a, b⟩ hab
      obtain ⟨_, hmask, h1, h2⟩ := mem_filter.mp hab
      refine ⟨(e24.symm a, e24.symm b), mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩,
        Prod.ext (e24.apply_symm_apply a) (e24.apply_symm_apply b)⟩
      · have h1' : innerLabel m c₁ 0 (xOf a) ⊆ rg :=
          (union_subset_iff.mp (union_subset_iff.mp h1).1).1
        have h2' : innerLabel m c₂ 0 (xOf (if isNext then ff.mulγ a else a)) ⊆ rg := by
          cases isNext <;> simpa [xOf] using (union_subset_iff.mp (union_subset_iff.mp h2).1).1
        simpa [f, e24.apply_symm_apply, hmask, both, mono] using ⟨h1', h2'⟩
      · have h1' : innerLabel m c₁ 1 (yOf b) ⊆ rg :=
          (union_subset_iff.mp (union_subset_iff.mp h1).1).2
        have h2' : innerLabel m c₂ 1 (yOf (if isNext then ff.mulγ b else b)) ⊆ rg := by
          cases isNext <;> simpa [yOf] using (union_subset_iff.mp (union_subset_iff.mp h2).1).2
        simpa [g, e24.apply_symm_apply, both, mono] using ⟨h1', h2'⟩
      · have he_xor : e24 (xor2 (e24.symm a) (e24.symm b)) = xorFin a b := by
          apply Fin.ext
          simp [e24, xor2_val, xorFin_val]
        have h1' : innerLabel m c₁ 2 (zOf (xorFin a b)) ⊆ rg := by
          rw [← hxor_xy]; exact (union_subset_iff.mp h1).2
        have h2' : innerLabel m c₂ 2 (zOf (if isNext then ff.mulγ (xorFin a b) else xorFin a b)) ⊆ rg := by
          cases isNext
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [← hxor_xy]; exact (union_subset_iff.mp h2).2
          · simp only [↓reduceIte, ff.mulγ_xor, ← hxor_xy]
            exact (union_subset_iff.mp h2).2
        simpa [h, he_xor, both, mono] using ⟨h1', h2'⟩

/-- Permuting ordinary blocks of `exactGraph` by any `π : Equiv.Perm (Fin r)` preserves
    all structural properties (`Graph`, `Prism.Connected`, `Proper`, 3-regularity, `ExactCover`). -/
theorem exactGraph_perm_props {r : ℕ} {η : Bool} {D : ℕ} (hr : 4 ≤ r)
    (hD : D ≤ (4 * r + if η then 6 else 0) / 6) (π : Equiv.Perm (Fin r)) :
    let pos := (canonPos r η).trans (permVertex (fun _ => π))
    let G := cycleMatchingGraph pos (exactMatching hr hD)
    Graph G ∧ Prism.Connected G ∧ Proper G ∧ (∀ v : Vertex r η, #{e ∈ G | v ∈ e} = 3) ∧
    ExactCover G (2 * r + (if η then 3 else 0) + D) := by
  let φ : Equiv.Perm (Vertex r η) := permVertex (fun _ => π)
  have hcol : ∀ v, colour (φ v) = colour v := fun v => by cases v <;> rfl
  let pos := (canonPos r η).trans φ
  let M := exactMatching hr hD
  have hvm0 := exactMatching_valid hr hD
  have hvm : ValidMatching pos M :=
    { involution := hvm0.involution
      no_fix := hvm0.no_fix
      no_next := hvm0.no_next
      no_prev := hvm0.no_prev
      proper_match := fun i => by simpa [pos, hcol] using hvm0.proper_match i }
  have hcyc : ∀ i : Fin (4 * r + if η then 6 else 0),
      colour (pos i) ≠ colour (pos ⟨(i.val + 1) % (4 * r + if η then 6 else 0),
        Nat.mod_lt _ (by omega)⟩) := fun i => by
    simpa [pos, hcol] using canonPos_cycle_proper (η := η) (by omega : 1 ≤ r) i
  have hprops := cycleMatchingGraph_props (by omega : 3 ≤ 4 * r + if η then 6 else 0) pos M hcyc hvm
  refine ⟨hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2, ?_⟩
  have hcov0 := exactGraph_cover hr hD
  have hG_eq : cycleMatchingGraph pos M = (exactGraph hr hD).image (fun e => e.image φ) := by
    ext ed
    simp only [cycleMatchingGraph, exactGraph, mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨cycleEdge (canonPos r η) i, .inl ⟨i, rfl⟩,
          by ext v; simp [cycleEdge, pos, Equiv.trans_apply]⟩
      · exact ⟨matchEdge (canonPos r η) M i, .inr ⟨i, rfl⟩,
          by ext v; simp [matchEdge, pos, M, Equiv.trans_apply]⟩
    · rintro ⟨e0, ⟨i, rfl⟩ | ⟨i, rfl⟩, rfl⟩
      · exact .inl ⟨i, by ext v; simp [cycleEdge, pos, Equiv.trans_apply]⟩
      · exact .inr ⟨i, by ext v; simp [matchEdge, pos, M, Equiv.trans_apply]⟩
  constructor
  · obtain ⟨C, hC_cov, hC_card⟩ := hcov0.1
    refine ⟨C.image φ, ?_, by rw [card_image_of_injective _ φ.injective, hC_card]⟩
    intro ed hed
    rw [hG_eq] at hed
    rcases mem_image.mp hed with ⟨e0, he0, rfl⟩
    obtain ⟨v, hve, hvC⟩ := hC_cov e0 he0
    exact ⟨φ v, mem_image_of_mem _ hve, mem_image_of_mem _ hvC⟩
  · intro C hC_cov
    have hC0 : Cover (exactGraph hr hD) (C.image φ.symm) := by
      intro e0 he0
      have hed : e0.image φ ∈ cycleMatchingGraph pos M := hG_eq ▸ mem_image_of_mem _ he0
      obtain ⟨w, hw_ed, hwC⟩ := hC_cov _ hed
      rcases mem_image.mp hw_ed with ⟨v, hve, rfl⟩
      exact ⟨v, hve, by simpa using mem_image_of_mem φ.symm hwC⟩
    have hle := hcov0.2 (C.image φ.symm) hC0
    rwa [card_image_of_injective _ φ.symm.injective] at hle

/-- Bulk edge descriptions for a scale-`j ≥ 1` aligned square `(reg, j, q)`:
    each entry `(c₁, c₂, isNext, maskA)` specifies edges `{(p, c₁), (p', c₂)}` with
    `p' = p + 1` if `isNext` else `p`, active on `a = (ff.order loc).1` with `maskA a = true`. -/
private def bulkDescs (reg : Fin 3) (j q : ℕ)
    (f3 : Fin (4 ^ j) → Fin 3) (isEnd : Fin (4 ^ j) → Bool) :
    List (Fin 4 × Fin 4 × Bool × (Fin (4 ^ j) → Bool)) :=
  let nz (a : Fin (4 ^ j)) : Bool := decide (a.val ≠ 0)
  let nzN (a : Fin (4 ^ j)) : Bool := decide (a.val ≠ 0) && !isEnd a
  let m0 (a : Fin (4 ^ j)) : Bool := nz a && decide ((q + (f3 a).val) % 3 = 0)
  let m2 (a : Fin (4 ^ j)) : Bool := nz a && decide ((q + (f3 a).val) % 3 = 2)
  let m0N (a : Fin (4 ^ j)) : Bool := nzN a && decide ((q + (f3 a).val) % 3 = 0)
  let m1N (a : Fin (4 ^ j)) : Bool := nzN a && decide ((q + (f3 a).val) % 3 = 1)
  let cyc := [(0, 1, false, nz), (1, 2, false, nz), (2, 3, false, nz), (3, 0, true, nzN)]
  match reg.val with
  | 0 => cyc ++ [(0, 2, false, m0), (1, 3, false, m2),
                 (1, 0, true, m0N), (3, 1, true, m0N),
                 (2, 0, true, m1N), (3, 2, true, m1N)]
  | 1 => cyc ++ [(0, 2, false, nz), (1, 3, false, nz)]
  | _ => cyc ++ [(0, 1, true, nzN), (2, 3, true, nzN)]

private theorem bulkDescs_length_le (reg : Fin 3) (j q : ℕ)
    (f3 : Fin (4 ^ j) → Fin 3) (isEnd : Fin (4 ^ j) → Bool) :
    (bulkDescs reg j q f3 isEnd).length ≤ 10 := by
  fin_cases reg <;> simp [bulkDescs]

private theorem bulkDescs_mask_props (reg : Fin 3) (j q : ℕ)
    (f3 : Fin (4 ^ j) → Fin 3) (isEnd : Fin (4 ^ j) → Bool)
    (desc : Fin 4 × Fin 4 × Bool × (Fin (4 ^ j) → Bool))
    (hdesc : desc ∈ bulkDescs reg j q f3 isEnd) (a : Fin (4 ^ j))
    (hact : desc.2.2.2 a = true) :
    a.val ≠ 0 ∧ (desc.2.2.1 = true → isEnd a = false) := by
  fin_cases reg <;>
    simp only [bulkDescs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hdesc
  · rcases hdesc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all
  · rcases hdesc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all
  · rcases hdesc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all

private theorem sum_four_pow_le (m : ℕ) :
    ∑ j ∈ Icc 1 m, 4 ^ j ≤ 2 * 4 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [h1, sum_insert (by simp)]
    have hpow : 4 ^ (m + 1) = 4 * 4 ^ m := by rw [pow_succ']
    omega

set_option maxHeartbeats 40000000 in
/-- Main cheap-circuit upper bound for Theorem 11: given the fixed cell assignment `cell` from
    `exists_cheapCells` (independent of `d`), for every `0 ≤ d < n / 6` there exists a connected
    simple cubic properly-4-coloured graph `G_hi` of exact cover size `k + 1` (with `D = d + 1`)
    whose `edgeOr` has circuit size at most `3500000 * 4^m * (m + 1)^2` and whose `maskedEdgeOr`
    has circuit size at most `3500000 * 4^m * (m + 1)^2 + Fintype.card (GridBit m)`. -/
theorem cheap_edgeOr_fits {r m d : ℕ} {η : Bool}
    (hm : 2 ≤ m) (hr_lo : 4 * 4 ^ m ≤ r) (hr_hi : r + 6 ≤ 4 ^ m * 4 ^ m)
    (hd : d < (4 * r + if η then 6 else 0) / 6)
    (cell : Vertex r η → Grid m)
    (hcell_blk : ∀ (p : Fin r) (c : Fin 4), cell (.inl (p, c)) = cell (.inl (p, 0)))
    (hcell_disp : #{p : Fin r | cell (.inl (p, 0)) ≠ quadOrder m ⟨p.val, by omega⟩} ≤ 4 * 4 ^ m) :
    ∃ G_hi : Finset (Finset (Vertex r η)),
      Graph G_hi ∧ Prism.Connected G_hi ∧ Proper G_hi ∧
      (∀ v : Vertex r η, #{e ∈ G_hi | v ∈ e} = 3) ∧
      ExactCover G_hi (2 * r + (if η then 3 else 0) + (d + 1)) ∧
      Fits {edgeOr (label cell) G_hi} (3500000 * 4 ^ m * (m + 1) ^ 2) ∧
      Fits {maskedEdgeOr (label cell) G_hi}
        (3500000 * 4 ^ m * (m + 1) ^ 2 + Fintype.card (GridBit m)) := by
  have hr4 : 4 ≤ r := by
    have : 4 ≤ 4 ^ m := by
      calc 4 ≤ 4 ^ 2 := by norm_num
        _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  set b := if η then 6 else 0
  set n := 4 * r + b
  have hD1 : d + 1 ≤ n / 6 := by omega
  have hspec := exactParams_spec hr4 hD1
  rcases hpar : exactParams r η (d + 1) with ⟨e, t, h, s⟩
  rw [hpar] at hspec
  obtain ⟨_, _, hsum, _, hs⟩ := hspec
  -- Decompose `[0, 3*t)`, `[3*t, 3*t + 2*h)`, `[3*t + 2*h, r)` into aligned squares
  obtain ⟨sqs0, hdisj0, hunion0, hcnt0⟩ := interval_quad_decomp m 0 (3 * t) (by omega) (by omega)
  obtain ⟨sqs1, hdisj1, hunion1, hcnt1⟩ := interval_quad_decomp m (3 * t) (3 * t + 2 * h) (by omega) (by omega)
  obtain ⟨sqs2, hdisj2, hunion2, hcnt2⟩ := interval_quad_decomp m (3 * t + 2 * h) r (by omega) (by omega)
  let SqTy := Σ j : Fin (m + 1), Fin (4 ^ (m - j.val) * 4 ^ (m - j.val))
  let sqIco (sq : SqTy) : Finset ℕ :=
    Ico (sq.2.val * (4 ^ sq.1.val * 4 ^ sq.1.val))
        ((sq.2.val + 1) * (4 ^ sq.1.val * 4 ^ sq.1.val))
  have hmem_sqIco : ∀ (sq : SqTy) (x : ℕ),
      x ∈ sqIco sq ↔ sq.2.val * (4 ^ sq.1.val * 4 ^ sq.1.val) ≤ x ∧
        x < sq.2.val * (4 ^ sq.1.val * 4 ^ sq.1.val) + 4 ^ sq.1.val * 4 ^ sq.1.val := fun sq x => by
    dsimp only [sqIco]; rw [mem_Ico, Nat.succ_mul]
  let allSqs : Finset (Fin 3 × SqTy) :=
    (sqs0.image (fun sq => ((0 : Fin 3), sq))) ∪
    (sqs1.image (fun sq => ((1 : Fin 3), sq))) ∪
    (sqs2.image (fun sq => ((2 : Fin 3), sq)))
  have hall_range : ∀ rs ∈ allSqs,
      sqIco rs.2 ⊆ match rs.1.val with
        | 0 => Ico 0 (3 * t)
        | 1 => Ico (3 * t) (3 * t + 2 * h)
        | _ => Ico (3 * t + 2 * h) r := by
    intro ⟨reg, sq⟩ hrs
    simp only [allSqs, mem_union, mem_image] at hrs
    rcases hrs with (⟨sq', hsq', heq⟩ | ⟨sq', hsq', heq⟩) | ⟨sq', hsq', heq⟩
    · injection heq with h1 h2; subst h1; subst h2
      intro x hx; rw [← hunion0]; exact mem_biUnion.mpr ⟨sq', hsq', hx⟩
    · injection heq with h1 h2; subst h1; subst h2
      intro x hx; rw [← hunion1]; exact mem_biUnion.mpr ⟨sq', hsq', hx⟩
    · injection heq with h1 h2; subst h1; subst h2
      intro x hx; rw [← hunion2]; exact mem_biUnion.mpr ⟨sq', hsq', hx⟩
  have hall_disj : ∀ rs₁ ∈ allSqs, ∀ rs₂ ∈ allSqs, rs₁ ≠ rs₂ → Disjoint (sqIco rs₁.2) (sqIco rs₂.2) := by
    intro rs₁ h₁ rs₂ h₂ hne
    by_cases hreg : rs₁.1 = rs₂.1
    · have hsq_ne : rs₁.2 ≠ rs₂.2 := fun h => hne (Prod.ext hreg h)
      rcases rs₁ with ⟨r₁, s₁⟩; rcases rs₂ with ⟨r₂, s₂⟩; dsimp only at hreg hsq_ne; subst hreg
      fin_cases r₁
      · have hs1 : s₁ ∈ sqs0 := by simp [allSqs] at h₁; exact h₁
        have hs2 : s₂ ∈ sqs0 := by simp [allSqs] at h₂; exact h₂
        exact hdisj0 s₁ hs1 s₂ hs2 hsq_ne
      · have hs1 : s₁ ∈ sqs1 := by simp [allSqs] at h₁; exact h₁
        have hs2 : s₂ ∈ sqs1 := by simp [allSqs] at h₂; exact h₂
        exact hdisj1 s₁ hs1 s₂ hs2 hsq_ne
      · have hs1 : s₁ ∈ sqs2 := by simp [allSqs] at h₁; exact h₁
        have hs2 : s₂ ∈ sqs2 := by simp [allSqs] at h₂; exact h₂
        exact hdisj2 s₁ hs1 s₂ hs2 hsq_ne
    · refine disjoint_left.mpr fun x hx1 hx2 => ?_
      have hr1 := hall_range rs₁ h₁ hx1
      have hr2 := hall_range rs₂ h₂ hx2
      rcases rs₁ with ⟨r₁, _⟩; rcases rs₂ with ⟨r₂, _⟩
      fin_cases r₁ <;> fin_cases r₂ <;> simp_all [mem_Ico] <;> omega
  have hall_cover : ∀ p : Fin r, ∃! rs ∈ allSqs, p.val ∈ sqIco rs.2 := by
    intro p
    have hex : ∃ rs ∈ allSqs, p.val ∈ sqIco rs.2 := by
      by_cases h1 : p.val < 3 * t
      · have hp : p.val ∈ Ico 0 (3 * t) := mem_Ico.mpr ⟨Nat.zero_le _, h1⟩
        rw [← hunion0] at hp
        rcases mem_biUnion.mp hp with ⟨sq, hsq, hpx⟩
        exact ⟨(0, sq), mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hsq)), hpx⟩
      · by_cases h2 : p.val < 3 * t + 2 * h
        · have hp : p.val ∈ Ico (3 * t) (3 * t + 2 * h) := mem_Ico.mpr ⟨by omega, h2⟩
          rw [← hunion1] at hp
          rcases mem_biUnion.mp hp with ⟨sq, hsq, hpx⟩
          exact ⟨(1, sq), mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hsq)), hpx⟩
        · have hp : p.val ∈ Ico (3 * t + 2 * h) r := mem_Ico.mpr ⟨by omega, p.isLt⟩
          rw [← hunion2] at hp
          rcases mem_biUnion.mp hp with ⟨sq, hsq, hpx⟩
          exact ⟨(2, sq), mem_union_right _ (mem_image_of_mem _ hsq), hpx⟩
    obtain ⟨rs, hrs, hpx⟩ := hex
    refine ⟨rs, ⟨hrs, hpx⟩, fun rs' ⟨hrs', hpx'⟩ => ?_⟩
    by_contra hne
    exact disjoint_left.mp (hall_disj rs' hrs' rs hrs hne) hpx' hpx
  have hall_cnt : ∀ j : Fin (m + 1), #{rs ∈ allSqs | rs.2.1 = j} ≤ 90 := by
    intro j
    have hsub : {rs ∈ allSqs | rs.2.1 = j} ⊆
        ({sq ∈ sqs0 | sq.1 = j}.image (fun sq => ((0 : Fin 3), sq))) ∪
        ({sq ∈ sqs1 | sq.1 = j}.image (fun sq => ((1 : Fin 3), sq))) ∪
        ({sq ∈ sqs2 | sq.1 = j}.image (fun sq => ((2 : Fin 3), sq))) := by
      intro ⟨reg, sq⟩ hrs
      obtain ⟨hmem, hj⟩ := mem_filter.mp hrs
      simp only [allSqs, mem_union, mem_image] at hmem
      rcases hmem with (⟨sq', hsq', heq⟩ | ⟨sq', hsq', heq⟩) | ⟨sq', hsq', heq⟩
      · injection heq with h1 h2; subst h1; subst h2
        exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hsq', hj⟩)))
      · injection heq with h1 h2; subst h1; subst h2
        exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hsq', hj⟩)))
      · injection heq with h1 h2; subst h1; subst h2
        exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hsq', hj⟩))
    have hc0 := hcnt0 j; have hc1 := hcnt1 j; have hc2 := hcnt2 j
    calc #{rs ∈ allSqs | rs.2.1 = j}
        ≤ _ := card_le_card hsub
      _ ≤ ({sq ∈ sqs0 | sq.1 = j}.image (fun sq => ((0 : Fin 3), sq))).card +
          ({sq ∈ sqs1 | sq.1 = j}.image (fun sq => ((1 : Fin 3), sq))).card +
          ({sq ∈ sqs2 | sq.1 = j}.image (fun sq => ((2 : Fin 3), sq))).card :=
            (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      _ ≤ #{sq ∈ sqs0 | sq.1 = j} + #{sq ∈ sqs1 | sq.1 = j} + #{sq ∈ sqs2 | sq.1 = j} :=
            Nat.add_le_add (Nat.add_le_add card_image_le card_image_le) card_image_le
      _ ≤ 90 := by omega
  -- Choose `FFSquare j` for every `j ≥ 1`
  let ffOf (j : ℕ) (hj : 1 ≤ j) : FFSquare j := Classical.choice (exists_ffSquare hj)
  -- Local permutation on each big square (`j ≥ 1`)
  let sqPerm (j : ℕ) (hj : 1 ≤ j) : Equiv.Perm (Fin (4 ^ j * 4 ^ j)) :=
    (ffOf j hj).order.trans (quadOrder j).symm
  -- Global block permutation `π : Equiv.Perm (Fin r)`
  let sqOf (p : Fin r) : Fin 3 × SqTy := Classical.choose (hall_cover p)
  have hsqOf_spec (p : Fin r) : sqOf p ∈ allSqs ∧ p.val ∈ sqIco (sqOf p).2 :=
    (Classical.choose_spec (hall_cover p)).1
  have hsqOf_uniq (p : Fin r) (rs : Fin 3 × SqTy) (hrs : rs ∈ allSqs) (hp : p.val ∈ sqIco rs.2) :
      sqOf p = rs := ((Classical.choose_spec (hall_cover p)).2 rs ⟨hrs, hp⟩).symm
  have hsq_lt_r : ∀ rs ∈ allSqs, ∀ x ∈ sqIco rs.2, x < r := by
    intro rs hrs x hx
    have hsub := hall_range rs hrs hx
    rcases rs with ⟨reg, sq⟩
    fin_cases reg <;> (simp only [mem_Ico] at hsub; omega)
  let πFun (p : Fin r) : Fin r :=
    let rs := sqOf p
    if hj : 1 ≤ rs.2.1.val then
      let S := 4 ^ rs.2.1.val * 4 ^ rs.2.1.val
      let base := rs.2.2.val * S
      let loc : Fin S := ⟨p.val - base, by
        have hmem := (hmem_sqIco rs.2 p.val).mp (hsqOf_spec p).2
        dsimp only [S, base] at hmem ⊢; omega⟩
      ⟨base + (sqPerm rs.2.1.val hj loc).val, by
        exact hsq_lt_r rs (hsqOf_spec p).1 _
          ((hmem_sqIco rs.2 _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (sqPerm rs.2.1.val hj loc).isLt _⟩)⟩
    else p
  let πInv (p : Fin r) : Fin r :=
    let rs := sqOf p
    if hj : 1 ≤ rs.2.1.val then
      let S := 4 ^ rs.2.1.val * 4 ^ rs.2.1.val
      let base := rs.2.2.val * S
      let loc : Fin S := ⟨p.val - base, by
        have hmem := (hmem_sqIco rs.2 p.val).mp (hsqOf_spec p).2
        dsimp only [S, base] at hmem ⊢; omega⟩
      ⟨base + ((sqPerm rs.2.1.val hj).symm loc).val, by
        exact hsq_lt_r rs (hsqOf_spec p).1 _
          ((hmem_sqIco rs.2 _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ((sqPerm rs.2.1.val hj).symm loc).isLt _⟩)⟩
    else p
  have hπ_same_sq : ∀ p : Fin r, sqOf (πFun p) = sqOf p := by
    intro p
    dsimp only [πFun]
    split_ifs with hj
    · refine hsqOf_uniq _ (sqOf p) (hsqOf_spec p).1 ((hmem_sqIco (sqOf p).2 _).mpr ?_)
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (sqPerm (sqOf p).2.1.val hj _).isLt _⟩
    · rfl
  have hπ_inv_same_sq : ∀ p : Fin r, sqOf (πInv p) = sqOf p := by
    intro p
    dsimp only [πInv]
    split_ifs with hj
    · refine hsqOf_uniq _ (sqOf p) (hsqOf_spec p).1 ((hmem_sqIco (sqOf p).2 _).mpr ?_)
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ((sqPerm (sqOf p).2.1.val hj).symm _).isLt _⟩
    · rfl
  have hπFun_val : ∀ (p : Fin r) (rs : Fin 3 × SqTy) (hrs : sqOf p = rs) (hj : 1 ≤ rs.2.1.val),
      let S := 4 ^ rs.2.1.val * 4 ^ rs.2.1.val
      let base := rs.2.2.val * S
      (πFun p).val = base + (sqPerm rs.2.1.val hj ⟨p.val - base, by
        have hmem := (hmem_sqIco rs.2 p.val).mp (hrs ▸ (hsqOf_spec p).2)
        dsimp only [S, base] at hmem ⊢; omega⟩).val := by
    intro p rs hrs hj
    subst hrs
    dsimp only [πFun]
    rw [dite_eq_left hj]
  have hπInv_val : ∀ (p : Fin r) (rs : Fin 3 × SqTy) (hrs : sqOf p = rs) (hj : 1 ≤ rs.2.1.val),
      let S := 4 ^ rs.2.1.val * 4 ^ rs.2.1.val
      let base := rs.2.2.val * S
      (πInv p).val = base + ((sqPerm rs.2.1.val hj).symm ⟨p.val - base, by
        have hmem := (hmem_sqIco rs.2 p.val).mp (hrs ▸ (hsqOf_spec p).2)
        dsimp only [S, base] at hmem ⊢; omega⟩).val := by
    intro p rs hrs hj
    subst hrs
    dsimp only [πInv]
    rw [dite_eq_left hj]
  let π : Equiv.Perm (Fin r) :=
    { toFun := πFun
      invFun := πInv
      left_inv := fun p => by
        apply Fin.ext
        by_cases hj : 1 ≤ (sqOf p).2.1.val
        · have h1 := hπInv_val (πFun p) (sqOf p) (hπ_same_sq p) hj
          have h2 := hπFun_val p (sqOf p) rfl hj
          dsimp only at h1 h2
          rw [h1]
          have hlt1 : (πFun p).val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val) <
              4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val := by
            have := (hmem_sqIco (sqOf p).2 (πFun p).val).mp (by rw [← hπ_same_sq p]; exact (hsqOf_spec (πFun p)).2)
            omega
          have hlt2 : p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val) <
              4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val := by
            have := (hmem_sqIco (sqOf p).2 p.val).mp (hsqOf_spec p).2
            omega
          have hfin : (⟨(πFun p).val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val), hlt1⟩ :
              Fin (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val)) =
              sqPerm (sqOf p).2.1.val hj ⟨p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val), hlt2⟩ := by
            apply Fin.ext; dsimp only; rw [h2]; exact Nat.add_sub_cancel_left _ _
          rw [hfin, Equiv.symm_apply_apply]
          have hlo := ((hmem_sqIco (sqOf p).2 p.val).mp (hsqOf_spec p).2).1
          dsimp only; omega
        · have hf : πFun p = p := by dsimp only [πFun]; rw [dite_eq_right hj]
          rw [hf]; dsimp only [πInv]; rw [dite_eq_right hj]
      right_inv := fun p => by
        apply Fin.ext
        by_cases hj : 1 ≤ (sqOf p).2.1.val
        · have h1 := hπFun_val (πInv p) (sqOf p) (hπ_inv_same_sq p) hj
          have h2 := hπInv_val p (sqOf p) rfl hj
          dsimp only at h1 h2
          rw [h1]
          have hlt1 : (πInv p).val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val) <
              4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val := by
            have := (hmem_sqIco (sqOf p).2 (πInv p).val).mp (by rw [← hπ_inv_same_sq p]; exact (hsqOf_spec (πInv p)).2)
            omega
          have hlt2 : p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val) <
              4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val := by
            have := (hmem_sqIco (sqOf p).2 p.val).mp (hsqOf_spec p).2
            omega
          have hfin : (⟨(πInv p).val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val), hlt1⟩ :
              Fin (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val)) =
              (sqPerm (sqOf p).2.1.val hj).symm ⟨p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val), hlt2⟩ := by
            apply Fin.ext; dsimp only; rw [h2]; exact Nat.add_sub_cancel_left _ _
          rw [hfin, Equiv.apply_symm_apply]
          have hlo := ((hmem_sqIco (sqOf p).2 p.val).mp (hsqOf_spec p).2).1
          dsimp only; omega
        · have hf : πInv p = p := by dsimp only [πInv]; rw [dite_eq_right hj]
          rw [hf]; dsimp only [πFun]; rw [dite_eq_right hj] }
  -- Define `G_hi` and get all structural properties immediately!
  let pos := (canonPos r η).trans (permVertex (fun _ => π))
  let M := exactMatching hr4 hD1
  let G_hi := cycleMatchingGraph pos M
  have hprops := exactGraph_perm_props hr4 hD1 π
  have hfits : Fits {edgeOr (label cell) G_hi} (3500000 * 4 ^ m * (m + 1) ^ 2) := by
    -- Un-displaced cell assignment `qCell`
    let qCell : Vertex r η → Grid m
      | .inl (p, _) => quadOrder m ⟨p.val, by omega⟩
      | .inr k => cell (.inr k)
    -- Big squares `S_big = {rs ∈ allSqs | 1 ≤ rs.2.1.val}`
    let S_big : Finset (Fin 3 × SqTy) := allSqs.filter fun rs => 1 ≤ rs.2.1.val
    -- Key formula for `qCell (.inl (π p, c))` on a big square `rs ∈ S_big`
    have hqCell_sq : ∀ (rs : Fin 3 × SqTy) (hrs : rs ∈ S_big)
        (loc : Fin (4 ^ rs.2.1.val * 4 ^ rs.2.1.val)) (c : Fin 4),
        let hj : 1 ≤ rs.2.1.val := (mem_filter.mp hrs).2
        let p_val := rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val) + loc.val
        have hp_lt : p_val < r := hsq_lt_r rs (mem_filter.mp hrs).1 p_val
          ((hmem_sqIco rs.2 p_val).mpr ⟨by omega, by have := loc.isLt; dsimp only [p_val]; omega⟩)
        let hx := (quadOrder (m - rs.2.1.val) rs.2.2).1
        let hy := (quadOrder (m - rs.2.1.val) rs.2.2).2
        let ab := (ffOf rs.2.1.val hj).order loc
        (qCell (.inl (π ⟨p_val, hp_lt⟩, c))).1.val = hx.val * 4 ^ rs.2.1.val + ab.1.val ∧
        (qCell (.inl (π ⟨p_val, hp_lt⟩, c))).2.val = hy.val * 4 ^ rs.2.1.val + ab.2.val := by
      intro rs hrs loc c
      have hj : 1 ≤ rs.2.1.val := (mem_filter.mp hrs).2
      have hrs_all : rs ∈ allSqs := (mem_filter.mp hrs).1
      set p_val := rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val) + loc.val
      have hp_lt : p_val < r := hsq_lt_r rs hrs_all p_val
        ((hmem_sqIco rs.2 p_val).mpr ⟨by omega, by have := loc.isLt; omega⟩)
      have hsq_eq : sqOf ⟨p_val, hp_lt⟩ = rs :=
        hsqOf_uniq ⟨p_val, hp_lt⟩ rs hrs_all ((hmem_sqIco rs.2 p_val).mpr ⟨by omega, by have := loc.isLt; omega⟩)
      have hπ_val : (π ⟨p_val, hp_lt⟩).val =
          rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val) + (sqPerm rs.2.1.val hj loc).val := by
        have hv := hπFun_val ⟨p_val, hp_lt⟩ rs hsq_eq hj
        dsimp only at hv
        change (πFun ⟨p_val, hp_lt⟩).val = _
        rw [hv]
        congr 1; congr 1; congr 1
        exact Fin.ext (Nat.add_sub_cancel_left _ _)
      have haligned := quadOrder_aligned m rs.2.1.val (by omega) rs.2.2 (sqPerm rs.2.1.val hj loc)
      dsimp only at haligned
      have hfin : (⟨(π ⟨p_val, hp_lt⟩).val, by omega⟩ : Fin (4 ^ m * 4 ^ m)) =
          ⟨rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val) + (sqPerm rs.2.1.val hj loc).val, by
            have := hπ_val; omega⟩ := Fin.ext hπ_val
      have hord : quadOrder rs.2.1.val (sqPerm rs.2.1.val hj loc) = (ffOf rs.2.1.val hj).order loc := by
        simp [sqPerm]
      change (quadOrder m ⟨(π ⟨p_val, hp_lt⟩).val, by omega⟩).1.val = _ ∧
             (quadOrder m ⟨(π ⟨p_val, hp_lt⟩).val, by omega⟩).2.val = _
      rw [hfin, haligned.1, haligned.2, hord]
      exact ⟨rfl, rfl⟩
    -- For each `rs ∈ S_big`, construct its bulk edge set `bulkSq rs` and show `bulkSq rs ⊆ G_hi`
    -- and that `bulkSq rs` is computed by the sum of `bulkDescs` on `rs`!
    let f3Of (j : ℕ) (hj : 1 ≤ j) : Fin (4 ^ j) → Fin 3 := Classical.choose (ffOf j hj).mod3_of_fst
    have hf3_spec (j : ℕ) (hj : 1 ≤ j) := Classical.choose_spec (ffOf j hj).mod3_of_fst
    let isEndOf (j : ℕ) (hj : 1 ≤ j) : Fin (4 ^ j) → Bool := Classical.choose (ffOf j hj).run_end_of_fst
    have hisEnd_spec (j : ℕ) (hj : 1 ≤ j) := Classical.choose_spec (ffOf j hj).run_end_of_fst
    -- Build the edge produced by `(rs, desc, loc)` when active
    let mkBulkEdge (rs : Fin 3 × SqTy) (hrs : rs ∈ S_big)
        (desc : Fin 4 × Fin 4 × Bool × (Fin (4 ^ rs.2.1.val) → Bool))
        (loc : Fin (4 ^ rs.2.1.val * 4 ^ rs.2.1.val)) : Finset (Vertex r η) :=
      let S := 4 ^ rs.2.1.val * 4 ^ rs.2.1.val
      let base := rs.2.2.val * S
      let p1 : Fin r := ⟨base + loc.val, hsq_lt_r rs (mem_filter.mp hrs).1 _
        ((hmem_sqIco rs.2 _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left loc.isLt _⟩)⟩
      let p2 : Fin r :=
        if h : desc.2.2.1 ∧ loc.val + 1 < S then
          ⟨base + (loc.val + 1), hsq_lt_r rs (mem_filter.mp hrs).1 _
            ((hmem_sqIco rs.2 _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left h.2 _⟩)⟩
        else p1
      {.inl (π p1, desc.1), .inl (π p2, desc.2.1)}
    -- Helper: `4^j * 4^j % 3 = 1`
    have h16_mod3 : ∀ j : ℕ, (4 ^ j * 4 ^ j) % 3 = 1 := by
      intro j
      have h4 : ∀ k : ℕ, 4 ^ k % 3 = 1 := fun k => by
        induction k with | zero => simp | succ k ih => rw [pow_succ]; omega
      have h := h4 j
      rw [Nat.mul_mod, h]
    -- Helper: `pos i = .inl (π p', c)` whenever `i.val = b + 4 * p'.val + c.val`
    have hpos_ord : ∀ (i : Fin n) (p' : Fin r) (c : Fin 4),
        i.val = b + 4 * p'.val + c.val → pos i = .inl (π p', c) := by
      intro i p' c hi
      have hnb : ¬ i.val < (if η then 6 else 0) := by dsimp only [b] at hi; omega
      dsimp only [pos, Equiv.trans_apply, canonPos, Equiv.coe_fn_mk]
      rw [dite_eq_right hnb]
      dsimp only [permVertex]; rw [Equiv.sumCongr_apply]; dsimp only [Sum.map_inl, Equiv.coe_fn_mk]
      exact congrArg Sum.inl (Prod.ext (congrArg π (Fin.ext (by dsimp only [b] at hi ⊢; omega)))
        (Fin.ext (by dsimp only [b] at hi ⊢; omega)))
    -- Show every active `(rs, loc, desc)` gives an edge in `G_hi`
    have hbulk_mem_G : ∀ (rs : Fin 3 × SqTy) (hrs : rs ∈ S_big)
        (loc : Fin (4 ^ rs.2.1.val * 4 ^ rs.2.1.val))
        (desc : Fin 4 × Fin 4 × Bool × (Fin (4 ^ rs.2.1.val) → Bool)),
        desc ∈ bulkDescs rs.1 rs.2.1.val rs.2.2.val
          (f3Of rs.2.1.val (mem_filter.mp hrs).2) (isEndOf rs.2.1.val (mem_filter.mp hrs).2) →
        desc.2.2.2 ((ffOf rs.2.1.val (mem_filter.mp hrs).2).order loc).1 = true →
        mkBulkEdge rs hrs desc loc ∈ G_hi := by
      intro ⟨reg, sq⟩ hrs loc desc hdesc hmask
      have hj : 1 ≤ sq.1.val := (mem_filter.mp hrs).2
      have hrs_all : (reg, sq) ∈ allSqs := (mem_filter.mp hrs).1
      let j := sq.1.val
      let q := sq.2.val
      let S := 4 ^ j * 4 ^ j
      let base := q * S
      let p := base + loc.val
      have hp_lt : p < r := hsq_lt_r (reg, sq) hrs_all p
        ((hmem_sqIco sq p).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left loc.isLt _⟩)
      have hreg3 : reg = 0 ∨ reg = 1 ∨ reg = 2 := by fin_cases reg <;> simp
      have hloc_nz : loc.val < 4 ^ j * (4 ^ j - 1) := by
        by_contra hge
        have ha0 : ((ffOf j hj).order loc).1.val = 0 := ((ffOf j hj).zero_row_iff loc).mpr (Nat.le_of_not_lt hge)
        exact (bulkDescs_mask_props reg j q _ _ desc hdesc _ hmask).1 ha0
      have hcyc_edge : ∀ (p' : Fin r) (c1 c2 : Fin 4), c2.val = c1.val + 1 →
          ({.inl (π p', c1), .inl (π p', c2)} : Finset (Vertex r η)) ∈ G_hi := by
        intro p' c1 c2 hc
        refine mem_union_left _ (mem_image.mpr ⟨⟨b + 4 * p'.val + c1.val, by omega⟩, mem_univ _, ?_⟩)
        dsimp only [cycleEdge]
        rw [hpos_ord _ p' c1 rfl]
        have hlt : b + 4 * p'.val + c1.val + 1 < n := by omega
        rw [hpos_ord _ p' c2 (by dsimp only; rw [Nat.mod_eq_of_lt hlt]; omega)]
      have hcyc_next : ∀ (loc' : Fin S) (hnext : loc'.val + 1 < S),
          let p1 : Fin r := ⟨base + loc'.val, hsq_lt_r (reg, sq) hrs_all _
            ((hmem_sqIco sq _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left loc'.isLt _⟩)⟩
          let p2 : Fin r := ⟨base + (loc'.val + 1), hsq_lt_r (reg, sq) hrs_all _
            ((hmem_sqIco sq _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hnext _⟩)⟩
          ({.inl (π p1, 3), .inl (π p2, 0)} : Finset (Vertex r η)) ∈ G_hi := by
        intro loc' hnext p1 p2
        have hp12 : p1.val + 1 = p2.val := by dsimp only [p1, p2]; omega
        have hp2_lt : p2.val < r := p2.isLt
        refine mem_union_left _ (mem_image.mpr ⟨⟨b + 4 * p1.val + 3, by omega⟩, mem_univ _, ?_⟩)
        dsimp only [cycleEdge]
        rw [hpos_ord _ p1 3 rfl]
        have hlt : b + 4 * p1.val + 3 + 1 < n := by omega
        rw [hpos_ord _ p2 0 (by dsimp only; rw [Nat.mod_eq_of_lt hlt]; omega)]
      have hmat_edge : ∀ (p1 p2 : Fin r) (c1 c2 : Fin 4),
          exactMatchFun r η (d + 1) (b + 4 * p1.val + c1.val) = b + 4 * p2.val + c2.val →
          ({.inl (π p1, c1), .inl (π p2, c2)} : Finset (Vertex r η)) ∈ G_hi := by
        intro p1 p2 c1 c2 hmeq
        refine mem_union_right _ (mem_image.mpr ⟨⟨b + 4 * p1.val + c1.val, by omega⟩, mem_univ _, ?_⟩)
        dsimp only [matchEdge]
        rw [hpos_ord _ p1 c1 rfl, hpos_ord _ p2 c2 hmeq]
      have hloc_next_of_nend : isEndOf j hj ((ffOf j hj).order loc).1 = false → loc.val + 1 < S := by
        intro _
        have h4ge2 : 2 ≤ 4 ^ j := by
          calc 2 ≤ 4 ^ 1 := by norm_num
            _ ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hj
        have hmul : 4 ^ j * (4 ^ j - 1) + 4 ^ j = S := by
          dsimp only [S]; rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
        calc loc.val + 1 ≤ 4 ^ j * (4 ^ j - 1) := hloc_nz
          _ < 4 ^ j * (4 ^ j - 1) + 4 ^ j := by omega
          _ = S := hmul
      have hreg_range := hall_range (reg, sq) hrs_all
        ((hmem_sqIco sq p).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left loc.isLt _⟩)
      have hf3_eq : (f3Of j hj ((ffOf j hj).order loc).1).val = loc.val % 3 := hf3_spec j hj loc hloc_nz
      have hp_mod3 : p % 3 = (q + (f3Of j hj ((ffOf j hj).order loc).1).val) % 3 := by
        have h16 : S % 3 = 1 := h16_mod3 j
        dsimp only [p, base]
        rw [Nat.add_mod, Nat.mul_mod, h16, mul_one, Nat.mod_mod, ← hf3_eq, Nat.mod_add_mod]
      have hdesc' : desc ∈ bulkDescs reg j q (f3Of j hj) (isEndOf j hj) := hdesc
      rcases hreg3 with hreg0 | hreg1 | hreg2
      · -- Region 0: `[0, 3*t)` (triangle groups)
        rw [hreg0] at hdesc' hreg_range
        have hp_tri : p < 3 * t := (mem_Ico.mp hreg_range).2
        simp only [bulkDescs, Fin.val_zero, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hdesc'
        rcases hdesc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]; exact hcyc_edge ⟨p, hp_lt⟩ 0 1 rfl
        · dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]; exact hcyc_edge ⟨p, hp_lt⟩ 1 2 rfl
        · dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]; exact hcyc_edge ⟨p, hp_lt⟩ 2 3 rfl
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmask
          have hnx := hloc_next_of_nend hmask.2
          dsimp only [mkBulkEdge]; rw [dite_eq_left ⟨rfl, hnx⟩]; exact hcyc_next loc hnx
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hmask
          have hm3 : p % 3 = 0 := hp_mod3.trans hmask.2
          dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]
          refine hmat_edge ⟨p, hp_lt⟩ ⟨p, hp_lt⟩ 0 2 ?_
          dsimp only [exactMatchFun]; rw [hpar]
          have hb_eq : (if η then 6 else 0) = b := rfl
          simp only [hb_eq, Fin.val_zero, Fin.val_two]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          have hm12 : (b + 4 * p + 0 - b) % 12 = 0 := by omega
          have hd12 : (b + 4 * p + 0 - b) / 12 = p / 3 := by omega
          rw [hm12, hd12]; change b + 12 * (p / 3) + 2 = _; omega
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hmask
          have hm3 : p % 3 = 2 := hp_mod3.trans hmask.2
          dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]
          refine hmat_edge ⟨p, hp_lt⟩ ⟨p, hp_lt⟩ 1 3 ?_
          dsimp only [exactMatchFun]; rw [hpar]
          have hb_eq : (if η then 6 else 0) = b := rfl
          simp only [hb_eq, Fin.val_one, show (3 : Fin 4).val = 3 from rfl]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          have hm12 : (b + 4 * p + 1 - b) % 12 = 9 := by omega
          have hd12 : (b + 4 * p + 1 - b) / 12 = p / 3 := by omega
          rw [hm12, hd12]; change b + 12 * (p / 3) + 11 = _; omega
        · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmask
          have hnx := hloc_next_of_nend hmask.1.2
          have hm3 : p % 3 = 0 := hp_mod3.trans hmask.2
          dsimp only [mkBulkEdge]; rw [dite_eq_left ⟨rfl, hnx⟩]
          refine hmat_edge ⟨p, hp_lt⟩ ⟨base + (loc.val + 1),
            hsq_lt_r (reg, sq) hrs_all _ ((hmem_sqIco sq _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hnx _⟩)⟩ 1 0 ?_
          dsimp only [exactMatchFun]; rw [hpar]
          have hb_eq : (if η then 6 else 0) = b := rfl
          simp only [hb_eq, Fin.val_zero, Fin.val_one]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          have hm12 : (b + 4 * p + 1 - b) % 12 = 1 := by omega
          have hd12 : (b + 4 * p + 1 - b) / 12 = p / 3 := by omega
          rw [hm12, hd12]; change b + 12 * (p / 3) + 4 = _; dsimp only [p]; omega
        · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmask
          have hnx := hloc_next_of_nend hmask.1.2
          have hm3 : p % 3 = 0 := hp_mod3.trans hmask.2
          dsimp only [mkBulkEdge]; rw [dite_eq_left ⟨rfl, hnx⟩]
          refine hmat_edge ⟨p, hp_lt⟩ ⟨base + (loc.val + 1),
            hsq_lt_r (reg, sq) hrs_all _ ((hmem_sqIco sq _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hnx _⟩)⟩ 3 1 ?_
          dsimp only [exactMatchFun]; rw [hpar]
          have hb_eq : (if η then 6 else 0) = b := rfl
          simp only [hb_eq, Fin.val_one, show (3 : Fin 4).val = 3 from rfl]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          have hm12 : (b + 4 * p + 3 - b) % 12 = 3 := by omega
          have hd12 : (b + 4 * p + 3 - b) / 12 = p / 3 := by omega
          rw [hm12, hd12]; change b + 12 * (p / 3) + 5 = _; dsimp only [p]; omega
        · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmask
          have hnx := hloc_next_of_nend hmask.1.2
          have hm3 : p % 3 = 1 := hp_mod3.trans hmask.2
          dsimp only [mkBulkEdge]; rw [dite_eq_left ⟨rfl, hnx⟩]
          refine hmat_edge ⟨p, hp_lt⟩ ⟨base + (loc.val + 1),
            hsq_lt_r (reg, sq) hrs_all _ ((hmem_sqIco sq _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hnx _⟩)⟩ 2 0 ?_
          dsimp only [exactMatchFun]; rw [hpar]
          have hb_eq : (if η then 6 else 0) = b := rfl
          simp only [hb_eq, Fin.val_zero, Fin.val_two]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          have hm12 : (b + 4 * p + 2 - b) % 12 = 6 := by omega
          have hd12 : (b + 4 * p + 2 - b) / 12 = p / 3 := by omega
          rw [hm12, hd12]; change b + 12 * (p / 3) + 8 = _; dsimp only [p]; omega
        · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmask
          have hnx := hloc_next_of_nend hmask.1.2
          have hm3 : p % 3 = 1 := hp_mod3.trans hmask.2
          dsimp only [mkBulkEdge]; rw [dite_eq_left ⟨rfl, hnx⟩]
          refine hmat_edge ⟨p, hp_lt⟩ ⟨base + (loc.val + 1),
            hsq_lt_r (reg, sq) hrs_all _ ((hmem_sqIco sq _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hnx _⟩)⟩ 3 2 ?_
          dsimp only [exactMatchFun]; rw [hpar]
          have hb_eq : (if η then 6 else 0) = b := rfl
          simp only [hb_eq, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          have hm12 : (b + 4 * p + 3 - b) % 12 = 7 := by omega
          have hd12 : (b + 4 * p + 3 - b) / 12 = p / 3 := by omega
          rw [hm12, hd12]; change b + 12 * (p / 3) + 10 = _; dsimp only [p]; omega
      · -- Region 1: `[3*t, 3*t + 2*h)` (diamond pairs)
        rw [hreg1] at hdesc' hreg_range
        have hp_dia := mem_Ico.mp hreg_range
        simp only [bulkDescs, Fin.val_one, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hdesc'
        rcases hdesc' with rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]; exact hcyc_edge ⟨p, hp_lt⟩ 0 1 rfl
        · dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]; exact hcyc_edge ⟨p, hp_lt⟩ 1 2 rfl
        · dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]; exact hcyc_edge ⟨p, hp_lt⟩ 2 3 rfl
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmask
          have hnx := hloc_next_of_nend hmask.2
          dsimp only [mkBulkEdge]; rw [dite_eq_left ⟨rfl, hnx⟩]; exact hcyc_next loc hnx
        · dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]
          refine hmat_edge ⟨p, hp_lt⟩ ⟨p, hp_lt⟩ 0 2 ?_
          dsimp only [exactMatchFun]; rw [hpar]
          have hb_eq : (if η then 6 else 0) = b := rfl
          simp only [hb_eq, Fin.val_zero, Fin.val_two]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          have hm4 : (b + 4 * p + 0 - b - 12 * t) % 4 = 0 := by omega
          have hd4 : (b + 4 * p + 0 - b - 12 * t) / 4 = p - 3 * t := by omega
          rw [hm4, hd4]; norm_num; omega
        · dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]
          refine hmat_edge ⟨p, hp_lt⟩ ⟨p, hp_lt⟩ 1 3 ?_
          dsimp only [exactMatchFun]; rw [hpar]
          have hb_eq : (if η then 6 else 0) = b := rfl
          simp only [hb_eq, Fin.val_one, show (3 : Fin 4).val = 3 from rfl]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          have hm4 : (b + 4 * p + 1 - b - 12 * t) % 4 = 1 := by omega
          have hd4 : (b + 4 * p + 1 - b - 12 * t) / 4 = p - 3 * t := by omega
          rw [hm4, hd4]; norm_num; omega
      · -- Region 2: `[3*t + 2*h, r)` (suffix)
        rw [hreg2] at hdesc' hreg_range
        have hp_suf := mem_Ico.mp hreg_range
        simp only [bulkDescs, Fin.val_two, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hdesc'
        rcases hdesc' with rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]; exact hcyc_edge ⟨p, hp_lt⟩ 0 1 rfl
        · dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]; exact hcyc_edge ⟨p, hp_lt⟩ 1 2 rfl
        · dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]; exact hcyc_edge ⟨p, hp_lt⟩ 2 3 rfl
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmask
          have hnx := hloc_next_of_nend hmask.2
          dsimp only [mkBulkEdge]; rw [dite_eq_left ⟨rfl, hnx⟩]; exact hcyc_next loc hnx
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmask
          have hnx := hloc_next_of_nend hmask.2
          have hp1_lt : base + (loc.val + 1) < r :=
            hsq_lt_r (reg, sq) hrs_all _ ((hmem_sqIco sq _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hnx _⟩)
          dsimp only [mkBulkEdge]; rw [dite_eq_left ⟨rfl, hnx⟩]
          refine hmat_edge ⟨p, hp_lt⟩ ⟨base + (loc.val + 1), hp1_lt⟩ 0 1 ?_
          dsimp only [exactMatchFun]; rw [hpar]
          have hb_eq : (if η then 6 else 0) = b := rfl
          simp only [hb_eq, Fin.val_zero, Fin.val_one]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          have hm4 : (b + 4 * p + 0 - b - 12 * t - 8 * h) % 4 = 0 := by omega
          have hd4 : (b + 4 * p + 0 - b - 12 * t - 8 * h) / 4 = p - 3 * t - 2 * h := by omega
          have hlt_s : p - 3 * t - 2 * h + 1 < s := by dsimp only [p]; omega
          rw [hm4, hd4, ite_eq_left rfl, Nat.mod_eq_of_lt hlt_s]; dsimp only [p]; omega
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmask
          have hnx := hloc_next_of_nend hmask.2
          have hp1_lt : base + (loc.val + 1) < r :=
            hsq_lt_r (reg, sq) hrs_all _ ((hmem_sqIco sq _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hnx _⟩)
          dsimp only [mkBulkEdge]; rw [dite_eq_left ⟨rfl, hnx⟩]
          refine hmat_edge ⟨p, hp_lt⟩ ⟨base + (loc.val + 1), hp1_lt⟩ 2 3 ?_
          dsimp only [exactMatchFun]; rw [hpar]
          have hb_eq : (if η then 6 else 0) = b := rfl
          simp only [hb_eq, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          have hm4 : (b + 4 * p + 2 - b - 12 * t - 8 * h) % 4 = 2 := by omega
          have hd4 : (b + 4 * p + 2 - b - 12 * t - 8 * h) / 4 = p - 3 * t - 2 * h := by omega
          have hlt_s : p - 3 * t - 2 * h + 1 < s := by dsimp only [p]; omega
          rw [hm4, hd4, ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_left rfl, Nat.mod_eq_of_lt hlt_s]; dsimp only [p]; omega
    -- Now collect the bulk edge multiset/finset: every active `(rs, idx, loc)` maps injectively to `G_hi`!
    let BulkIdx := Σ (rs : {x // x ∈ S_big}),
      Fin (bulkDescs rs.val.1 rs.val.2.1.val rs.val.2.2.val
        (f3Of rs.val.2.1.val (mem_filter.mp rs.property).2)
        (isEndOf rs.val.2.1.val (mem_filter.mp rs.property).2)).length ×
      Fin (4 ^ rs.val.2.1.val * 4 ^ rs.val.2.1.val)
    let isAct (x : BulkIdx) : Bool :=
      let rs := x.1.val
      let hj := (mem_filter.mp x.1.property).2
      let desc := (bulkDescs rs.1 rs.2.1.val rs.2.2.val (f3Of rs.2.1.val hj) (isEndOf rs.2.1.val hj)).get x.2.1
      desc.2.2.2 ((ffOf rs.2.1.val hj).order x.2.2).1
    let toEdge (x : BulkIdx) : Finset (Vertex r η) :=
      let rs := x.1.val
      let hj := (mem_filter.mp x.1.property).2
      let desc := (bulkDescs rs.1 rs.2.1.val rs.2.2.val (f3Of rs.2.1.val hj) (isEndOf rs.2.1.val hj)).get x.2.1
      mkBulkEdge rs x.1.property desc x.2.2
    have htoEdge_inj : ∀ x₁ x₂ : BulkIdx, isAct x₁ = true → isAct x₂ = true →
        toEdge x₁ = toEdge x₂ → x₁ = x₂ := by
      intro ⟨⟨rs₁, hrs₁⟩, ⟨i₁, loc₁⟩⟩ ⟨⟨rs₂, hrs₂⟩, ⟨i₂, loc₂⟩⟩ ha₁ ha₂ heq
      have hj₁ := (mem_filter.mp hrs₁).2
      have hj₂ := (mem_filter.mp hrs₂).2
      set d₁ := (bulkDescs rs₁.1 rs₁.2.1.val rs₁.2.2.val (f3Of _ hj₁) (isEndOf _ hj₁)).get i₁
      set d₂ := (bulkDescs rs₂.1 rs₂.2.1.val rs₂.2.2.val (f3Of _ hj₂) (isEndOf _ hj₂)).get i₂
      -- Extract the two endpoints `(p₁, c₁), (p₁', c₁')` and `(p₂, c₂), (p₂', c₂')`
      -- Every `desc` in `bulkDescs` has either `isNext = false ∧ c₁ < c₂` or `isNext = true` (so `p₁ < p₁'`)!
      have hdesc_ord : ∀ (reg : Fin 3) (j q : ℕ) f3 ie (i : Fin (bulkDescs reg j q f3 ie).length),
          let d := (bulkDescs reg j q f3 ie).get i
          (d.2.2.1 = false → d.1.val < d.2.1.val) := by
        intro reg j q f3 ie i
        fin_cases reg <;> (fin_cases i <;> simp [bulkDescs])
      have hdesc_inj : ∀ (reg : Fin 3) (j q : ℕ) f3 ie (i a : Fin (bulkDescs reg j q f3 ie).length),
          let di := (bulkDescs reg j q f3 ie).get i
          let da := (bulkDescs reg j q f3 ie).get a
          di.1 = da.1 → di.2.1 = da.2.1 → di.2.2.1 = da.2.2.1 → i = a := by
        intro reg j q f3 ie i a
        fin_cases reg <;> (fin_cases i <;> fin_cases a <;> simp [bulkDescs])
      have hnx_of_act : ∀ (rs : Fin 3 × SqTy) (hrs : rs ∈ S_big)
          (i : Fin (bulkDescs rs.1 rs.2.1.val rs.2.2.val (f3Of _ (mem_filter.mp hrs).2) (isEndOf _ (mem_filter.mp hrs).2)).length)
          (loc : Fin (4 ^ rs.2.1.val * 4 ^ rs.2.1.val)),
          ((bulkDescs rs.1 rs.2.1.val rs.2.2.val (f3Of _ (mem_filter.mp hrs).2) (isEndOf _ (mem_filter.mp hrs).2)).get i).2.2.2
            ((ffOf _ (mem_filter.mp hrs).2).order loc).1 = true →
          ((bulkDescs rs.1 rs.2.1.val rs.2.2.val (f3Of _ (mem_filter.mp hrs).2) (isEndOf _ (mem_filter.mp hrs).2)).get i).2.2.1 = true →
          loc.val + 1 < 4 ^ rs.2.1.val * 4 ^ rs.2.1.val := by
        intro ⟨reg, sq⟩ hrs i loc hact _
        have hj := (mem_filter.mp hrs).2
        have hloc_nz : loc.val < 4 ^ sq.1.val * (4 ^ sq.1.val - 1) := by
          by_contra hge
          have ha0 : ((ffOf _ hj).order loc).1.val = 0 := ((ffOf _ hj).zero_row_iff loc).mpr (Nat.le_of_not_lt hge)
          exact (bulkDescs_mask_props reg sq.1.val sq.2.val _ _ _ (List.get_mem _ i) _ hact).1 ha0
        have h4ge2 : 2 ≤ 4 ^ sq.1.val := by
          calc 2 ≤ 4 ^ 1 := by norm_num
            _ ≤ 4 ^ sq.1.val := Nat.pow_le_pow_right (by norm_num) hj
        have hmul : 4 ^ sq.1.val * (4 ^ sq.1.val - 1) + 4 ^ sq.1.val = 4 ^ sq.1.val * 4 ^ sq.1.val := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
        calc loc.val + 1 ≤ 4 ^ sq.1.val * (4 ^ sq.1.val - 1) := hloc_nz
          _ < 4 ^ sq.1.val * (4 ^ sq.1.val - 1) + 4 ^ sq.1.val := by omega
          _ = 4 ^ sq.1.val * 4 ^ sq.1.val := hmul
      let S₁ := 4 ^ rs₁.2.1.val * 4 ^ rs₁.2.1.val
      let S₂ := 4 ^ rs₂.2.1.val * 4 ^ rs₂.2.1.val
      let p₁ : Fin r := ⟨rs₁.2.2.val * S₁ + loc₁.val, hsq_lt_r rs₁ (mem_filter.mp hrs₁).1 _
        ((hmem_sqIco rs₁.2 _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left loc₁.isLt _⟩)⟩
      let p₂ : Fin r := ⟨rs₂.2.2.val * S₂ + loc₂.val, hsq_lt_r rs₂ (mem_filter.mp hrs₂).1 _
        ((hmem_sqIco rs₂.2 _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left loc₂.isLt _⟩)⟩
      let p₁' : Fin r := if h : d₁.2.2.1 ∧ loc₁.val + 1 < S₁ then
          ⟨rs₁.2.2.val * S₁ + (loc₁.val + 1), hsq_lt_r rs₁ (mem_filter.mp hrs₁).1 _
            ((hmem_sqIco rs₁.2 _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left h.2 _⟩)⟩ else p₁
      let p₂' : Fin r := if h : d₂.2.2.1 ∧ loc₂.val + 1 < S₂ then
          ⟨rs₂.2.2.val * S₂ + (loc₂.val + 1), hsq_lt_r rs₂ (mem_filter.mp hrs₂).1 _
            ((hmem_sqIco rs₂.2 _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left h.2 _⟩)⟩ else p₂
      have hp1_le : p₁.val ≤ p₁'.val := by dsimp only [p₁', p₁]; split_ifs <;> dsimp only <;> omega
      have hp2_le : p₂.val ≤ p₂'.val := by dsimp only [p₂', p₂]; split_ifs <;> dsimp only <;> omega
      have hp1_eq_iff : p₁'.val = p₁.val + (if d₁.2.2.1 then 1 else 0) := by
        cases hd1 : d₁.2.2.1
        · simp [p₁', hd1]
        · have hnx := hnx_of_act rs₁ hrs₁ i₁ loc₁ ha₁ hd1
          dsimp only [p₁', p₁]; rw [dite_eq_left ⟨hd1, hnx⟩]; simp only [ite_true]; omega
      have hp2_eq_iff : p₂'.val = p₂.val + (if d₂.2.2.1 then 1 else 0) := by
        cases hd2 : d₂.2.2.1
        · simp [p₂', hd2]
        · have hnx := hnx_of_act rs₂ hrs₂ i₂ loc₂ ha₂ hd2
          dsimp only [p₂', p₂]; rw [dite_eq_left ⟨hd2, hnx⟩]; simp only [ite_true]; omega
      have heq_set : ({.inl (π p₁, d₁.1), .inl (π p₁', d₁.2.1)} : Finset (Vertex r η)) =
          {.inl (π p₂, d₂.1), .inl (π p₂', d₂.2.1)} := heq
      have hmem1 : (Sum.inl (π p₁, d₁.1) : Vertex r η) ∈ ({.inl (π p₂, d₂.1), .inl (π p₂', d₂.2.1)} : Finset (Vertex r η)) := by
        rw [← heq_set]; exact mem_insert_self _ _
      have hmem2 : (Sum.inl (π p₁', d₁.2.1) : Vertex r η) ∈ ({.inl (π p₂, d₂.1), .inl (π p₂', d₂.2.1)} : Finset (Vertex r η)) := by
        rw [← heq_set]; exact mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at hmem1 hmem2
      have hpair_eq : p₁ = p₂ ∧ p₁' = p₂' ∧ d₁.1 = d₂.1 ∧ d₁.2.1 = d₂.2.1 := by
        rcases hmem1 with ⟨h11, hc11⟩ | ⟨h12, hc12⟩
        · have hp12 : p₁ = p₂ := π.injective h11
          rcases hmem2 with ⟨h21, hc21⟩ | ⟨h22, hc22⟩
          · have hp1'2 : p₁' = p₂ := π.injective h21
            exfalso
            have hp_eq : p₁'.val = p₁.val := by rw [hp1'2, hp12]
            have hf1 : d₁.2.2.1 = false := by
              cases h : d₁.2.2.1
              · rfl
              · rw [h] at hp1_eq_iff; simp only [ite_true] at hp1_eq_iff; omega
            have hlt : d₁.1.val < d₁.2.1.val := hdesc_ord rs₁.1 _ _ _ _ i₁ hf1
            have hc := congrArg Fin.val (hc11.trans hc21.symm)
            omega
          · exact ⟨hp12, π.injective h22, hc11, hc22⟩
        · have hp12' : p₁ = p₂' := π.injective h12
          rcases hmem2 with ⟨h21, hc21⟩ | ⟨h22, hc22⟩
          · have hp1'2 : p₁' = p₂ := π.injective h21
            exfalso
            have h1 := congrArg Fin.val hp12'
            have h2 := congrArg Fin.val hp1'2
            have hp_eq : p₁'.val = p₁.val := by omega
            have hp2_eq : p₂'.val = p₂.val := by omega
            have hf1 : d₁.2.2.1 = false := by
              cases h : d₁.2.2.1
              · rfl
              · rw [h] at hp1_eq_iff; simp only [ite_true] at hp1_eq_iff; omega
            have hf2 : d₂.2.2.1 = false := by
              cases h : d₂.2.2.1
              · rfl
              · rw [h] at hp2_eq_iff; simp only [ite_true] at hp2_eq_iff; omega
            have hlt1 : d₁.1.val < d₁.2.1.val := hdesc_ord rs₁.1 _ _ _ _ i₁ hf1
            have hlt2 : d₂.1.val < d₂.2.1.val := hdesc_ord rs₂.1 _ _ _ _ i₂ hf2
            have h1c := congrArg Fin.val hc12
            have h2c := congrArg Fin.val hc21
            omega
          · have hp1'2' : p₁' = p₂' := π.injective h22
            exfalso
            have hp_eq : p₁'.val = p₁.val := by rw [hp1'2', hp12']
            have hf1 : d₁.2.2.1 = false := by
              cases h : d₁.2.2.1
              · rfl
              · rw [h] at hp1_eq_iff; simp only [ite_true] at hp1_eq_iff; omega
            have hlt : d₁.1.val < d₁.2.1.val := hdesc_ord rs₁.1 _ _ _ _ i₁ hf1
            have hc := congrArg Fin.val (hc12.trans hc22.symm)
            omega
      obtain ⟨hp12, hp12', hc1, hc2⟩ := hpair_eq
      have hrs_eq : rs₁ = rs₂ := by
        have h1 := hsqOf_uniq p₁ rs₁ (mem_filter.mp hrs₁).1
          ((hmem_sqIco rs₁.2 _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left loc₁.isLt _⟩)
        have h2 := hsqOf_uniq p₂ rs₂ (mem_filter.mp hrs₂).1
          ((hmem_sqIco rs₂.2 _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left loc₂.isLt _⟩)
        rw [hp12] at h1; exact h1.symm.trans h2
      subst hrs_eq
      have hloc_eq : loc₁ = loc₂ := Fin.ext (by
        have hv := congrArg Fin.val hp12; dsimp only [p₁, p₂, S₁, S₂] at hv; exact Nat.add_left_cancel hv)
      have hnx_eq : d₁.2.2.1 = d₂.2.2.1 := by
        have hv1 := congrArg Fin.val hp12
        have hv2 := congrArg Fin.val hp12'
        cases h1 : d₁.2.2.1 <;> cases h2 : d₂.2.2.1
        · rfl
        · rw [h1] at hp1_eq_iff; rw [h2] at hp2_eq_iff; simp only [Bool.false_eq_true, ite_false, ite_true] at hp1_eq_iff hp2_eq_iff; omega
        · rw [h1] at hp1_eq_iff; rw [h2] at hp2_eq_iff; simp only [Bool.false_eq_true, ite_false, ite_true] at hp1_eq_iff hp2_eq_iff; omega
        · rfl
      have hi_eq : i₁ = i₂ := hdesc_inj rs₁.1 _ _ _ _ i₁ i₂ hc1 hc2 hnx_eq
      subst hloc_eq; subst hi_eq; rfl
    let actIdx : Finset BulkIdx := univ.filter fun x => isAct x = true
    let E_bulk : Finset (Finset (Vertex r η)) := actIdx.image toEdge
    have hE_bulk_sub : E_bulk ⊆ G_hi := by
      intro ed hed
      rcases mem_image.mp hed with ⟨x, hx, rfl⟩
      exact hbulk_mem_G x.1.val x.1.property x.2.2 _ (List.get_mem _ _) (mem_filter.mp hx).2
    let E_disp : Finset (Finset (Vertex r η)) := E_bulk.filter fun ed => ∃ v ∈ ed, cell v ≠ qCell v
    let E_rem : Finset (Finset (Vertex r η)) := G_hi \ E_bulk
    -- Bound `E_disp.card ≤ 48 * 4^m`
    have hE_disp_card : E_disp.card ≤ 48 * 4 ^ m := by
      let dispBlk : Finset (Fin r) := univ.filter fun p : Fin r => cell (.inl (p, 0)) ≠ quadOrder m ⟨p.val, by omega⟩
      let dispV : Finset (Vertex r η) := (dispBlk ×ˢ (univ : Finset (Fin 4))).image Sum.inl
      have hdispV_card : dispV.card ≤ 16 * 4 ^ m := by
        calc dispV.card ≤ (dispBlk ×ˢ (univ : Finset (Fin 4))).card := card_image_le
          _ = dispBlk.card * 4 := by rw [card_product, card_univ, Fintype.card_fin]
          _ ≤ 4 * 4 ^ m * 4 := Nat.mul_le_mul_right 4 hcell_disp
          _ = 16 * 4 ^ m := by ring
      have hsub : E_disp ⊆ dispV.biUnion fun v => G_hi.filter fun ed => v ∈ ed := by
        intro ed hed
        obtain ⟨hbul, v, hve, hne⟩ := mem_filter.mp hed
        have hv_disp : v ∈ dispV := by
          cases v with
          | inl pc =>
            refine mem_image.mpr ⟨pc, mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩, rfl⟩
            simpa only [hcell_blk pc.1 pc.2, qCell] using hne
          | inr k => exact (hne rfl).elim
        exact mem_biUnion.mpr ⟨v, hv_disp, mem_filter.mpr ⟨hE_bulk_sub hbul, hve⟩⟩
      calc E_disp.card
          ≤ (dispV.biUnion fun v => G_hi.filter fun ed => v ∈ ed).card := card_le_card hsub
        _ ≤ ∑ v ∈ dispV, #{ed ∈ G_hi | v ∈ ed} := card_biUnion_le
        _ = ∑ _v ∈ dispV, 3 := Finset.sum_congr rfl fun v _ => hprops.2.2.2.1 v
        _ = dispV.card * 3 := by simp
        _ ≤ 16 * 4 ^ m * 3 := Nat.mul_le_mul_right 3 hdispV_card
        _ = 48 * 4 ^ m := by ring
    -- Bound `E_rem.card ≤ 4500 * 4^m`
    have hE_rem_card : E_rem.card ≤ 4500 * 4 ^ m := by
      -- Boundary blocks: unit squares (`j = 0`), plus zero-row and run-end blocks in `S_big`
      let unitBlk : Finset (Fin r) := univ.filter fun p : Fin r => (sqOf p).2.1.val = 0
      let sqBdryBlk : Finset (Fin r) := univ.filter fun p : Fin r =>
        let rs := sqOf p
        1 ≤ rs.2.1.val ∧
        let loc := p.val - rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val)
        let Mj := 4 ^ rs.2.1.val - 1
        4 ^ rs.2.1.val * Mj ≤ loc ∨ loc % Mj + 1 = Mj
      let bdryBlk : Finset (Fin r) := unitBlk ∪ sqBdryBlk
      let bdryV : Finset (Vertex r η) :=
        ((bdryBlk ×ˢ (univ : Finset (Fin 4))).image (fun pc => Sum.inl (π pc.1, pc.2))) ∪
        (univ.image Sum.inr)
      have hunit_card : unitBlk.card ≤ 90 := by
        have hinj : Set.InjOn (fun p : Fin r => sqOf p) (unitBlk : Set (Fin r)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          dsimp only at heq
          have hj1 : (sqOf p₁).2.1.val = 0 := (mem_filter.mp hp₁).2
          have hm1 := (hmem_sqIco (sqOf p₁).2 p₁.val).mp (hsqOf_spec p₁).2
          have hm2 := (hmem_sqIco (sqOf p₂).2 p₂.val).mp (hsqOf_spec p₂).2
          rw [← heq] at hm2
          simp only [hj1, pow_zero, mul_one] at hm1 hm2
          exact Fin.ext (by omega)
        have hsub : unitBlk.image sqOf ⊆ {rs ∈ allSqs | rs.2.1 = ⟨0, by omega⟩} := by
          intro rs hrs
          rcases mem_image.mp hrs with ⟨p, hp, rfl⟩
          exact mem_filter.mpr ⟨(hsqOf_spec p).1, Fin.ext (mem_filter.mp hp).2⟩
        calc unitBlk.card = (unitBlk.image sqOf).card := (card_image_of_injOn hinj).symm
          _ ≤ #{rs ∈ allSqs | rs.2.1 = ⟨0, by omega⟩} := card_le_card hsub
          _ ≤ 90 := hall_cnt ⟨0, by omega⟩
      have hsqBdry_card : sqBdryBlk.card ≤ 360 * 4 ^ m := by
        have hsub : sqBdryBlk ⊆ S_big.biUnion fun rs =>
            univ.filter fun p : Fin r =>
              sqOf p = rs ∧
              let loc := p.val - rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val)
              let Mj := 4 ^ rs.2.1.val - 1
              4 ^ rs.2.1.val * Mj ≤ loc ∨ loc % Mj + 1 = Mj := by
          intro p hp
          obtain ⟨_, hj, hcond⟩ := mem_filter.mp hp
          exact mem_biUnion.mpr ⟨sqOf p, mem_filter.mpr ⟨(hsqOf_spec p).1, hj⟩,
            mem_filter.mpr ⟨mem_univ _, rfl, hcond⟩⟩
        have hper_sq : ∀ rs ∈ S_big,
            #{p : Fin r | sqOf p = rs ∧
              let loc := p.val - rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val)
              let Mj := 4 ^ rs.2.1.val - 1
              4 ^ rs.2.1.val * Mj ≤ loc ∨ loc % Mj + 1 = Mj} ≤ 2 * 4 ^ rs.2.1.val := by
          intro rs hrs
          set j := rs.2.1.val
          have hj1 : 1 ≤ j := (mem_filter.mp hrs).2
          set L := 4 ^ j
          set Mj := L - 1
          have hL4 : 4 ≤ L := by
            calc 4 = 4 ^ 1 := by norm_num
              _ ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
          have hMj_pos : 0 < Mj := by omega
          have hLM : L * Mj + L = L * L := by
            calc L * Mj + L = L * (Mj + 1) := by ring
              _ = L * L := by rw [show Mj + 1 = L by omega]
          let S_z := univ.filter fun p : Fin r => sqOf p = rs ∧ L * Mj ≤ p.val - rs.2.2.val * (L * L)
          let S_e := univ.filter fun p : Fin r => sqOf p = rs ∧
            p.val - rs.2.2.val * (L * L) < L * Mj ∧ (p.val - rs.2.2.val * (L * L)) % Mj + 1 = Mj
          have hsub' : (univ.filter fun p : Fin r => sqOf p = rs ∧
              (L * Mj ≤ p.val - rs.2.2.val * (L * L) ∨ (p.val - rs.2.2.val * (L * L)) % Mj + 1 = Mj)) ⊆
              S_z ∪ S_e := by
            intro p hp
            obtain ⟨_, hsq, h1 | h2⟩ := mem_filter.mp hp
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hsq, h1⟩)
            · by_cases hlt : p.val - rs.2.2.val * (L * L) < L * Mj
              · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hsq, hlt, h2⟩)
              · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hsq, by omega⟩)
          have hL_eq : 4 ^ rs.2.1.val = L := rfl
          have hSz_le : S_z.card ≤ L := by
            let f (p : Fin r) : ℕ := p.val - rs.2.2.val * (L * L) - L * Mj
            have hinj : Set.InjOn f (S_z : Set (Fin r)) := by
              intro p₁ hp₁ p₂ hp₂ heq
              have h1 := (mem_filter.mp hp₁).2; have h2 := (mem_filter.mp hp₂).2
              have h1s := (hsqOf_spec p₁).2; rw [h1.1] at h1s
              have h2s := (hsqOf_spec p₂).2; rw [h2.1] at h2s
              have hm1 := (hmem_sqIco rs.2 p₁.val).mp h1s; rw [hL_eq] at hm1
              have hm2 := (hmem_sqIco rs.2 p₂.val).mp h2s; rw [hL_eq] at hm2
              dsimp only [f] at heq; exact Fin.ext (by omega)
            have himg : S_z.image f ⊆ range L := by
              intro x hx
              rcases mem_image.mp hx with ⟨p, hp, rfl⟩
              have h1 := (mem_filter.mp hp).2
              have h1s := (hsqOf_spec p).2; rw [h1.1] at h1s
              have hm1 := (hmem_sqIco rs.2 p.val).mp h1s; rw [hL_eq] at hm1
              exact mem_range.mpr (by dsimp only [f]; omega)
            calc S_z.card = (S_z.image f).card := (card_image_of_injOn hinj).symm
              _ ≤ (range L).card := card_le_card himg
              _ = L := card_range L
          have hSe_le : S_e.card ≤ L := by
            let f (p : Fin r) : ℕ := (p.val - rs.2.2.val * (L * L)) / Mj
            have hinj : Set.InjOn f (S_e : Set (Fin r)) := by
              intro p₁ hp₁ p₂ hp₂ heq
              have h1 := (mem_filter.mp hp₁).2; have h2 := (mem_filter.mp hp₂).2
              have h1s := (hsqOf_spec p₁).2; rw [h1.1] at h1s
              have h2s := (hsqOf_spec p₂).2; rw [h2.1] at h2s
              have hm1 := (hmem_sqIco rs.2 p₁.val).mp h1s
              have hm2 := (hmem_sqIco rs.2 p₂.val).mp h2s
              have hd1 := Nat.div_add_mod (p₁.val - rs.2.2.val * (L * L)) Mj
              have hd2 := Nat.div_add_mod (p₂.val - rs.2.2.val * (L * L)) Mj
              dsimp only [f] at heq
              have hm_eq : (p₁.val - rs.2.2.val * (L * L)) % Mj = (p₂.val - rs.2.2.val * (L * L)) % Mj := by omega
              have hsub_eq : p₁.val - rs.2.2.val * (L * L) = p₂.val - rs.2.2.val * (L * L) := by
                rw [← hd1, ← hd2, heq, hm_eq]
              exact Fin.ext (by omega)
            have himg : S_e.image f ⊆ range L := by
              intro x hx
              rcases mem_image.mp hx with ⟨p, hp, rfl⟩
              have h1 := (mem_filter.mp hp).2
              exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hMj_pos).mpr h1.2.1)
            calc S_e.card = (S_e.image f).card := (card_image_of_injOn hinj).symm
              _ ≤ (range L).card := card_le_card himg
              _ = L := card_range L
          calc _ ≤ (S_z ∪ S_e).card := card_le_card hsub'
            _ ≤ S_z.card + S_e.card := card_union_le _ _
            _ ≤ 2 * L := by omega
        calc sqBdryBlk.card
            ≤ ∑ rs ∈ S_big, 2 * 4 ^ rs.2.1.val :=
              (card_le_card hsub).trans (card_biUnion_le.trans (Finset.sum_le_sum hper_sq))
          _ = ∑ j ∈ Icc 1 m, ∑ rs ∈ S_big.filter (fun rs => rs.2.1.val = j), 2 * 4 ^ rs.2.1.val := by
              rw [← Finset.sum_biUnion]
              · congr 1; ext rs
                simp only [mem_biUnion, mem_Icc, mem_filter, S_big]
                constructor
                · intro ⟨ha, hj⟩; exact ⟨rs.2.1.val, ⟨hj, by omega⟩, ⟨ha, hj⟩, rfl⟩
                · rintro ⟨_, _, ⟨ha, hj⟩, _⟩; exact ⟨ha, hj⟩
              · intro j₁ _ j₂ _ hne
                exact disjoint_left.mpr fun rs h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
          _ ≤ ∑ j ∈ Icc 1 m, 90 * (2 * 4 ^ j) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj_lt : j < m + 1 := by have := (mem_Icc.mp hj).2; omega
              calc ∑ rs ∈ S_big.filter (fun rs => rs.2.1.val = j), 2 * 4 ^ rs.2.1.val
                  = ∑ _rs ∈ S_big.filter (fun rs => rs.2.1.val = j), 2 * 4 ^ j :=
                    Finset.sum_congr rfl fun rs hrs => by rw [(mem_filter.mp hrs).2]
                _ = #{rs ∈ S_big | rs.2.1.val = j} * (2 * 4 ^ j) := by simp
                _ ≤ 90 * (2 * 4 ^ j) := by
                    apply Nat.mul_le_mul_right
                    calc #{rs ∈ S_big | rs.2.1.val = j}
                        ≤ #{rs ∈ allSqs | rs.2.1 = ⟨j, hj_lt⟩} := card_le_card fun rs hrs => by
                          obtain ⟨hbig, hjeq⟩ := mem_filter.mp hrs
                          exact mem_filter.mpr ⟨(mem_filter.mp hbig).1, Fin.ext hjeq⟩
                      _ ≤ 90 := hall_cnt ⟨j, hj_lt⟩
          _ = 180 * ∑ j ∈ Icc 1 m, 4 ^ j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ 180 * (2 * 4 ^ m) := Nat.mul_le_mul_left 180 (sum_four_pow_le m)
          _ = 360 * 4 ^ m := by ring
      have hbdryV_card : bdryV.card ≤ 1500 * 4 ^ m := by
        have h4m : 16 ≤ 4 ^ m := by
          calc 16 = 4 ^ 2 := by norm_num
            _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
        calc bdryV.card
            ≤ (bdryBlk ×ˢ (univ : Finset (Fin 4))).card + (univ : Finset (Fin b)).card :=
              (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
          _ ≤ (unitBlk.card + sqBdryBlk.card) * 4 + 6 := by
              rw [card_product, card_univ, Fintype.card_fin, card_univ, Fintype.card_fin]
              have h1 : bdryBlk.card ≤ unitBlk.card + sqBdryBlk.card := card_union_le unitBlk sqBdryBlk
              have hb6 : b ≤ 6 := by dsimp only [b]; cases η <;> simp
              omega
          _ ≤ (90 + 360 * 4 ^ m) * 4 + 6 := by omega
          _ ≤ 1500 * 4 ^ m := by omega
      -- Every edge in `E_rem = G_hi \ E_bulk` is incident to some vertex in `bdryV`!
      have hrem_inc : E_rem ⊆ bdryV.biUnion fun v => G_hi.filter fun ed => v ∈ ed := by
        intro ed hed
        obtain ⟨hedG, hedNot⟩ := mem_sdiff.mp hed
        by_contra hnot
        have hno_bdry : ∀ v ∈ ed, v ∉ bdryV := fun v hve hvb =>
          hnot (mem_biUnion.mpr ⟨v, hvb, mem_filter.mpr ⟨hedG, hve⟩⟩)
        have hnot_extra : ∀ i : Fin n, pos i ∈ ed → b ≤ i.val := by
          intro i hi
          by_contra hlt
          have hvinr : pos i = .inr ⟨i.val, by omega⟩ := by
            dsimp only [pos, Equiv.trans_apply, canonPos, Equiv.coe_fn_mk]
            rw [dite_eq_left (by dsimp only [b] at hlt; omega : i.val < if η then 6 else 0)]
            rfl
          exact hno_bdry (pos i) hi (mem_union_right _ (by rw [hvinr]; exact mem_image_of_mem _ (mem_univ _)))
        have hgood_blk : ∀ (p : Fin r) (c : Fin 4), .inl (π p, c) ∈ ed →
            let rs := sqOf p
            1 ≤ rs.2.1.val ∧
            let S := 4 ^ rs.2.1.val * 4 ^ rs.2.1.val
            let loc := p.val - rs.2.2.val * S
            let Mj := 4 ^ rs.2.1.val - 1
            loc < 4 ^ rs.2.1.val * Mj ∧ loc % Mj + 1 < Mj := by
          intro p c hmem
          have hnb : p ∉ bdryBlk := fun hpb =>
            hno_bdry (.inl (π p, c)) hmem
              (mem_union_left _ (mem_image.mpr ⟨(p, c), mem_product.mpr ⟨hpb, mem_univ _⟩, rfl⟩))
          have hnu : p ∉ unitBlk := fun h => hnb (mem_union_left _ h)
          have hns : p ∉ sqBdryBlk := fun h => hnb (mem_union_right _ h)
          have hj1 : 1 ≤ (sqOf p).2.1.val := by
            by_contra h0; exact hnu (mem_filter.mpr ⟨mem_univ _, by omega⟩)
          have hnot_cond : ¬ (4 ^ (sqOf p).2.1.val * (4 ^ (sqOf p).2.1.val - 1) ≤
              p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val) ∨
              (p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val)) %
                (4 ^ (sqOf p).2.1.val - 1) + 1 = 4 ^ (sqOf p).2.1.val - 1) := fun h =>
            hns (mem_filter.mpr ⟨mem_univ _, hj1, h⟩)
          push Not at hnot_cond
          have hMj_pos : 0 < 4 ^ (sqOf p).2.1.val - 1 := by
            have : 4 ≤ 4 ^ (sqOf p).2.1.val := by
              calc 4 = 4 ^ 1 := by norm_num
                _ ≤ 4 ^ (sqOf p).2.1.val := Nat.pow_le_pow_right (by norm_num) hj1
            omega
          have hmod_lt := Nat.mod_lt (p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val)) hMj_pos
          exact ⟨hj1, hnot_cond.1, by omega⟩
        -- Helper to show `ed ∈ E_bulk` from a witness `(p, c₁, c₂, isNext)`
        have hin_bulk : ∀ (p : Fin r) (c₁ c₂ : Fin 4) (isNext : Bool)
            (hmem : .inl (π p, c₁) ∈ ed),
            (let rs := sqOf p
             have hj : 1 ≤ rs.2.1.val := (hgood_blk p c₁ hmem).1
             have hrs_big : rs ∈ S_big := mem_filter.mpr ⟨(hsqOf_spec p).1, hj⟩
             let S := 4 ^ rs.2.1.val * 4 ^ rs.2.1.val
             let loc : Fin S := ⟨p.val - rs.2.2.val * S, by
               have := (hmem_sqIco rs.2 p.val).mp (hsqOf_spec p).2; dsimp only [S] at this ⊢; omega⟩
             ∃ desc ∈ bulkDescs rs.1 rs.2.1.val rs.2.2.val (f3Of _ hj) (isEndOf _ hj),
               desc.1 = c₁ ∧ desc.2.1 = c₂ ∧ desc.2.2.1 = isNext ∧
               desc.2.2.2 ((ffOf _ hj).order loc).1 = true ∧
               mkBulkEdge rs hrs_big desc loc = ed) → False := by
          intro p c₁ c₂ isNext hmem hex
          have hj := (hgood_blk p c₁ hmem).1
          have hrs_big : sqOf p ∈ S_big := mem_filter.mpr ⟨(hsqOf_spec p).1, hj⟩
          let S := 4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val
          let loc : Fin S := ⟨p.val - (sqOf p).2.2.val * S, by
            have := (hmem_sqIco (sqOf p).2 p.val).mp (hsqOf_spec p).2; dsimp only [S] at this ⊢; omega⟩
          obtain ⟨desc, hdesc_mem, _, _, _, hact, hmk_eq⟩ := hex
          obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hdesc_mem
          apply hedNot
          refine mem_image.mpr ⟨⟨⟨sqOf p, hrs_big⟩, ⟨idx, loc⟩⟩,
            mem_filter.mpr ⟨mem_univ _, by dsimp only [isAct]; rw [hidx]; exact hact⟩, ?_⟩
          dsimp only [toEdge]; rw [hidx]; exact hmk_eq
        -- Helper: for a good block `p`, `nz = true` and `nzN = true`
        have hgood_masks : ∀ (p : Fin r) (c : Fin 4) (hmem : .inl (π p, c) ∈ ed),
            let rs := sqOf p
            let hj : 1 ≤ rs.2.1.val := (hgood_blk p c hmem).1
            let j := rs.2.1.val
            let S := 4 ^ j * 4 ^ j
            let loc : Fin S := ⟨p.val - rs.2.2.val * S, by
              have := (hmem_sqIco rs.2 p.val).mp (hsqOf_spec p).2; dsimp only [S, j] at this ⊢; omega⟩
            ((ffOf j hj).order loc).1.val ≠ 0 ∧
            isEndOf j hj ((ffOf j hj).order loc).1 = false ∧
            loc.val + 1 < S ∧
            (rs.2.2.val + (f3Of j hj ((ffOf j hj).order loc).1).val) % 3 = p.val % 3 := by
          intro p c hmem
          obtain ⟨hj, hlt1, hlt2⟩ := hgood_blk p c hmem
          set j := (sqOf p).2.1.val
          set S := 4 ^ j * 4 ^ j
          set loc : Fin S := ⟨p.val - (sqOf p).2.2.val * S, by
            have := (hmem_sqIco (sqOf p).2 p.val).mp (hsqOf_spec p).2; dsimp only [S, j] at this ⊢; omega⟩
          have hnz : ((ffOf j hj).order loc).1.val ≠ 0 := by
            intro h0; have := ((ffOf j hj).zero_row_iff loc).mp h0
            dsimp only [loc, S, j] at this hlt1 ⊢; omega
          have hnend : isEndOf j hj ((ffOf j hj).order loc).1 = false := by
            rw [Bool.eq_false_iff]; intro ht
            have := (hisEnd_spec j hj loc hlt1).mp ht
            dsimp only [loc, S, j] at this hlt2 ⊢; omega
          have hnx : loc.val + 1 < S := by
            have h4ge2 : 2 ≤ 4 ^ j := by
              calc 2 ≤ 4 ^ 1 := by norm_num
                _ ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hj
            have hmul : 4 ^ j * (4 ^ j - 1) + 4 ^ j = S := by
              dsimp only [S]; rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
            have hlt1' : loc.val < 4 ^ j * (4 ^ j - 1) := hlt1
            calc loc.val + 1 ≤ 4 ^ j * (4 ^ j - 1) := hlt1'
              _ < 4 ^ j * (4 ^ j - 1) + 4 ^ j := by omega
              _ = S := hmul
          have hmod3 : ((sqOf p).2.2.val + (f3Of j hj ((ffOf j hj).order loc).1).val) % 3 = p.val % 3 := by
            have hf3 := hf3_spec j hj loc hlt1
            have h16 : S % 3 = 1 := h16_mod3 j
            have hlo := ((hmem_sqIco (sqOf p).2 p.val).mp (hsqOf_spec p).2).1
            have hp_eq : p.val = (sqOf p).2.2.val * S + loc.val := by dsimp only [loc, S, j] at hlo ⊢; omega
            conv_rhs => rw [hp_eq, Nat.add_mod, Nat.mul_mod, h16, mul_one, Nat.mod_mod, ← hf3]
            rw [Nat.mod_add_mod]
          exact ⟨hnz, hnend, hnx, hmod3⟩
        -- Membership helpers for `bulkDescs` (avoids uninstantiated metavariables in `simp`)
        have hcyc_in : ∀ (reg : Fin 3) (j q : ℕ) f3 ie,
            (0, 1, false, fun a => decide (a.val ≠ 0)) ∈ bulkDescs reg j q f3 ie ∧
            (1, 2, false, fun a => decide (a.val ≠ 0)) ∈ bulkDescs reg j q f3 ie ∧
            (2, 3, false, fun a => decide (a.val ≠ 0)) ∈ bulkDescs reg j q f3 ie ∧
            (3, 0, true, fun a => decide (a.val ≠ 0) && !ie a) ∈ bulkDescs reg j q f3 ie := by
          intro reg j q f3 ie; fin_cases reg <;> simp [bulkDescs]
        have hreg0_in : ∀ (j q : ℕ) f3 ie,
            (0, 2, false, fun a => decide (a.val ≠ 0) && decide ((q + (f3 a).val) % 3 = 0)) ∈ bulkDescs 0 j q f3 ie ∧
            (1, 3, false, fun a => decide (a.val ≠ 0) && decide ((q + (f3 a).val) % 3 = 2)) ∈ bulkDescs 0 j q f3 ie ∧
            (1, 0, true, fun a => decide (a.val ≠ 0) && !ie a && decide ((q + (f3 a).val) % 3 = 0)) ∈ bulkDescs 0 j q f3 ie ∧
            (3, 1, true, fun a => decide (a.val ≠ 0) && !ie a && decide ((q + (f3 a).val) % 3 = 0)) ∈ bulkDescs 0 j q f3 ie ∧
            (2, 0, true, fun a => decide (a.val ≠ 0) && !ie a && decide ((q + (f3 a).val) % 3 = 1)) ∈ bulkDescs 0 j q f3 ie ∧
            (3, 2, true, fun a => decide (a.val ≠ 0) && !ie a && decide ((q + (f3 a).val) % 3 = 1)) ∈ bulkDescs 0 j q f3 ie := by
          intro j q f3 ie; simp [bulkDescs]
        have hreg1_in : ∀ (j q : ℕ) f3 ie,
            (0, 2, false, fun a => decide (a.val ≠ 0)) ∈ bulkDescs 1 j q f3 ie ∧
            (1, 3, false, fun a => decide (a.val ≠ 0)) ∈ bulkDescs 1 j q f3 ie := by
          intro j q f3 ie; simp [bulkDescs]
        have hreg2_in : ∀ (j q : ℕ) f3 ie,
            (0, 1, true, fun a => decide (a.val ≠ 0) && !ie a) ∈ bulkDescs 2 j q f3 ie ∧
            (2, 3, true, fun a => decide (a.val ≠ 0) && !ie a) ∈ bulkDescs 2 j q f3 ie := by
          intro j q f3 ie; simp [bulkDescs]
        -- Now case-split on `ed ∈ G_hi`: cycle edge vs matching edge!
        rcases mem_union.mp hedG with hcyc | hmat
        · rcases mem_image.mp hcyc with ⟨i, _, rfl⟩
          have hi_ge : b ≤ i.val := hnot_extra i (mem_insert_self _ _)
          let i1 : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
          have hi1_ge : b ≤ i1.val := hnot_extra i1 (mem_insert_of_mem (mem_singleton_self _))
          set p : Fin r := ⟨(i.val - b) / 4, by omega⟩
          set c : Fin 4 := ⟨(i.val - b) % 4, Nat.mod_lt _ (by omega)⟩
          have hpos_i : pos i = .inl (π p, c) := hpos_ord i p c (by dsimp only [p, c]; omega)
          have hmem_p : .inl (π p, c) ∈ cycleEdge pos i := by rw [← hpos_i]; exact mem_insert_self _ _
          obtain ⟨hnz, hnend, hnx, _⟩ := hgood_masks p c hmem_p
          dsimp only at hnx
          have hlo := ((hmem_sqIco (sqOf p).2 p.val).mp (hsqOf_spec p).2).1
          have hbase_loc : (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val) +
              (p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val)) = p.val := by omega
          have hp1_lt : p.val + 1 < r := hsq_lt_r (sqOf p) (hsqOf_spec p).1 (p.val + 1)
            ((hmem_sqIco (sqOf p).2 _).mpr ⟨by omega, by rw [← hbase_loc, Nat.add_assoc]; exact Nat.add_lt_add_left hnx _⟩)
          have hp_fin : ∀ hlt, (⟨(sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val) +
              (p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val)), hlt⟩ : Fin r) = p :=
            fun _ => Fin.ext hbase_loc
          have hp1_fin : ∀ hlt, (⟨(sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val) +
              ((p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val)) + 1), hlt⟩ : Fin r) =
              ⟨p.val + 1, hp1_lt⟩ := fun _ => Fin.ext (by dsimp only; rw [← Nat.add_assoc, hbase_loc])
          have hlt_n : i.val + 1 < n := by
            by_contra hwrap
            have hlast : i.val + 1 = n := by omega
            have hi1_0 : i1.val = 0 := by dsimp only [i1]; rw [hlast, Nat.mod_self]
            have hp_last : p.val + 1 = r := by dsimp only [p]; omega
            omega
          have hi1_val : i1.val = i.val + 1 := Nat.mod_eq_of_lt hlt_n
          have hdm := Nat.div_add_mod (i.val - b) 4
          have hc4 := c.isLt
          interval_cases hcv : c.val
          · have hc0 : c = 0 := Fin.ext hcv; rw [hc0] at hpos_i hmem_p
            have hpos_i1 : pos i1 = .inl (π p, 1) := hpos_ord i1 p 1 (by rw [hi1_val]; dsimp only [p, c] at hcv ⊢; omega)
            refine hin_bulk p 0 1 false hmem_p ⟨_, (hcyc_in _ _ _ _ _).1, rfl, rfl, rfl, by simp [hnz], ?_⟩
            dsimp only [mkBulkEdge, cycleEdge]; rw [dite_eq_right (by simp), hpos_i, hpos_i1, hp_fin]
          · have hc1 : c = 1 := Fin.ext hcv; rw [hc1] at hpos_i hmem_p
            have hpos_i1 : pos i1 = .inl (π p, 2) := hpos_ord i1 p 2 (by rw [hi1_val]; dsimp only [p, c] at hcv ⊢; omega)
            refine hin_bulk p 1 2 false hmem_p ⟨_, (hcyc_in _ _ _ _ _).2.1, rfl, rfl, rfl, by simp [hnz], ?_⟩
            dsimp only [mkBulkEdge, cycleEdge]; rw [dite_eq_right (by simp), hpos_i, hpos_i1, hp_fin]
          · have hc2 : c = 2 := Fin.ext hcv; rw [hc2] at hpos_i hmem_p
            have hpos_i1 : pos i1 = .inl (π p, 3) := hpos_ord i1 p 3 (by rw [hi1_val]; dsimp only [p, c] at hcv ⊢; omega)
            refine hin_bulk p 2 3 false hmem_p ⟨_, (hcyc_in _ _ _ _ _).2.2.1, rfl, rfl, rfl, by simp [hnz], ?_⟩
            dsimp only [mkBulkEdge, cycleEdge]; rw [dite_eq_right (by simp), hpos_i, hpos_i1, hp_fin]
          · have hc3 : c = 3 := Fin.ext hcv; rw [hc3] at hpos_i hmem_p
            have hpos_i1 : pos i1 = .inl (π ⟨p.val + 1, hp1_lt⟩, 0) :=
              hpos_ord i1 ⟨p.val + 1, hp1_lt⟩ 0 (by rw [hi1_val]; dsimp only [p, c] at hcv ⊢; omega)
            refine hin_bulk p 3 0 true hmem_p ⟨_, (hcyc_in _ _ _ _ _).2.2.2, rfl, rfl, rfl, by simp [hnz, hnend], ?_⟩
            dsimp only [mkBulkEdge, cycleEdge]; rw [hpos_i, hpos_i1, dite_eq_left ⟨rfl, hnx⟩, hp_fin, hp1_fin]
        · rcases mem_image.mp hmat with ⟨i, _, rfl⟩
          have hi_ge : b ≤ i.val := hnot_extra i (mem_insert_self _ _)
          have hmi_ge : b ≤ (M i).val := hnot_extra (M i) (mem_insert_of_mem (mem_singleton_self _))
          -- Pick the smaller endpoint `i₀ := min i (M i)` so `matchEdge pos M i = matchEdge pos M i₀`
          let i₀ : Fin n := if i.val ≤ (M i).val then i else M i
          have hmeq_edge : matchEdge pos M i = matchEdge pos M i₀ := by
            by_cases hle : i.val ≤ (M i).val
            · simp only [i₀, hle, ↓reduceIte]
            · simp only [i₀, hle, ↓reduceIte]; dsimp only [matchEdge, M]
              rw [(exactMatching_valid hr4 hD1).involution, pair_comm]
          have hi0_le : i₀.val < (M i₀).val := by
            have hne := (exactMatching_valid hr4 hD1).no_fix i
            have hne' : i.val ≠ (M i).val := fun h => hne (Fin.ext h.symm)
            by_cases hle : i.val ≤ (M i).val
            · simp only [i₀, hle, ↓reduceIte]; omega
            · simp only [i₀, hle, ↓reduceIte]
              have hinv : M (M i) = i := (exactMatching_valid hr4 hD1).involution i
              rw [hinv]; omega
          have hi0_ge : b ≤ i₀.val := by
            by_cases hle : i.val ≤ (M i).val
            · simp only [i₀, hle, ↓reduceIte]; exact hi_ge
            · simp only [i₀, hle, ↓reduceIte]; exact hmi_ge
          set p : Fin r := ⟨(i₀.val - b) / 4, by omega⟩
          set c : Fin 4 := ⟨(i₀.val - b) % 4, Nat.mod_lt _ (by omega)⟩
          have hpos_i0 : pos i₀ = .inl (π p, c) := hpos_ord i₀ p c (by dsimp only [p, c]; omega)
          have hmem_p : .inl (π p, c) ∈ matchEdge pos M i := by
            rw [hmeq_edge, ← hpos_i0]; exact mem_insert_self _ _
          obtain ⟨hnz, hnend, hnx, hmod3⟩ := hgood_masks p c hmem_p
          dsimp only at hnx
          have hlo := ((hmem_sqIco (sqOf p).2 p.val).mp (hsqOf_spec p).2).1
          have hbase_loc : (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val) +
              (p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val)) = p.val := by omega
          have hp1_lt : p.val + 1 < r := hsq_lt_r (sqOf p) (hsqOf_spec p).1 (p.val + 1)
            ((hmem_sqIco (sqOf p).2 _).mpr ⟨by omega, by rw [← hbase_loc, Nat.add_assoc]; exact Nat.add_lt_add_left hnx _⟩)
          have hp_fin : ∀ hlt, (⟨(sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val) +
              (p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val)), hlt⟩ : Fin r) = p :=
            fun _ => Fin.ext hbase_loc
          have hp1_fin : ∀ hlt, (⟨(sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val) +
              ((p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val)) + 1), hlt⟩ : Fin r) =
              ⟨p.val + 1, hp1_lt⟩ := fun _ => Fin.ext (by dsimp only; rw [← Nat.add_assoc, hbase_loc])
          have hreg_range := hall_range (sqOf p) (hsqOf_spec p).1 (hsqOf_spec p).2
          have hmi0_val : (M i₀).val = exactMatchFun r η (d + 1) i₀.val := rfl
          have hi0_eq : i₀.val = b + 4 * p.val + c.val := by dsimp only [p, c]; omega
          have hb_eq : (if η then 6 else 0) = b := rfl
          -- Case-split on the region of `sqOf p`!
          have hreg3 : (sqOf p).1 = 0 ∨ (sqOf p).1 = 1 ∨ (sqOf p).1 = 2 := by
            have := (sqOf p).1.isLt; omega
          rcases hreg3 with hsq_reg | hsq_reg | hsq_reg
          · -- Region 0: `[0, 3*t)`
            have hp_tri : p.val < 3 * t := by
              rw [hsq_reg] at hreg_range; exact (mem_Ico.mp hreg_range).2
            dsimp only [exactMatchFun] at hmi0_val
            rw [hpar, ite_eq_right (show ¬ i₀.val < (if η then 6 else 0) by rw [hb_eq]; omega),
              ite_eq_left (show i₀.val - (if η then 6 else 0) < 12 * t by rw [hb_eq]; omega)] at hmi0_val
            change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + _ at hmi0_val
            have hm12_lt : (i₀.val - b) % 12 < 12 := Nat.mod_lt _ (by omega)
            have hd12 : (i₀.val - b) / 12 = p.val / 3 := by omega
            have hm12_eq : (i₀.val - b) % 12 = 4 * (p.val % 3) + c.val := by omega
            -- Only 6 cases of `(i₀.val - b) % 12` satisfy `i₀.val < (M i₀).val`: `0, 1, 3, 6, 7, 9`!
            interval_cases hm12 : (i₀.val - b) % 12
            · -- `0 ↔ 2`: `(p, 0) ↔ (p, 2)`
              change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 2 at hmi0_val
              have hc0 : c = 0 := Fin.ext (by omega); rw [hc0] at hpos_i0 hmem_p
              have hm3 : p.val % 3 = 0 := by omega
              have hmi0_pos : pos (M i₀) = .inl (π p, 2) :=
                hpos_ord (M i₀) p 2 (by rw [hmi0_val]; omega)
              refine hin_bulk p 0 2 false hmem_p ⟨_, by rw [hsq_reg]; exact (hreg0_in _ _ _ _).1,
                rfl, rfl, rfl, by simp [hnz, hmod3, hm3], ?_⟩
              dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp), hmeq_edge]; dsimp only [matchEdge]
              rw [hpos_i0, hmi0_pos, hp_fin]
            · -- `1 ↔ 4`: `(p, 1) ↔ (p + 1, 0)`
              change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 4 at hmi0_val
              have hc1 : c = 1 := Fin.ext (by omega); rw [hc1] at hpos_i0 hmem_p
              have hm3 : p.val % 3 = 0 := by omega
              have hmi0_pos : pos (M i₀) = .inl (π ⟨p.val + 1, hp1_lt⟩, 0) :=
                hpos_ord (M i₀) ⟨p.val + 1, hp1_lt⟩ 0 (by rw [hmi0_val]; dsimp only; omega)
              refine hin_bulk p 1 0 true hmem_p ⟨_, by rw [hsq_reg]; exact (hreg0_in _ _ _ _).2.2.1,
                rfl, rfl, rfl, by simp [hnz, hnend, hmod3, hm3], ?_⟩
              dsimp only [mkBulkEdge]; rw [hmeq_edge]; dsimp only [matchEdge]
              rw [hpos_i0, hmi0_pos, dite_eq_left ⟨rfl, hnx⟩, hp_fin, hp1_fin]
            · change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 0 at hmi0_val; omega
            · -- `3 ↔ 5`: `(p, 3) ↔ (p + 1, 1)`
              change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 5 at hmi0_val
              have hc3 : c = 3 := Fin.ext (by omega); rw [hc3] at hpos_i0 hmem_p
              have hm3 : p.val % 3 = 0 := by omega
              have hmi0_pos : pos (M i₀) = .inl (π ⟨p.val + 1, hp1_lt⟩, 1) :=
                hpos_ord (M i₀) ⟨p.val + 1, hp1_lt⟩ 1 (by rw [hmi0_val]; dsimp only; omega)
              refine hin_bulk p 3 1 true hmem_p ⟨_, by rw [hsq_reg]; exact (hreg0_in _ _ _ _).2.2.2.1,
                rfl, rfl, rfl, by simp [hnz, hnend, hmod3, hm3], ?_⟩
              dsimp only [mkBulkEdge]; rw [hmeq_edge]; dsimp only [matchEdge]
              rw [hpos_i0, hmi0_pos, dite_eq_left ⟨rfl, hnx⟩, hp_fin, hp1_fin]
            · change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 1 at hmi0_val; omega
            · change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 3 at hmi0_val; omega
            · -- `6 ↔ 8`: `(p, 2) ↔ (p + 1, 0)`
              change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 8 at hmi0_val
              have hc2 : c = 2 := Fin.ext (by omega); rw [hc2] at hpos_i0 hmem_p
              have hm3 : p.val % 3 = 1 := by omega
              have hmi0_pos : pos (M i₀) = .inl (π ⟨p.val + 1, hp1_lt⟩, 0) :=
                hpos_ord (M i₀) ⟨p.val + 1, hp1_lt⟩ 0 (by rw [hmi0_val]; dsimp only; omega)
              refine hin_bulk p 2 0 true hmem_p ⟨_, by rw [hsq_reg]; exact (hreg0_in _ _ _ _).2.2.2.2.1,
                rfl, rfl, rfl, by simp [hnz, hnend, hmod3, hm3], ?_⟩
              dsimp only [mkBulkEdge]; rw [hmeq_edge]; dsimp only [matchEdge]
              rw [hpos_i0, hmi0_pos, dite_eq_left ⟨rfl, hnx⟩, hp_fin, hp1_fin]
            · -- `7 ↔ 10`: `(p, 3) ↔ (p + 1, 2)`
              change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 10 at hmi0_val
              have hc3 : c = 3 := Fin.ext (by omega); rw [hc3] at hpos_i0 hmem_p
              have hm3 : p.val % 3 = 1 := by omega
              have hmi0_pos : pos (M i₀) = .inl (π ⟨p.val + 1, hp1_lt⟩, 2) :=
                hpos_ord (M i₀) ⟨p.val + 1, hp1_lt⟩ 2 (by rw [hmi0_val]; dsimp only; omega)
              refine hin_bulk p 3 2 true hmem_p ⟨_, by rw [hsq_reg]; exact (hreg0_in _ _ _ _).2.2.2.2.2,
                rfl, rfl, rfl, by simp [hnz, hnend, hmod3, hm3], ?_⟩
              dsimp only [mkBulkEdge]; rw [hmeq_edge]; dsimp only [matchEdge]
              rw [hpos_i0, hmi0_pos, dite_eq_left ⟨rfl, hnx⟩, hp_fin, hp1_fin]
            · change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 6 at hmi0_val; omega
            · -- `9 ↔ 11`: `(p, 1) ↔ (p, 3)`
              change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 11 at hmi0_val
              have hc1 : c = 1 := Fin.ext (by omega); rw [hc1] at hpos_i0 hmem_p
              have hm3 : p.val % 3 = 2 := by omega
              have hmi0_pos : pos (M i₀) = .inl (π p, 3) :=
                hpos_ord (M i₀) p 3 (by rw [hmi0_val]; omega)
              refine hin_bulk p 1 3 false hmem_p ⟨_, by rw [hsq_reg]; exact (hreg0_in _ _ _ _).2.1,
                rfl, rfl, rfl, by simp [hnz, hmod3, hm3], ?_⟩
              dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp), hmeq_edge]; dsimp only [matchEdge]
              rw [hpos_i0, hmi0_pos, hp_fin]
            · change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 7 at hmi0_val; omega
            · change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 9 at hmi0_val; omega
          · -- Region 1: `[3*t, 3*t + 2*h)`
            have hp_dia : 3 * t ≤ p.val ∧ p.val < 3 * t + 2 * h := by
              rw [hsq_reg] at hreg_range; exact mem_Ico.mp hreg_range
            dsimp only [exactMatchFun] at hmi0_val
            rw [hpar, ite_eq_right (show ¬ i₀.val < (if η then 6 else 0) by rw [hb_eq]; omega),
              ite_eq_right (show ¬ i₀.val - (if η then 6 else 0) < 12 * t by rw [hb_eq]; omega),
              ite_eq_left (show i₀.val - (if η then 6 else 0) < 12 * t + 8 * h by rw [hb_eq]; omega)] at hmi0_val
            change (M i₀).val = b + 12 * t + 4 * ((i₀.val - b - 12 * t) / 4) +
              (if (i₀.val - b - 12 * t) % 4 < 2 then (i₀.val - b - 12 * t) % 4 + 2 else (i₀.val - b - 12 * t) % 4 - 2) at hmi0_val
            have hm4 : (i₀.val - b - 12 * t) % 4 = c.val := by omega
            have hd4 : (i₀.val - b - 12 * t) / 4 = p.val - 3 * t := by omega
            rw [hm4, hd4] at hmi0_val
            have hc4 := c.isLt
            interval_cases hcv : c.val
            · have hc0 : c = 0 := Fin.ext hcv; rw [hc0] at hpos_i0 hmem_p
              change (M i₀).val = b + 12 * t + 4 * (p.val - 3 * t) + 2 at hmi0_val
              have hmi0_pos : pos (M i₀) = .inl (π p, 2) :=
                hpos_ord (M i₀) p 2 (by rw [hmi0_val]; omega)
              refine hin_bulk p 0 2 false hmem_p ⟨_, by rw [hsq_reg]; exact (hreg1_in _ _ _ _).1,
                rfl, rfl, rfl, by simp [hnz], ?_⟩
              dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp), hmeq_edge]; dsimp only [matchEdge]
              rw [hpos_i0, hmi0_pos, hp_fin]
            · have hc1 : c = 1 := Fin.ext hcv; rw [hc1] at hpos_i0 hmem_p
              change (M i₀).val = b + 12 * t + 4 * (p.val - 3 * t) + 3 at hmi0_val
              have hmi0_pos : pos (M i₀) = .inl (π p, 3) :=
                hpos_ord (M i₀) p 3 (by rw [hmi0_val]; omega)
              refine hin_bulk p 1 3 false hmem_p ⟨_, by rw [hsq_reg]; exact (hreg1_in _ _ _ _).2,
                rfl, rfl, rfl, by simp [hnz], ?_⟩
              dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp), hmeq_edge]; dsimp only [matchEdge]
              rw [hpos_i0, hmi0_pos, hp_fin]
            · change (M i₀).val = b + 12 * t + 4 * (p.val - 3 * t) + 0 at hmi0_val; omega
            · change (M i₀).val = b + 12 * t + 4 * (p.val - 3 * t) + 1 at hmi0_val; omega
          · -- Region 2: `[3*t + 2*h, r)`
            have hp_suf : 3 * t + 2 * h ≤ p.val ∧ p.val < r := by
              rw [hsq_reg] at hreg_range; exact mem_Ico.mp hreg_range
            dsimp only [exactMatchFun] at hmi0_val
            rw [hpar, ite_eq_right (show ¬ i₀.val < (if η then 6 else 0) by rw [hb_eq]; omega),
              ite_eq_right (show ¬ i₀.val - (if η then 6 else 0) < 12 * t by rw [hb_eq]; omega),
              ite_eq_right (show ¬ i₀.val - (if η then 6 else 0) < 12 * t + 8 * h by rw [hb_eq]; omega)] at hmi0_val
            change (M i₀).val =
              let base := b + 12 * t + 8 * h
              let blk := (i₀.val - b - 12 * t - 8 * h) / 4
              let c' := (i₀.val - b - 12 * t - 8 * h) % 4
              if c' = 0 then base + 4 * ((blk + 1) % s) + 1
              else if c' = 1 then base + 4 * ((blk + s - 1) % s) + 0
              else if c' = 2 then base + 4 * ((blk + 1) % s) + 3
              else base + 4 * ((blk + s - 1) % s) + 2 at hmi0_val
            have hm4 : (i₀.val - b - 12 * t - 8 * h) % 4 = c.val := by omega
            have hd4 : (i₀.val - b - 12 * t - 8 * h) / 4 = p.val - 3 * t - 2 * h := by omega
            have hlt_s : p.val - 3 * t - 2 * h + 1 < s := by omega
            dsimp only at hmi0_val; rw [hm4, hd4] at hmi0_val
            have hc4 := c.isLt
            interval_cases hcv : c.val
            · have hc0 : c = 0 := Fin.ext hcv; rw [hc0] at hpos_i0 hmem_p
              change (M i₀).val = b + 12 * t + 8 * h + 4 * ((p.val - 3 * t - 2 * h + 1) % s) + 1 at hmi0_val
              rw [Nat.mod_eq_of_lt hlt_s] at hmi0_val
              have hmi0_pos : pos (M i₀) = .inl (π ⟨p.val + 1, hp1_lt⟩, 1) :=
                hpos_ord (M i₀) ⟨p.val + 1, hp1_lt⟩ 1 (by rw [hmi0_val]; dsimp only; omega)
              refine hin_bulk p 0 1 true hmem_p ⟨_, by rw [hsq_reg]; exact (hreg2_in _ _ _ _).1,
                rfl, rfl, rfl, by simp [hnz, hnend], ?_⟩
              dsimp only [mkBulkEdge]; rw [hmeq_edge]; dsimp only [matchEdge]
              rw [hpos_i0, hmi0_pos, dite_eq_left ⟨rfl, hnx⟩, hp_fin, hp1_fin]
            · change (M i₀).val = b + 12 * t + 8 * h + 4 * ((p.val - 3 * t - 2 * h + s - 1) % s) + 0 at hmi0_val
              by_cases hblk0 : p.val - 3 * t - 2 * h = 0
              · have hm_last : (M i₀).val = b + 4 * (r - 1) + 0 := by
                  rw [hmi0_val, hblk0, zero_add, Nat.mod_eq_of_lt (by omega : s - 1 < s)]; omega
                have hr1 : r - 1 < r := by omega
                have hpos_last : pos (M i₀) = .inl (π ⟨r - 1, hr1⟩, 0) :=
                  hpos_ord (M i₀) ⟨r - 1, hr1⟩ 0 hm_last
                have hmem_last : .inl (π ⟨r - 1, hr1⟩, 0) ∈ matchEdge pos M i := by
                  rw [hmeq_edge, ← hpos_last]; exact mem_insert_of_mem (mem_singleton_self _)
                obtain ⟨_, _, hnx_last, _⟩ := hgood_masks ⟨r - 1, hr1⟩ 0 hmem_last
                dsimp only at hnx_last
                have hlo_last := ((hmem_sqIco (sqOf ⟨r - 1, hr1⟩).2 (r - 1)).mp (hsqOf_spec ⟨r - 1, hr1⟩).2).1
                have hbase_last : (sqOf ⟨r - 1, hr1⟩).2.2.val * (4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val * 4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val) +
                    (r - 1 - (sqOf ⟨r - 1, hr1⟩).2.2.val * (4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val * 4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val)) = r - 1 := by omega
                have hlt_r := hsq_lt_r (sqOf ⟨r - 1, hr1⟩) (hsqOf_spec ⟨r - 1, hr1⟩).1 r
                  ((hmem_sqIco (sqOf ⟨r - 1, hr1⟩).2 r).mpr ⟨by omega, by
                    have h1 : (sqOf ⟨r - 1, hr1⟩).2.2.val * (4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val * 4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val) +
                        ((r - 1 - (sqOf ⟨r - 1, hr1⟩).2.2.val * (4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val * 4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val)) + 1) = r := by
                      rw [← Nat.add_assoc, hbase_last]; omega
                    exact lt_of_eq_of_lt h1.symm (Nat.add_lt_add_left hnx_last _)⟩)
                omega
              · rw [show p.val - 3 * t - 2 * h + s - 1 = s + (p.val - 3 * t - 2 * h - 1) by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmi0_val
                omega
            · have hc2 : c = 2 := Fin.ext hcv; rw [hc2] at hpos_i0 hmem_p
              change (M i₀).val = b + 12 * t + 8 * h + 4 * ((p.val - 3 * t - 2 * h + 1) % s) + 3 at hmi0_val
              rw [Nat.mod_eq_of_lt hlt_s] at hmi0_val
              have hmi0_pos : pos (M i₀) = .inl (π ⟨p.val + 1, hp1_lt⟩, 3) :=
                hpos_ord (M i₀) ⟨p.val + 1, hp1_lt⟩ 3 (by rw [hmi0_val]; dsimp only; omega)
              refine hin_bulk p 2 3 true hmem_p ⟨_, by rw [hsq_reg]; exact (hreg2_in _ _ _ _).2,
                rfl, rfl, rfl, by simp [hnz, hnend], ?_⟩
              dsimp only [mkBulkEdge]; rw [hmeq_edge]; dsimp only [matchEdge]
              rw [hpos_i0, hmi0_pos, dite_eq_left ⟨rfl, hnx⟩, hp_fin, hp1_fin]
            · change (M i₀).val = b + 12 * t + 8 * h + 4 * ((p.val - 3 * t - 2 * h + s - 1) % s) + 2 at hmi0_val
              by_cases hblk0 : p.val - 3 * t - 2 * h = 0
              · have hm_last : (M i₀).val = b + 4 * (r - 1) + 2 := by
                  rw [hmi0_val, hblk0, zero_add, Nat.mod_eq_of_lt (by omega : s - 1 < s)]; omega
                have hr1 : r - 1 < r := by omega
                have hpos_last : pos (M i₀) = .inl (π ⟨r - 1, hr1⟩, 2) :=
                  hpos_ord (M i₀) ⟨r - 1, hr1⟩ 2 hm_last
                have hmem_last : .inl (π ⟨r - 1, hr1⟩, 2) ∈ matchEdge pos M i := by
                  rw [hmeq_edge, ← hpos_last]; exact mem_insert_of_mem (mem_singleton_self _)
                obtain ⟨_, _, hnx_last, _⟩ := hgood_masks ⟨r - 1, hr1⟩ 2 hmem_last
                dsimp only at hnx_last
                have hlo_last := ((hmem_sqIco (sqOf ⟨r - 1, hr1⟩).2 (r - 1)).mp (hsqOf_spec ⟨r - 1, hr1⟩).2).1
                have hbase_last : (sqOf ⟨r - 1, hr1⟩).2.2.val * (4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val * 4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val) +
                    (r - 1 - (sqOf ⟨r - 1, hr1⟩).2.2.val * (4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val * 4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val)) = r - 1 := by omega
                have hlt_r := hsq_lt_r (sqOf ⟨r - 1, hr1⟩) (hsqOf_spec ⟨r - 1, hr1⟩).1 r
                  ((hmem_sqIco (sqOf ⟨r - 1, hr1⟩).2 r).mpr ⟨by omega, by
                    have h1 : (sqOf ⟨r - 1, hr1⟩).2.2.val * (4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val * 4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val) +
                        ((r - 1 - (sqOf ⟨r - 1, hr1⟩).2.2.val * (4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val * 4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val)) + 1) = r := by
                      rw [← Nat.add_assoc, hbase_last]; omega
                    exact lt_of_eq_of_lt h1.symm (Nat.add_lt_add_left hnx_last _)⟩)
                omega
              · rw [show p.val - 3 * t - 2 * h + s - 1 = s + (p.val - 3 * t - 2 * h - 1) by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmi0_val
                omega
      calc E_rem.card
          ≤ (bdryV.biUnion fun v => G_hi.filter fun ed => v ∈ ed).card := card_le_card hrem_inc
        _ ≤ ∑ v ∈ bdryV, #{ed ∈ G_hi | v ∈ ed} := card_biUnion_le
        _ = ∑ _v ∈ bdryV, 3 := Finset.sum_congr rfl fun v _ => hprops.2.2.2.1 v
        _ = bdryV.card * 3 := by simp
        _ ≤ 1500 * 4 ^ m * 3 := Nat.mul_le_mul_right 3 hbdryV_card
        _ = 4500 * 4 ^ m := by ring
    -- Now assemble the `k`-bit circuit (`k = 6 * m + 4`)!
    let k := 6 * m + 4
    obtain ⟨U_in, hU_in_fit, hU_in⟩ := allInnerDicts_fits (m := m) (by omega)
    obtain ⟨w0, hw0_fit, hw0_val⟩ := zeroWord_fits (D := GridBit m) (k := k) (U := U_in)
    -- Step 1: accumulate all bulk descriptions across all `rs ∈ S_big`
    let descItems : Finset (Σ rs : {x // x ∈ S_big},
        Fin (bulkDescs rs.val.1 rs.val.2.1.val rs.val.2.2.val
          (f3Of rs.val.2.1.val (mem_filter.mp rs.property).2)
          (isEndOf rs.val.2.1.val (mem_filter.mp rs.property).2)).length) := univ
    let itemCount (it : Σ rs : {x // x ∈ S_big},
        Fin (bulkDescs rs.val.1 rs.val.2.1.val rs.val.2.2.val
          (f3Of rs.val.2.1.val (mem_filter.mp rs.property).2)
          (isEndOf rs.val.2.1.val (mem_filter.mp rs.property).2)).length)
        (bg : Bool) (rg : Finset (GridBit m)) : ℕ :=
      #{loc : Fin (4 ^ it.1.val.2.1.val * 4 ^ it.1.val.2.1.val) |
        isAct ⟨it.1, (it.2, loc)⟩ = true ∧ edgeInd qCell (toEdge ⟨it.1, (it.2, loc)⟩) bg rg}
    have hfold_bulk : ∀ T : Finset (Σ rs : {x // x ∈ S_big},
          Fin (bulkDescs rs.val.1 rs.val.2.1.val rs.val.2.2.val
            (f3Of rs.val.2.1.val (mem_filter.mp rs.property).2)
            (isEndOf rs.val.2.1.val (mem_filter.mp rs.property).2)).length),
        ∃ w : Word (GridBit m) k,
          FitsExt U_in (wordSet w)
            (2 + ∑ it ∈ T, (4 ^ it.1.val.2.1.val * (24 * k ^ 2 + (72 * it.1.val.2.1.val + 19) * k +
              12 * it.1.val.2.1.val + 15) + 11 * k + 12)) ∧
          ∀ bg rg, wordZMod w bg rg = ((∑ it ∈ T, itemCount it bg rg : ℕ) : ZMod (2 ^ k)) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        exact ⟨w0, hw0_fit, fun bg rg => by simp [wordZMod, hw0_val]⟩
      | @insert it T hit ih =>
        obtain ⟨w_prev, hw_fit, hw_val⟩ := ih
        set rs := it.1.val
        have hj1 : 1 ≤ rs.2.1.val := (mem_filter.mp it.1.property).2
        have hjm : rs.2.1.val ≤ m := by omega
        set desc := (bulkDescs rs.1 rs.2.1.val rs.2.2.val (f3Of _ hj1) (isEndOf _ hj1)).get it.2
        have hU_prev : ∀ c t x, Has (U_in ∪ wordSet w_prev) (mono (innerLabel m c t x)) :=
          fun c t x => (hU_in c t x).mono subset_union_left
        obtain ⟨w_it, hw_it_fit, hw_it_val⟩ := bulkDesc_fits (m := m) (j := rs.2.1.val) (k := k)
          hj1 hjm (by dsimp only [k]; omega) hU_prev
          (quadOrder (m - rs.2.1.val) rs.2.2).1 (quadOrder (m - rs.2.1.val) rs.2.2).2
          (ffOf rs.2.1.val hj1) desc.1 desc.2.1 desc.2.2.1 desc.2.2.2
        have hstep1 := FitsExt.trans hw_fit hw_it_fit
        obtain ⟨w_next, hw_next_fit, hw_next_val⟩ := addWord_fits (U := U_in ∪ (wordSet w_prev ∪ wordSet w_it)) w_prev w_it
          (fun i => .inr (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))))
          (fun i => .inr (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))))
        refine ⟨w_next, (FitsExt.trans' hstep1 hw_next_fit).mono_len ?_, fun bg rg => ?_⟩
        · rw [sum_insert hit]; dsimp only [rs]; omega
        · rw [hw_next_val, hw_val, wordZMod, hw_it_val, sum_insert hit, Nat.cast_add, add_comm]
          congr 2
          -- Bijection between `ab : Fin (4^j) × Fin (4^j)` and `loc : Fin (4^j * 4^j)` via `(ffOf j hj1).order`
          refine card_bij (fun ab _ => (ffOf rs.2.1.val hj1).order.symm ab) ?_ ?_ ?_
          · intro ab hab
            obtain ⟨_, hmask, h1, h2⟩ := mem_filter.mp hab
            set loc := (ffOf rs.2.1.val hj1).order.symm ab
            have hord : (ffOf rs.2.1.val hj1).order loc = ab := Equiv.apply_symm_apply _ _
            have hact_loc : desc.2.2.2 ((ffOf rs.2.1.val hj1).order loc).1 = true := by rw [hord]; exact hmask
            refine mem_filter.mpr ⟨mem_univ _, hact_loc, ?_⟩
            -- Relate `qCell` of the two endpoints to `x₁, y₁, x₂, y₂`!
            have hq1 := hqCell_sq rs it.1.property loc desc.1
            dsimp only at hq1
            rw [hord] at hq1
            have hp_loc1 : (qCell (.inl (π ⟨rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val) + loc.val, _⟩, desc.1))) =
                (⟨(quadOrder (m - rs.2.1.val) rs.2.2).1.val * 4 ^ rs.2.1.val + ab.1.val, by rw [← hq1.1]; exact Fin.isLt _⟩,
                 ⟨(quadOrder (m - rs.2.1.val) rs.2.2).2.val * 4 ^ rs.2.1.val + ab.2.val, by rw [← hq1.2]; exact Fin.isLt _⟩) :=
              Prod.ext (Fin.ext hq1.1) (Fin.ext hq1.2)
            dsimp only [rs, desc] at hp_loc1
            simp only [edgeInd, toEdge, mkBulkEdge, biUnion_insert, singleton_biUnion, union_subset_iff]
            refine ⟨?_, ?_⟩
            · simp only [label, colour, hp_loc1]; exact h1
            · cases hnx : desc.2.2.1
              · simp only [Bool.false_eq_true, false_and, ↓reduceDIte]
                have hq1' := hqCell_sq rs it.1.property loc desc.2.1
                dsimp only at hq1'; rw [hord] at hq1'
                have hp_loc1' : qCell (.inl (π ⟨rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val) + loc.val, _⟩, desc.2.1)) =
                    (⟨(quadOrder (m - rs.2.1.val) rs.2.2).1.val * 4 ^ rs.2.1.val + ab.1.val, by rw [← hq1'.1]; exact Fin.isLt _⟩,
                     ⟨(quadOrder (m - rs.2.1.val) rs.2.2).2.val * 4 ^ rs.2.1.val + ab.2.val, by rw [← hq1'.2]; exact Fin.isLt _⟩) :=
                  Prod.ext (Fin.ext hq1'.1) (Fin.ext hq1'.2)
                dsimp only [rs, desc] at hp_loc1'
                simp only [hnx, Bool.false_eq_true, ↓reduceIte] at h2
                simp only [label, colour, hp_loc1']; exact h2
              · have hmp := bulkDescs_mask_props rs.1 rs.2.1.val rs.2.2.val (f3Of _ hj1) (isEndOf _ hj1)
                  desc (List.get_mem _ it.2) ab.1 hmask
                have hloc_nz : loc.val < 4 ^ rs.2.1.val * (4 ^ rs.2.1.val - 1) := by
                  by_contra hge
                  have ha0 : ab.1.val = 0 := by rw [← hord]; exact ((ffOf _ hj1).zero_row_iff loc).mpr (by omega)
                  exact hmp.1 ha0
                have hloc_nend : loc.val % (4 ^ rs.2.1.val - 1) + 1 < 4 ^ rs.2.1.val - 1 := by
                  have hne_end : isEndOf rs.2.1.val hj1 ab.1 = false := hmp.2 hnx
                  have hMj_pos : 0 < 4 ^ rs.2.1.val - 1 := by
                    have : 4 ≤ 4 ^ rs.2.1.val := by
                      calc 4 = 4 ^ 1 := by norm_num
                        _ ≤ 4 ^ rs.2.1.val := Nat.pow_le_pow_right (by norm_num) hj1
                    omega
                  have hlt_m := Nat.mod_lt loc.val hMj_pos
                  by_contra hge
                  have heq_m : loc.val % (4 ^ rs.2.1.val - 1) + 1 = 4 ^ rs.2.1.val - 1 := by omega
                  have ht := (hisEnd_spec rs.2.1.val hj1 loc hloc_nz).mpr heq_m
                  change isEndOf rs.2.1.val hj1 ((ffOf rs.2.1.val hj1).order loc).1 = true at ht
                  rw [hord, hne_end] at ht; contradiction
                have hloc1_lt : loc.val + 1 < 4 ^ rs.2.1.val * 4 ^ rs.2.1.val := by
                  have h4ge2 : 2 ≤ 4 ^ rs.2.1.val := by
                    calc 2 ≤ 4 ^ 1 := by norm_num
                      _ ≤ 4 ^ rs.2.1.val := Nat.pow_le_pow_right (by norm_num) hj1
                  have hmul : 4 ^ rs.2.1.val * (4 ^ rs.2.1.val - 1) + 4 ^ rs.2.1.val =
                      4 ^ rs.2.1.val * 4 ^ rs.2.1.val := by
                    rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
                  calc loc.val + 1 ≤ 4 ^ rs.2.1.val * (4 ^ rs.2.1.val - 1) := hloc_nz
                    _ < 4 ^ rs.2.1.val * (4 ^ rs.2.1.val - 1) + 4 ^ rs.2.1.val := by omega
                    _ = 4 ^ rs.2.1.val * 4 ^ rs.2.1.val := hmul
                rw [dite_eq_left ⟨rfl, hloc1_lt⟩]
                have hstep := (ffOf rs.2.1.val hj1).run_step loc hloc_nz hloc_nend
                rw [hord] at hstep
                have hq2 := hqCell_sq rs it.1.property ⟨loc.val + 1, hloc1_lt⟩ desc.2.1
                dsimp only at hq2; rw [hstep] at hq2
                have hp_loc2 : qCell (.inl (π ⟨rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val) + (loc.val + 1), _⟩, desc.2.1)) =
                    (⟨(quadOrder (m - rs.2.1.val) rs.2.2).1.val * 4 ^ rs.2.1.val + ((ffOf rs.2.1.val hj1).mulγ ab.1).val, by rw [← hq2.1]; exact Fin.isLt _⟩,
                     ⟨(quadOrder (m - rs.2.1.val) rs.2.2).2.val * 4 ^ rs.2.1.val + ((ffOf rs.2.1.val hj1).mulγ ab.2).val, by rw [← hq2.2]; exact Fin.isLt _⟩) :=
                  Prod.ext (Fin.ext hq2.1) (Fin.ext hq2.2)
                dsimp only [rs, desc] at hp_loc2
                simp only [hnx, ↓reduceIte] at h2
                simp only [label, colour, hp_loc2]; exact h2
          · intro ab₁ _ ab₂ _ heq; exact (ffOf rs.2.1.val hj1).order.symm.injective heq
          · intro loc hloc
            obtain ⟨_, hact_loc, hedge_loc⟩ := mem_filter.mp hloc
            set ab := (ffOf rs.2.1.val hj1).order loc
            refine ⟨ab, mem_filter.mpr ⟨mem_univ _, hact_loc, ?_, ?_⟩, Equiv.symm_apply_apply _ _⟩
            · simp only [edgeInd, toEdge, mkBulkEdge, biUnion_insert, singleton_biUnion, union_subset_iff] at hedge_loc
              have hq1 := hqCell_sq rs it.1.property loc desc.1
              dsimp only at hq1
              have hp_loc1 : qCell (.inl (π ⟨rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val) + loc.val, _⟩, desc.1)) =
                  (⟨(quadOrder (m - rs.2.1.val) rs.2.2).1.val * 4 ^ rs.2.1.val + ab.1.val, by rw [← hq1.1]; exact Fin.isLt _⟩,
                   ⟨(quadOrder (m - rs.2.1.val) rs.2.2).2.val * 4 ^ rs.2.1.val + ab.2.val, by rw [← hq1.2]; exact Fin.isLt _⟩) :=
                Prod.ext (Fin.ext hq1.1) (Fin.ext hq1.2)
              dsimp only [rs, desc] at hp_loc1
              simpa only [label, colour, hp_loc1] using hedge_loc.1
            · simp only [edgeInd, toEdge, mkBulkEdge, biUnion_insert, singleton_biUnion, union_subset_iff] at hedge_loc
              cases hnx : desc.2.2.1
              · rw [dite_eq_right (by intro h; exact absurd (h.1.symm.trans hnx) (by decide))] at hedge_loc
                have hq1' := hqCell_sq rs it.1.property loc desc.2.1
                dsimp only at hq1'
                have hp_loc1' : qCell (.inl (π ⟨rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val) + loc.val, _⟩, desc.2.1)) =
                    (⟨(quadOrder (m - rs.2.1.val) rs.2.2).1.val * 4 ^ rs.2.1.val + ab.1.val, by rw [← hq1'.1]; exact Fin.isLt _⟩,
                     ⟨(quadOrder (m - rs.2.1.val) rs.2.2).2.val * 4 ^ rs.2.1.val + ab.2.val, by rw [← hq1'.2]; exact Fin.isLt _⟩) :=
                  Prod.ext (Fin.ext hq1'.1) (Fin.ext hq1'.2)
                dsimp only [rs, desc] at hp_loc1'
                simp only [Bool.false_eq_true, ↓reduceIte]
                simpa only [label, colour, hp_loc1'] using hedge_loc.2
              · have hmp := bulkDescs_mask_props rs.1 rs.2.1.val rs.2.2.val (f3Of _ hj1) (isEndOf _ hj1)
                  desc (List.get_mem _ it.2) ab.1 hact_loc
                have hloc_nz : loc.val < 4 ^ rs.2.1.val * (4 ^ rs.2.1.val - 1) := by
                  by_contra hge
                  have ha0 : ab.1.val = 0 := ((ffOf _ hj1).zero_row_iff loc).mpr (Nat.le_of_not_lt hge)
                  exact hmp.1 ha0
                have hloc_nend : loc.val % (4 ^ rs.2.1.val - 1) + 1 < 4 ^ rs.2.1.val - 1 := by
                  have hne_end : isEndOf rs.2.1.val hj1 ab.1 = false := hmp.2 hnx
                  have hMj_pos : 0 < 4 ^ rs.2.1.val - 1 := by
                    have : 4 ≤ 4 ^ rs.2.1.val := by
                      calc 4 = 4 ^ 1 := by norm_num
                        _ ≤ 4 ^ rs.2.1.val := Nat.pow_le_pow_right (by norm_num) hj1
                    omega
                  have hlt_m := Nat.mod_lt loc.val hMj_pos
                  by_contra hge
                  have heq_m : loc.val % (4 ^ rs.2.1.val - 1) + 1 = 4 ^ rs.2.1.val - 1 := by omega
                  have ht := (hisEnd_spec rs.2.1.val hj1 loc hloc_nz).mpr heq_m
                  change isEndOf rs.2.1.val hj1 ab.1 = true at ht
                  rw [hne_end] at ht; contradiction
                have hloc1_lt : loc.val + 1 < 4 ^ rs.2.1.val * 4 ^ rs.2.1.val := by
                  have h4ge2 : 2 ≤ 4 ^ rs.2.1.val := by
                    calc 2 ≤ 4 ^ 1 := by norm_num
                      _ ≤ 4 ^ rs.2.1.val := Nat.pow_le_pow_right (by norm_num) hj1
                  have hmul : 4 ^ rs.2.1.val * (4 ^ rs.2.1.val - 1) + 4 ^ rs.2.1.val =
                      4 ^ rs.2.1.val * 4 ^ rs.2.1.val := by
                    rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
                  calc loc.val + 1 ≤ 4 ^ rs.2.1.val * (4 ^ rs.2.1.val - 1) := hloc_nz
                    _ < 4 ^ rs.2.1.val * (4 ^ rs.2.1.val - 1) + 4 ^ rs.2.1.val := by omega
                    _ = 4 ^ rs.2.1.val * 4 ^ rs.2.1.val := hmul
                rw [dite_eq_left ⟨hnx, hloc1_lt⟩] at hedge_loc
                have hstep := (ffOf rs.2.1.val hj1).run_step loc hloc_nz hloc_nend
                have hq2 := hqCell_sq rs it.1.property ⟨loc.val + 1, hloc1_lt⟩ desc.2.1
                dsimp only at hq2; rw [hstep] at hq2
                have hp_loc2 : qCell (.inl (π ⟨rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val) + (loc.val + 1), _⟩, desc.2.1)) =
                    (⟨(quadOrder (m - rs.2.1.val) rs.2.2).1.val * 4 ^ rs.2.1.val + ((ffOf rs.2.1.val hj1).mulγ ab.1).val, by rw [← hq2.1]; exact Fin.isLt _⟩,
                     ⟨(quadOrder (m - rs.2.1.val) rs.2.2).2.val * 4 ^ rs.2.1.val + ((ffOf rs.2.1.val hj1).mulγ ab.2).val, by rw [← hq2.2]; exact Fin.isLt _⟩) :=
                  Prod.ext (Fin.ext hq2.1) (Fin.ext hq2.2)
                dsimp only [rs, desc] at hp_loc2
                simp only [↓reduceIte]
                simpa only [label, colour, hp_loc2] using hedge_loc.2
    obtain ⟨w_bulk, hw_bulk_fit, hw_bulk_val⟩ := hfold_bulk descItems
    -- Relate `∑ it ∈ descItems, itemCount it bg rg` to `∑ ed ∈ E_bulk, if edgeInd qCell ed bg rg then 1 else 0`
    have hbulk_sum_eq : ∀ bg rg,
        ((∑ it ∈ descItems, itemCount it bg rg : ℕ) : ZMod (2 ^ k)) =
        ∑ ed ∈ E_bulk, if edgeInd qCell ed bg rg then (1 : ZMod (2 ^ k)) else 0 := by
      intro bg rg
      have hcard_eq : ∑ it ∈ descItems, itemCount it bg rg =
          #{ed ∈ E_bulk | edgeInd qCell ed bg rg} := by
        have hact_eq : ∑ it ∈ descItems, itemCount it bg rg =
            #{x ∈ actIdx | edgeInd qCell (toEdge x) bg rg} := by
          rw [← card_sigma]
          refine card_bij (fun p _ => ⟨p.1.1, (p.1.2, p.2)⟩) ?_ ?_ ?_
          · rintro ⟨it, loc⟩ hp
            obtain ⟨_, hact, hedge⟩ := mem_filter.mp (mem_sigma.mp hp).2
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hact⟩, hedge⟩
          · rintro ⟨⟨rs₁, i₁⟩, loc₁⟩ _ ⟨⟨rs₂, i₂⟩, loc₂⟩ _ heq
            cases heq; rfl
          · rintro ⟨rs, ⟨i, loc⟩⟩ hx
            obtain ⟨hact, hedge⟩ := mem_filter.mp hx
            exact ⟨⟨⟨rs, i⟩, loc⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hact).2, hedge⟩⟩, rfl⟩
        rw [hact_eq]
        refine card_bij (fun x _ => toEdge x) ?_ ?_ ?_
        · intro x hx
          obtain ⟨hact, hedge⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨mem_image_of_mem _ hact, hedge⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          exact htoEdge_inj x₁ x₂ (mem_filter.mp (mem_filter.mp hx₁).1).2 (mem_filter.mp (mem_filter.mp hx₂).1).2 heq
        · intro ed hed
          obtain ⟨hedB, hedge⟩ := mem_filter.mp hed
          rcases mem_image.mp hedB with ⟨x, hx, rfl⟩
          exact ⟨x, mem_filter.mpr ⟨hx, hedge⟩, rfl⟩
      rw [hcard_eq, card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun ed _ => by split_ifs <;> simp
    -- Step 2: subtract `E_disp` under `qCell`, add `E_disp` under `cell`, add `E_rem` under `cell`
    have hE_disp_2 : ∀ ed ∈ E_disp, ed.card = 2 := fun ed hed => hprops.1 ed (hE_bulk_sub (mem_filter.mp hed).1)
    have hE_rem_2 : ∀ ed ∈ E_rem, ed.card = 2 := fun ed hed => hprops.1 ed (mem_sdiff.mp hed).1
    let U1 := U_in ∪ wordSet w_bulk
    have hU1 : ∀ c t x, Has U1 (mono (innerLabel m c t x)) := fun c t x => (hU_in c t x).mono subset_union_left
    have hk1 : 1 ≤ k := by dsimp only [k]; omega
    obtain ⟨w_sub, hw_sub_fit, hw_sub_val⟩ := accumEdgeSet_fits hk1 hU1 qCell E_disp hE_disp_2 false w_bulk
      (fun i => .inr (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
    let U2 := U1 ∪ wordSet w_sub
    have hU2 : ∀ c t x, Has U2 (mono (innerLabel m c t x)) := fun c t x => (hU1 c t x).mono subset_union_left
    obtain ⟨w_add1, hw_add1_fit, hw_add1_val⟩ := accumEdgeSet_fits hk1 hU2 cell E_disp hE_disp_2 true w_sub
      (fun i => .inr (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
    let U3 := U2 ∪ wordSet w_add1
    have hU3 : ∀ c t x, Has U3 (mono (innerLabel m c t x)) := fun c t x => (hU2 c t x).mono subset_union_left
    obtain ⟨w_tot, hw_tot_fit, hw_tot_val⟩ := accumEdgeSet_fits hk1 hU3 cell E_rem hE_rem_2 true w_add1
      (fun i => .inr (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
    -- Step 3: `wordNonZero_fits` + AND with `guard`
    let U4 := U3 ∪ wordSet w_tot
    obtain ⟨nzTab, hnz_fit, hnz_val⟩ := wordNonZero_fits (U := U4) w_tot
      (fun i => .inr (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
    have htot_count : ∀ bg rg, wordNat w_tot bg rg = #{ed ∈ G_hi | edgeInd cell ed bg rg} := by
      intro bg rg
      have hG_card_lt : G_hi.card < 2 ^ k := by
        have hG_le : G_hi.card ≤ 2 * n := by
          have h1 : G_hi.card ≤ n + n := by
            dsimp only [G_hi, cycleMatchingGraph]
            exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (by simp [n, b]))
              (card_image_le.trans (by simp [n, b])))
          omega
        have hn_le : n ≤ 4 * (4 ^ m * 4 ^ m) := by
          have hb6 : b ≤ 6 := by dsimp only [b]; cases η <;> simp
          dsimp only [n]; omega
        have h2k : 2 ^ k = 16 * (4 ^ m * 4 ^ m * 4 ^ m) := by
          dsimp only [k]
          rw [pow_add, show 2 ^ 4 = 16 by norm_num, show 6 * m = 2 * m + 2 * m + 2 * m by ring,
            pow_add, pow_add, ← four_pow_eq_two_pow]; ring
        have h4m_pos : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
        nlinarith
      have hcnt_lt : #{ed ∈ G_hi | edgeInd cell ed bg rg} < 2 ^ k :=
        lt_of_le_of_lt (card_filter_le _ _) hG_card_lt
      have hz_eq : wordZMod w_tot bg rg = (#{ed ∈ G_hi | edgeInd cell ed bg rg} : ZMod (2 ^ k)) := by
        rw [hw_tot_val, hw_add1_val, hw_sub_val, hw_bulk_val, hbulk_sum_eq]
        simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul]
        have hbulk_split :
            (∑ ed ∈ E_bulk, if edgeInd qCell ed bg rg then (1 : ZMod (2 ^ k)) else 0) +
            -(∑ ed ∈ E_disp, if edgeInd qCell ed bg rg then (1 : ZMod (2 ^ k)) else 0) +
            (∑ ed ∈ E_disp, if edgeInd cell ed bg rg then (1 : ZMod (2 ^ k)) else 0) =
            ∑ ed ∈ E_bulk, if edgeInd cell ed bg rg then (1 : ZMod (2 ^ k)) else 0 := by
          have h1 : E_bulk = (E_bulk \ E_disp) ∪ E_disp := (sdiff_union_of_subset (filter_subset _ _)).symm
          have hdj : Disjoint (E_bulk \ E_disp) E_disp := sdiff_disjoint
          have hagree : ∑ ed ∈ E_bulk \ E_disp, (if edgeInd qCell ed bg rg then (1 : ZMod (2 ^ k)) else 0) =
              ∑ ed ∈ E_bulk \ E_disp, (if edgeInd cell ed bg rg then (1 : ZMod (2 ^ k)) else 0) := by
            refine Finset.sum_congr rfl fun ed hed => ?_
            have hnd : ¬ ∃ v ∈ ed, cell v ≠ qCell v := fun h =>
              (mem_sdiff.mp hed).2 (mem_filter.mpr ⟨(mem_sdiff.mp hed).1, h⟩)
            push Not at hnd
            have heq_ind : edgeInd qCell ed bg rg ↔ edgeInd cell ed bg rg := by
              simp only [edgeInd]
              have : ed.biUnion (label qCell) = ed.biUnion (label cell) := by
                refine biUnion_congr rfl fun v hv => ?_
                simp only [label, hnd v hv]
              rw [this]
            simp only [heq_ind]
          conv_lhs => rw [h1, sum_union hdj]
          conv_rhs => rw [h1, sum_union hdj]
          rw [hagree]; ring
        rw [hbulk_split]
        have hG_split : G_hi = E_bulk ∪ E_rem := (union_sdiff_of_subset hE_bulk_sub).symm
        have hG_dj : Disjoint E_bulk E_rem := disjoint_sdiff
        rw [card_filter, Nat.cast_sum, hG_split, sum_union hG_dj]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp)
          (Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp)
      have hmod : wordNat w_tot bg rg % 2 ^ k = #{ed ∈ G_hi | edgeInd cell ed bg rg} % 2 ^ k := by
        have := congrArg ZMod.val hz_eq
        simpa only [wordZMod, ZMod.val_natCast] using this
      rwa [Nat.mod_eq_of_lt (wordNat_lt w_tot bg rg), Nat.mod_eq_of_lt hcnt_lt] at hmod
    have hfinal_eq : edgeOr (label cell) G_hi = both (guard (GridBit m)) nzTab := by
      funext bg rg; apply propext
      simp only [edgeOr, both, guard, hnz_val, htot_count]
      rw [Finset.card_ne_zero]
      constructor
      · intro ⟨hbg, ed, hedG, hsub⟩
        exact ⟨hbg, ed, mem_filter.mpr ⟨hedG, by dsimp only [edgeInd]; convert hsub⟩⟩
      · intro ⟨hbg, ed, hed⟩
        obtain ⟨hedG, hsub⟩ := mem_filter.mp hed
        exact ⟨hbg, ed, hedG, by dsimp only [edgeInd] at hsub; convert hsub⟩
    have hfinal_step : FitsExt (U4 ∪ {nzTab}) {edgeOr (label cell) G_hi} 1 :=
      FitsExt.step (hfinal_eq ▸ .conj (.inl (.inl rfl)) (.inr (mem_union_right _ (mem_singleton_self _))))
    -- Chain all `FitsExt` steps and bound the total gate count!
    have hc1 := FitsExt.trans hU_in_fit (hw_bulk_fit.mono_base (by simp))
    have hc2 := FitsExt.trans hc1 (hw_sub_fit.mono_base (by simp [U1]))
    have hc3 := FitsExt.trans hc2 (hw_add1_fit.mono_base (by simp [U2, U1, union_assoc]))
    have hc4 := FitsExt.trans hc3 (hw_tot_fit.mono_base (by simp [U3, U2, U1, union_assoc]))
    have hc5 := FitsExt.trans hc4 (hnz_fit.mono_base (by simp [U4, U3, U2, U1, union_assoc]))
    have hchain := FitsExt.trans' hc5 (hfinal_step.mono_base (by simp [U4, U3, U2, U1, union_assoc]))
    have hbulk_gates :
        ∑ it ∈ descItems, (4 ^ it.1.val.2.1.val * (24 * k ^ 2 + (72 * it.1.val.2.1.val + 19) * k +
          12 * it.1.val.2.1.val + 15) + 11 * k + 12) ≤ 2800000 * 4 ^ m * (m + 1) ^ 2 := by
      have hk_le : k ≤ 6 * (m + 1) := by dsimp only [k]; omega
      have hper_it : ∀ it ∈ descItems,
          4 ^ it.1.val.2.1.val * (24 * k ^ 2 + (72 * it.1.val.2.1.val + 19) * k +
            12 * it.1.val.2.1.val + 15) + 11 * k + 12 ≤ 1550 * 4 ^ it.1.val.2.1.val * (m + 1) ^ 2 := by
        intro it _
        have hjm : it.1.val.2.1.val ≤ m := by omega
        have h4pos : 1 ≤ 4 ^ it.1.val.2.1.val := Nat.one_le_pow _ 4 (by norm_num)
        have h1 : 24 * k ^ 2 + (72 * it.1.val.2.1.val + 19) * k + 12 * it.1.val.2.1.val + 15 + 11 * k + 12 ≤
            1550 * (m + 1) ^ 2 := by nlinarith
        nlinarith
      calc ∑ it ∈ descItems, _
          ≤ ∑ it ∈ descItems, 1550 * 4 ^ it.1.val.2.1.val * (m + 1) ^ 2 := Finset.sum_le_sum hper_it
        _ = ∑ rs ∈ S_big.attach, ∑ _i : Fin (bulkDescs rs.val.1 rs.val.2.1.val rs.val.2.2.val
              (f3Of _ (mem_filter.mp rs.property).2) (isEndOf _ (mem_filter.mp rs.property).2)).length,
              1550 * 4 ^ rs.val.2.1.val * (m + 1) ^ 2 := by
            rw [Fintype.sum_sigma]
            refine Finset.sum_congr rfl fun rs _ => rfl
        _ ≤ ∑ rs ∈ S_big.attach, 10 * (1550 * 4 ^ rs.val.2.1.val * (m + 1) ^ 2) := by
            refine Finset.sum_le_sum fun rs _ => ?_
            simp only [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
            exact Nat.mul_le_mul_right _ (bulkDescs_length_le _ _ _ _ _)
        _ = ∑ rs ∈ S_big, 15500 * 4 ^ rs.2.1.val * (m + 1) ^ 2 := by
            rw [← Finset.sum_attach S_big]; refine Finset.sum_congr rfl fun rs _ => by ring
        _ = ∑ j ∈ Icc 1 m, ∑ rs ∈ S_big.filter (fun rs => rs.2.1.val = j), 15500 * 4 ^ rs.2.1.val * (m + 1) ^ 2 := by
            rw [← Finset.sum_biUnion]
            · congr 1; ext rs
              simp only [mem_biUnion, mem_Icc, mem_filter, S_big]
              constructor
              · intro ⟨ha, hj⟩; exact ⟨rs.2.1.val, ⟨hj, by omega⟩, ⟨ha, hj⟩, rfl⟩
              · rintro ⟨_, _, ⟨ha, hj⟩, _⟩; exact ⟨ha, hj⟩
            · intro j₁ _ j₂ _ hne
              exact disjoint_left.mpr fun rs h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
        _ ≤ ∑ j ∈ Icc 1 m, 90 * (15500 * 4 ^ j * (m + 1) ^ 2) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_lt : j < m + 1 := by have := (mem_Icc.mp hj).2; omega
            calc ∑ rs ∈ S_big.filter (fun rs => rs.2.1.val = j), 15500 * 4 ^ rs.2.1.val * (m + 1) ^ 2
                = ∑ _rs ∈ S_big.filter (fun rs => rs.2.1.val = j), 15500 * 4 ^ j * (m + 1) ^ 2 :=
                  Finset.sum_congr rfl fun rs hrs => by rw [(mem_filter.mp hrs).2]
              _ = #{rs ∈ S_big | rs.2.1.val = j} * (15500 * 4 ^ j * (m + 1) ^ 2) := by simp
              _ ≤ 90 * (15500 * 4 ^ j * (m + 1) ^ 2) := by
                  apply Nat.mul_le_mul_right
                  calc #{rs ∈ S_big | rs.2.1.val = j}
                      ≤ #{rs ∈ allSqs | rs.2.1 = ⟨j, hj_lt⟩} := card_le_card fun rs hrs => by
                        obtain ⟨hbig, hjeq⟩ := mem_filter.mp hrs
                        exact mem_filter.mpr ⟨(mem_filter.mp hbig).1, Fin.ext hjeq⟩
                    _ ≤ 90 := hall_cnt ⟨j, hj_lt⟩
        _ = 1395000 * (∑ j ∈ Icc 1 m, 4 ^ j) * (m + 1) ^ 2 := by
            rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ 1395000 * (2 * 4 ^ m) * (m + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (sum_four_pow_le m))
        _ ≤ 2800000 * 4 ^ m * (m + 1) ^ 2 := by nlinarith
    have htotal_le :
        6144 * 4 ^ m +
        (2 + ∑ it ∈ descItems, (4 ^ it.1.val.2.1.val * (24 * k ^ 2 + (72 * it.1.val.2.1.val + 19) * k +
          12 * it.1.val.2.1.val + 15) + 11 * k + 12)) +
        E_disp.card * (12 * k + 9) +
        E_disp.card * (12 * k + 9) +
        E_rem.card * (12 * k + 9) +
        (k + 2) + 1 ≤
        3500000 * 4 ^ m * (m + 1) ^ 2 := by
      have h4m_pos : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
      have hm1_pos : 1 ≤ (m + 1) ^ 2 := by nlinarith
      have h12k : 12 * k + 9 ≤ 81 * (m + 1) ^ 2 := by dsimp only [k]; nlinarith
      have hd1 : E_disp.card * (12 * k + 9) ≤ 48 * 4 ^ m * (81 * (m + 1) ^ 2) :=
        Nat.mul_le_mul hE_disp_card h12k
      have hr1 : E_rem.card * (12 * k + 9) ≤ 4500 * 4 ^ m * (81 * (m + 1) ^ 2) :=
        Nat.mul_le_mul hE_rem_card h12k
      have hk3 : k + 5 ≤ 11 * (m + 1) ^ 2 := by dsimp only [k]; nlinarith
      nlinarith
    exact (hchain.mono_len htotal_le).to_fits
  exact ⟨G_hi, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1, hprops.2.2.2.2,
    hfits, maskTable_fits hfits⟩

/-- **Theorem 11 (Adjacent-cover OR reversal).**
    For every `m ≥ 2`, `η : Bool`, and `r` with `4 * 4^m ≤ r` and `r + 6 ≤ 4^m * 4^m`
    (so `n = 4*r + (if η then 6 else 0)` and `4^m = Θ(√n)`), assuming the input-length fit
    `2 * |GridBit m| + 1 + 2 * n ≤ 4 * n`, there exists a fixed XOR-grid vertex label assignment
    `cell : Vertex r η → Grid m` (independent of `d`) such that:
    1. `ValidCells cell`, `Sep2 (label cell)`, and the auxiliary dictionary `auxGrid cell`
       satisfies `Dictionary (label cell) (auxGrid cell)` with
       `(auxGrid cell).card ≤ 2 * n + 6144 * 4^m`.
    2. Both `edgeOr (label cell)` and `maskedEdgeOr (label cell)` recover any simple properly
       4-coloured graph (`edgeOr_injective`, `maskedEdgeOr_injective`), and `maskedEdgeOr` has
       all `2^|GridBit m|` bit-mask cofactors (`maskedEdgeOr_cofactor`).
    3. For every simple graph `G`, the joint cost of `{U_e : e ∈ G}` equals `minCover G`
       (`joint_cost_sep2`), and any cover `C` of `G` yields single-output circuits of size
       `|G| + |C| + |auxGrid cell| + 1` for `edgeOr` (`edgeOr_fits_joint`) and
       `+ |GridBit m|` for `maskedEdgeOr` (`maskTable_fits`).
    4. For every `0 ≤ d < n / 6`, letting `k = 2*r + (if η then 3 else 0) + d`:
       - *(Upper bound at `k + 1`)*: there exists a connected simple cubic properly-4-coloured
         graph `G_hi` of exact cover size `k + 1` whose `edgeOr` has circuit size at most
         `3500000 * 4^m * (m + 1)^2` and whose `maskedEdgeOr` has circuit size at most
         `3500000 * 4^m * (m + 1)^2 + |GridBit m|`.
       - *(Lower tail at `k`)*: every `G ∈ familyY r η d` is a connected simple cubic
         properly-4-coloured graph of exact cover size `k`, and for every threshold
         `s ≤ B_bound n d - 80082 * n / log₂ n`, the fraction of `G ∈ familyY r η d` with
         `Fits {edgeOr (label cell) G} s ∨ Fits {maskedEdgeOr (label cell) G} s` is at most
         `2 ^ (-n)`. -/
theorem theorem_11_adjacent_reversal {r m : ℕ} {η : Bool}
    (hm : 2 ≤ m) (hr_lo : 4 * 4 ^ m ≤ r) (hr_hi : r + 6 ≤ 4 ^ m * 4 ^ m)
    (hm_fit : 2 * Fintype.card (GridBit m) + 1 + 2 * (4 * r + if η then 6 else 0) ≤
      4 * (4 * r + if η then 6 else 0)) :
    let n := 4 * r + if η then 6 else 0
    ∃ cell : Vertex r η → Grid m,
      ValidCells cell ∧
      Sep2 (label cell) ∧
      Dictionary (label cell) (auxGrid cell) ∧
      (auxGrid cell).card ≤ 2 * n + 6144 * 4 ^ m ∧
      (∀ G₁ G₂ : Finset (Finset (Vertex r η)),
        Graph G₁ → Proper G₁ → Graph G₂ → Proper G₂ →
        edgeOr (label cell) G₁ = edgeOr (label cell) G₂ → G₁ = G₂) ∧
      (∀ G₁ G₂ : Finset (Finset (Vertex r η)),
        Graph G₁ → Proper G₁ → Graph G₂ → Proper G₂ →
        maskedEdgeOr (label cell) G₁ = maskedEdgeOr (label cell) G₂ → G₁ = G₂) ∧
      (∀ (G : Finset (Finset (Vertex r η))),
        Graph G → Proper G → ∀ e ∈ G, ∀ b X,
        maskedEdgeOr (label cell) G b
          (X.image (Sum.inl (β := GridBit m)) ∪ (e.biUnion (label cell)).image (Sum.inr (α := GridBit m))) ↔
          edge (label cell) e b X) ∧
      (∀ (G : Finset (Finset (Vertex r η))) (s : ℕ),
        Graph G → Proper G →
        (Fits (targets (label cell) (auxGrid cell) G) s ↔
          ∃ C : Finset (Vertex r η), Cover G C ∧ (auxGrid cell).card + G.card + C.card ≤ s)) ∧
      (∀ (d : ℕ), d < n / 6 →
        let k := 2 * r + (if η then 3 else 0) + d
        (∃ G_hi : Finset (Finset (Vertex r η)),
          Graph G_hi ∧ Prism.Connected G_hi ∧ Proper G_hi ∧
          (∀ v : Vertex r η, #{e ∈ G_hi | v ∈ e} = 3) ∧
          ExactCover G_hi (k + 1) ∧
          Fits {edgeOr (label cell) G_hi} (3500000 * 4 ^ m * (m + 1) ^ 2) ∧
          Fits {maskedEdgeOr (label cell) G_hi}
            (3500000 * 4 ^ m * (m + 1) ^ 2 + Fintype.card (GridBit m))) ∧
        (∀ G ∈ familyY r η d,
          Graph G ∧ Prism.Connected G ∧ Proper G ∧
          (∀ v : Vertex r η, #{e ∈ G | v ∈ e} = 3) ∧ ExactCover G k) ∧
        (∀ (s : ℕ),
          (s : ℝ) ≤ B_bound n d - 80082 * (n : ℝ) / Real.logb 2 (n : ℝ) →
          let Y := familyY r η d
          let Bad := Y.filter fun G =>
            Fits {edgeOr (label cell) G} s ∨ Fits {maskedEdgeOr (label cell) G} s
          (Bad.card : ℝ) ≤ (Y.card : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))) := by
  have hr4 : 4 ≤ r := by
    have : 4 ≤ 4 ^ m := by
      calc 4 ≤ 4 ^ 2 := by norm_num
        _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  obtain ⟨cell, hvalid, _, hblk, hdisp⟩ := exists_cheapCells (η := η) hm hr_lo hr_hi
  have hsep : Sep2 (label cell) := label_sep2 hvalid
  have hdict : Dictionary (label cell) (auxGrid cell) := auxGrid_dictionary (by omega) cell
  have haux_card : (auxGrid cell).card ≤ 2 * (4 * r + if η then 6 else 0) + 6144 * 4 ^ m := by
    have := auxGrid_card_le (by omega) cell
    rwa [card_vertex r η] at this
  refine ⟨cell, hvalid, hsep, hdict, haux_card,
    fun _ _ h1 h2 h3 h4 => edgeOr_injective hsep h1 h2 h3 h4,
    fun _ _ h1 h2 h3 h4 => maskedEdgeOr_injective hsep h1 h2 h3 h4,
    fun G hG hP e he b X => by convert maskedEdgeOr_cofactor hsep hG hP he b X,
    fun G s hG hP => joint_cost_sep2 hsep hG hP hdict s,
    fun d hd => ⟨cheap_edgeOr_fits hm hr_lo hr_hi hd cell hblk hdisp,
      fun G hG => (mem_filter.mp hG).2,
      fun s hs => adjacent_lower_tail hr4 hd hm_fit cell hvalid s hs⟩⟩

end
end Multi.AdjacentReversal
