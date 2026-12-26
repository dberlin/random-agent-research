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

theorem code_card_ge {n : ℕ} (x : Fin n) : 4 ≤ (code n x).card := by
  let w := Greedy.build (Nat.log 2 n + 1) n (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hsub : (univ : Finset (Fin (4 * (Nat.log 2 n + 1)))).image (fun i => (i, w x i)) ⊆
      code n x := by
    intro p hp
    rcases mem_image.mp hp with ⟨i, _, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, rfl⟩
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ (fun _ _ h => by injection h), card_univ, Fintype.card_fin] at hcard
  omega

theorem innerLabel_card_ge {m : ℕ} (c : Fin 4) (t : Fin 3) (x : Fin (4 ^ m)) :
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

theorem innerDict_spec {m : ℕ} (hm : 1 ≤ m) :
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

end
end Multi.AdjacentReversal
