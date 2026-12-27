module

public import Thm6B_Gen
public import Thm6_Core

/-!
# Theorem 6, linear layers: blocks of three XOR layers

A `Blk` is a three-layer XOR circuit given by source lists: gate `i` of layer `1` reads
layer-`0` gates `s1 i` (global indices), gate `i` of layer `2` reads the block's layer-1
gates `s2 i`, and so on. `Blk.par` places two blocks side by side (the second one's
indices shifted); `Blk.toNet` turns a block into the layers `0..3` of a `Net`.
`genBlk D ι` is the block of a generic map `D` whose inputs are the layer-0 gates `ι`;
its gates compute `z1`, `od`, `row` (`genBlk_v1`, `genBlk_v2`, `genBlk_v3`).
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace Thm6B

open Finset Thm6

noncomputable section

theorem countP_eq_sum {β : Type} (L : List β) (P : β → Bool) :
    L.countP P = (L.map fun i => if P i = true then 1 else 0).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.countP_cons, List.map_cons, List.sum_cons, ih]
    split_ifs <;> simp [add_comm]

theorem countP_finRange (m : ℕ) (P : Fin m → Bool) :
    (List.finRange m).countP P = (univ.filter fun i => P i = true).card := by
  rw [countP_eq_sum, card_filter, ← Fin.sum_univ_def]

theorem xorL_eq {β : Type} (L : List β) (z : β → Bool) :
    xorL (L.map z) = decide (L.countP z % 2 = 1) :=
  (countP_parity L z).symm

/-- Three XOR layers given by source lists. -/
structure Blk : Type where
  w1 : ℕ
  w2 : ℕ
  w3 : ℕ
  s1 : ℕ → List ℕ
  s2 : ℕ → List ℕ
  s3 : ℕ → List ℕ

namespace Blk

variable (A B : Blk)

def v1 (z0 : ℕ → Bool) (i : ℕ) : Bool := xorL ((A.s1 i).map z0)

def v2 (z0 : ℕ → Bool) (i : ℕ) : Bool := xorL ((A.s2 i).map (A.v1 z0))

def v3 (z0 : ℕ → Bool) (i : ℕ) : Bool := xorL ((A.s3 i).map (A.v2 z0))

/-- Sources lie in the previous layer. -/
structure WF (w0 : ℕ) : Prop where
  h1 : ∀ i < A.w1, ∀ s ∈ A.s1 i, s < w0
  h2 : ∀ i < A.w2, ∀ s ∈ A.s2 i, s < A.w1
  h3 : ∀ i < A.w3, ∀ s ∈ A.s3 i, s < A.w2

/-- The wires of the three layers. -/
def wires : ℕ :=
  (∑ i ∈ range A.w1, (A.s1 i).length) + (∑ i ∈ range A.w2, (A.s2 i).length) +
    ∑ i ∈ range A.w3, (A.s3 i).length

/-- Two blocks side by side. -/
def par : Blk where
  w1 := A.w1 + B.w1
  w2 := A.w2 + B.w2
  w3 := A.w3 + B.w3
  s1 i := if i < A.w1 then A.s1 i else B.s1 (i - A.w1)
  s2 i := if i < A.w2 then A.s2 i else (B.s2 (i - A.w2)).map (A.w1 + ·)
  s3 i := if i < A.w3 then A.s3 i else (B.s3 (i - A.w3)).map (A.w2 + ·)

theorem par_v1_left (z0 : ℕ → Bool) {i : ℕ} (hi : i < A.w1) : (A.par B).v1 z0 i = A.v1 z0 i := by
  simp [v1, par, hi]

theorem par_v1_right (z0 : ℕ → Bool) (i : ℕ) : (A.par B).v1 z0 (A.w1 + i) = B.v1 z0 i := by
  simp [v1, par]

theorem par_v2_left {w0 : ℕ} (hA : A.WF w0) (z0 : ℕ → Bool) {i : ℕ} (hi : i < A.w2) :
    (A.par B).v2 z0 i = A.v2 z0 i := by
  unfold v2
  have : (A.par B).s2 i = A.s2 i := by simp [par, hi]
  rw [this]
  congr 1
  exact List.map_congr_left fun s hs => A.par_v1_left B z0 (hA.h2 i hi s hs)

theorem par_v2_right (z0 : ℕ → Bool) (i : ℕ) :
    (A.par B).v2 z0 (A.w2 + i) = B.v2 z0 i := by
  unfold v2
  have : (A.par B).s2 (A.w2 + i) = (B.s2 i).map (A.w1 + ·) := by simp [par]
  rw [this, List.map_map]
  congr 1
  exact List.map_congr_left fun s _ => A.par_v1_right B z0 s

theorem par_v3_left {w0 : ℕ} (hA : A.WF w0) (z0 : ℕ → Bool) {i : ℕ} (hi : i < A.w3) :
    (A.par B).v3 z0 i = A.v3 z0 i := by
  unfold v3
  have : (A.par B).s3 i = A.s3 i := by simp [par, hi]
  rw [this]
  congr 1
  exact List.map_congr_left fun s hs => A.par_v2_left B hA z0 (hA.h3 i hi s hs)

theorem par_v3_right (z0 : ℕ → Bool) (i : ℕ) :
    (A.par B).v3 z0 (A.w3 + i) = B.v3 z0 i := by
  unfold v3
  have : (A.par B).s3 (A.w3 + i) = (B.s3 i).map (A.w2 + ·) := by simp [par]
  rw [this, List.map_map]
  congr 1
  exact List.map_congr_left fun s _ => A.par_v2_right B z0 s

theorem par_WF {w0 : ℕ} (hA : A.WF w0) (hB : B.WF w0) : (A.par B).WF w0 where
  h1 := by
    intro i hi s hs
    simp only [par] at hi hs
    split_ifs at hs with h
    · exact hA.h1 i h s hs
    · exact hB.h1 (i - A.w1) (by omega) s hs
  h2 := by
    intro i hi s hs
    simp only [par] at hi hs ⊢
    split_ifs at hs with h
    · have := hA.h2 i h s hs
      omega
    · rw [List.mem_map] at hs
      obtain ⟨s', hs', rfl⟩ := hs
      have := hB.h2 (i - A.w2) (by omega) s' hs'
      omega
  h3 := by
    intro i hi s hs
    simp only [par] at hi hs ⊢
    split_ifs at hs with h
    · have := hA.h3 i h s hs
      omega
    · rw [List.mem_map] at hs
      obtain ⟨s', hs', rfl⟩ := hs
      have := hB.h3 (i - A.w3) (by omega) s' hs'
      omega

theorem par_wires : (A.par B).wires = A.wires + B.wires := by
  unfold wires par
  simp only
  rw [sum_range_add, sum_range_add, sum_range_add]
  have e1 : (∑ i ∈ range A.w1, (if i < A.w1 then A.s1 i else B.s1 (i - A.w1)).length) =
      ∑ i ∈ range A.w1, (A.s1 i).length :=
    sum_congr rfl fun i hi => by simp only [mem_range.mp hi, ↓reduceIte]
  have e2 : (∑ i ∈ range A.w2, (if i < A.w2 then A.s2 i else
      (B.s2 (i - A.w2)).map (A.w1 + ·)).length) = ∑ i ∈ range A.w2, (A.s2 i).length :=
    sum_congr rfl fun i hi => by simp only [mem_range.mp hi, ↓reduceIte]
  have e3 : (∑ i ∈ range A.w3, (if i < A.w3 then A.s3 i else
      (B.s3 (i - A.w3)).map (A.w2 + ·)).length) = ∑ i ∈ range A.w3, (A.s3 i).length :=
    sum_congr rfl fun i hi => by simp only [mem_range.mp hi, ↓reduceIte]
  rw [e1, e2, e3]
  simp only [show ∀ i, ¬ (A.w1 + i < A.w1) from fun i => by omega,
    show ∀ i, ¬ (A.w2 + i < A.w2) from fun i => by omega,
    show ∀ i, ¬ (A.w3 + i < A.w3) from fun i => by omega, ↓reduceIte, Nat.add_sub_cancel_left,
    List.length_map]
  ring

/-- Gates that depend only on layer-0 values related by `r`. -/
def Resp (r : (ℕ → Bool) → (ℕ → Bool) → Prop) : Prop :=
  ∀ z z', r z z' → (∀ i < A.w1, A.v1 z i = A.v1 z' i) ∧ (∀ i < A.w2, A.v2 z i = A.v2 z' i) ∧
    (∀ i < A.w3, A.v3 z i = A.v3 z' i)

theorem par_resp {w0 : ℕ} (hA : A.WF w0) (r : (ℕ → Bool) → (ℕ → Bool) → Prop)
    (hrA : A.Resp r) (hrB : B.Resp r) : (A.par B).Resp r := by
  intro z z' hz
  obtain ⟨a1, a2, a3⟩ := hrA z z' hz
  obtain ⟨b1, b2, b3⟩ := hrB z z' hz
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · by_cases h : i < A.w1
    · rw [A.par_v1_left B z h, A.par_v1_left B z' h, a1 i h]
    · obtain ⟨k, rfl⟩ : ∃ k, i = A.w1 + k := ⟨i - A.w1, by omega⟩
      rw [A.par_v1_right, A.par_v1_right, b1 k (by simp [par] at hi; omega)]
  · by_cases h : i < A.w2
    · rw [A.par_v2_left B hA z h, A.par_v2_left B hA z' h, a2 i h]
    · obtain ⟨k, rfl⟩ : ∃ k, i = A.w2 + k := ⟨i - A.w2, by omega⟩
      have hk : k < B.w2 := by simp [par] at hi; omega
      rw [A.par_v2_right B z k, A.par_v2_right B z' k, b2 k hk]
  · by_cases h : i < A.w3
    · rw [A.par_v3_left B hA z h, A.par_v3_left B hA z' h, a3 i h]
    · obtain ⟨k, rfl⟩ : ∃ k, i = A.w3 + k := ⟨i - A.w3, by omega⟩
      have hk : k < B.w3 := by simp [par] at hi; omega
      rw [A.par_v3_right B z k, A.par_v3_right B z' k, b3 k hk]

/-- A two-sided classification of all gates. -/
def Typed2 (rA rT : (ℕ → Bool) → (ℕ → Bool) → Prop) : Prop :=
  (∀ i < A.w1, (∀ z z', rA z z' → A.v1 z i = A.v1 z' i) ∨ (∀ z z', rT z z' → A.v1 z i = A.v1 z' i)) ∧
  (∀ i < A.w2, (∀ z z', rA z z' → A.v2 z i = A.v2 z' i) ∨ (∀ z z', rT z z' → A.v2 z i = A.v2 z' i)) ∧
  (∀ i < A.w3, (∀ z z', rA z z' → A.v3 z i = A.v3 z' i) ∨ (∀ z z', rT z z' → A.v3 z i = A.v3 z' i))

theorem par_typed2 {w0 : ℕ} (hA : A.WF w0)
    (rA rT : (ℕ → Bool) → (ℕ → Bool) → Prop) (hrA : A.Resp rA) (hrB : B.Resp rT) :
    (A.par B).Typed2 rA rT := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · by_cases h : i < A.w1
    · left
      intro z z' hz
      rw [A.par_v1_left B z h, A.par_v1_left B z' h]
      exact (hrA z z' hz).1 i h
    · right
      obtain ⟨k, rfl⟩ : ∃ k, i = A.w1 + k := ⟨i - A.w1, by omega⟩
      have hk : k < B.w1 := by simp [par] at hi; omega
      intro z z' hz
      rw [A.par_v1_right, A.par_v1_right]
      exact (hrB z z' hz).1 k hk
  · by_cases h : i < A.w2
    · left
      intro z z' hz
      rw [A.par_v2_left B hA z h, A.par_v2_left B hA z' h]
      exact (hrA z z' hz).2.1 i h
    · right
      obtain ⟨k, rfl⟩ : ∃ k, i = A.w2 + k := ⟨i - A.w2, by omega⟩
      have hk : k < B.w2 := by simp [par] at hi; omega
      intro z z' hz
      rw [A.par_v2_right B z k, A.par_v2_right B z' k]
      exact (hrB z z' hz).2.1 k hk
  · by_cases h : i < A.w3
    · left
      intro z z' hz
      rw [A.par_v3_left B hA z h, A.par_v3_left B hA z' h]
      exact (hrA z z' hz).2.2 i h
    · right
      obtain ⟨k, rfl⟩ : ∃ k, i = A.w3 + k := ⟨i - A.w3, by omega⟩
      have hk : k < B.w3 := by simp [par] at hi; omega
      intro z z' hz
      rw [A.par_v3_right B z k, A.par_v3_right B z' k]
      exact (hrB z z' hz).2.2 k hk

/-- The layers `0..3` of a net (no ANDs). -/
def toNet {b B : ℕ} (w0 : ℕ) (var : ℕ → Var b B) : Net b B where
  width j := if j = 0 then w0 else if j = 1 then A.w1 else if j = 2 then A.w2 else
    if j = 3 then A.w3 else 0
  var := var
  src j := if j = 1 then A.s1 else if j = 2 then A.s2 else if j = 3 then A.s3 else fun _ => []

variable {b B : ℕ}

theorem toNet_val1 (w0 : ℕ) (var : ℕ → Var b B) (x : LookupInput b B) (i : ℕ) :
    (A.toNet w0 var).val x 1 i = A.v1 (fun s => (var s).val x) i := by
  rw [Net.val_xor _ x (by norm_num : (0 : ℕ) ≠ 3)]
  have hs : (A.toNet w0 var).srcs (0 + 1) i = A.s1 i := by simp [Net.srcs, toNet]
  rw [hs, v1]
  rfl

theorem toNet_val2 (w0 : ℕ) (var : ℕ → Var b B) (x : LookupInput b B) (i : ℕ) :
    (A.toNet w0 var).val x 2 i = A.v2 (fun s => (var s).val x) i := by
  rw [Net.val_xor _ x (by norm_num : (1 : ℕ) ≠ 3)]
  have : (A.toNet w0 var).srcs (1 + 1) i = A.s2 i := by simp [Net.srcs, toNet]
  rw [this, v2]
  congr 1

theorem toNet_val3 (w0 : ℕ) (var : ℕ → Var b B) (x : LookupInput b B) (i : ℕ) :
    (A.toNet w0 var).val x 3 i = A.v3 (fun s => (var s).val x) i := by
  rw [Net.val_xor _ x (by norm_num : (2 : ℕ) ≠ 3)]
  have : (A.toNet w0 var).srcs (2 + 1) i = A.s3 i := by simp [Net.srcs, toNet]
  rw [this, v3]
  congr 1

theorem toNet_lowWires (w0 : ℕ) (var : ℕ → Var b B) :
    (A.toNet w0 var).lowWires = w0 + A.wires := by
  unfold Net.lowWires wires
  have hI : Icc 1 3 = {1, 2, 3} := by decide
  rw [hI, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp [toNet]
  ring

end Blk

/-! ### The block of a generic map -/

variable {n a eLo S R : ℕ}

/-- Flat index of a second-layer gate. -/
def flat (i : Fin S) (g : Fin (gG a eLo S i)) : ℕ := (finSigmaFinEquiv ⟨i, g⟩ : ℕ)

theorem flat_lt (i : Fin S) (g : Fin (gG a eLo S i)) : flat i g < ∑ i, gG a eLo S i :=
  (finSigmaFinEquiv ⟨i, g⟩).2

/-- The layer-1 sources of position `q`: input `ι a` once for each draw of `a` at `q`. -/
def src1 (D : GenData n a eLo S R) (ι : Fin n → ℕ) (q : Fin (2 ^ a)) : List ℕ :=
  (List.finRange n).flatMap fun c =>
    List.replicate (univ.filter fun d => D.f1 c d = q).card (ι c)

/-- The layer-2 sources of a gate. -/
def src2 (D : GenData n a eLo S R) (i : Fin S) (g : Fin (gG a eLo S i)) : List ℕ :=
  (List.finRange (2 ^ (a - (eLo + i) - 1))).map fun k => (D.f2 i g k : ℕ)

/-- The layer-3 sources of a row. -/
def src3 (D : GenData n a eLo S R) (p : Fin (2 ^ a)) : List ℕ :=
  (List.finRange R).flatMap fun r => (List.finRange S).flatMap fun i =>
    if (D.f3 p r i).2 = true then [flat i (D.f3 p r i).1] else []

/-- The block of a generic map with inputs at the layer-0 indices `ι`. -/
def genBlk (D : GenData n a eLo S R) (ι : Fin n → ℕ) : Blk where
  w1 := 2 ^ a
  w2 := ∑ i, gG a eLo S i
  w3 := 2 ^ a
  s1 p := if h : p < 2 ^ a then src1 D ι ⟨p, h⟩ else []
  s2 q := if h : q < ∑ i, gG a eLo S i then
      src2 D (finSigmaFinEquiv.symm ⟨q, h⟩).1 (finSigmaFinEquiv.symm ⟨q, h⟩).2 else []
  s3 p := if h : p < 2 ^ a then src3 D ⟨p, h⟩ else []

theorem cnt_eq_sum (f : Fin n → Fin 16 → Fin (2 ^ a)) (X : Fin n → Bool) (q : Fin (2 ^ a)) :
    cnt f X q = ∑ c, if X c = true then (univ.filter fun d => f c d = q).card else 0 := by
  unfold cnt
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  split_ifs with hc
  · rw [card_filter]
    refine sum_congr rfl fun d _ => ?_
    simp [hc]
  · simp [hc]

theorem genBlk_v1 (D : GenData n a eLo S R) (ι : Fin n → ℕ) (z0 : ℕ → Bool) {p : ℕ}
    (hp : p < 2 ^ a) : (genBlk D ι).v1 z0 p = z1 D.f1 (fun c => z0 (ι c)) ⟨p, hp⟩ := by
  unfold Blk.v1 z1
  simp only [genBlk, hp, ↓reduceDIte]
  rw [xorL_eq, src1, List.countP_flatMap, cnt_eq_sum, Fin.sum_univ_def]
  have hfun : (List.countP z0 ∘ fun c => List.replicate (univ.filter fun d => D.f1 c d =
      (⟨p, hp⟩ : Fin (2 ^ a))).card (ι c)) = fun c =>
      if z0 (ι c) = true then (univ.filter fun d => D.f1 c d = (⟨p, hp⟩ : Fin (2 ^ a))).card
      else 0 := by
    funext c
    simp only [Function.comp_apply, List.countP_replicate]
  rw [hfun]

theorem genBlk_v2 (D : GenData n a eLo S R) (ι : Fin n → ℕ) (z0 : ℕ → Bool) (i : Fin S)
    (g : Fin (gG a eLo S i)) :
    (genBlk D ι).v2 z0 (flat i g) = D.od (fun c => z0 (ι c)) i g := by
  unfold Blk.v2 GenData.od odd2
  have hq := flat_lt i g
  have hsrc : (genBlk D ι).s2 (flat i g) = src2 D i g := by
    simp only [genBlk, hq, ↓reduceDIte]
    have : (finSigmaFinEquiv.symm ⟨flat i g, hq⟩ : (i : Fin S) × Fin (gG a eLo S i)) = ⟨i, g⟩ := by
      rw [Equiv.symm_apply_eq]
      rfl
    rw [this]
  rw [hsrc, src2, List.map_map, xorL_eq, countP_finRange]
  simp only [Function.comp_apply, genBlk_v1 D ι z0 (Fin.isLt _), Fin.eta]

theorem countP_src3 (D : GenData n a eLo S R) (p : Fin (2 ^ a)) (h : ℕ → Bool) :
    (src3 D p).countP h = (univ.filter fun q : Fin R × Fin S =>
      (D.f3 p q.1 q.2).2 = true ∧ h (flat q.2 (D.f3 p q.1 q.2).1) = true).card := by
  rw [card_filter, Fintype.sum_prod_type, src3, List.countP_flatMap, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply]
  rw [List.countP_flatMap, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply]
  split_ifs with h1 h2 h2 <;> simp_all

theorem genBlk_v3 (D : GenData n a eLo S R) (ι : Fin n → ℕ) (z0 : ℕ → Bool) {p : ℕ}
    (hp : p < 2 ^ a) : (genBlk D ι).v3 z0 p = D.row (fun c => z0 (ι c)) ⟨p, hp⟩ := by
  unfold Blk.v3 GenData.row row3
  have hs : (genBlk D ι).s3 p = src3 D ⟨p, hp⟩ := by simp [genBlk, hp]
  rw [hs, xorL_eq, countP_src3]
  simp only [genBlk_v2]

theorem genBlk_WF (D : GenData n a eLo S R) (ι : Fin n → ℕ) (w0 : ℕ) (hι : ∀ c, ι c < w0) :
    (genBlk D ι).WF w0 where
  h1 := by
    intro p hp s hs
    simp only [genBlk] at hp hs
    simp only [hp, ↓reduceDIte, src1, List.mem_flatMap, List.mem_replicate] at hs
    obtain ⟨c, -, -, rfl⟩ := hs
    exact hι c
  h2 := by
    intro q hq s hs
    simp only [genBlk] at hq hs ⊢
    simp only [hq, ↓reduceDIte, src2, List.mem_map] at hs
    obtain ⟨k, -, rfl⟩ := hs
    exact Fin.isLt _
  h3 := by
    intro p hp s hs
    simp only [genBlk] at hp hs ⊢
    simp only [hp, ↓reduceDIte, src3, List.mem_flatMap] at hs
    obtain ⟨r, -, i, -, hs⟩ := hs
    split_ifs at hs
    · rw [List.mem_singleton] at hs
      rw [hs]
      exact flat_lt _ _
    · simp at hs

theorem genBlk_resp (D : GenData n a eLo S R) (ι : Fin n → ℕ) :
    (genBlk D ι).Resp fun z z' => ∀ c, z (ι c) = z' (ι c) := by
  intro z z' hz
  have hz' : (fun c => z (ι c)) = fun c => z' (ι c) := funext hz
  refine ⟨fun p hp => ?_, fun q hq => ?_, fun p hp => ?_⟩
  · rw [genBlk_v1 D ι z hp, genBlk_v1 D ι z' hp, hz']
  · obtain ⟨⟨i, g⟩, rfl⟩ : ∃ ig : (i : Fin S) × Fin (gG a eLo S i), flat ig.1 ig.2 = q :=
      ⟨finSigmaFinEquiv.symm ⟨q, hq⟩, by simp [flat]⟩
    rw [genBlk_v2, genBlk_v2, hz']
  · rw [genBlk_v3 D ι z hp, genBlk_v3 D ι z' hp, hz']

/-! ### Wires of a generic block -/

theorem length_src1_sum (D : GenData n a eLo S R) (ι : Fin n → ℕ) :
    (∑ q : Fin (2 ^ a), (src1 D ι q).length) = 16 * n := by
  simp only [src1, List.length_flatMap, List.length_replicate, ← Fin.sum_univ_def]
  rw [sum_comm]
  have : ∀ c : Fin n, (∑ q : Fin (2 ^ a), (univ.filter fun d => D.f1 c d = q).card) = 16 := by
    intro c
    rw [← card_eq_sum_card_fiberwise (f := fun d => D.f1 c d) (s := univ) (t := univ)
      (fun _ _ => mem_coe.mpr (mem_univ _))]
    simp
  rw [sum_congr rfl fun c _ => this c, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    mul_comm]

theorem length_src3_le (D : GenData n a eLo S R) (p : Fin (2 ^ a)) : (src3 D p).length ≤ R * S := by
  simp only [src3, List.length_flatMap, ← Fin.sum_univ_def]
  calc (∑ r : Fin R, ∑ i : Fin S, (if (D.f3 p r i).2 = true then [flat i (D.f3 p r i).1]
        else []).length) ≤ ∑ _r : Fin R, ∑ _i : Fin S, 1 := by
        refine sum_le_sum fun r _ => sum_le_sum fun i _ => ?_
        split_ifs <;> simp
    _ = R * S := by simp

theorem genBlk_wires (D : GenData n a eLo S R) (ι : Fin n → ℕ) :
    (genBlk D ι).wires ≤ 16 * n + (∑ i : Fin S, gG a eLo S i * 2 ^ (a - (eLo + i) - 1)) +
      2 ^ a * (R * S) := by
  unfold Blk.wires
  simp only [genBlk]
  rw [Finset.sum_range, Finset.sum_range, Finset.sum_range]
  simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
  rw [length_src1_sum]
  have e2 : (∑ q : Fin (∑ i, gG a eLo S i), (src2 D (finSigmaFinEquiv.symm q).1
      (finSigmaFinEquiv.symm q).2).length) = ∑ i : Fin S, gG a eLo S i * 2 ^ (a - (eLo + i) - 1) := by
    rw [Equiv.sum_comp finSigmaFinEquiv.symm (fun ig => (src2 D ig.1 ig.2).length),
      Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    simp [src2]
  rw [e2]
  have e3 : (∑ p : Fin (2 ^ a), (src3 D p).length) ≤ 2 ^ a * (R * S) := by
    calc (∑ p : Fin (2 ^ a), (src3 D p).length) ≤ ∑ _p : Fin (2 ^ a), R * S :=
          sum_le_sum fun p _ => length_src3_le D p
      _ = 2 ^ a * (R * S) := by simp
  omega

/-! ### Identity block -/

/-- `m` gates copying the layer-0 gates `ι' p` through three layers. -/
def idBlk (m : ℕ) (ι' : ℕ → ℕ) : Blk where
  w1 := m
  w2 := m
  w3 := m
  s1 p := [ι' p]
  s2 p := [p]
  s3 p := [p]

theorem idBlk_v3 (m : ℕ) (ι' : ℕ → ℕ) (z0 : ℕ → Bool) (p : ℕ) :
    (idBlk m ι').v3 z0 p = z0 (ι' p) := by
  simp [Blk.v3, Blk.v2, Blk.v1, idBlk, xorL]

theorem idBlk_WF (m : ℕ) (ι' : ℕ → ℕ) (w0 : ℕ) (hι : ∀ p < m, ι' p < w0) :
    (idBlk m ι').WF w0 where
  h1 := by
    intro p hp s hs
    simp only [idBlk, List.mem_singleton] at hs hp
    rw [hs]
    exact hι p hp
  h2 := by
    intro p hp s hs
    simp only [idBlk, List.mem_singleton] at hs hp ⊢
    omega
  h3 := by
    intro p hp s hs
    simp only [idBlk, List.mem_singleton] at hs hp ⊢
    omega

theorem idBlk_resp (m : ℕ) (ι' : ℕ → ℕ) :
    (idBlk m ι').Resp fun z z' => ∀ p < m, z (ι' p) = z' (ι' p) := by
  intro z z' hz
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · simp [Blk.v1, idBlk, xorL, hz p hp]
  · simp [Blk.v2, Blk.v1, idBlk, xorL, hz p hp]
  · simp [Blk.v3, Blk.v2, Blk.v1, idBlk, xorL, hz p hp]

theorem idBlk_wires (m : ℕ) (ι' : ℕ → ℕ) : (idBlk m ι').wires = 3 * m := by
  simp [Blk.wires, idBlk]
  ring

end

end Thm6B

end SelectiveLookup
