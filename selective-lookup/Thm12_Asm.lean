module

public import Thm12_Coord
public import Thm12_Maps
public import Thm6B_Asm

/-!
# Theorem 12: assembling the depth-five net

The data (`Thm12.Data`): `J` address maps `am i` (two parity layers each, padded
to width `V`), `JT` table maps `tm j` (padded to width `Vt`), copy numbers
`Ct j` and a repetition number `R`.

Layout of the net (`Thm12.mk`):
* layer `0`: the `n = B b` address bits, then the `M = 2^b` table bits
  (`Thm6B.var`);
* layers `1, 2`: the address map blocks `[i V, i V + V)` for `i < J`, the
  identity block `[J V, J V + M)` of the table bits, and the table map blocks
  `[J V + M + j Vt, J V + M + j Vt + Vt)`;
* layer `3`: AND gates, gate `e + E i` (`E` the length of the coefficient list
  `coefs`) reading the coefficient `coefs[e]` and the two rows
  `i V + sel i e 0`, `i V + sel i e 1` of address map `i`.

The coefficient list is `R` copies of: the identity gates, then `Ct j` copies
of the rows of table map `j`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

open Thm6B (var zOf zOf_addr zOf_table Xa Yt wt z1 cnt odd2)
open Thm6 (xorL xorL_cons)

/-! ### One map -/

/-- A two-layer parity map with `n` inputs: `16` first-layer positions per
input among `v`, and `v` second-layer gates reading `K` positions each. -/
structure MapD (n : ℕ) where
  v : ℕ
  K : ℕ
  f : Fin n → Fin 16 → Fin v
  h : Fin v → Fin K → Fin v

variable {n : ℕ}

/-- The sources of first-layer gate `q` (literal offset `o`). -/
def src1 (D : MapD n) (o q : ℕ) : List ℕ :=
  (List.finRange n).flatMap fun p =>
    ((List.finRange 16).filter fun t => ((D.f p t : ℕ) = q)).map fun _ => o + (p : ℕ)

/-- The sources of second-layer gate `q` (gate offset `o`). -/
def src2 (D : MapD n) (o q : ℕ) : List ℕ :=
  if hq : q < D.v then (List.finRange D.K).map fun k => o + (D.h ⟨q, hq⟩ k : ℕ) else []

/-- First-layer value. -/
def z1N (D : MapD n) (X : Fin n → Bool) (q : ℕ) : Bool :=
  if hq : q < D.v then z1 D.f X ⟨q, hq⟩ else false

/-- Second-layer value. -/
def mapN (D : MapD n) (X : Fin n → Bool) (q : ℕ) : Bool :=
  if hq : q < D.v then mapVal D.f D.h X ⟨q, hq⟩ else false

theorem countP_finRange {m : ℕ} (p : Fin m → Bool) :
    (List.finRange m).countP p = (univ.filter fun x => p x = true).card := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
  congr 1
  ext x
  simp

theorem xorL_eq_count {α : Type} (L : List α) (g : α → Bool) :
    xorL (L.map g) = decide (L.countP g % 2 = 1) := by
  unfold xorL
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons, List.foldr_cons, ih, List.countP_cons]
    cases g a
    · simp
    · simp only [Bool.true_xor, ↓reduceIte]
      rcases Nat.mod_two_eq_zero_or_one (List.countP g L) with h | h
      · simp [h, Nat.add_mod]
      · simp [h, Nat.add_mod]

theorem countP_src1 (D : MapD n) (o q : ℕ) (g : ℕ → Bool) (X : Fin n → Bool)
    (hg : ∀ p : Fin n, g (o + p) = X p) :
    (src1 D o q).countP g =
      (univ.filter fun r : Fin n × Fin 16 => X r.1 = true ∧ (D.f r.1 r.2 : ℕ) = q).card := by
  unfold src1
  rw [List.countP_flatMap, ← Fin.sum_univ_def, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  simp only [Function.comp_apply, List.countP_map]
  have e : (g ∘ fun _ : Fin 16 => o + (p : ℕ)) = fun _ => X p := by
    funext t; simp [hg p]
  rw [e]
  by_cases hX : X p = true
  · simp only [hX, true_and, List.countP_true]
    rw [← List.countP_eq_length_filter, countP_finRange, card_filter]
    simp
  · simp [hX]

theorem xor_src1 (D : MapD n) (o q : ℕ) (g : ℕ → Bool) (X : Fin n → Bool)
    (hg : ∀ p : Fin n, g (o + p) = X p) : xorL ((src1 D o q).map g) = z1N D X q := by
  rw [xorL_eq_count, countP_src1 D o q g X hg]
  unfold z1N
  split_ifs with hq
  · unfold z1 cnt
    congr 2
  · have : (univ.filter fun r : Fin n × Fin 16 => X r.1 = true ∧ (D.f r.1 r.2 : ℕ) = q) = ∅ := by
      refine filter_false_of_mem fun r _ h => ?_
      have := (D.f r.1 r.2).2
      omega
    simp [this]

theorem xor_src2 (D : MapD n) (o q : ℕ) (g : ℕ → Bool) (X : Fin n → Bool)
    (hg : ∀ p : Fin D.v, g (o + p) = z1 D.f X p) : xorL ((src2 D o q).map g) = mapN D X q := by
  unfold src2 mapN
  split_ifs with hq
  · rw [List.map_map, xorL_eq_count]
    unfold mapVal odd2
    rw [countP_finRange]
    simp only [Function.comp_apply, hg]
  · rfl

theorem length_src1_sum (D : MapD n) (o V : ℕ) (hV : D.v ≤ V) :
    ∑ q ∈ range V, (src1 D o q).length = 16 * n := by
  have h := fun q => countP_src1 D o q (fun _ => true) (fun _ => true) (fun _ => rfl)
  simp only [List.countP_true, true_and] at h
  simp only [h]
  rw [← card_eq_sum_card_fiberwise (f := fun r : Fin n × Fin 16 => (D.f r.1 r.2 : ℕ))
    (t := range V) (fun r _ => mem_range.mpr (lt_of_lt_of_le (D.f r.1 r.2).2 hV))]
  simp [Nat.mul_comm]

theorem length_src2_sum (D : MapD n) (o V : ℕ) (hV : D.v ≤ V) :
    ∑ q ∈ range V, (src2 D o q).length = D.v * D.K := by
  have h1 : ∀ q ∈ range V, (src2 D o q).length = if q < D.v then D.K else 0 := by
    intro q _
    unfold src2
    split_ifs <;> simp
  rw [sum_congr rfl h1, ← sum_filter]
  have : (range V).filter (fun q => q < D.v) = range D.v := by
    ext q; simp only [mem_filter, mem_range]; omega
  rw [this, sum_const, card_range, smul_eq_mul]

theorem mem_src1 (D : MapD n) (o q s : ℕ) (hs : s ∈ src1 D o q) : o ≤ s ∧ s < o + n := by
  unfold src1 at hs
  obtain ⟨p, -, hp⟩ := List.mem_flatMap.mp hs
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hp
  exact ⟨by omega, by have := p.2; omega⟩

theorem mem_src2 (D : MapD n) (o q s : ℕ) (hs : s ∈ src2 D o q) : o ≤ s ∧ s < o + D.v := by
  unfold src2 at hs
  split_ifs at hs with hq
  · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hs
    exact ⟨by omega, by have := (D.h ⟨q, hq⟩ k).2; omega⟩
  · simp at hs

/-! ### Block arithmetic -/

theorem blk_lt {J V : ℕ} (i : Fin J) {q : ℕ} (hq : q < V) : (i : ℕ) * V + q < J * V := by
  have := i.2
  calc (i : ℕ) * V + q < (i : ℕ) * V + V := by omega
    _ = ((i : ℕ) + 1) * V := by ring
    _ ≤ J * V := Nat.mul_le_mul_right _ this

theorem blk_div {V : ℕ} (i q : ℕ) (hq : q < V) : (i * V + q) / V = i := by
  have hV : 0 < V := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hV, Nat.div_eq_of_lt hq, zero_add]

theorem blk_mod {V : ℕ} (i q : ℕ) (hq : q < V) : (i * V + q) % V = q := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]

theorem div_lt_of {J V g : ℕ} (h : g < J * V) : g / V < J :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)

theorem pos_of_lt_mul {J V g : ℕ} (h : g < J * V) : 0 < V := by
  rcases Nat.eq_zero_or_pos V with hV | hV
  · subst hV; simp at h
  · exact hV

/-! ### The data and the net -/

/-- The data of the construction. -/
structure Data (b B : ℕ) where
  J : ℕ
  V : ℕ
  am : Fin J → MapD (B * b)
  hV : ∀ i, (am i).v ≤ V
  JT : ℕ
  Vt : ℕ
  tm : Fin JT → MapD (2 ^ b)
  hVt : ∀ j, (tm j).v ≤ Vt
  Ct : Fin JT → ℕ
  R : ℕ

variable {b B : ℕ} (D : Data b B)

namespace Data

/-- Width of the two linear layers. -/
def W12 : ℕ := D.J * D.V + 2 ^ b + D.JT * D.Vt

/-- Offset of table map `j` in the linear layers. -/
def offT (j : ℕ) : ℕ := D.J * D.V + 2 ^ b + j * D.Vt

/-- One copy of the coefficient list. -/
def coefBase : List ℕ :=
  (List.range (2 ^ b)).map (fun k => D.J * D.V + k) ++
    (List.finRange D.JT).flatMap fun j =>
      (List.replicate (D.Ct j) ((List.range (D.tm j).v).map fun q => D.offT j + q)).flatten

/-- The coefficient list. -/
def coefs : List ℕ := (List.replicate D.R D.coefBase).flatten

/-- Its length. -/
def E : ℕ := D.coefs.length

/-- The choices of the rows of the products. -/
abbrev Sel : Type := (i : Fin D.J) → Fin D.E → Fin 2 → Fin (D.am i).v

/-- Layer-one sources. -/
def src1L (g : ℕ) : List ℕ :=
  if h : g < D.J * D.V then src1 (D.am ⟨g / D.V, div_lt_of h⟩) 0 (g % D.V)
  else if h2 : g < D.J * D.V + 2 ^ b then [B * b + (g - D.J * D.V)]
  else if h' : g < D.W12 then
    src1 (D.tm ⟨(g - D.J * D.V - 2 ^ b) / D.Vt, div_lt_of (by unfold W12 at h'; omega)⟩) (B * b)
      ((g - D.J * D.V - 2 ^ b) % D.Vt)
  else []

/-- Layer-two sources. -/
def src2L (g : ℕ) : List ℕ :=
  if h : g < D.J * D.V then src2 (D.am ⟨g / D.V, div_lt_of h⟩) (g / D.V * D.V) (g % D.V)
  else if h2 : g < D.J * D.V + 2 ^ b then [g]
  else if h' : g < D.W12 then
    src2 (D.tm ⟨(g - D.J * D.V - 2 ^ b) / D.Vt, div_lt_of (by unfold W12 at h'; omega)⟩)
      (D.offT ((g - D.J * D.V - 2 ^ b) / D.Vt)) ((g - D.J * D.V - 2 ^ b) % D.Vt)
  else []

/-- The AND gates of a choice `sel`. -/
def andSrc (sel : D.Sel) (g : ℕ) : List ℕ :=
  if h : g < D.J * D.E then
    [D.coefs.getD (g % D.E) 0,
      g / D.E * D.V + (sel ⟨g / D.E, div_lt_of h⟩ ⟨g % D.E, Nat.mod_lt _ (pos_of_lt_mul h)⟩ 0 : ℕ),
      g / D.E * D.V + (sel ⟨g / D.E, div_lt_of h⟩ ⟨g % D.E, Nat.mod_lt _ (pos_of_lt_mul h)⟩ 1 : ℕ)]
  else []

/-- The net with layer-three sources `s3` and width `w3`. -/
def mkN (s3 : ℕ → List ℕ) (w3 : ℕ) : Net5 b B where
  width l := if l = 0 then B * b + 2 ^ b else if l ≤ 2 then D.W12 else w3
  var := var b B
  src l g := if l = 1 then D.src1L g else if l = 2 then D.src2L g else s3 g

/-- The net of a choice. -/
def net (sel : D.Sel) : Net5 b B := D.mkN (D.andSrc sel) (D.J * D.E)

/-- The linear layers alone. -/
def base : Net5 b B := D.mkN (fun _ => []) 0

/-! ### Values -/

theorem mkN_val_low (s3 s3' : ℕ → List ℕ) (w3 w3' : ℕ) (x : LookupInput b B) :
    ∀ l ≤ 2, ∀ g, (D.mkN s3 w3).val x l g = (D.mkN s3' w3').val x l g := by
  intro l
  induction l with
  | zero => intro _ g; rfl
  | succ l ih =>
    intro hl g
    have h2 : l ≠ 2 := by omega
    rw [Net5.val_xor _ x h2, Net5.val_xor _ x h2]
    have e : (D.mkN s3 w3).srcs (l + 1) g = (D.mkN s3' w3').srcs (l + 1) g := by
      unfold Net5.srcs mkN
      have h4 : l + 1 ≠ 4 := by omega
      simp only [h4, ↓reduceIte]
      rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl <;> simp
    rw [e]
    congr 1
    exact List.map_congr_left fun s _ => ih (by omega) s

theorem net_val_low (sel : D.Sel) (x : LookupInput b B) (l : ℕ) (hl : l ≤ 2) (g : ℕ) :
    (D.net sel).val x l g = D.base.val x l g := D.mkN_val_low _ _ _ _ x l hl g

theorem base_val0 (x : LookupInput b B) (s : ℕ) : D.base.val x 0 s = zOf x s := rfl

theorem base_val1 (x : LookupInput b B) (g : ℕ) :
    D.base.val x 1 g = xorL ((D.src1L g).map (zOf x)) := by
  rw [Net5.val_xor _ x (by norm_num : (0 : ℕ) ≠ 2)]
  simp [Net5.srcs, mkN, base]
  rfl

theorem base_val2 (x : LookupInput b B) (g : ℕ) :
    D.base.val x 2 g = xorL ((D.src2L g).map (D.base.val x 1)) := by
  rw [Net5.val_xor _ x (by norm_num : (1 : ℕ) ≠ 2)]
  simp [Net5.srcs, mkN, base]

theorem val1_addr (x : LookupInput b B) (i : Fin D.J) (q : ℕ) (hq : q < D.V) :
    D.base.val x 1 (i * D.V + q) = z1N (D.am i) (Xa x.2) q := by
  rw [base_val1]
  have hlt := blk_lt i hq
  have hd := blk_div (i : ℕ) q hq
  have hm := blk_mod (i : ℕ) q hq
  unfold src1L
  simp only [hlt, ↓reduceDIte]
  have hi : (⟨(i * D.V + q) / D.V, div_lt_of hlt⟩ : Fin D.J) = i := Fin.ext hd
  rw [hi, hm]
  refine xor_src1 _ 0 q (zOf x) (Xa x.2) fun p => ?_
  rw [zero_add]
  exact zOf_addr x p

theorem val1_id (x : LookupInput b B) (k : Fin (2 ^ b)) :
    D.base.val x 1 (D.J * D.V + k) = Yt x.1 k := by
  rw [base_val1]
  unfold src1L
  have h1 : ¬ (D.J * D.V + k < D.J * D.V) := by omega
  have h2 : D.J * D.V + (k : ℕ) < D.J * D.V + 2 ^ b := by have := k.2; omega
  simp only [h1, h2, ↓reduceDIte]
  simp only [List.map_cons, List.map_nil, xorL_cons, Thm6.xorL_nil, Bool.xor_false]
  rw [show D.J * D.V + (k : ℕ) - D.J * D.V = k by omega]
  exact zOf_table x k

theorem val1_tab (x : LookupInput b B) (j : Fin D.JT) (q : ℕ) (hq : q < D.Vt) :
    D.base.val x 1 (D.offT j + q) = z1N (D.tm j) (Yt x.1) q := by
  rw [base_val1]
  unfold src1L
  have hlt : (j : ℕ) * D.Vt + q < D.JT * D.Vt := blk_lt j hq
  have hW : D.W12 = D.J * D.V + 2 ^ b + D.JT * D.Vt := rfl
  have hO : D.offT j = D.J * D.V + 2 ^ b + j * D.Vt := rfl
  have e : D.offT j + q - D.J * D.V - 2 ^ b = j * D.Vt + q := by
    rw [hO]; generalize D.J * D.V = a; generalize (j : ℕ) * D.Vt = u; omega
  have h1 : ¬ (D.offT j + q < D.J * D.V) := by
    rw [hO]
    exact Nat.not_lt.mpr (le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (Nat.le_add_right _ _))
  have h2 : ¬ (D.offT j + q < D.J * D.V + 2 ^ b) := by
    rw [hO]
    exact Nat.not_lt.mpr (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have h3 : D.offT j + q < D.W12 := by
    rw [hW, hO]; generalize D.J * D.V = a; generalize (j : ℕ) * D.Vt = u at hlt ⊢
    generalize D.JT * D.Vt = w at hlt ⊢; omega
  simp only [h1, h2, h3, ↓reduceDIte]
  have hj' : (⟨(D.offT j + q - D.J * D.V - 2 ^ b) / D.Vt,
      div_lt_of (by rw [e]; exact hlt)⟩ : Fin D.JT) = j := Fin.ext (by
        simp only [e]; exact blk_div (j : ℕ) q hq)
  rw [hj']
  simp only [e, blk_mod (j : ℕ) q hq]
  refine xor_src1 _ (B * b) q (zOf x) (Yt x.1) fun p => ?_
  exact zOf_table x p

theorem val2_addr (x : LookupInput b B) (i : Fin D.J) (q : ℕ) (hq : q < D.V) :
    D.base.val x 2 (i * D.V + q) = mapN (D.am i) (Xa x.2) q := by
  rw [base_val2]
  have hlt := blk_lt i hq
  have hd := blk_div (i : ℕ) q hq
  have hm := blk_mod (i : ℕ) q hq
  unfold src2L
  simp only [hlt, ↓reduceDIte]
  have hi : (⟨(i * D.V + q) / D.V, div_lt_of hlt⟩ : Fin D.J) = i := Fin.ext hd
  rw [hi, hm, hd]
  refine xor_src2 _ _ q _ (Xa x.2) fun p => ?_
  rw [val1_addr D x i p (lt_of_lt_of_le p.2 (D.hV i))]
  simp [z1N, p.2]

theorem val2_id (x : LookupInput b B) (k : Fin (2 ^ b)) :
    D.base.val x 2 (D.J * D.V + k) = Yt x.1 k := by
  rw [base_val2]
  unfold src2L
  have h1 : ¬ (D.J * D.V + k < D.J * D.V) := by omega
  have h2 : D.J * D.V + (k : ℕ) < D.J * D.V + 2 ^ b := by have := k.2; omega
  simp only [h1, h2, ↓reduceDIte]
  simp only [List.map_cons, List.map_nil, xorL_cons, Thm6.xorL_nil, Bool.xor_false]
  exact val1_id D x k

theorem val2_tab (x : LookupInput b B) (j : Fin D.JT) (q : ℕ) (hq : q < D.Vt) :
    D.base.val x 2 (D.offT j + q) = mapN (D.tm j) (Yt x.1) q := by
  rw [base_val2]
  unfold src2L
  have hlt : (j : ℕ) * D.Vt + q < D.JT * D.Vt := blk_lt j hq
  have hW : D.W12 = D.J * D.V + 2 ^ b + D.JT * D.Vt := rfl
  have hO : D.offT j = D.J * D.V + 2 ^ b + j * D.Vt := rfl
  have e : D.offT j + q - D.J * D.V - 2 ^ b = j * D.Vt + q := by
    rw [hO]; generalize D.J * D.V = a; generalize (j : ℕ) * D.Vt = u; omega
  have h1 : ¬ (D.offT j + q < D.J * D.V) := by
    rw [hO]
    exact Nat.not_lt.mpr (le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (Nat.le_add_right _ _))
  have h2 : ¬ (D.offT j + q < D.J * D.V + 2 ^ b) := by
    rw [hO]
    exact Nat.not_lt.mpr (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have h3 : D.offT j + q < D.W12 := by
    rw [hW, hO]; generalize D.J * D.V = a; generalize (j : ℕ) * D.Vt = u at hlt ⊢
    generalize D.JT * D.Vt = w at hlt ⊢; omega
  simp only [h1, h2, h3, ↓reduceDIte]
  have hj' : (⟨(D.offT j + q - D.J * D.V - 2 ^ b) / D.Vt,
      div_lt_of (by rw [e]; exact hlt)⟩ : Fin D.JT) = j := Fin.ext (by
        simp only [e]; exact blk_div (j : ℕ) q hq)
  rw [hj']
  simp only [e, blk_mod (j : ℕ) q hq, blk_div (j : ℕ) q hq]
  refine xor_src2 _ _ q _ (Yt x.1) fun p => ?_
  rw [val1_tab D x j p (lt_of_lt_of_le p.2 (D.hVt j))]
  simp [z1N, p.2]

end Data

end Thm12

end

end SelectiveLookup
