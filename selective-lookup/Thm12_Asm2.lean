module

public import Thm12_Asm

/-!
# Theorem 12: the assembled net — structure, wires, output, active entries

For the net `D.net sel` of `Thm12_Asm`:
* `Data.net_WF`, `Data.net_typed`: the hypotheses of `main_of_core`;
* `Data.wireCount_eq`: the exact wire count;
* `Data.out_toZ`: the output as a sum over (scale, entry) of
  `coefficient · row · row` in `ZMod 2`;
* `Data.card_act`: the number of active entries as a count over the
  coefficient list, `Data.act_ge_id` (`≥ R · wt y`), `Data.act_ge_tab`
  (`≥ R · Ct j · #odd rows of map j`), `Data.E_eq`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

open Thm6B (var zOf zOf_addr zOf_table Xa Yt wt z1 cnt odd2 countP_flatten_replicate
  length_flatten_replicate)
open Thm6 (xorL xorL_cons)
open Thm6S (toZ toZ_xorL toZ_all list_range_sum)

theorem sum_blocks {M : Type*} [AddCommMonoid M] (J V : ℕ) (f : ℕ → M) :
    ∑ g ∈ range (J * V), f g = ∑ i ∈ range J, ∑ q ∈ range V, f (i * V + q) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem blk_decomp {J V g : ℕ} (h : g < J * V) :
    ∃ i : Fin J, ∃ q < V, g = i * V + q := by
  have hV := pos_of_lt_mul h
  exact ⟨⟨g / V, div_lt_of h⟩, g % V, Nat.mod_lt _ hV, by simp [Nat.div_add_mod']⟩

variable {b B : ℕ} (D : Data b B)

namespace Data

theorem W12_eq : D.W12 = D.J * D.V + 2 ^ b + D.JT * D.Vt := rfl

theorem offT_add_lt (j : Fin D.JT) {q : ℕ} (hq : q < D.Vt) : D.offT j + q < D.W12 := by
  have h := blk_lt j hq
  have hO : D.offT j = D.J * D.V + 2 ^ b + j * D.Vt := rfl
  rw [W12_eq, hO]
  generalize D.J * D.V = a
  generalize (j : ℕ) * D.Vt = u at h ⊢
  generalize D.JT * D.Vt = w at h ⊢
  omega

theorem tab_decomp {g : ℕ} (h1 : D.J * D.V + 2 ^ b ≤ g) (h2 : g < D.W12) :
    ∃ j : Fin D.JT, ∃ q < D.Vt, g = D.offT j + q := by
  have h3 : g - D.J * D.V - 2 ^ b < D.JT * D.Vt := by rw [W12_eq] at h2; omega
  obtain ⟨j, q, hq, he⟩ := blk_decomp h3
  refine ⟨j, q, hq, ?_⟩
  have hO : D.offT j = D.J * D.V + 2 ^ b + j * D.Vt := rfl
  rw [hO]
  omega

/-! ### Coefficients -/

theorem mem_coefBase {s : ℕ} (hs : s ∈ D.coefBase) :
    (∃ k : Fin (2 ^ b), s = D.J * D.V + k) ∨
      ∃ j : Fin D.JT, ∃ q < (D.tm j).v, s = D.offT j + q := by
  unfold coefBase at hs
  rcases List.mem_append.mp hs with h | h
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨⟨k, List.mem_range.mp hk⟩, rfl⟩
  · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp h
    obtain ⟨L, hL, hsL⟩ := List.mem_flatten.mp hj
    rw [List.eq_of_mem_replicate hL] at hsL
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hsL
    exact Or.inr ⟨j, q, List.mem_range.mp hq, rfl⟩

theorem mem_coefs {s : ℕ} (hs : s ∈ D.coefs) :
    (∃ k : Fin (2 ^ b), s = D.J * D.V + k) ∨
      ∃ j : Fin D.JT, ∃ q < (D.tm j).v, s = D.offT j + q := by
  unfold coefs at hs
  obtain ⟨L, hL, hsL⟩ := List.mem_flatten.mp hs
  rw [List.eq_of_mem_replicate hL] at hsL
  exact D.mem_coefBase hsL

theorem coefs_lt {s : ℕ} (hs : s ∈ D.coefs) : D.J * D.V ≤ s ∧ s < D.W12 := by
  rcases D.mem_coefs hs with ⟨k, rfl⟩ | ⟨j, q, hq, rfl⟩
  · constructor
    · omega
    · rw [W12_eq]; have := k.2; omega
  · constructor
    · have hO : D.offT j = D.J * D.V + 2 ^ b + j * D.Vt := rfl
      rw [hO]
      exact le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        (Nat.le_add_right _ _)
    · exact D.offT_add_lt j (lt_of_lt_of_le hq (D.hVt j))

theorem getD_mem {g : ℕ} (h : g < D.E) : D.coefs.getD g 0 ∈ D.coefs := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

/-! ### Values at layer two -/

/-- A coefficient gate depends only on the table. -/
theorem coef_val {s : ℕ} (hs : s ∈ D.coefs) (Y : Word b → Bool) (x x' : Fin B → Word b) :
    D.base.val (Y, x) 2 s = D.base.val (Y, x') 2 s := by
  rcases D.mem_coefs hs with ⟨k, rfl⟩ | ⟨j, q, hq, rfl⟩
  · rw [D.val2_id, D.val2_id]
  · rw [D.val2_tab _ j q (lt_of_lt_of_le hq (D.hVt j)),
      D.val2_tab _ j q (lt_of_lt_of_le hq (D.hVt j))]

/-- A row gate depends only on the addresses. -/
theorem row_val (i : Fin D.J) (q : ℕ) (hq : q < D.V) (Y Y' : Word b → Bool)
    (x : Fin B → Word b) : D.base.val (Y, x) 2 (i * D.V + q) = D.base.val (Y', x) 2 (i * D.V + q) := by
  rw [D.val2_addr _ i q hq, D.val2_addr _ i q hq]

/-! ### Structure -/

theorem width_net (sel : D.Sel) (l : ℕ) :
    (D.net sel).width l = if l = 0 then B * b + 2 ^ b else if l ≤ 2 then D.W12 else D.J * D.E :=
  rfl

theorem src_net (sel : D.Sel) (l g : ℕ) :
    (D.net sel).src l g = if l = 1 then D.src1L g else if l = 2 then D.src2L g
      else D.andSrc sel g := rfl

theorem andSrc_eq (sel : D.Sel) (i : Fin D.J) (e : Fin D.E) :
    D.andSrc sel (i * D.E + e) = [D.coefs.getD e 0, i * D.V + (sel i e 0 : ℕ),
      i * D.V + (sel i e 1 : ℕ)] := by
  have hlt := blk_lt i e.2
  have hd := blk_div (i : ℕ) (e : ℕ) e.2
  have hm := blk_mod (i : ℕ) (e : ℕ) e.2
  unfold andSrc
  simp only [hlt, ↓reduceDIte]
  have hi : (⟨(i * D.E + e) / D.E, div_lt_of hlt⟩ : Fin D.J) = i := Fin.ext hd
  have he : (⟨(i * D.E + e) % D.E, Nat.mod_lt _ (pos_of_lt_mul hlt)⟩ : Fin D.E) = e :=
    Fin.ext hm
  rw [hi, he, hm, hd]

theorem src1L_addr (i : Fin D.J) (q : ℕ) (hq : q < D.V) :
    D.src1L (i * D.V + q) = src1 (D.am i) 0 q := by
  have hlt := blk_lt i hq
  unfold src1L
  simp only [hlt, ↓reduceDIte]
  have hi : (⟨(i * D.V + q) / D.V, div_lt_of hlt⟩ : Fin D.J) = i :=
    Fin.ext (blk_div (i : ℕ) q hq)
  rw [hi, blk_mod (i : ℕ) q hq]

theorem src2L_addr (i : Fin D.J) (q : ℕ) (hq : q < D.V) :
    D.src2L (i * D.V + q) = src2 (D.am i) (i * D.V) q := by
  have hlt := blk_lt i hq
  unfold src2L
  simp only [hlt, ↓reduceDIte]
  have hi : (⟨(i * D.V + q) / D.V, div_lt_of hlt⟩ : Fin D.J) = i :=
    Fin.ext (blk_div (i : ℕ) q hq)
  rw [hi, blk_mod (i : ℕ) q hq, blk_div (i : ℕ) q hq]

theorem src1L_id (k : Fin (2 ^ b)) : D.src1L (D.J * D.V + k) = [B * b + k] := by
  unfold src1L
  have h1 : ¬ (D.J * D.V + k < D.J * D.V) := by omega
  have h2 : D.J * D.V + (k : ℕ) < D.J * D.V + 2 ^ b := by have := k.2; omega
  simp only [h1, h2, ↓reduceDIte]
  congr 2
  omega

theorem src2L_id (k : Fin (2 ^ b)) : D.src2L (D.J * D.V + k) = [D.J * D.V + k] := by
  unfold src2L
  have h1 : ¬ (D.J * D.V + k < D.J * D.V) := by omega
  have h2 : D.J * D.V + (k : ℕ) < D.J * D.V + 2 ^ b := by have := k.2; omega
  simp only [h1, h2, ↓reduceDIte]

theorem tab_facts (j : Fin D.JT) (q : ℕ) (hq : q < D.Vt) :
    ¬ (D.offT j + q < D.J * D.V) ∧ ¬ (D.offT j + q < D.J * D.V + 2 ^ b) ∧
      D.offT j + q < D.W12 ∧ D.offT j + q - D.J * D.V - 2 ^ b = j * D.Vt + q := by
  have hO : D.offT j = D.J * D.V + 2 ^ b + j * D.Vt := rfl
  refine ⟨?_, ?_, D.offT_add_lt j hq, ?_⟩
  · rw [hO]
    exact Nat.not_lt.mpr (le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (Nat.le_add_right _ _))
  · rw [hO]
    exact Nat.not_lt.mpr (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  · rw [hO]; generalize D.J * D.V = a; generalize (j : ℕ) * D.Vt = u; omega

theorem src1L_tab (j : Fin D.JT) (q : ℕ) (hq : q < D.Vt) :
    D.src1L (D.offT j + q) = src1 (D.tm j) (B * b) q := by
  obtain ⟨h1, h2, h3, e⟩ := D.tab_facts j q hq
  have hlt : (j : ℕ) * D.Vt + q < D.JT * D.Vt := blk_lt j hq
  unfold src1L
  simp only [h1, h2, h3, ↓reduceDIte]
  have hj' : (⟨(D.offT j + q - D.J * D.V - 2 ^ b) / D.Vt,
      div_lt_of (by rw [e]; exact hlt)⟩ : Fin D.JT) = j := Fin.ext (by
        simp only [e]; exact blk_div (j : ℕ) q hq)
  rw [hj']
  simp only [e, blk_mod (j : ℕ) q hq]

theorem src2L_tab (j : Fin D.JT) (q : ℕ) (hq : q < D.Vt) :
    D.src2L (D.offT j + q) = src2 (D.tm j) (D.offT j) q := by
  obtain ⟨h1, h2, h3, e⟩ := D.tab_facts j q hq
  have hlt : (j : ℕ) * D.Vt + q < D.JT * D.Vt := blk_lt j hq
  unfold src2L
  simp only [h1, h2, h3, ↓reduceDIte]
  have hj' : (⟨(D.offT j + q - D.J * D.V - 2 ^ b) / D.Vt,
      div_lt_of (by rw [e]; exact hlt)⟩ : Fin D.JT) = j := Fin.ext (by
        simp only [e]; exact blk_div (j : ℕ) q hq)
  rw [hj']
  simp only [e, blk_mod (j : ℕ) q hq, blk_div (j : ℕ) q hq]

/-- The three regions of the linear layers. -/
theorem region (g : ℕ) (hg : g < D.W12) :
    (∃ i : Fin D.J, ∃ q < D.V, g = i * D.V + q) ∨ (∃ k : Fin (2 ^ b), g = D.J * D.V + k) ∨
      ∃ j : Fin D.JT, ∃ q < D.Vt, g = D.offT j + q := by
  by_cases h1 : g < D.J * D.V
  · exact Or.inl (blk_decomp h1)
  · by_cases h2 : g < D.J * D.V + 2 ^ b
    · exact Or.inr (Or.inl ⟨⟨g - D.J * D.V, by omega⟩, by simp only; omega⟩)
    · exact Or.inr (Or.inr (D.tab_decomp (by omega) hg))

theorem net_WF (sel : D.Sel) : (D.net sel).WF := by
  intro j hj1 hj3 g hg s hs
  rw [width_net] at hg ⊢
  rw [src_net] at hs
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
  · simp only [↓reduceIte] at hs
    suffices s < B * b + 2 ^ b by simpa using this
    have hg' : g < D.W12 := by simpa using hg
    rcases D.region g hg' with ⟨i, q, hq, rfl⟩ | ⟨k, rfl⟩ | ⟨j, q, hq, rfl⟩
    · rw [D.src1L_addr i q hq] at hs
      have := mem_src1 _ 0 _ s hs; have := Nat.zero_le (2 ^ b); omega
    · rw [D.src1L_id k, List.mem_singleton] at hs
      have := k.2; omega
    · rw [D.src1L_tab j q hq] at hs
      have := mem_src1 _ (B * b) _ s hs; omega
  · simp only [show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte] at hs
    suffices s < D.W12 by simpa using this
    have hg' : g < D.W12 := by simpa using hg
    rcases D.region g hg' with ⟨i, q, hq, rfl⟩ | ⟨k, rfl⟩ | ⟨j, q, hq, rfl⟩
    · rw [D.src2L_addr i q hq] at hs
      have h4 := mem_src2 _ _ _ s hs
      have h5 := D.hV i
      have h6 : (i : ℕ) * D.V + D.V ≤ D.J * D.V := by
        calc (i : ℕ) * D.V + D.V = ((i : ℕ) + 1) * D.V := by ring
          _ ≤ D.J * D.V := Nat.mul_le_mul_right _ i.2
      rw [W12_eq]
      have := Nat.zero_le (2 ^ b); omega
    · rw [D.src2L_id k, List.mem_singleton] at hs
      rw [hs]; exact hg'
    · rw [D.src2L_tab j q hq] at hs
      have h4 := mem_src2 _ _ _ s hs
      have h5 := D.hVt j
      have h7 := D.offT_add_lt j (show D.Vt - 1 < D.Vt by omega)
      omega
  · simp only [show (3 : ℕ) ≠ 1 by norm_num, show (3 : ℕ) ≠ 2 by norm_num, ↓reduceIte] at hs
    have hg' : g < D.J * D.E := by simpa using hg
    suffices s < D.W12 by simpa using this
    obtain ⟨i, e, he, rfl⟩ := blk_decomp hg'
    rw [show (i : ℕ) * D.E + e = i * D.E + (⟨e, he⟩ : Fin D.E) from rfl, andSrc_eq] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact (D.coefs_lt (D.getD_mem he)).2
    · have h1 := blk_lt i (lt_of_lt_of_le (sel i ⟨e, he⟩ 0).2 (D.hV i))
      rw [W12_eq]; have := Nat.zero_le (2 ^ b); omega
    · have h1 := blk_lt i (lt_of_lt_of_le (sel i ⟨e, he⟩ 1).2 (D.hV i))
      rw [W12_eq]; have := Nat.zero_le (2 ^ b); omega

/-! ### Typing -/

theorem addrDep_iff (sel : D.Sel) {l : ℕ} (hl : l ≤ 2) (g : ℕ) :
    (D.net sel).AddrDep l g ↔ ∀ (Y Y' : Word b → Bool) (x : Fin B → Word b),
      D.base.val (Y, x) l g = D.base.val (Y', x) l g := by
  unfold Net5.AddrDep
  simp only [D.net_val_low sel _ l hl]

theorem tableDep_iff (sel : D.Sel) {l : ℕ} (hl : l ≤ 2) (g : ℕ) :
    (D.net sel).TableDep l g ↔ ∀ (Y : Word b → Bool) (x x' : Fin B → Word b),
      D.base.val (Y, x) l g = D.base.val (Y, x') l g := by
  unfold Net5.TableDep
  simp only [D.net_val_low sel _ l hl]

theorem net_typed (sel : D.Sel) : (D.net sel).Typed where
  low := by
    intro l hl g hg
    rw [width_net] at hg
    rw [D.addrDep_iff sel hl, D.tableDep_iff sel hl]
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl
    · simp only [↓reduceIte] at hg
      by_cases h : g < B * b
      · left
        intro Y Y' x
        rw [base_val0, base_val0]
        have e1 := zOf_addr (Y, x) ⟨g, h⟩
        have e2 := zOf_addr (Y', x) ⟨g, h⟩
        simp only at e1 e2
        rw [e1, e2]
      · right
        intro Y x x'
        rw [base_val0, base_val0]
        simp [zOf, var, h, Var.val]
    · simp only [show (1 : ℕ) ≠ 0 by norm_num, show (1 : ℕ) ≤ 2 by norm_num, ↓reduceIte] at hg
      by_cases h1 : g < D.J * D.V
      · left
        obtain ⟨i, q, hq, rfl⟩ := blk_decomp h1
        intro Y Y' x
        rw [D.val1_addr _ i q hq, D.val1_addr _ i q hq]
      · right
        by_cases h2 : g < D.J * D.V + 2 ^ b
        · obtain ⟨k, hk⟩ : ∃ k : Fin (2 ^ b), g = D.J * D.V + k := ⟨⟨g - D.J * D.V, by omega⟩, by
            simp only; omega⟩
          subst hk
          intro Y x x'
          rw [D.val1_id, D.val1_id]
        · obtain ⟨j, q, hq, rfl⟩ := D.tab_decomp (by omega) hg
          intro Y x x'
          rw [D.val1_tab _ j q hq, D.val1_tab _ j q hq]
    · simp only [show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≤ 2 by norm_num, ↓reduceIte] at hg
      by_cases h1 : g < D.J * D.V
      · left
        obtain ⟨i, q, hq, rfl⟩ := blk_decomp h1
        exact D.row_val i q hq
      · right
        by_cases h2 : g < D.J * D.V + 2 ^ b
        · obtain ⟨k, hk⟩ : ∃ k : Fin (2 ^ b), g = D.J * D.V + k := ⟨⟨g - D.J * D.V, by omega⟩, by
            simp only; omega⟩
          subst hk
          intro Y x x'
          rw [D.val2_id, D.val2_id]
        · obtain ⟨j, q, hq, rfl⟩ := D.tab_decomp (by omega) hg
          intro Y x x'
          rw [D.val2_tab _ j q hq, D.val2_tab _ j q hq]
  and := by
    intro g hg
    rw [width_net] at hg
    simp only [show (3 : ℕ) ≠ 0 by norm_num, show ¬ (3 : ℕ) ≤ 2 by norm_num, ↓reduceIte] at hg
    obtain ⟨i, e, he, rfl⟩ := blk_decomp hg
    refine ⟨D.coefs.getD e 0, i * D.V + (sel i ⟨e, he⟩ 0 : ℕ), i * D.V + (sel i ⟨e, he⟩ 1 : ℕ),
      ?_, ?_, ?_, ?_⟩
    · rw [src_net]
      simp only [show (3 : ℕ) ≠ 1 by norm_num, show (3 : ℕ) ≠ 2 by norm_num, ↓reduceIte]
      exact D.andSrc_eq sel i ⟨e, he⟩
    · rw [D.tableDep_iff sel le_rfl]
      exact D.coef_val (D.getD_mem he)
    · rw [D.addrDep_iff sel le_rfl]
      exact D.row_val i _ (lt_of_lt_of_le (sel i ⟨e, he⟩ 0).2 (D.hV i))
    · rw [D.addrDep_iff sel le_rfl]
      exact D.row_val i _ (lt_of_lt_of_le (sel i ⟨e, he⟩ 1).2 (D.hV i))

/-! ### The output -/

theorem out_toZ (sel : D.Sel) (x : LookupInput b B) :
    toZ ((D.net sel).val x 4 0) = ∑ i : Fin D.J, ∑ e : Fin D.E,
      toZ (D.base.val x 2 (D.coefs.getD e 0)) * toZ (D.base.val x 2 (i * D.V + (sel i e 0 : ℕ))) *
        toZ (D.base.val x 2 (i * D.V + (sel i e 1 : ℕ))) := by
  rw [Net5.val_out, toZ_xorL, List.map_map, list_range_sum]
  have hw : (D.net sel).width 3 = D.J * D.E := rfl
  rw [hw, sum_blocks, ← Fin.sum_univ_eq_sum_range (fun i => ∑ q ∈ range D.E, _)]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun e _ => ?_
  simp only [Function.comp_apply]
  rw [Net5.val_and, src_net]
  simp only [show (3 : ℕ) ≠ 1 by norm_num, show (3 : ℕ) ≠ 2 by norm_num, ↓reduceIte]
  rw [D.andSrc_eq sel i e]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rw [D.net_val_low sel x 2 le_rfl, D.net_val_low sel x 2 le_rfl, D.net_val_low sel x 2 le_rfl]
  rw [Thm6S.toZ_and, Thm6S.toZ_and]
  ring

end Data

end Thm12

end

end SelectiveLookup
