import LocalAcceptance
import Mathlib.Data.Finset.Powerset
import Mathlib.NumberTheory.Bertrand
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace LocalAcceptance
open Finset
open scoped symmDiff
noncomputable section

/-- Positions carrying a one, with the compulsory leading one omitted. -/
abbrev Cube (m : ℕ) := Finset (Fin m)
variable {m : ℕ}

def layers (L H : ℕ) := Icc L (2 * H * L)

def shell (i : ℕ) (x y : Cube m) : ℝ :=
  if (x ∆ y).card = i then ((m.choose i : ℝ))⁻¹ else 0

def kernel (L H : ℕ) (x y : Cube m) : ℝ :=
  (∑ i ∈ layers L H, shell i x y) / (layers L H).card

theorem shell_nonneg (i : ℕ) (x y : Cube m) : 0 ≤ shell i x y := by
  unfold shell; split <;> positivity

theorem kernel_nonneg (L H : ℕ) (x y : Cube m) : 0 ≤ kernel L H x y :=
  div_nonneg (sum_nonneg fun i _ => shell_nonneg i x y) (by positivity)

theorem kernel_symm (L H : ℕ) (x y : Cube m) : kernel L H x y = kernel L H y x := by
  simp only [kernel, shell, symmDiff_comm x y]

theorem shell_row (x : Cube m) {i : ℕ} (hi : i ≤ m) :
    ∑ y : Cube m, shell i x y = 1 := by
  have h : (univ.filter (fun y : Cube m => (x ∆ y).card = i)).card = m.choose i := by
    rw [← show (powersetCard i (univ : Cube m)).card = m.choose i by
      simp [card_powersetCard]]
    apply card_bij' (fun y _ => x ∆ y) (fun t _ => x ∆ t)
    · intro y hy; exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hy).2⟩
    · intro t ht; simp [(mem_powersetCard.mp ht).2]
    · intro y _; exact symmDiff_symmDiff_cancel_left x y
    · intro t _; exact symmDiff_symmDiff_cancel_left x t
  have hpos : (m.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  simp only [shell, ← sum_filter, sum_const, nsmul_eq_mul, h, mul_inv_cancel₀ hpos]

theorem layers_nonempty {L H : ℕ} (h : 0 < H) : (layers L H).Nonempty := by
  exact ⟨L, mem_Icc.mpr ⟨le_rfl, Nat.le_mul_of_pos_left _ (by omega)⟩⟩

theorem kernel_row {H L : ℕ} (x : Cube m) (h : 0 < H) (hmax : 2 * H * L ≤ m) :
    ∑ y : Cube m, kernel L H x y = 1 := by
  have hp : ((layers L H).card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr (layers_nonempty h)).ne'
  unfold kernel
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  have hr (i) (hi : i ∈ layers L H) := shell_row x ((mem_Icc.mp hi).2.trans hmax)
  rw [sum_congr rfl hr]; simp [hp]

theorem restricted_row {H L : ℕ} (x : Cube m) (D : Finset (Cube m))
    (h : 0 < H) (hmax : 2 * H * L ≤ m) : ∑ y ∈ D, kernel L H x y ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ D)
    (fun y _ _ => kernel_nonneg L H x y)).trans_eq (kernel_row x h hmax)

theorem kernel_column {H L : ℕ} (y : Cube m) (P : Finset (Cube m))
    (h : 0 < H) (hmax : 2 * H * L ≤ m) : ∑ x ∈ P, kernel L H x y ≤ 1 := by
  simp_rw [fun x => kernel_symm L H x y]
  exact restricted_row y P h hmax

/-- Uniform live sets of a fixed size. -/
def live (m M : ℕ) : Finset (Cube m) := powersetCard M univ

@[simp] theorem card_live (m M : ℕ) : (live m M).card = m.choose M := by
  simp [live, card_powersetCard]

@[simp] theorem mem_live {M} {F : Cube m} : F ∈ live m M ↔ F.card = M := by
  simp [live, mem_powersetCard]

/-- Count the possible live sets containing a fixed displacement. -/
theorem supersets (t : Cube m) {M} (ht : t.card ≤ M) :
    ((live m M).filter fun F => t ⊆ F).card = (m - t.card).choose (M - t.card) := by
  have hc : (univ \ t).card = m - t.card := by
    simp [card_sdiff_of_subset (subset_univ t)]
  rw [← hc, ← card_powersetCard]
  apply card_bij' (fun F _ => F \ t) (fun G _ => G ∪ t)
  · intro F hF
    obtain ⟨hF, htF⟩ := mem_filter.mp hF
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl,
      by rw [card_sdiff_of_subset htF, mem_live.mp hF]⟩
  · intro G hG
    obtain ⟨hG, he⟩ := mem_powersetCard.mp hG
    have hd : Disjoint G t := disjoint_left.mpr fun _ ha => (mem_sdiff.mp (hG ha)).2
    exact mem_filter.mpr ⟨mem_live.mpr (by rw [card_union_of_disjoint hd, he, Nat.sub_add_cancel ht]),
      subset_union_right⟩
  · intro F hF; exact sdiff_union_of_subset (mem_filter.mp hF).2
  · intro G hG
    have hG' := (mem_powersetCard.mp hG).1
    ext a
    have hh : a ∈ G → a ∉ t := fun ha => (mem_sdiff.mp (hG' ha)).2
    simp only [mem_sdiff, mem_union]; tauto

def hit (L H : ℕ) (x : Cube m) (E : Finset (Cube m)) := ∑ y ∈ E, kernel L H x y

def encounter (L H : ℕ) (x : Cube m) (E : Finset (Cube m)) (F : Cube m) : Prop :=
  ∃ y ∈ E, (x ∆ y) ⊆ F ∧ (x ∆ y).card ∈ layers L H

open scoped Classical in
def successful (L H M : ℕ) (x : Cube m) (E : Finset (Cube m)) :=
  (live m M).filter (encounter L H x E)

/-- Counting supersets cancels the ambient binomial coefficient. This
is the sampling-within-a-live-set step, not a bound by a full cube ball. -/
theorem displacement_bound {M L H : ℕ} (hm : M ≤ m) (hh : 0 < H)
    (x y : Cube m) :
    (((live m M).filter fun F => (x ∆ y) ⊆ F ∧ (x ∆ y).card ∈ layers L H).card : ℝ)
      ≤ (m.choose M : ℝ) * (2:ℝ)^M * (layers L H).card * kernel L H x y := by
  by_cases he : (x ∆ y).card ≤ M ∧ (x ∆ y).card ∈ layers L H
  · obtain ⟨ht, hi⟩ := he
    have hsub := card_le_card (show
        ((live m M).filter fun F => (x ∆ y) ⊆ F ∧ (x ∆ y).card ∈ layers L H) ⊆
        ((live m M).filter fun F => (x ∆ y) ⊆ F) from
      fun F hF => mem_filter.mpr ⟨(mem_filter.mp hF).1, (mem_filter.mp hF).2.1⟩)
    rw [supersets _ ht] at hsub
    have hc : (0 : ℝ) < (m.choose (x ∆ y).card : ℝ) := by
      exact_mod_cast Nat.choose_pos (ht.trans hm)
    have hL : ((layers L H).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr (layers_nonempty hh)).ne'
    have heq : (((m - (x ∆ y).card).choose (M - (x ∆ y).card) : ℝ)) ≤
        (m.choose M : ℝ) * 2^M * shell (x ∆ y).card x y := by
      rw [shell, ite_eq_left rfl, ← div_eq_mul_inv, le_div_iff₀ hc, mul_comm]
      exact_mod_cast (Nat.choose_mul ht (n := m)).symm.le.trans
        (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _))
    refine (Nat.cast_le.mpr hsub).trans (heq.trans ?_)
    unfold kernel
    rw [mul_assoc _ ((layers L H).card : ℝ), mul_div_cancel₀ _ hL]
    exact mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => shell_nonneg i x y) hi)
      (by positivity)
  · have hnil : ((live m M).filter fun F => (x ∆ y) ⊆ F ∧ (x ∆ y).card ∈ layers L H) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro F hF
      obtain ⟨hl, hs, hi⟩ := mem_filter.mp hF
      exact he ⟨(card_le_card hs).trans_eq (mem_live.mp hl), hi⟩
    rw [hnil, card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) (kernel_nonneg _ _ _ _)

theorem successful_bound {M L H : ℕ} (hm : M ≤ m) (hh : 0 < H)
    (x : Cube m) (E : Finset (Cube m)) :
    ((successful L H M x E).card : ℝ) ≤
      (m.choose M : ℝ) * 2^M * (layers L H).card * hit L H x E := by
  classical
  let G (y : Cube m) := (live m M).filter fun F =>
    (x ∆ y) ⊆ F ∧ (x ∆ y).card ∈ layers L H
  have hsub : successful L H M x E ⊆ E.biUnion G := by
    intro F hF
    obtain ⟨hl, y, hy, hs⟩ := mem_filter.mp hF
    exact mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨hl, hs⟩⟩
  have hc := (card_le_card hsub).trans (card_biUnion_le)
  unfold hit
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum (s := E) (fun y _ => displacement_bound hm hh x y (L := L)))
  exact_mod_cast hc

def threshold (L H : ℕ) : ℝ := ((2:ℝ)^(4*H*L))⁻¹

theorem layers_bound {H L : ℕ} (hL : 0 < L) (hh : 0 < H) :
    (layers L H).card ≤ 2^(H*L) := by
  have aux (n : ℕ) (hn : 0 < n) : 2*n ≤ 2^n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn' : n = 0
      · subst n; decide
      · rw [pow_succ]; specialize ih (by omega); omega
  rw [layers, Nat.card_Icc, mul_assoc]
  exact le_trans (by omega : 2 * (H*L) + 1 - L ≤ 2 * (H*L)) (aux _ (by positivity))

theorem exceptional_exposure {M L H : ℕ} (hh : 0 < H) (hL : 0 < L)
    (hm : M ≤ m) (hM : M ≤ 2 * H * L)
    (x : Cube m) (E : Finset (Cube m)) (hx : hit L H x E < threshold L H) :
    (successful L H M x E).card * 2^(H*L) < m.choose M := by
  have hpos : (0 : ℝ) < m.choose M := by exact_mod_cast Nat.choose_pos hm
  have hn : 0 ≤ hit L H x E := sum_nonneg fun y _ => kernel_nonneg L H x y
  have hc : ((layers L H).card : ℝ) ≤ 2^(H*L) := by exact_mod_cast layers_bound hL hh
  have hpow : (2:ℝ)^M ≤ 2^(2*H*L) := pow_le_pow_right₀ (by norm_num) hM
  have hs := successful_bound hm hh x E (L := L)
  have hb : ((successful L H M x E).card : ℝ) * 2^(H*L) < (m.choose M : ℝ) := by
    calc
      _ ≤ (m.choose M : ℝ) * 2^(2*H*L) * 2^(H*L) * hit L H x E * 2^(H*L) :=
        mul_le_mul_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hpow hpos.le) hc (by positivity)
            (by positivity)) hn)) (by positivity)
      _ = (m.choose M : ℝ) * (hit L H x E * 2^(4*H*L)) := by
        rw [show 4*H*L = 2*H*L + H*L + H*L by ring, pow_add, pow_add]
        ring
      _ < _ := by
        rw [threshold, ← one_div] at hx
        have he := (lt_div_iff₀ (by positivity : (0:ℝ) < 2^(4*H*L))).mp hx
        simpa using mul_lt_mul_of_pos_left he hpos
  exact_mod_cast hb

#print axioms exceptional_exposure
#print axioms kernel_row
#print axioms kernel_column
#print axioms supersets
end
end LocalAcceptance
