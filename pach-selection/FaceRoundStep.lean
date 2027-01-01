module

public import FaceSignedBlocks

@[expose] public section
noncomputable section
namespace PachSelection.GramLift.Rounding
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {i j : ι} {m : ℕ}

def fractional (p : ι → ℝ) := univ.filter fun i => 0 < p i ∧ p i < 1

def Feasible (m : ℕ) (p : ι → ℝ) : Prop :=
  (∀ i, p i ∈ Set.Icc (0:ℝ) 1) ∧ (∑ i, p i) = (m:ℝ)

omit [DecidableEq ι] in
lemma mem_fractional : i ∈ fractional p ↔ 0 < p i ∧ p i < 1 := by simp [fractional]

omit [DecidableEq ι] in
lemma Feasible.boundary (hp : Feasible m p) (hi : i ∉ fractional p) : p i = 0 ∨ p i = 1 := by
  rcases (hp.1 i).1.eq_or_lt with h|h
  · exact Or.inl h.symm
  exact Or.inr ((hp.1 i).2.eq_or_lt.resolve_right fun h' => hi (mem_fractional.mpr ⟨h,h'⟩))

lemma Feasible.partner (hp : Feasible m p) (hi : i ∈ fractional p) :
    ∃ j ∈ fractional p, i ≠ j := by
  by_contra! hh
  let U := (univ.erase i).filter fun j => p j = 1
  have he : (∑ j ∈ univ.erase i, p j) = (U.card:ℝ) := by
    have hk (j : ι) (hj : j ∈ univ.erase i) : p j = if p j = 1 then 1 else 0 := by
      rcases hp.boundary (i := j) (fun h => (ne_of_mem_erase hj) (hh j h).symm) with h|h <;> simp [h]
    rw [sum_congr rfl hk,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hm := hp.2
  rw [← sum_erase_add _ _ (mem_univ i),he] at hm
  have hs : (U.card:ℝ) < m := by linarith only [hm,(mem_fractional.mp hi).1]
  have ht : (m:ℝ) < U.card+1 := by linarith only [hm,(mem_fractional.mp hi).2]
  have h₁ : U.card < m := by exact_mod_cast hs
  have h₂ : m < U.card+1 := by exact_mod_cast ht
  omega

def slide (p : ι → ℝ) (i j : ι) (d : ℝ) (k : ι) := p k + (if k = i then d else 0) - (if k = j then d else 0)

omit [Fintype ι] in
lemma slide_first (h : i ≠ j) (p : ι → ℝ) (d : ℝ) : slide p i j d i = p i+d := by simp [slide,h]
omit [Fintype ι] in
lemma slide_second (h : i ≠ j) (p : ι → ℝ) (d : ℝ) : slide p i j d j = p j-d := by simp [slide,h.symm]
omit [Fintype ι] in
lemma slide_else {k : ι} (hi : k ≠ i) (hj : k ≠ j) (p : ι → ℝ) (d : ℝ) : slide p i j d k = p k := by
  simp [slide,hi,hj]

def reach (p : ι → ℝ) (i j : ι) := min (1-p i) (p j)

omit [DecidableEq ι] in
lemma reach_pos (hi : i ∈ fractional p) (hj : j ∈ fractional p) : 0 < reach p i j :=
  lt_min (sub_pos.mpr (mem_fractional.mp hi).2) (mem_fractional.mp hj).1

lemma Feasible.slide (hp : Feasible m p) (h : i ≠ j) :
    Feasible m (Rounding.slide p i j (reach p i j)) := by
  have hd := le_min (sub_nonneg.mpr (hp.1 i).2) (hp.1 j).1
  constructor
  · intro k
    by_cases hk : k = i
    · rw [hk,slide_first h,reach]
      exact ⟨add_nonneg (hp.1 i).1 hd,by linarith only [min_le_left (1-p i) (p j)]⟩
    by_cases hk' : k = j
    · rw [hk',slide_second h,reach]
      exact ⟨sub_nonneg.mpr (min_le_right _ _),(sub_le_self _ hd).trans (hp.1 j).2⟩
    rw [slide_else hk hk']; exact hp.1 k
  simp [Rounding.slide,sum_sub_distrib,sum_add_distrib,hp.2]

lemma slide_lt (hi : i ∈ fractional p) (hj : j ∈ fractional p) (h : i ≠ j) :
    (fractional (slide p i j (reach p i j))).card < (fractional p).card := by
  apply card_lt_card
  constructor
  · intro k hk
    by_cases hki : k = i
    · exact hki.symm ▸ hi
    by_cases hkj : k = j
    · exact hkj.symm ▸ hj
    simpa only [mem_fractional,slide_else hki hkj] using hk
  intro hs
  rcases le_total (1-p i) (p j) with hl|hl
  · have hx := (mem_fractional.mp (hs hi)).2
    rw [slide_first h,reach,min_eq_left hl] at hx
    linarith only [hx]
  have hx := (mem_fractional.mp (hs hj)).1
  rw [slide_second h,reach,min_eq_right hl,sub_self] at hx
  exact lt_irrefl _ hx

end PachSelection.GramLift.Rounding
