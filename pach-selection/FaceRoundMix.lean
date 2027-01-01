module

public import FaceRoundStep

@[expose] public section
noncomputable section
namespace PachSelection.GramLift.Rounding
open Finset
variable {ι : Type} [DecidableEq ι] {i j : ι} {p : ι → ℝ}

def dir (i j k : ι) : ℝ := (if k = i then 1 else 0)-(if k = j then 1 else 0)

lemma slide_dir (p : ι → ℝ) (i j : ι) (t : ℝ) (k : ι) :
    slide p i j t k = p k+t*dir i j k := by
  unfold slide dir; split_ifs <;> ring

lemma dir_swap (i j k : ι) : dir j i k = -dir i j k := by unfold dir; ring

lemma dir_pair {k l : ι} (h : k ≠ l) (i j : ι) : dir i j k*dir i j l ≤ 0 := by
  by_cases hki : k = i
  · subst i
    have hlk : l ≠ k := h.symm
    simp only [dir,ite_true,ite_eq_right hlk]
    split_ifs <;> norm_num
  by_cases hkj : k = j
  · subst j
    have hlk : l ≠ k := h.symm
    simp only [dir,ite_true,ite_eq_right hlk,ite_eq_right hki]
    split_ifs <;> norm_num
  simp [dir,hki,hkj]

lemma slide_mean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ι → ℝ) (i j k : ι) :
    b/(a+b)*slide p i j a k+a/(a+b)*slide p j i b k = p k := by
  rw [slide_dir,slide_dir,dir_swap i j]
  field_simp; ring

lemma slide_product {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k l : ι} (h : k ≠ l)
    (p : ι → ℝ) (i j : ι) :
    b/(a+b)*(slide p i j a k*slide p i j a l)+a/(a+b)*(slide p j i b k*slide p j i b l) ≤ p k*p l := by
  have he : b/(a+b)*(slide p i j a k*slide p i j a l)+a/(a+b)*(slide p j i b k*slide p j i b l) =
      p k*p l+a*b*(dir i j k*dir i j l) := by
    simp only [slide_dir,dir_swap i j]
    field_simp; ring
  rw [he]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (mul_pos ha hb).le (dir_pair h i j))

lemma slide_fixed [Fintype ι] {k : ι} (hi : i ∈ fractional p) (hj : j ∈ fractional p)
    (hk : k ∉ fractional p) (d : ℝ) :
    k ∉ fractional (slide p i j d) ∧ slide p i j d k = p k := by
  have hh := slide_else (show k ≠ i from fun e => hk (e.symm ▸ hi))
    (show k ≠ j from fun e => hk (e.symm ▸ hj)) p d
  exact ⟨by simpa only [mem_fractional,hh] using hk,hh⟩

end PachSelection.GramLift.Rounding
