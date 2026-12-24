module

public import Signatures

@[expose] public section

namespace GeodesicConsensus
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {L : Set (Word I)} {flags : Word I → Finset I}
  {t b : ℝ} {l n k : ℕ}

/-- A successful transition retains a common signed k-subset. The modified
refresh pins all of the source flags, not only the subset ultimately counted. -/
def shared (L : Set (Word I)) (flags : Word I → Finset I) (l n k : ℕ) (x : Word I) :=
  {y | x ∈ L ∧ (flags x).card = l ∧ y ∈ L ∧ (flags y).card ≤ n ∧ k ≤ (flags x ∩ flags y).card}

def returns (L : Set (Word I)) (flags : Word I → Finset I) (l n k : ℕ) (t : ℝ) :=
  fair fun x => frozen t (flags x) x (shared L flags l n k x)

lemma frozen_nonneg (ht : t ∈ Set.Icc (0:ℝ) 1) (S : Finset I) (x : Word I) (E : Set (Word I)) :
    0 ≤ frozen t S x E := by
  unfold frozen
  have g := toss_mono (s := univ) (f := fun _ => 0)
    (g := fun R => toss R (1/2) fun Z => bit (pin S x (resample x R Z) ∈ E)) ht
    (fun _ _ => toss_positive fun _ => bit_nonneg _)
  rwa [toss_const] at g

lemma shared_count (hl : l ≤ n) (x y : Word I) :
    bit (y ∈ shared L flags l n k x) ≤ ∑ S ∈ powersetCard k (univ : Finset I),
      bit (x ∈ signature L flags n S ∧ (flags x).card = l) * bit (y ∈ signature L flags n S) := by
  have pos (S : Finset I) := mul_nonneg (bit_nonneg (x ∈ signature L flags n S ∧ (flags x).card = l))
    (bit_nonneg (y ∈ signature L flags n S))
  by_cases h : y ∈ shared L flags l n k x
  · obtain ⟨hx,ex,hy,ey,le⟩ := h
    obtain ⟨S,sub,size⟩ := exists_subset_card_eq le
    obtain ⟨a,b⟩ := subset_inter_iff.mp sub
    refine le_trans ?_ (single_le_sum (fun S _ => pos S) (mem_powersetCard.mpr ⟨subset_univ S,size⟩))
    rw [bit_true (show x ∈ signature L flags n S ∧ (flags x).card = l from ⟨⟨hx,a,ex.le.trans hl⟩,ex⟩),
      bit_true (show y ∈ signature L flags n S from ⟨hy,b,ey⟩)]
    unfold bit; split <;> norm_num
  · rw [bit_false h]; exact sum_nonneg fun S _ => pos S

/-- Take the subset count inside the same random draw before taking means. -/
theorem signature_lower (ht : t ∈ Set.Icc (0:ℝ) 1) (hl : l ≤ n) (L : Set (Word I))
    (flags : Word I → Finset I) (k : ℕ) :
    (1-t)^(l-k)*returns L flags l n k t ≤
      ∑ S ∈ powersetCard k (univ : Finset I), fair (fun x =>
        bit (x ∈ signature L flags n S)*frozen t S x (signature L flags n S)) := by
  let A := powersetCard k (univ : Finset I)
  let E := signature L flags n
  unfold returns
  rw [← fair_mul,fair_sum _ (fun S x => bit (x ∈ E S)*frozen t S x (E S))]
  apply fair_mono
  intro x
  let w := fun S => bit (x ∈ E S ∧ (flags x).card = l)
  have first : frozen t (flags x) x (shared L flags l n k x) ≤
      ∑ S ∈ A, w S*frozen t (flags x) x (E S) := by
    unfold frozen
    conv_rhs =>
      enter [2,S]; rw [← toss_mul]
    rw [sum_toss]
    apply toss_mono ht
    intro R _
    conv_rhs =>
      enter [2,S]; rw [← toss_mul]
    rw [sum_toss]
    apply toss_mono (by constructor <;> norm_num)
    intro Z _
    exact shared_count hl x _
  refine (mul_le_mul_of_nonneg_left first (pow_nonneg (sub_nonneg.mpr ht.2) _)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro S hS
  by_cases g : x ∈ E S ∧ (flags x).card = l
  · have eq : w S = 1 := bit_true g
    rw [eq,one_mul,bit_true g.1,one_mul,← g.2]
    have size := (mem_powersetCard.mp hS).2
    have bound := freeze_more ht g.1.2.1 x (E S)
    rwa [size] at bound
  · have eq : w S = 0 := bit_false g
    rw [eq,zero_mul,mul_zero]
    exact mul_nonneg (bit_nonneg _) (frozen_nonneg ht _ _ _)

/-- If the observed signed overlap beats the small-set expansion ceiling,
some k-coordinate pinning has conditional live density strictly above b. -/
theorem dense_restriction (ht : t ∈ Set.Ico (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hl : l ≤ n) (success : b^(t/2)*((n.choose k : ℝ)*density L) <
      (1-t)^(l-k)*returns L flags l n k t) :
    ∃ S : Finset I, S.card = k ∧ ∃ a, b < density (cylinder L S a) := by
  by_contra! bad
  exact success.not_ge ((signature_lower ⟨ht.1,ht.2.le⟩ hl L flags k).trans
    (signature_upper ht hb flags n bad))

end
end GeodesicConsensus
