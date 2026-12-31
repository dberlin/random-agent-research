module

public import PachFourFactor
public import PachModerateIntegral

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Finset Real
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A B C : ArrayOn ι} {i j k l : ι}

omit [DecidableEq ι] in
lemma positive_segment_closed (ha : Positive I A) (hb : Positive I B)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : Positive I (segment A B t) := by
  rcases ht.1.eq_or_lt with h | h₁
  · rw [show segment A B t = A by funext i j; simp [segment, ← h]]
    exact ha
  rcases ht.2.eq_or_lt with h | h₂
  · rw [show segment A B t = B by funext i j; simp [segment,h]]
    exact hb
  exact positive_segment ha hb ⟨h₁,h₂⟩

lemma factor_swap (hs : A i j = A j i) : factor I A i j = factor I A j i := by
  have hrest : rest I i j = rest I j i := erase_right_comm
  have hd : pairDet A i j = pairDet A j i := by unfold pairDet; rw [hs,mul_comm]
  have he : conditional A i j = conditional A j i := by
    funext k l
    unfold conditional correction
    rw [hs,hd]
    ring
  by_cases h : i = j
  · subst j; rfl
  rw [factor, factor, ite_eq_right h, ite_eq_right (Ne.symm h), hrest, he, hd]

lemma four_pair_factor (hP : Plackett ι) (hp : Positive I A)
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hl : l ∈ I) (hc : I.card = 4)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    factor I A i j = (1 - 2/π * arcsin (opposite A i j k l)) / √(pairDet A i j) := by
  refine four_factor hP hp hi hj hij ?_ hkl
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (mem_erase.mpr ⟨hjk.symm,mem_erase.mpr ⟨hik.symm,hk⟩⟩)
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨hjl.symm,mem_erase.mpr ⟨hil.symm,hl⟩⟩))
  · rw [rest, card_erase_of_mem (mem_erase.mpr ⟨hij.symm,hj⟩), card_erase_of_mem hi, hc]
    simp [hkl]

/-- The normalized derivative is the sum over six *unordered* edges. -/
lemma edgeSum_four (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hl : l ∉ ({i,j,k} : Finset ι)) (hI : I = {i,j,k,l})
    (ha : ∀ p q, A p q = A q p) (hb : ∀ p q, B p q = B q p)
    (hc : ∀ p q, C p q = C q p) (hd : ∀ p, A p p = B p p) :
    -edgeSum I A B C / 2 =
      (A i j-B i j)*factor I C i j + (A i k-B i k)*factor I C i k +
      (A j k-B j k)*factor I C j k + (A i l-B i l)*factor I C i l +
      (A j l-B j l)*factor I C j l + (A k l-B k l)*factor I C k l := by
  let f (p q : ι) := (B p q-A p q)*factor I C p q
  have he (p q : ι) : f p q = f q p := by unfold f; rw [ha p q,hb p q,factor_swap (hc p q)]
  have hz (p : ι) : f p p = 0 := by simp [f,hd]
  have hsum (g : ι → ℝ) : (∑ p ∈ I, g p) = g i + (g j + (g k + g l)) := by
    rw [hI, show ({i,j,k,l} : Finset ι) = insert l {i,j,k} by ext; simp; tauto,
      sum_insert hl, sum_insert (by simp [hij,hki.symm]), sum_insert (by simp [hkj.symm]),
      sum_singleton]
    ring
  change -(∑ p ∈ I, ∑ q ∈ I, f p q)/2 = _
  simp only [hsum, hz, he j i, he k i, he k j, he l i, he l j, he l k]
  unfold f
  ring

end PachSelection.Orthant
