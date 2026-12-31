module

public import MixedPivot
public import MixedSketchInput

@[expose] public section
namespace ThresholdCounting.Mixed.Pivot
open Sketch Sketch.Coordinates ProductPanel MixedInput ParityScope Finset
variable {n d q R : ℕ} {K : Type} {J : K → Type}
    (P : MixedInput (Fin n) K J d) (B : List (Row n)) (red : Reduced B)
    (ko : Order K) (D U : K → ℕ)

/-- Pinning can identify many distinct masks. Regroup their coefficients
before deciding whether the resulting rotation is exempt. -/
theorem merged (i : K) (m : Finset (Fin B.length)) (hm : m ≠ ∅) :
    (project P B red).mergedAt D i m = ∑ a : P.Mk ko,
      if restrictScope B (P.mask ko a) = m then P.coefAt ko D i a else 0 := by
  let f (t : Finset (Fin n) × ℚ) := if restrictScope B t.1 = m then scale t.2 (D i) else 0
  have eq : (project P B red).mergedAt D i m = ((P.par i).map f).sum := by
    rw [mergedAt,← sum_map_ite]
    simp only [project,List.map_map]
    rfl
  have part (s : Finset (Fin n)) : (((P.par i).filter fun t => t.1 = s).map f).sum =
      if restrictScope B s = m then P.mergedAt D i s else 0 := by
    split
    · rename_i h
      unfold mergedAt
      apply congrArg List.sum
      refine List.map_congr_left fun t ht => ?_
      have e : t.1 = s := of_decide_eq_true (List.mem_filter.mp ht).2
      simp only [f,e,h,↓reduceIte]
    · rename_i h
      have zero (t) (ht : t ∈ (P.par i).filter fun t => t.1 = s) : f t = 0 := by
        have e : t.1 = s := of_decide_eq_true (List.mem_filter.mp ht).2
        simp only [f,e,h,↓reduceIte]
      rw [List.map_congr_left (g := fun _ => (0 : ℤ)) zero]
      simp
  rw [eq,P.regroup ko (P.par i) f (fun _ ht hn => P.mem_maskList ko i ht hn),part]
  have e : restrictScope B ∅ = ∅ := by ext; simp [mem_scope]
  rw [e,ite_eq_right (Ne.symm hm),zero_add]
  exact sum_congr rfl fun a _ => part (P.mask ko a)

variable [Fintype K]

theorem witness (a : (project P B red).Mk ko)
    (bad : a ∉ (project P B red).exemptAt ko D U q) :
    ∃ b : P.Mk ko, b ∉ P.exemptAt ko D U q ∧
      restrictScope B (P.mask ko b) = (project P B red).mask ko a := by
  let m := (project P B red).mask ko a
  have nz : m ≠ ∅ := (((project P B red).mem_maskList_iff ko m).mp
    ((project P B red).mem_maskList_mask ko a)).1
  by_contra no
  apply bad
  refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
  let c (b : P.Mk ko) := if restrictScope B (P.mask ko b) = m then P.coefAt ko D i b else 0
  have each (b : P.Mk ko) : Grid q (2*(c b : ℚ) / (2*half (bitsAt U i))) := by
    unfold c
    split
    · rename_i hit
      have free : b ∈ P.exemptAt ko D U q := by
        by_contra bad'
        exact no ⟨b,bad',hit⟩
      exact grid_of_den ((mem_filter.mp free).2 i)
    · exact ⟨0,by simp⟩
  choose z hz using each
  have eq : (project P B red).coefAt ko D i a = ∑ b, c b := merged P B red ko D i m nz
  rw [eq,Int.cast_sum,mul_sum,Finset.sum_div,mul_sum]
  simp only [hz,← Int.cast_sum,Rat.den_intCast]

/-- No new incidence allowance even when several masks coalesce. -/
theorem read (hr : P.ReadAt ko D U q R) : (project P B red).ReadAt ko D U q R := by
  intro j
  let A := univ.filter fun a => a ∉ P.exemptAt ko D U q ∧ pivot B j ∈ P.mask ko a
  let send := fun a => restrictScope B (P.mask ko a)
  have size : (A.image send).card ≤ R := card_image_le.trans (hr (pivot B j))
  refine le_trans ?_ size
  refine card_le_card_of_injOn ((project P B red).mask ko) (fun a ha => ?_)
    (fun _ _ _ _ h => (project P B red).mask_injective ko h)
  obtain ⟨bad,hj⟩ := (mem_filter.mp ha).2
  obtain ⟨b,hb,eq⟩ := witness P B red ko D U a bad
  have hit : j ∈ restrictScope B (P.mask ko b) := eq.symm ▸ hj
  exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,hb,(mem_scope B _ j).mp hit⟩,eq⟩

end ThresholdCounting.Mixed.Pivot
