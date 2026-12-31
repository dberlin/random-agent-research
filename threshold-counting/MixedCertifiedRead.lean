module
public import MixedCertifiedDouble

@[expose] public section
namespace ThresholdCounting.Mixed.CertifiedDouble
open Finset Sketch MixedInput ParityScope
variable {n d q R : ℕ} {J : Type} (P : MixedInput (Fin n) Unit (fun _ => J) d)
  (D U : Unit → ℕ) (j : ℕ) (u : Fin n → Bool) (l : ℕ)

private theorem copied (c : Bool) (m : Finset (Fin n)) :
    (double P j u l).mergedAt (lift D 1) (cpSlot c) (m.map (cpEm j c)) = P.mergedAt D () m := by
  rw [mergedAt,dPar_cp,show lift D 1 (cpSlot c) = D () by cases c <;> rfl, mapped_sum]
  rfl

private theorem absent (c : Bool) (m : Finset (Pair n)) (hm : m ≠ ∅)
    (miss : ∀ a : P.Mk ordUnit, (P.mask ordUnit a).map (cpEm j c) ≠ m) :
    (double P j u l).mergedAt (lift D 1) (cpSlot c) m = 0 := by
  rw [mergedAt,dPar_cp]
  have ne (t) (ht : t ∈ (P.par ()).map fun t => (t.1.map (cpEm j c),t.2)) : t.1 ≠ m := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    intro eq
    have nz : s.1 ≠ ∅ := by intro h; exact hm (eq.symm.trans (by simp [h]))
    obtain ⟨a,ha⟩ := List.get_of_mem (P.mem_maskList ordUnit () hs nz)
    exact miss a ((congrArg (fun m => Finset.map (cpEm j c) m) ha).trans eq)
  rw [List.filter_eq_nil_iff.mpr (fun t ht => by simpa using ne t ht)]
  rfl

/-- Even if the two mapped masks coincide on the shared suffix, one
    nonintegral turn witnesses an original, nonexempt source mask. -/
theorem witness (a : (double P j u l).Mk dOrder)
    (bad : a ∉ (double P j u l).exemptAt dOrder (lift D 1) (lift U (2*j+l+1)) q) :
    ∃ c : Bool, ∃ b : P.Mk ordUnit, b ∉ P.exemptAt ordUnit D U q ∧
      (P.mask ordUnit b).map (cpEm j c) = (double P j u l).mask dOrder a := by
  let m := (double P j u l).mask dOrder a
  have nz : m ≠ ∅ := (((double P j u l).mem_maskList_iff dOrder m).mp
    ((double P j u l).mem_maskList_mask dOrder a)).1
  by_contra no
  apply bad
  refine mem_filter.mpr ⟨mem_univ _, fun s => ?_⟩
  have fromCopy (c : Bool) :
      ((2:ℚ)^q * (2*((double P j u l).mergedAt (lift D 1) (cpSlot c) m : ℚ) /
        (2*half (bitsAt (lift U (2*j+l+1)) (cpSlot c))))).den = 1 := by
    by_cases hit : ∃ b : P.Mk ordUnit, (P.mask ordUnit b).map (cpEm j c) = m
    · obtain ⟨b,hb⟩ := hit
      have free : b ∈ P.exemptAt ordUnit D U q := by
        by_contra h
        exact no ⟨c,b,h,hb⟩
      rw [← hb,copied,show bitsAt (lift U (2*j+l+1)) (cpSlot c) = bitsAt U () by cases c <;> rfl]
      exact (mem_filter.mp free).2 ()
    · rw [absent P D j u l c m nz (not_exists.mp hit)]
      norm_num
  cases s with
  | left => exact fromCopy false
  | right => exact fromCopy true
  | low | high => simp [coefAt,mergedAt,dPar]

/-- A coordinate of the doubled problem lies in at most two images of
    the original bad-mask set. There is no local table incidence premise. -/
theorem read (hr : P.ReadAt ordUnit D U q R) :
    (double P j u l).ReadAt dOrder (lift D 1) (lift U (2*j+l+1)) q (2*R) := by
  intro y
  let A := univ.filter fun a => a ∉ P.exemptAt ordUnit D U q ∧ idx y ∈ P.mask ordUnit a
  let send := fun (c : Bool) (a : P.Mk ordUnit) => (P.mask ordUnit a).map (cpEm j c)
  have size (c : Bool) : (A.image (send c)).card ≤ R := card_image_le.trans (hr (idx y))
  refine le_trans ?_ ((card_union_le (A.image (send false)) (A.image (send true))).trans
    ((Nat.add_le_add (size false) (size true)).trans_eq (two_mul R).symm))
  refine card_le_card_of_injOn ((double P j u l).mask dOrder) (fun a ha => ?_)
    (fun _ _ _ _ h => (double P j u l).mask_injective dOrder h)
  obtain ⟨bad,hy⟩ := (mem_filter.mp ha).2
  obtain ⟨c,b,hb,eq⟩ := witness P D U j u l a bad
  have src : b ∈ A := mem_filter.mpr ⟨mem_univ _,hb,mem_map_cpEm (eq ▸ hy)⟩
  have hit : (double P j u l).mask dOrder a ∈ A.image (send c) := mem_image.mpr ⟨b,src,eq⟩
  cases c
  · exact mem_union_left _ hit
  · exact mem_union_right _ hit

end ThresholdCounting.Mixed.CertifiedDouble
