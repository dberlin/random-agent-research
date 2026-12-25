module

public import CliqueColex

@[expose] public section
namespace SliceCore.Block.JointKernel.Clique
open Finset Finset.Colex
open scoped FinsetFamily
variable {A : Family} {n t r : ℕ}

theorem inside (a : IsInitSeg A t) (h : #A ≤ n.choose t) : A ⊆ (range n).powersetCard t :=
  nested a (full _ _) (by simpa using h)

theorem count_choose (ht : 0 < t) (n : ℕ) : count t (n.choose t) = n.choose (t+1) := by
  obtain ⟨a,ha⟩ := first_spec ht (n.choose t)
  have e := eq_of_subset_of_card_le (inside a ha.le) (by simp [ha])
  rw [count, e]
  have eq : cliques t ((range n).powersetCard t) = (range n).powersetCard (t+1) := by
    ext s
    constructor
    · intro h
      refine mem_powersetCard.mpr ⟨?_, ((mem_cliques ht).mp h).1⟩
      apply ((mem_powersetCard.mp (mem_filter.mp h).1).1).trans
      exact biUnion_subset_iff_forall_subset.mpr fun _ hu => (mem_powersetCard.mp hu).1
    intro h
    obtain ⟨hs, cs⟩ := mem_powersetCard.mp h
    exact (mem_cliques ht).mpr ⟨cs, fun i hi => mem_powersetCard.mpr
      ⟨(erase_subset i s).trans hs, by rw [card_erase_of_mem hi, cs]; rfl⟩⟩
  simp [eq]

theorem count_mono (ht : 0 < t) {a b : ℕ} (h : a ≤ b) : count t a ≤ count t b :=
  clique_bound ht ((first_spec ht a).2.le.trans h)

theorem count_zero (ht : 0 < t) (h : r ≤ t) : count t r = 0 := by
  by_contra ne
  obtain ⟨s, hs⟩ := card_pos.mp (Nat.pos_of_ne_zero ne : 0 < #(cliques t (first t r)))
  obtain ⟨cs, hs'⟩ := (mem_cliques ht).mp hs
  have le := card_le_card_of_injOn s.erase (t := first t r) (fun _ hi => hs' _ hi) s.erase_injOn
  rw [cs, (first_spec ht r).2] at le
  omega

private theorem local_shadow (ht : 0 < t) (hn : n < 2*t)
    (a : Set.Sized t (A : Set (Finset ℕ))) (sub : ∀ s ∈ A, s ⊆ range n) : #A ≤ #(∂ A) := by
  obtain ⟨D, rfl⟩ := lift_family sub
  have le := local_lubell_yamamoto_meshalkin_inequality_mul (sized_val a)
  rw [Fintype.card_fin] at le
  simp only [shadow_val, card_image_of_injective _ (image_injective Fin.val_injective)]
  exact Nat.le_of_mul_le_mul_right (le.trans (Nat.mul_le_mul_left _ (by omega))) ht

/-- In at most `2t` vertices, peel off the last vertex. Its link is at or
above the middle level, so local LYM pays for every removed set. -/
private theorem small_initial (ht : 0 < t) (hn : n ≤ 2*t) (a : IsInitSeg A (t+1))
    (pos : 0 < #A) (h : #A ≤ n.choose (t+1)) : #A + t ≤ #(∂ A) := by
  induction n generalizing A with
  | zero => rw [Nat.choose_eq_zero_of_lt (by omega)] at h; omega
  | succ n ih =>
    obtain ⟨s,hs⟩ := card_pos.mp pos
    have sub := inside a h
    have sn := card_le_card (mem_powersetCard.mp (sub hs)).1
    rw [a.1 hs,card_range] at sn
    by_cases small : n ≤ t
    · have e : n = t := by omega
      subst n
      rw [Nat.choose_self] at h
      have le := card_le_card_of_injOn s.erase (t := ∂ A)
        (fun _ hi => erase_mem_shadow hs hi) s.erase_injOn
      rw [a.1 hs] at le
      omega
    by_cases fits : #A ≤ n.choose (t+1)
    · exact ih (by omega) a pos fits
    let B := (range n).powersetCard (t+1)
    have cb : #B = n.choose (t+1) := by simp [B]
    have ba : B ⊆ A := nested (full _ _) a (by omega)
    have old := ih (by omega) (full n (t+1)) (cb.symm ▸ Nat.choose_pos (by omega)) cb.le
    let D := A \ B
    have last : ∀ s ∈ D, n ∈ s := by
      intro u hu
      obtain ⟨uA,un⟩ := mem_sdiff.mp hu
      by_contra hn'
      apply un
      refine mem_powersetCard.mpr ⟨fun i hi => mem_range.mpr ?_, a.1 uA⟩
      exact lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp ((mem_powersetCard.mp
        (sub uA)).1 hi))) (ne_of_mem_of_not_mem hi hn')
    let L := D.image fun s => s.erase n
    have cl : #L + #B = #A := by
      have inj : Set.InjOn (fun s : Finset ℕ => s.erase n) D := by
        intro x hx y hy e
        exact (insert_erase (last x hx)).symm.trans
          ((congrArg (insert n) e).trans (insert_erase (last y hy)))
      rw [show #L = #D from card_image_of_injOn inj]
      exact card_sdiff_add_card_eq_card ba
    have sz : Set.Sized t (L : Set (Finset ℕ)) := by
      intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      rw [card_erase_of_mem (last v hv), a.1 (mem_sdiff.mp hv).1]; rfl
    have bound : ∀ u ∈ L, u ⊆ range n := by
      intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      intro i hi
      obtain ⟨ine,hi'⟩ := mem_erase.mp hi
      have := mem_range.mp ((mem_powersetCard.mp (sub (mem_sdiff.mp hv).1)).1 hi')
      exact mem_range.mpr (by omega)
    have le := local_shadow ht (show n < 2*t by omega) sz bound
    have fresh : ∀ u ∈ ∂ L, n ∉ u := by
      intro u hu hi
      obtain ⟨v,hv,sub'⟩ := exists_subset_of_mem_shadow hu
      exact (Nat.lt_irrefl _) (mem_range.mp (bound v hv (sub' hi)))
    have inj : Set.InjOn (insert n : Finset ℕ → Finset ℕ) (∂ L) := by
      intro x hx y hy e
      simpa only [erase_insert (fresh x hx), erase_insert (fresh y hy)] using
        congrArg (fun s : Finset ℕ => s.erase n) e
    have inc : (∂ L).image (insert n) ⊆ (∂ A) \ (∂ B) := by
      intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      apply mem_sdiff.mpr
      constructor
      · obtain ⟨w,hw,i,hi,rfl⟩ := mem_shadow_iff.mp hv
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
        rw [← erase_insert_of_ne (mem_erase.mp hi).1.symm, insert_erase (last z hz)]
        exact erase_mem_shadow (mem_sdiff.mp hz).1 (mem_erase.mp hi).2
      · intro hh
        obtain ⟨w,hw,sub'⟩ := exists_subset_of_mem_shadow hh
        exact (Nat.lt_irrefl _) (mem_range.mp ((mem_powersetCard.mp hw).1
          (sub' (mem_insert_self _ _))))
    have new := card_le_card inc
    rw [card_image_of_injOn inj] at new
    have tot := card_sdiff_add_card_eq_card (shadow_mono ba)
    change #B + t ≤ #(∂ B) at old
    omega

theorem small_shadow (ht : 0 < t) (a : Set.Sized (t+1) (A : Set (Finset ℕ)))
    (pos : 0 < #A) (h : #A ≤ (2*t).choose (t+1)) : #A + t ≤ #(∂ A) := by
  obtain ⟨b,hb⟩ := first_spec (show 0 < t+1 by omega) #A
  have le := small_initial ht le_rfl b (hb.symm ▸ pos) (hb.le.trans h)
  exact (by simpa only [hb] using le.trans (shadow_min a b hb.le))

private theorem complement_gap (ht : 0 < t) (a : IsInitSeg A t)
    (large : (2*t).choose t ≤ #A) (h : #A < (2*t+1).choose t) :
    #(cliques t A) + t ≤ #A := by
  let U := range (2*t+1)
  let D := U.powersetCard t \ A
  have cd : #D + #A = (2*t+1).choose t := by
    simpa [U,D] using card_sdiff_add_card_eq_card (inside a h.le)
  let E := D.image (fun s => U \ s)
  have ce : #E = #D := by
    apply card_image_of_injOn
    intro x hx y hy e
    have ex := Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_sdiff.mp hx).1).1
    have ey := Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_sdiff.mp hy).1).1
    exact ex.symm.trans ((congrArg (fun u => U \ u) e).trans ey)
  have sized : Set.Sized (t+1) (E : Set (Finset ℕ)) := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨sub, sz⟩ := mem_powersetCard.mp (mem_sdiff.mp hv).1
    rw [card_sdiff_of_subset sub,sz,show #U = 2*t+1 from card_range _]; omega
  have eq : (2*t+1).choose (t+1) = (2*t+1).choose t := by
    simpa only [show 2*t+1-t = t+1 by omega] using Nat.choose_symm (show t ≤ 2*t+1 by omega)
  have pascal := Nat.choose_succ_succ (2*t) t
  change (2*t+1).choose (t+1) = (2*t).choose t + (2*t).choose (t+1) at pascal
  have le := small_shadow ht sized (by omega) (by omega)
  have bounded : ∀ u ∈ ∂ E, u ⊆ U := by
    intro u hu
    obtain ⟨v,hv,sub⟩ := exists_subset_of_mem_shadow hu
    obtain ⟨w,_,rfl⟩ := mem_image.mp hv
    exact sub.trans sdiff_subset
  have inc : #(∂ E) ≤ #(U.powersetCard (t+1) \ cliques t A) := by
    apply card_le_card_of_injOn (fun s => U \ s)
    · intro u hu
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, ?_⟩
      · rw [card_sdiff_of_subset (bounded u hu), sized.shadow hu,
          show #U = 2*t+1 from card_range _]; omega
      intro bad
      obtain ⟨v,hv,i,hi,rfl⟩ := mem_shadow_iff.mp hu
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      obtain ⟨iw,nw⟩ := mem_sdiff.mp hi
      change U \ (U \ w).erase i ∈ cliques t A at bad
      rw [sdiff_erase iw,Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_sdiff.mp hw).1).1] at bad
      have mem := ((mem_cliques ht).mp bad).2 i (mem_insert_self _ _)
      rw [erase_insert nw] at mem
      exact (mem_sdiff.mp hw).2 mem
    intro x hx y hy e
    exact (Finset.sdiff_sdiff_eq_self (bounded x hx)).symm.trans
      ((congrArg (fun u => U \ u) e).trans (Finset.sdiff_sdiff_eq_self (bounded y hy)))
  have cl : cliques t A ⊆ U.powersetCard (t+1) := by
    intro u hu
    refine mem_powersetCard.mpr ⟨?_, ((mem_cliques ht).mp hu).1⟩
    apply ((mem_powersetCard.mp (mem_filter.mp hu).1).1).trans
    exact biUnion_subset_iff_forall_subset.mpr fun _ hv => (mem_powersetCard.mp (inside a h.le hv)).1
  have tot := card_sdiff_add_card_eq_card cl
  rw [card_powersetCard, show #U = 2*t+1 from card_range _] at tot
  omega

/-- The integral gap, including the upper tail just below the middle binomial. -/
theorem gap (ht : 0 < t) (hr : t ≤ r) (h : r < (2*t+1).choose t) : count t r + t ≤ r := by
  obtain ⟨a,ha⟩ := first_spec ht r
  by_cases big : (2*t).choose t ≤ r
  · exact (complement_gap ht a (big.trans ha.ge) (ha.le.trans_lt h)).trans ha.le
  by_cases pos : 0 < count t r
  · have le := count_mono ht (le_of_not_ge big)
    rw [count_choose ht] at le
    exact (small_shadow ht (initial_cliques ht a).1 pos le).trans
      ((card_le_card (shadow_subset ht)).trans ha.le)
  omega

theorem threshold (ht : 0 < t) {e m : ℕ} (dim : r ≤ m) (pos : 0 < count t r)
    (cost : r ≤ count t r + e) : (if t ≤ e then t+1 else (2*t+1).choose t) ≤ m := by
  have small : t < r := lt_of_not_ge fun h => pos.ne' (count_zero ht h)
  split
  · omega
  by_contra! bad
  have := gap ht small.le (dim.trans_lt bad)
  omega

#check inside
#print axioms inside
#check count_choose
#print axioms count_choose
#check count_mono
#print axioms count_mono
#check count_zero
#print axioms count_zero
#check small_shadow
#print axioms small_shadow
#check gap
#print axioms gap
#check threshold
#print axioms threshold
end SliceCore.Block.JointKernel.Clique
