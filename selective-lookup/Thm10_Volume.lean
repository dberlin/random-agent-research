module

public import FirstBit

/-! A flat and the odd-address family both have faithful coordinate
projections. The former uses a basis of the restricted coordinate forms;
the latter deletes one parity coordinate. -/

@[expose] public section
namespace SelectiveLookup.Feedback
open Finset Module
open scoped Classical
noncomputable section

def volume (m B : ℕ) : ℕ := ∑ j ∈ range (B + 1), m.choose j

/-- `N(m,B)` in parity layers, including the zero layer for even B. -/
def parityCount (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => m
  | B + 2 => parityCount m B + m.choose (B + 2)

theorem pascal (m B : ℕ) : parityCount (m + 1) B = volume m B := by
  induction B using Nat.twoStepInduction with
  | zero => simp [parityCount, volume]
  | one => simp [parityCount, volume, Finset.sum_range_succ, add_comm]
  | more B ih _ =>
    rw [parityCount, ih, Nat.choose_succ_succ']
    unfold volume
    rw [sum_range_succ _ (B + 2), sum_range_succ _ (B + 1), show B + 1 + 1 = B + 2 from rfl]
    omega

private def ball (α : Type) [Fintype α] [DecidableEq α] (B : ℕ) :=
  (range (B + 1)).biUnion fun j => powersetCard j (univ : Finset α)

private theorem ball_card (α : Type) [Fintype α] [DecidableEq α] (B : ℕ) :
    (ball α B).card = volume (Fintype.card α) B := by
  unfold ball
  rw [card_biUnion]
  · simp only [card_powersetCard, card_univ, volume]
  · intro i _ j _ h
    apply Finset.disjoint_left.mpr
    intro s hs ht
    exact h ((mem_powersetCard.mp hs).2.symm.trans (mem_powersetCard.mp ht).2)

private theorem mem_ball {α : Type} [Fintype α] [DecidableEq α] {s : Finset α} {B : ℕ} :
    s ∈ ball α B ↔ s.card ≤ B := by
  simp [ball, mem_powersetCard]

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I]

private def project {κ : Type} [Fintype κ] (b : κ → ι) (x : Vec ι) :=
  univ.filter fun i => x (b i) ≠ 0

omit [Fintype ι] in
private theorem project_bound {κ : Type} [Fintype κ] (b : κ → ι) (hb : Function.Injective b)
    (x : I → ι) : (project b (oddVec x)).card ≤ Fintype.card I := by
  have hs : (project b (oddVec x)).image b ⊆ univ.image x := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    by_contra h
    have hem : (univ.filter fun k => x k = b i) = ∅ := by
      ext k
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      exact fun he => h (mem_image.mpr ⟨k, mem_univ _, he⟩)
    exact (mem_filter.mp hi).2 (by simp [oddVec, hem])
  rw [← card_image_of_injective _ hb]
  exact (card_le_card hs).trans (card_image_le.trans (card_univ.le))

omit [Fintype ι] [DecidableEq ι] in
private theorem proj_eq {κ : Type} [Fintype κ] {b : κ → ι} {x y : Vec ι}
    (he : project b x = project b y) (j : κ) : x (b j) = y (b j) := by
  have hj : x (b j) ≠ 0 ↔ y (b j) ≠ 0 := by
    simpa [project] using (show j ∈ project b x ↔ j ∈ project b y by rw [he])
  rcases FirstBit.zmod2_cases (x (b j)) with hx | hx <;>
    rcases FirstBit.zmod2_cases (y (b j)) with hy | hy <;> simp [hx,hy] at hj ⊢

private theorem flat_bound (I : Type) [Fintype I] (u : Vec ι)
    (W : Submodule (ZMod 2) (Vec ι)) {q : ℕ} (hw : finrank (ZMod 2) W ≤ q) :
    ((univ.image (oddVec : (I → ι) → Vec ι)).filter fun x => x - u ∈ W).card ≤
      volume q (Fintype.card I) := by
  let v (j : ι) : Module.Dual (ZMod 2) W := (LinearMap.proj j).comp W.subtype
  obtain ⟨κ,b,hb,hspan,hli⟩ := exists_linearIndependent' (ZMod 2) v
  have : Finite κ := Finite.of_injective b hb
  let _ : Fintype κ := Fintype.ofFinite _
  have hκ : Fintype.card κ ≤ q := by
    have h := hli.fintype_card_le_finrank
    simp only [Subspace.dual_finrank_eq] at h
    exact h.trans hw
  have hinj (w : W) (h : ∀ i, v (b i) w = 0) : (w : Vec ι) = 0 := by
    funext j
    have hj : v j ∈ Submodule.span (ZMod 2) (Set.range (v ∘ b)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨j,rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hj
    obtain ⟨c,hc⟩ := hj
    change v j w = 0
    rw [← hc, LinearMap.sum_apply]
    simp [Function.comp_apply, h]
  apply le_trans (b := (ball κ (Fintype.card I)).card)
  · refine card_le_card_of_injOn (project b) ?_ ?_
    · intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      exact mem_ball.mpr (project_bound b hb y)
    · intro x hx y hy hxy
      have hxy' : x - y ∈ W := by
        simpa using W.sub_mem (mem_filter.mp hx).2 (mem_filter.mp hy).2
      exact sub_eq_zero.mp (hinj ⟨_,hxy'⟩ fun i => sub_eq_zero.mpr (proj_eq hxy i))
  · rw [ball_card]
    exact sum_le_sum fun j _ => Nat.choose_le_choose j hκ

/-- Every short subset of the non-pivot labels arises: write its members
once and fill the unused addresses with the pivot. -/
private theorem fill (I : Type) [Fintype I] (a : ι) (s : Finset {j : ι // j ≠ a})
    (hs : s.card ≤ Fintype.card I) :
    ∃ x : I → ι, project (fun j : {j : ι // j ≠ a} => j.val) (oddVec x) = s := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥s) (β := I)
    (by simpa using hs)
  let x := Function.extend e (fun j => j.val.val) (fun _ => a)
  have hx (j : ↥s) : x (e j) = j.val.val := e.injective.extend_apply _ _ _
  refine ⟨x, ?_⟩
  ext j
  have hit (i : I) (hi : x i = j.val) : ∃ z : ↥s, z.val = j ∧ e z = i := by
    by_cases h : i ∈ Set.range e
    · obtain ⟨z,rfl⟩ := h
      exact ⟨z, Subtype.ext ((hx z).symm.trans hi), rfl⟩
    · change ¬∃ j, e j = i at h
      have ha : x i = a := by simp only [x, Function.extend, dite_eq_right h]
      exact (j.property (hi.symm.trans ha)).elim
  by_cases hj : j ∈ s
  · have h : (univ.filter fun i => x i = j.val) = {e ⟨j,hj⟩} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hi
        obtain ⟨z,hz,rfl⟩ := hit i hi
        exact congrArg e (Subtype.ext hz)
      · rintro rfl
        exact hx _
    simp [project, oddVec, h, hj]
  · have h : (univ.filter fun i => x i = j.val) = ∅ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro hi
      obtain ⟨z,hz,_⟩ := hit i hi
      exact hj (hz ▸ z.property)
    simp [project, oddVec, h, hj]

/-- Counting bound for any number of addresses, even above half the table. -/
theorem counting [Nonempty ι] (I : Type) [Fintype I] (q : ℕ) :
    parityCount (Fintype.card ι) (Fintype.card I) ≤
      affineCover (Set.range (oddVec : (I → ι) → Vec ι)) q * parityCount (q + 1) (Fintype.card I) := by
  let a : ι := Classical.arbitrary ι
  let S := univ.image (oddVec : (I → ι) → Vec ι)
  let n := affineCover (Set.range (oddVec : (I → ι) → Vec ι)) q
  have hne : {m | Covered (Set.range (oddVec : (I → ι) → Vec ι)) q m}.Nonempty := by
    let e := Fintype.equivFin (Vec ι)
    exact ⟨_, fun i => (e.symm i, ⊥), fun _ => by simp, fun s _ => ⟨e s, by simp⟩⟩
  have hc : Covered (Set.range (oddVec : (I → ι) → Vec ι)) q n := Nat.sInf_mem hne
  obtain ⟨F,hd,hcov⟩ := hc
  let A (i : Fin n) := S.filter fun x => x - (F i).1 ∈ (F i).2
  have hsub : S ⊆ univ.biUnion A := by
    intro x hx
    obtain ⟨y,_,hy⟩ := mem_image.mp hx
    obtain ⟨i,hi⟩ := hcov x ⟨y,hy⟩
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,hi⟩⟩
  let κ := {j : ι // j ≠ a}
  have he : Fintype.card κ + 1 = Fintype.card ι := by
    have h0 := Fintype.card_pos (α := ι)
    simp only [κ, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  have hb : ball κ (Fintype.card I) ⊆ S.image (project (fun j : κ => j.val)) := by
    intro s hs
    obtain ⟨x,hx⟩ := fill I a s (mem_ball.mp hs)
    exact mem_image.mpr ⟨_, mem_image.mpr ⟨x,mem_univ _,rfl⟩,hx⟩
  rw [pascal q]
  calc
    _ = (ball κ (Fintype.card I)).card := by rw [ball_card, ← pascal, he]
    _ ≤ S.card := (card_le_card hb).trans card_image_le
    _ ≤ (univ.biUnion A).card := card_le_card hsub
    _ ≤ ∑ i, (A i).card := card_biUnion_le
    _ ≤ ∑ _ : Fin n, volume q (Fintype.card I) := sum_le_sum fun i _ =>
      flat_bound I (F i).1 (F i).2 (hd i)
    _ = n * volume q (Fintype.card I) := by simp

end
end SelectiveLookup.Feedback
