module

public import MatchDesign

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.MonomialCover.Design
open Classical Finset Guard

variable {r t b : ℕ} {U G D : Type} {P : Design r t U G D}

/-- In each gadget reserve the unique missed edge, or any tuple if there is none. -/
private theorem reserve (ht : 1 ≤ t) {A : Finset (Fin r × U)} (h : P.Meets A) (d : D) :
    ∃ e : Tuple r t, ∀ f, P.Miss A d f → f = e := by
  by_cases hm : ∃ f, P.Miss A d f
  · obtain ⟨e, he⟩ := hm
    exact ⟨e, fun f hf => h d f e hf he⟩
  · exact ⟨fun _ => ⟨0, ht⟩, fun f hf => (hm ⟨f, hf⟩).elim⟩

/-- With no output copies the guard's vertices are all private input points. -/
private def privatePoint (d : D) : Example.Vert Empty r t 0 → Fin r × Input r t U D
  | ⟨none, j⟩ => Empty.elim j.1
  | ⟨some i, v⟩ => (i, .inr (d, v))

/-- Expose the specified mark and pay one output singleton per gadget.
All rows outside these outputs are covered at every one of their input points. -/
theorem upper_plan [Fintype U] [Fintype G] [Fintype D] (hr : 3 ≤ r) (ht : 1 ≤ t)
    (hp : P.Priced b) {z : G} (hz : z ∈ P.marked) :
    ∃ (C : Finset (Fin r × Input r t U D)) (B : Finset (Label r t G D)),
      P.Pays hr C (insert (.inl z) B) ∧ C.card + B.card + 1 ≤ b + fee r t D ∧
      .inl z ∉ B := by
  obtain ⟨A, ha, hm, hpure⟩ := hp.expose z hz
  choose e he using reserve ht hm
  let lift : Fin r × U → Fin r × Input r t U D := fun v => (v.1, .inl v.2)
  let block (d : D) := (Example.near Empty hr (e d) 0).image (privatePoint (U := U) d)
  let C := A.image lift ∪ univ.biUnion block
  let out : D → Label r t G D := fun d => .inr (d, .inr (e d))
  let B := univ.image out
  have effective {x : Fin r → U} (hx : Hit A x) : Hit C (fun i => .inl (x i)) := by
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, mem_union_left _ (mem_image_of_mem lift hi)⟩
  have guard (d : D) (l : Example.Label r t 0) (hl : l ≠ .inl (e d)) :
      Hit C (fun i => .inr (d, Example.vertex hr l i)) := by
    obtain ⟨i, hi⟩ := Example.critical_cover Empty hr (e d) l hl
    exact ⟨i, mem_union_right _ (mem_biUnion.mpr ⟨d, mem_univ d,
      mem_image.mpr ⟨_, hi, rfl⟩⟩)⟩
  refine ⟨C, B, ?_, ?_, ?_⟩
  · rintro (w | ⟨d, l | f⟩) h
    · have hw : w ≠ z := by rintro rfl; exact h (mem_insert_self _ _)
      exact ⟨effective (hpure w hw), by simp [right]⟩
    · exact ⟨guard d (.inr (.inl l)) (by simp), by simp [right]⟩
    · have hf : f ≠ e d := by
        rintro rfl
        exact h (mem_insert_of_mem (mem_image_of_mem out (mem_univ d)))
      refine ⟨guard d (.inl f) (by simpa using hf), ?_⟩
      intro x hx
      rw [right, Option.map_eq_some_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      apply effective
      by_contra hmiss
      exact hf (he d f ⟨y, hy, hmiss⟩)
  · have hb (d : D) : (block d).card ≤ r * (2*t-1) := by
      apply card_image_le.trans
      have hs := Example.near_size Empty hr ht (e d) 0
      omega
    have hblocks : (univ.biUnion block).card ≤ Fintype.card D * (r * (2*t-1)) := by
      refine card_biUnion_le.trans ?_
      simpa using sum_le_sum (s := univ) (fun d _ => hb d)
    have hc : C.card ≤ A.card + Fintype.card D * (r * (2*t-1)) :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le hblocks)
    have ho : B.card ≤ Fintype.card D := card_image_le.trans (le_of_eq card_univ)
    rw [fee, Nat.mul_add, Nat.mul_one]
    omega
  · simp [B, out]

#check upper_plan
#print axioms upper_plan
end SliceCore.Block.Rectangular.MonomialCover.Design
