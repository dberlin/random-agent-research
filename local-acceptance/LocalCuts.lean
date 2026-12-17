import LocalProgram

namespace LocalAcceptance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {G : Program m} {x B : Cube m}

theorem Path.split {i j n} (h : Path G x B i j n) (l : ℕ) (hl : l ≤ n) :
    ∃ z, Path G x B i z l ∧ Path G x B z j (n-l) := by
  induction h generalizing l with
  | nil i =>
    have : l = 0 := by omega
    subst l; exact ⟨i,.nil _,.nil _⟩
  | free e _ ih =>
    obtain ⟨z,ha,hb⟩ := ih l hl
    exact ⟨z,.free e ha,hb⟩
  | @read i j k n a e ha hp ih =>
    cases l with
    | zero => exact ⟨i,.nil _,.read e ha hp⟩
    | succ l =>
      obtain ⟨z,hu,hv⟩ := ih l (by omega)
      exact ⟨z,.read e ha hu,by simpa using hv⟩

def width (K m r : ℕ) := K*m/r + 1

theorem width_covers {r : ℕ} (K m : ℕ) (hr : 0 < r) : K*m ≤ r * width K m r := by
  rw [width, mul_add, mul_one]
  have he := Nat.mod_add_div (K*m) r
  have := Nat.mod_lt (K*m) hr
  omega

/-- A cut records only the endpoints and test count, not a path or its
support. Repeated cuts permit zero-cost segments. -/
def shortSegment (G : Program m) (w : ℕ) :=
  (((univ : Finset (Fin G.size)) ×ˢ (univ : Finset (Fin G.size))) ×ˢ range (w+1)).image
    (fun z => (⟨z.1.1,z.1.2,z.2,false⟩ : Segment G))

def schedules (G : Program m) (w : ℕ) : ℕ → Finset (List (Segment G))
  | 0 => {[]}
  | r+1 => ((shortSegment G w) ×ˢ schedules G w r).image fun p => p.1 :: p.2

theorem schedule_count (G : Program m) (w r : ℕ) :
    (schedules G w r).card ≤ (G.size * G.size * (w+1))^r := by
  have hc : (shortSegment G w).card ≤ G.size * G.size * (w+1) := by
    unfold shortSegment; apply card_image_le.trans; simp [card_product]
  induction r with
  | zero => simp [schedules]
  | succ r ih =>
    rw [schedules, pow_succ, mul_comm _ (G.size * G.size * (w+1))]
    apply card_image_le.trans
    rw [card_product]; exact Nat.mul_le_mul hc ih

theorem decompose {i : Fin G.size} {n : ℕ} (h : Path G x ∅ i G.sink n)
    {r w : ℕ} (hr : 0 < r) (hn : n ≤ r*w) :
    ∃ p ∈ schedules G w r, (p.map Segment.cost).sum = n ∧ linked G i p ∧
        part G p false x ∅ := by
  induction r generalizing i n with
  | zero => omega
  | succ r ih =>
    rw [Nat.succ_mul] at hn
    by_cases hr : r = 0
    · subst r
      let s : Segment G := ⟨i,G.sink,n,false⟩
      have hw : n ≤ w := by simpa using hn
      have hs : s ∈ shortSegment G w := mem_image.mpr
        ⟨((i,G.sink),n),by simp [hw],rfl⟩
      exact ⟨[s],mem_image.mpr ⟨(s,[]),mem_product.mpr ⟨hs,by simp [schedules]⟩,rfl⟩,
        by simp [s],by simp [s,linked],by simpa [part,s] using h⟩
    obtain ⟨z,hp,hq⟩ := h.split (min n w) (min_le_left _ _)
    obtain ⟨p,hm,he,hc,hf⟩ := ih hq (Nat.pos_of_ne_zero hr) (by omega)
    let s : Segment G := ⟨i,z,min n w,false⟩
    have hs : s ∈ shortSegment G w := mem_image.mpr ⟨((i,z),min n w),by simp,rfl⟩
    refine ⟨s :: p,mem_image.mpr ⟨(s,p),mem_product.mpr ⟨hs,hm⟩,rfl⟩,?_,⟨rfl,hc⟩,?_⟩
    · simp only [List.map_cons, List.sum_cons, he, s]; omega
    · intro a ha hred
      rcases List.mem_cons.mp ha with rfl|ht
      · exact hp
      · exact hf _ ht hred

/-- Select a largest common schedule class using only the graph size,
segment width, and number of cuts. -/
theorem common_schedule {X : Finset (Cube m)} {r w : ℕ} (hr : 0 < r)
    (hw : G.deadline ≤ r*w) (hX : X.Nonempty) (ha : ∀ x ∈ X, Accepts G x) :
    ∃ (p : List (Segment G)) (Y : Finset (Cube m)), p ∈ schedules G w r ∧ valid G p ∧
      Y ⊆ X ∧ Y.Nonempty ∧ (∀ y ∈ Y, part G p false y ∅) ∧
      X.card ≤ (G.size*G.size*(w+1))^r * Y.card := by
  let W := (schedules G w r).filter (valid G)
  let cls (p : List (Segment G)) := X.filter (fun x => part G p false x ∅)
  have hs : X ⊆ W.biUnion cls := by
    intro x hx
    obtain ⟨n,hn,hp⟩ := ha x hx
    obtain ⟨p,hm,he,hc,hf⟩ := decompose hp hr (hn.trans hw)
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hm,hc,he.le.trans hn⟩,mem_filter.mpr ⟨hx,hf⟩⟩
  obtain ⟨x,hx⟩ := hX
  obtain ⟨q,hq,hxq⟩ := mem_biUnion.mp (hs hx)
  obtain ⟨p,hp,hmax⟩ := exists_max_image W (fun p => (cls p).card) ⟨q,hq⟩
  refine ⟨p,cls p,(mem_filter.mp hp).1,(mem_filter.mp hp).2,filter_subset _ _,
    card_pos.mp ((card_pos.mpr ⟨x,hxq⟩).trans_le (hmax q hq)),fun _ hy => (mem_filter.mp hy).2,?_⟩
  calc
    _ ≤ ∑ p ∈ W, (cls p).card := (card_le_card hs).trans card_biUnion_le
    _ ≤ ∑ _ ∈ W, (cls p).card := sum_le_sum hmax
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans (schedule_count _ _ _))

#print axioms common_schedule
end
end LocalAcceptance
