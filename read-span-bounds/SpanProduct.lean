import SpanModel

noncomputable section
namespace Discovery
open GrowingBudget Finset Real
open scoped Classical
variable {m n N r w : ℕ}

private theorem path_bound {P : Program m N} {a b : Fin N} {l : List (Test m)}
    (hp : P.Path a b l) : a.val + l.length ≤ b.val := by
  induction hp with
  | nil => simp
  | free edge _ ih => have := P.dag _ _ _ edge; omega
  | read edge _ ih => have := P.dag _ _ _ edge; simp only [List.length_cons]; omega

/-- Glue at the common nodes first. Topological order bounds the length of
    this new path, without any relation between the lengths of the pieces. -/
private theorem accept_segments {P : Program m N} {v : Fin (r+1) → Fin N} {x : Input m}
    (hs : v 0 = P.source) (he : v (Fin.last r) = P.sink)
    (h : ∀ i : Fin r, ∃ l, P.Path (v i.castSucc) (v i.succ) l ∧ Program.Hits x l) :
    P.Accept N x := by
  have full : ∃ l, P.Path (v 0) (v (Fin.last r)) l ∧ Program.Hits x l := by
    clear hs he
    induction r with
    | zero => exact ⟨[], .nil _, by simp [Program.Hits]⟩
    | succ r ih =>
      obtain ⟨l,hp,hh⟩ := h 0
      obtain ⟨l',hp',hh'⟩ := ih (v := fun i => v i.succ) (fun i => h i.succ)
      exact ⟨l ++ l', hp.append hp', fun j hj => (List.mem_append.mp hj).elim (hh j) (hh' j)⟩
  rw [hs,he] at full
  obtain ⟨l,hp,hh⟩ := full
  exact ⟨l,hp,hh,(Nat.le_add_left _ _).trans ((path_bound hp).trans P.sink.isLt.le)⟩

/-- The counting part of `Seeds` needs only the cell footprints. Use empty
    paths to instantiate it; the actual segments are supplied separately. -/
private theorem cell_product {L : Lists n r w} {s : Scale} (C : Cells L s ∅)
    (e : Fin n ↪ Fin m) (z : Input m) (P : Program m N)
    (cover : ∀ x ∈ L.domain, ∀ q : Input n,
      (∀ i : Fin r, ∃ y ∈ L.domain, ∀ j ∈ L.touched y i, q j = y j) →
        P.Accept N (fill e z q)) :
    ∃ x ∈ L.domain, ∃ A B, s.Admissible A B ∧ SliceProduct e z P A B x := by
  let D : Program n 1 := ⟨0,0,fun _ _ _ => False,fun _ _ _ h => h.elim⟩
  let S := C.seeds (P := D) (v := fun _ => 0) (t := 0) (by
    intro x _ i A _
    exact ⟨[],.nil _,by simp [Program.Hits],by simp [Program.quota],by simp⟩)
  have enough : S.Enough := by
    have h : Margins S.live.card S.a S.b S.c S.d S.Z.card := C.margins
    have hp : 0 < (S.Z.card:ℝ) * S.d * ((S.live.card-S.c).choose S.b:ℝ) := by exact_mod_cast h.pos
    unfold Seeds.Enough
    nlinarith only [hp, mul_le_mul_of_nonneg_left h.red (Nat.cast_nonneg (α := ℝ) S.Z.card),
      mul_le_mul_of_nonneg_left h.white (Nat.cast_nonneg (α := ℝ) S.d)]
  obtain ⟨B,x,hb,hx,hu,hv⟩ := S.select enough
  have hcard := (mem_powersetCard.mp hb).2
  let Y := S.Z.filter fun y => S.code B y = S.code B x
  let get := fun y : Input n => fun i : ↥B => y i
  have cls {y} (hy : y ∈ Y) : y ∈ S.Z ∧ S.A y = S.A x ∧ ∀ i ∉ B, y i = x i := by
    obtain ⟨hy,hcode⟩ := mem_filter.mp hy
    refine ⟨hy,congrArg Prod.fst hcode,?_⟩
    intro i hi
    by_cases hl : i ∈ S.live
    · exact congrFun (congrArg Prod.snd hcode) ⟨i,mem_sdiff.mpr ⟨hl,hi⟩⟩
    · exact S.fixed y hy x hx i hl
  have inj : Set.InjOn get Y := by
    intro y hy y' hy' eq
    funext i
    by_cases hi : i ∈ B
    · exact congrFun eq ⟨i,hi⟩
    · exact ((cls hy).2.2 i hi).trans ((cls hy').2.2 i hi).symm
  have disj : Disjoint (S.A x) B := by
    have hn : (S.survivors B x).Nonempty := by
      rw [← card_pos]
      exact_mod_cast (exp_pos _).trans_le hu
    obtain ⟨u,hu⟩ := hn
    obtain ⟨hu,miss⟩ := mem_filter.mp hu
    exact disjoint_left.mpr fun i hi hbi =>
      (mem_sdiff.mp (miss hbi)).2 ((S.footprint x hx u hu).1 hi)
  refine ⟨x,C.marked hx,S.A x,B,?_,S.survivors B x,Y.image get,?_,?_,?_⟩
  · refine ⟨disj,?_,?_,?_,?_⟩
    · rw [(S.positions x hx).2]; exact C.lower
    · rw [(S.positions x hx).2,hcard]; exact C.order
    · rw [hcard]; exact C.upper
    · rw [(S.positions x hx).2,hcard]; exact C.ratio
  · rwa [(S.positions x hx).2]
  · rw [card_image_iff.mpr inj,hcard]; exact hv
  intro u h₁ b h₂
  obtain ⟨hu,miss⟩ := mem_filter.mp h₁
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h₂
  obtain ⟨hy,ha,eq⟩ := cls hy
  apply cover x (C.marked hx)
  intro i
  by_cases hi : i ∈ C.R
  · let t : Input n := fun j => if h : j ∈ S.A x then u ⟨j,h⟩ else x j
    refine ⟨t,(C.completions x hx u hu).1,?_⟩
    intro j hj
    have hjB : j ∉ B := by
      intro hjB
      obtain ⟨hl,hn⟩ := mem_sdiff.mp (miss hjB)
      exact hn (mem_union_right _ (mem_inter.mpr ⟨hl,mem_biUnion.mpr ⟨i,hi,hj⟩⟩))
    simp [box,t,hjB]
  · refine ⟨y,C.marked hy,?_⟩
    intro j hj
    have hjA : j ∉ S.A x := by
      rw [← ha]
      intro hjA
      obtain ⟨y',hy',same,diff⟩ := C.varying y hy j hjA
      exact L.white_avoids (C.marked hy) hy' same diff hi hj
    by_cases hjB : j ∈ B
    · simp [box,hjA,hjB,get]
    · simp [box,hjA,hjB,eq j hjB]

/-- A common cut yields lists on the prescribed cube. Each first hit
    identifies an actual segment, including all its tests outside the cube. -/
theorem slice_product (P : Program m N) (e : Fin n ↪ Fin m) (z : Input m)
    (v : Fin (r+1) → Fin N) (H : Finset (Input n)) (hc : ∀ x ∈ H, Cut P e w v (fill e z x)) :
    ∃ L : Lists n r w, L.domain = H ∧ ∀ s : Scale, Nonempty (Cells L s ∅) →
      ∃ x ∈ H, ∃ A B, s.Admissible A B ∧ SliceProduct e z P A B x := by
  choose! path hpath using fun x hx i => (hc x hx).2.2 i
  let L : Lists n r w := ⟨H,fun x i => support e (path x i),fun x hx i => (hpath x hx i).2.2⟩
  refine ⟨L,rfl,?_⟩
  rintro s ⟨C⟩
  apply cell_product C e z P
  intro x hx q hq
  apply accept_segments (hc x hx).1 (hc x hx).2.1
  intro i
  obtain ⟨y,hy,agree⟩ := hq i
  obtain ⟨ha,hit,_⟩ := L.first_spec hy i
  obtain ⟨hp,hh,_⟩ := hpath (L.first y i) ha i
  refine ⟨_,hp,?_⟩
  intro j hj
  refine Eq.trans ?_ (hh j hj)
  by_cases h : ∃ k, e k = j.1
  · obtain ⟨k,hk⟩ := h
    have mem : k ∈ L.touched y i := mem_filter.mpr
      ⟨mem_univ _,List.mem_map.mpr ⟨j,hj,hk.symm⟩⟩
    rw [← hk,fill_apply,fill_apply]
    exact (agree k mem).trans (hit k mem)
  · rw [fill_outside e z _ h,fill_outside e z _ h]

#print axioms slice_product
end Discovery
