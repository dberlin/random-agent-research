import TreeModel

noncomputable section
namespace RestrictionEnvelope.Tree
open Finset
open scoped Classical
variable {κ : Type} [DecidableEq κ]

private abbrev Family (κ : Type) := Finset (Finset κ)
private abbrev Decoder (κ : Type) := List Bool → Family κ × List Bool

/-- A decoder consumes one tree, leaving the following sibling's bits untouched. -/
private def Parses (A : Finset κ) (U : Family κ) (f : Decoder κ) :=
  ∀ S : Family κ, ∃ (w : List Bool) (C : Family κ),
    w.length ≤ 2 * (U ∩ S).card + 1 ∧ C ⊆ U ∧ C.card ≤ (U ∩ S).card + 1 ∧
    Disjoint C S ∧ (∀ x ∈ A, x ∈ C.biUnion id ∨ ({x} : Finset κ) ∈ S) ∧
    ∀ tail, f (w ++ tail) = (C, tail)

private structure Plan (A : Finset κ) (h : ℕ) where
  layer : ℕ → Family κ
  nodes : Family κ
  decode : Decoder κ
  inside : ∀ I ∈ nodes, I.Nonempty ∧ I ⊆ A
  occurs : ∀ I ∈ nodes, ∃ d ≤ h, I ∈ layer d
  included : ∀ d, layer d ⊆ nodes
  apart : ∀ d, (layer d : Set (Finset κ)).PairwiseDisjoint id
  last : layer h = A.image (fun x => {x})
  parses : Parses A nodes decode

private def terminal (U : Family κ) : Decoder κ
  | false :: t => (U,t)
  | true :: t => (∅,t)
  | [] => (∅,[])

private def smallPlan (A : Finset κ) (h : ℕ) (ha : A.card ≤ 1) : Plan A h := by
  let U := A.image (fun x => ({x} : Finset κ))
  have hu : U.card ≤ 1 := card_image_le.trans ha
  refine ⟨fun _ => U,U,terminal U,?_,?_,fun _ => Subset.rfl,?_,rfl,?_⟩
  · intro I hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact ⟨singleton_nonempty _,singleton_subset_iff.mpr hx⟩
  · exact fun _ hi => ⟨0,Nat.zero_le _,hi⟩
  · intro _ I hi J hj hne
    exact (hne (card_le_one.mp hu _ hi _ hj)).elim
  · intro S
    by_cases hd : Disjoint U S
    · refine ⟨[false],U,by simp,Subset.rfl,hu.trans (by omega),hd,?_,fun _ => rfl⟩
      intro x hx
      exact Or.inl (mem_biUnion.mpr ⟨{x},mem_image_of_mem _ hx,mem_singleton_self x⟩)
    · obtain ⟨I,hi,hs⟩ := not_disjoint_iff.mp hd
      refine ⟨[true],∅,by simp,empty_subset _,by simp,disjoint_empty_left S,?_,fun _ => rfl⟩
      intro x hx
      have he : ({x} : Finset κ) = I := card_le_one.mp hu _ (mem_image_of_mem _ hx) _ hi
      exact Or.inr (he.symm ▸ hs)

private def branch (A : Finset κ) (f g : Decoder κ) : Decoder κ
  | false :: t => ({A},t)
  | true :: t =>
    let l := f t
    let r := g l.2
    (l.1 ∪ r.1,r.2)
  | [] => (∅,[])

private lemma branch_parses {A B C : Finset κ} {U V : Family κ} {f g : Decoder κ}
    (he : B ∪ C = A) (hd : Disjoint U V) (ha : A ∉ U ∪ V)
    (hf : Parses B U f) (hg : Parses C V g) :
    Parses A (insert A (U ∪ V)) (branch A f g) := by
  intro S
  by_cases hs : A ∈ S
  · obtain ⟨w,X,hw,hx,hxc,hxd,hxb,hf'⟩ := hf S
    obtain ⟨v,Y,hv,hy,hyc,hyd,hyc',hg'⟩ := hg S
    have count : (insert A (U ∪ V) ∩ S).card = (U ∩ S).card + (V ∩ S).card + 1 := by
      rw [show insert A (U ∪ V) ∩ S = insert A ((U ∩ S) ∪ (V ∩ S)) by
        ext; simp only [mem_inter,mem_insert,mem_union]; grind,
        card_insert_of_notMem (by simp [hs,show A ∉ U from fun h => ha (mem_union_left _ h),
          show A ∉ V from fun h => ha (mem_union_right _ h)]),
        card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)]
    refine ⟨true :: (w ++ v),X ∪ Y,?_,?_,?_,disjoint_union_left.mpr ⟨hxd,hyd⟩,?_,?_⟩
    · rw [List.length_cons,List.length_append,count]; omega
    · exact (union_subset_union hx hy).trans (subset_insert _ _)
    · rw [count]; exact (card_union_le _ _).trans (by omega)
    · intro x h
      rw [← he,mem_union] at h
      rcases h with hb | hc
      · simpa only [union_biUnion,mem_union] using
          (show (x ∈ X.biUnion id ∨ x ∈ Y.biUnion id) ∨ ({x} : Finset κ) ∈ S from
            (hxb x hb).imp_left Or.inl)
      · simpa only [union_biUnion,mem_union] using
          (show (x ∈ X.biUnion id ∨ x ∈ Y.biUnion id) ∨ ({x} : Finset κ) ∈ S from
            (hyc' x hc).imp_left Or.inr)
    · intro t
      simp only [List.cons_append,List.append_assoc,branch,hf',hg']
  · refine ⟨[false],{A},by simp,singleton_subset_iff.mpr (mem_insert_self _ _),by simp,
      disjoint_singleton_left.mpr hs,?_,fun _ => rfl⟩
    intro x hx
    exact Or.inl (mem_biUnion.mpr ⟨A,mem_singleton_self _,hx⟩)

private def join {A B C : Finset κ} {h : ℕ} (he : B ∪ C = A) (hd : Disjoint B C)
    (hb : B.Nonempty) (hc : C.Nonempty) (p : Plan B h) (q : Plan C h) : Plan A (h+1) := by
  have hba : B ⊆ A := he ▸ subset_union_left
  have hca : C ⊆ A := he ▸ subset_union_right
  have cross : ∀ I ∈ p.nodes, ∀ J ∈ q.nodes, Disjoint I J :=
    fun I hi J hj => hd.mono (p.inside I hi).2 (q.inside J hj).2
  have dn : Disjoint p.nodes q.nodes := by
    refine disjoint_left.mpr fun I hi hj => ?_
    obtain ⟨x,hx⟩ := (p.inside I hi).1
    exact disjoint_left.mp (cross I hi I hj) hx hx
  have fresh : A ∉ p.nodes ∪ q.nodes := by
    intro ha
    rcases mem_union.mp ha with h | h
    · obtain ⟨x,hx⟩ := hc
      exact disjoint_left.mp hd ((p.inside A h).2 (hca hx)) hx
    · obtain ⟨x,hx⟩ := hb
      exact disjoint_left.mp hd hx ((q.inside A h).2 (hba hx))
  let L : ℕ → Family κ := fun d => Nat.casesOn d {A} (fun i => p.layer i ∪ q.layer i)
  refine ⟨L,insert A (p.nodes ∪ q.nodes),branch A p.decode q.decode,?_,?_,?_,?_,?_,
    branch_parses he dn fresh p.parses q.parses⟩
  · intro I hi
    rcases mem_insert.mp hi with rfl | hi
    · exact ⟨hb.mono hba,Subset.rfl⟩
    rcases mem_union.mp hi with hp | hq
    · exact ⟨(p.inside I hp).1,(p.inside I hp).2.trans hba⟩
    · exact ⟨(q.inside I hq).1,(q.inside I hq).2.trans hca⟩
  · intro I hi
    rcases mem_insert.mp hi with rfl | hi
    · exact ⟨0,Nat.zero_le _,mem_singleton_self _⟩
    rcases mem_union.mp hi with hp | hq
    · obtain ⟨i,hi,hm⟩ := p.occurs I hp
      exact ⟨i+1,Nat.succ_le_succ hi,mem_union_left _ hm⟩
    · obtain ⟨i,hi,hm⟩ := q.occurs I hq
      exact ⟨i+1,Nat.succ_le_succ hi,mem_union_right _ hm⟩
  · rintro (_ | i)
    · exact singleton_subset_iff.mpr (mem_insert_self _ _)
    · exact (union_subset_union (p.included i) (q.included i)).trans (subset_insert _ _)
  · rintro (_ | i)
    · change (({A} : Family κ) : Set (Finset κ)).PairwiseDisjoint id
      simp
    · change (↑(p.layer i ∪ q.layer i : Family κ) : Set (Finset κ)).PairwiseDisjoint id
      rw [coe_union,Set.pairwiseDisjoint_union]
      exact ⟨p.apart i,q.apart i,fun I hi J hj _ => cross I (p.included i hi) J (q.included i hj)⟩
  · change p.layer h ∪ q.layer h = _
    rw [p.last,q.last,← image_union,he]

private theorem build (h : ℕ) (A : Finset κ) (ha : A.card ≤ 2^h) : Nonempty (Plan A h) := by
  induction h generalizing A with
  | zero => exact ⟨smallPlan A 0 (by simpa using ha)⟩
  | succ h ih =>
    by_cases hs : A.card ≤ 1
    · exact ⟨smallPlan A _ hs⟩
    rw [pow_succ] at ha
    obtain ⟨B,hb,hsize⟩ := exists_subset_card_eq (show min (2^h) (A.card-1) ≤ A.card by omega)
    have hc := card_sdiff_of_subset hb
    have ht : 0 < 2^h := by positivity
    obtain ⟨p⟩ := ih B (by omega)
    obtain ⟨q⟩ := ih (A \ B) (by omega)
    exact ⟨join (union_sdiff_of_subset hb) disjoint_sdiff_self_left.symm
      (card_pos.mp (by omega)) (card_pos.mp (by omega)) p q⟩

private lemma pad {n : ℕ} (w : List Bool) (hw : w.length ≤ n) :
    ∃ (b : Fin n → Bool) (t : List Bool), List.ofFn b = w ++ t := by
  let t := List.replicate (n-w.length) false
  have he : (w ++ t).length = n := by simp [t,Nat.add_sub_of_le hw]
  suffices ∀ (v : List Bool) (k : ℕ), v.length = k → ∃ b : Fin k → Bool, List.ofFn b = v by
    obtain ⟨b,hb⟩ := this _ _ he
    exact ⟨b,t,hb⟩
  rintro v _ rfl
  exact ⟨v.get,List.ofFn_get v⟩

/-- Binary pruning stops on every unmarked block. A marked singleton is
omitted, and the singleton levels are repeated only for depth accounting. -/
theorem shapes [Fintype κ] (h D R : ℕ) (hk : Fintype.card κ ≤ 2^h) :
    ∃ (T : Levels κ h) (pool : Finset (Finset (Finset κ))),
      pool.card ≤ 2^(2*R+2) ∧ (∀ C ∈ pool, T.Choices D R C) ∧
      ∀ S : Finset (Finset κ), (T.nodes ∩ S).card ≤ R →
        (T.atDepth (Fin.last h) ∩ S).card ≤ D → ∃ C ∈ pool, Disjoint C S := by
  obtain ⟨p⟩ := build h (univ : Finset κ) (by simpa using hk)
  let T : Levels κ h := ⟨fun d => p.layer d.val,fun d => p.apart d.val,
    fun d I hi => (p.inside I (p.included d.val hi)).1,p.last⟩
  have sub : p.nodes ⊆ T.nodes := by
    intro I hi
    obtain ⟨d,hd,hm⟩ := p.occurs I hi
    exact mem_biUnion.mpr ⟨⟨d,Nat.lt_succ_of_le hd⟩,mem_univ _,hm⟩
  let read := fun b : Fin (2*R+2) → Bool => (p.decode (List.ofFn b)).1
  let pool := (univ.image read).filter (T.Choices D R)
  refine ⟨T,pool,?_,fun C hc => (mem_filter.mp hc).2,?_⟩
  · exact (card_filter_le _ _).trans (card_image_le.trans (by simp))
  intro S hs hd
  have count := (card_le_card (inter_subset_inter sub (Subset.refl S))).trans hs
  obtain ⟨w,C,hw,hc,hsize,hdis,hcover,hparse⟩ := p.parses S
  obtain ⟨b,t,hb⟩ := pad (n := 2*R+2) w (by omega)
  refine ⟨C,mem_filter.mpr ⟨mem_image.mpr ⟨b,mem_univ _,?_⟩,hc.trans sub,by omega,?_⟩,hdis⟩
  · simp only [read,hb,hparse]
  · let f := fun x : κ => ({x} : Finset κ)
    have inj : Function.Injective f := by intro x y; simp [f]
    rw [← card_image_of_injective _ inj]
    apply le_trans _ hd
    apply card_le_card
    intro I hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨hx,hout⟩ := mem_sdiff.mp hx
    rw [T.leaves]
    exact mem_inter.mpr ⟨mem_image_of_mem _ hx,(hcover x hx).resolve_left hout⟩

#print axioms shapes
end RestrictionEnvelope.Tree
