module

public import AffineMem.UpperGreedy
public import AffineMem.UpperChecks

/-! # Packing the canonical checks, on an ordered coordinate set

`X` is the ordered set of binary coordinates, `blk x` the block of coordinate `x`
(monotone).  The canonical check ending at `m` occupies the cuts
`blk (fstc C m) < j ≤ blk m`.  The greedy keeps a set `kept` of checks; `enlF` is the
common kernel of the kept checks.  The construction commutes with restriction to an
initial segment of the coordinates (`enlF_prefix`). -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace AffineMemory

open Finset Module

section Pack

variable {X : Type*} [Fintype X] [LinearOrder X]
variable (C : Submodule (ZMod 2) (X → ZMod 2)) (blk : X → ℕ) (w : ℕ → ℕ)

/-- The cuts occupied by the canonical check ending at `m`. -/
noncomputable def cutIcc (m : X) : Finset ℕ := Finset.Icc (blk (fstc C m) + 1) (blk m)

/-- The coordinates at which a check ends, in increasing order. -/
noncomputable def checkList : List X := (ends (orth C)).sort

/-- The kept checks, as a list. -/
noncomputable def keptList : List X := greedyKeep (cutIcc C blk) (checkList C) w

/-- The kept checks (by their last coordinates). -/
noncomputable def kept : Finset X := (keptList C blk w).toFinset

/-- The enlargement in flat coordinates: the common kernel of the kept checks. -/
noncomputable def enlF : Submodule (ZMod 2) (X → ZMod 2) :=
  orth (Submodule.span (ZMod 2) (bvec C '' (kept C blk w : Set X)))

variable {C blk w}

theorem kept_subset {m : X} (h : m ∈ kept C blk w) : m ∈ ends (orth C) := by
  have h1 : m ∈ keptList C blk w := List.mem_toFinset.mp h
  have h2 : m ∈ checkList C := (greedyKeep_sublist _ _ _).subset h1
  exact (Finset.mem_sort _).mp h2

theorem mem_enlF {y : X → ZMod 2} :
    y ∈ enlF C blk w ↔ ∀ m ∈ kept C blk w, dotProduct (bvec C m) y = 0 := by
  constructor
  · intro hy m hm
    rw [dotProduct_comm]
    exact hy _ (Submodule.subset_span ⟨m, hm, rfl⟩)
  · intro h b hb
    have hle : Submodule.span (ZMod 2) (bvec C '' (kept C blk w : Set X)) ≤
        orth (Submodule.span (ZMod 2) {y}) := by
      rw [Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩ z hz
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [dotProduct_smul, h m hm, smul_zero]
    rw [dotProduct_comm]
    exact hle hb y (Submodule.subset_span rfl)

theorem le_enlF : C ≤ enlF C blk w := by
  intro y hy
  rw [mem_enlF]
  intro m _
  exact bvec_mem m y hy

theorem finrank_enlF :
    finrank (ZMod 2) (enlF C blk w) + (kept C blk w).card = Fintype.card X := by
  have hli : LinearIndependent (ZMod 2) (fun m : kept C blk w => bvec C (m : X)) :=
    linearIndependent_of_endsAt _ (fun m => (m : X)) Subtype.val_injective
      (fun m => bvec_endsAt (kept_subset m.2))
  have h1 := finrank_span_eq_card hli
  have hrange : Set.range (fun m : kept C blk w => bvec C (m : X)) =
      bvec C '' (kept C blk w : Set X) := by
    ext v
    constructor
    · rintro ⟨m, rfl⟩; exact ⟨m, m.2, rfl⟩
    · rintro ⟨m, hm, rfl⟩; exact ⟨⟨m, hm⟩, rfl⟩
  rw [hrange, Fintype.card_coe] at h1
  have h2 := finrank_orth (Submodule.span (ZMod 2) (bvec C '' (kept C blk w : Set X)))
  rw [h1] at h2
  exact h2

variable (C blk w)

/-- The greedy set carries a cut certificate. -/
theorem kept_certificate (hb : Monotone blk) :
    ∃ J : Finset ℕ, CutCertificate (cutIcc C blk) w (ends (orth C)) (kept C blk w)
      ((ends (orth C)).biUnion (cutIcc C blk)) J := by
  have h := greedy_certificate (fun m => blk (fstc C m) + 1) blk (checkList C)
    (Finset.sort_nodup _ _)
    ((Finset.pairwise_sort (ends (orth C)) (fun a b => a ≤ b)).imp fun hab => hb hab) w
  have hfin : (checkList C).toFinset = ends (orth C) := Finset.sort_toFinset _ _
  rw [hfin] at h
  exact h

variable {C blk w}

/-- Truncating a word of the enlargement at a cut gives a word of the enlargement as soon
as the partial parities of the kept checks crossing the cut vanish. -/
theorem trunc_mem_enlF (hb : Monotone blk) (j : ℕ) {e : X → ZMod 2} (he : e ∈ enlF C blk w)
    (h : ∀ m ∈ kept C blk w, j ∈ cutIcc C blk m →
      dotProduct (bvec C m) (fun x => if blk x < j then e x else 0) = 0) :
    (fun x => if blk x < j then e x else 0) ∈ enlF C blk w := by
  rw [mem_enlF] at he ⊢
  intro m hm
  by_cases hj : j ∈ cutIcc C blk m
  · exact h m hm hj
  · rw [cutIcc, mem_Icc, not_and_or] at hj
    rcases hj with hj | hj
    · apply Finset.sum_eq_zero
      intro x _
      by_cases hx : bvec C m x = 0
      · rw [hx, zero_mul]
      · have h1 := hb (bvec_support hx).1
        change bvec C m x * (if blk x < j then e x else 0) = 0
        rw [ite_eq_right (by omega), mul_zero]
    · refine Eq.trans ?_ (he m hm)
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : bvec C m x = 0
      · rw [hx, zero_mul, zero_mul]
      · have h1 := hb (bvec_support hx).2
        change bvec C m x * (if blk x < j then e x else 0) = _
        rw [ite_eq_left (by omega)]

theorem bvec_eq_zero {m : X} (hm : m ∉ ends (orth C)) : bvec C m = 0 := by
  have hne : ¬ ∃ c, Canon C m c := fun ⟨c, hc⟩ => hm (mem_ends.mpr ⟨c, hc.1, hc.2.1⟩)
  rw [bvec, dite_eq_right hne]

theorem fstc_eq_self {m : X} (hm : m ∉ ends (orth C)) : fstc C m = m := by
  have hne : ¬ ∃ f, StartsAt (bvec C m) f := by
    rintro ⟨f, hf⟩
    rw [bvec_eq_zero hm] at hf
    exact zero_ne_one hf.1
  rw [fstc, dite_eq_right hne]

end Pack

/-! ## Restriction to an initial segment of the coordinates -/

section Prefix

variable {X X' : Type*} [Fintype X] [LinearOrder X] [Fintype X'] [LinearOrder X']
variable (emb : X' → X)

/-- Extension by zero along `emb`. -/
noncomputable def extZ (c : X' → ZMod 2) : X → ZMod 2 := Function.extend emb c (fun _ => 0)

variable {emb}

theorem extZ_apply (hemb : StrictMono emb) (c : X' → ZMod 2) (x' : X') :
    extZ emb c (emb x') = c x' :=
  hemb.injective.extend_apply c (fun _ => 0) x'

theorem extZ_apply' (c : X' → ZMod 2) {x : X} (hx : ¬ ∃ x', emb x' = x) : extZ emb c x = 0 :=
  Function.extend_apply' c (fun _ => 0) x hx

theorem dot_extZ (hemb : StrictMono emb) (c : X' → ZMod 2) (y : X → ZMod 2) :
    dotProduct (extZ emb c) y = dotProduct c (fun x' => y (emb x')) := by
  symm
  apply Fintype.sum_of_injective emb hemb.injective
  · intro x hx
    rw [extZ_apply' c (by simpa using hx), zero_mul]
  · intro x'
    rw [extZ_apply hemb]

theorem extZ_comp (hemb : StrictMono emb) {c : X → ZMod 2}
    (hc : ∀ x, (¬ ∃ x', emb x' = x) → c x = 0) : extZ emb (fun x' => c (emb x')) = c := by
  funext x
  by_cases hx : ∃ x', emb x' = x
  · obtain ⟨x', rfl⟩ := hx
    rw [extZ_apply hemb]
  · rw [extZ_apply' _ hx, hc x hx]

variable (C : Submodule (ZMod 2) (X → ZMod 2))

/-- The code restricted to the coordinates in the range of `emb`. -/
def restr (emb : X' → X) : Submodule (ZMod 2) (X' → ZMod 2) :=
  C.map (LinearMap.funLeft (ZMod 2) (ZMod 2) emb)

variable {C}

theorem mem_orth_restr (hemb : StrictMono emb) {c : X' → ZMod 2} :
    c ∈ orth (restr C emb) ↔ extZ emb c ∈ orth C := by
  constructor
  · intro h y hy
    rw [dot_extZ hemb]
    exact h _ ⟨y, hy, rfl⟩
  · rintro h _ ⟨y, hy, rfl⟩
    have := h y hy
    rw [dot_extZ hemb] at this
    exact this

theorem endsAt_extZ (hemb : StrictMono emb) {c : X' → ZMod 2} {m : X'} :
    EndsAt (extZ emb c) (emb m) ↔ EndsAt c m := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by rwa [extZ_apply hemb] at h1, fun x hx => ?_⟩
    have := h2 (emb x) (hemb hx)
    rwa [extZ_apply hemb] at this
  · rintro ⟨h1, h2⟩
    refine ⟨by rwa [extZ_apply hemb], fun x hx => ?_⟩
    by_cases hr : ∃ x', emb x' = x
    · obtain ⟨x', rfl⟩ := hr
      rw [extZ_apply hemb]
      exact h2 x' (hemb.lt_iff_lt.mp hx)
    · exact extZ_apply' c hr

theorem startsAt_extZ (hemb : StrictMono emb) {c : X' → ZMod 2} {f : X'} :
    StartsAt (extZ emb c) (emb f) ↔ StartsAt c f := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by rwa [extZ_apply hemb] at h1, fun x hx => ?_⟩
    have := h2 (emb x) (hemb hx)
    rwa [extZ_apply hemb] at this
  · rintro ⟨h1, h2⟩
    refine ⟨by rwa [extZ_apply hemb], fun x hx => ?_⟩
    by_cases hr : ∃ x', emb x' = x
    · obtain ⟨x', rfl⟩ := hr
      rw [extZ_apply hemb]
      exact h2 x' (hemb.lt_iff_lt.mp hx)
    · exact extZ_apply' c hr

/-- A vector ending inside the initial segment vanishes outside it. -/
theorem zero_outside_of_endsAt (hlow : ∀ x x', x ≤ emb x' → ∃ x'', emb x'' = x)
    {c : X → ZMod 2} {m : X'} (h : EndsAt c (emb m)) :
    ∀ x, (¬ ∃ x', emb x' = x) → c x = 0 := by
  intro x hx
  apply h.2
  by_contra hle
  exact hx (hlow x m (not_lt.mp hle))

theorem mem_ends_restr (hemb : StrictMono emb)
    (hlow : ∀ x x', x ≤ emb x' → ∃ x'', emb x'' = x) {m : X'} :
    m ∈ ends (orth (restr C emb)) ↔ emb m ∈ ends (orth C) := by
  rw [mem_ends, mem_ends]
  constructor
  · rintro ⟨c, hc, he⟩
    exact ⟨extZ emb c, (mem_orth_restr hemb).mp hc, (endsAt_extZ hemb).mpr he⟩
  · rintro ⟨c, hc, he⟩
    have hz := zero_outside_of_endsAt hlow he
    have hcc := extZ_comp hemb hz
    refine ⟨fun x' => c (emb x'), ?_, ?_⟩
    · rw [mem_orth_restr hemb, hcc]; exact hc
    · rw [← endsAt_extZ hemb, hcc]; exact he

theorem canon_extZ (hemb : StrictMono emb)
    (hlow : ∀ x x', x ≤ emb x' → ∃ x'', emb x'' = x) {m : X'} {c : X' → ZMod 2}
    (h : Canon (restr C emb) m c) : Canon C (emb m) (extZ emb c) := by
  refine ⟨(mem_orth_restr hemb).mp h.1, (endsAt_extZ hemb).mpr h.2.1, ?_⟩
  intro d hd f m1 hsd hed hlt
  obtain ⟨m1', rfl⟩ := hlow m1 m hlt.le
  have hz := zero_outside_of_endsAt hlow hed
  have hdd := extZ_comp hemb hz
  obtain ⟨f', rfl⟩ := hlow f m1' (hsd.le_endsAt hed)
  rw [extZ_apply hemb]
  refine h.2.2 (fun x' => d (emb x')) ?_ f' m1' ?_ ?_ (hemb.lt_iff_lt.mp hlt)
  · rw [mem_orth_restr hemb, hdd]; exact hd
  · rw [← startsAt_extZ hemb, hdd]; exact hsd
  · rw [← endsAt_extZ hemb, hdd]; exact hed

theorem extZ_zero : extZ emb (0 : X' → ZMod 2) = 0 := by
  funext x
  by_cases hr : ∃ x', emb x' = x
  · obtain ⟨x', rfl⟩ := hr
    unfold extZ
    rw [Function.extend_def, dite_eq_left ⟨x', rfl⟩]
    rfl
  · exact extZ_apply' _ hr

theorem bvec_restr (hemb : StrictMono emb)
    (hlow : ∀ x x', x ≤ emb x' → ∃ x'', emb x'' = x) (m : X') :
    bvec C (emb m) = extZ emb (bvec (restr C emb) m) := by
  by_cases hm : m ∈ ends (orth (restr C emb))
  · exact bvec_eq_of_canon (canon_extZ hemb hlow (bvec_canon hm))
  · rw [bvec_eq_zero hm, bvec_eq_zero (fun h => hm ((mem_ends_restr hemb hlow).mpr h)), extZ_zero]

theorem fstc_restr (hemb : StrictMono emb)
    (hlow : ∀ x x', x ≤ emb x' → ∃ x'', emb x'' = x) (m : X') :
    fstc C (emb m) = emb (fstc (restr C emb) m) := by
  by_cases hm : m ∈ ends (orth (restr C emb))
  · apply fstc_eq_of_startsAt
    rw [bvec_restr hemb hlow, startsAt_extZ hemb]
    exact fstc_spec hm
  · rw [fstc_eq_self hm, fstc_eq_self (fun h => hm ((mem_ends_restr hemb hlow).mpr h))]

variable (blk : X → ℕ) (w : ℕ → ℕ)

theorem cutIcc_restr (hemb : StrictMono emb)
    (hlow : ∀ x x', x ≤ emb x' → ∃ x'', emb x'' = x) (m : X') :
    cutIcc C blk (emb m) = cutIcc (restr C emb) (fun x' => blk (emb x')) m := by
  unfold cutIcc
  rw [fstc_restr hemb hlow]

/-- The list of check ends of the code is the list for the restricted code followed by the
ends outside the initial segment. -/
theorem checkList_restr (hemb : StrictMono emb)
    (hlow : ∀ x x', x ≤ emb x' → ∃ x'', emb x'' = x) :
    ∃ rest : List X, (∀ x ∈ rest, ¬ ∃ x', emb x' = x) ∧
      checkList C = (checkList (restr C emb)).map emb ++ rest := by
  classical
  set R : Finset X := (ends (orth C)).filter fun x => ¬ ∃ x', emb x' = x with hR
  refine ⟨R.sort, fun x hx => (mem_filter.mp ((Finset.mem_sort _).mp hx)).2, ?_⟩
  have hout : ∀ x, (¬ ∃ x', emb x' = x) → ∀ x', emb x' < x := by
    intro x hx x'
    by_contra hle
    exact hx (hlow x x' (not_lt.mp hle))
  apply List.Perm.eq_of_pairwise' (r := fun a b : X => a ≤ b)
  · exact Finset.pairwise_sort _ _
  · rw [List.pairwise_append]
    refine ⟨?_, Finset.pairwise_sort _ _, ?_⟩
    · rw [List.pairwise_map]
      exact (Finset.pairwise_sort (ends (orth (restr C emb))) (fun a b => a ≤ b)).imp
        fun hab => hemb.monotone hab
    · intro a ha b hb
      obtain ⟨a', _, rfl⟩ := List.mem_map.mp ha
      exact (hout b (mem_filter.mp ((Finset.mem_sort _).mp hb)).2 a').le
  · apply List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _)
    · rw [List.nodup_append']
      refine ⟨(Finset.sort_nodup _ _).map hemb.injective, Finset.sort_nodup _ _, ?_⟩
      rw [List.disjoint_left]
      intro a ha hb
      obtain ⟨a', _, rfl⟩ := List.mem_map.mp ha
      exact (mem_filter.mp ((Finset.mem_sort _).mp hb)).2 ⟨a', rfl⟩
    · ext x
      simp only [checkList, List.mem_toFinset, Finset.mem_sort, List.mem_append, List.mem_map,
        hR, mem_filter]
      constructor
      · intro hx
        by_cases hr : ∃ x', emb x' = x
        · obtain ⟨x', rfl⟩ := hr
          exact Or.inl ⟨x', (mem_ends_restr hemb hlow).mpr hx, rfl⟩
        · exact Or.inr ⟨hx, hr⟩
      · rintro (⟨x', hx', rfl⟩ | ⟨hx, _⟩)
        · exact (mem_ends_restr hemb hlow).mp hx'
        · exact hx

theorem mem_kept_restr (hemb : StrictMono emb)
    (hlow : ∀ x x', x ≤ emb x' → ∃ x'', emb x'' = x) {m : X'} :
    m ∈ kept (restr C emb) (fun x' => blk (emb x')) w ↔ emb m ∈ kept C blk w := by
  obtain ⟨rest, hrest, hl⟩ := checkList_restr (C := C) hemb hlow
  obtain ⟨w', hw'⟩ := greedyKeep_append (cutIcc C blk) ((checkList (restr C emb)).map emb) rest w
  have hF : (fun a => cutIcc C blk (emb a)) = cutIcc (restr C emb) (fun x' => blk (emb x')) :=
    funext fun a => cutIcc_restr blk hemb hlow a
  have hkl : keptList C blk w =
      (keptList (restr C emb) (fun x' => blk (emb x')) w).map emb ++
        greedyKeep (cutIcc C blk) rest w' := by
    unfold keptList
    rw [hl, hw', greedyKeep_map, hF]
  unfold kept
  rw [List.mem_toFinset, List.mem_toFinset, hkl, List.mem_append]
  constructor
  · intro h
    exact Or.inl (List.mem_map.mpr ⟨m, h, rfl⟩)
  · rintro (h | h)
    · obtain ⟨m1, hm1, he⟩ := List.mem_map.mp h
      rwa [← hemb.injective he]
    · exact absurd ⟨m, rfl⟩ (hrest _ ((greedyKeep_sublist _ _ _).subset h))

/-- Prefix consistency in flat coordinates. -/
theorem enlF_prefix (hemb : StrictMono emb)
    (hlow : ∀ x x', x ≤ emb x' → ∃ x'', emb x'' = x) :
    enlF (restr C emb) (fun x' => blk (emb x')) w =
      (enlF C blk w).map (LinearMap.funLeft (ZMod 2) (ZMod 2) emb) := by
  classical
  apply le_antisymm
  · intro y' hy'
    rw [mem_enlF] at hy'
    have hP : ∀ x ∈ (univ : Finset X').image emb, ∀ u, u ≤ x → u ∈ (univ : Finset X').image emb := by
      intro x hx u hux
      obtain ⟨x', _, rfl⟩ := mem_image.mp hx
      obtain ⟨u', rfl⟩ := hlow u x' hux
      exact mem_image_of_mem _ (mem_univ _)
    obtain ⟨z, hz1, hz2⟩ := exists_extension (kept C blk w) (bvec C)
      (fun t ht => bvec_endsAt (kept_subset ht)) ((univ : Finset X').image emb) hP (extZ emb y')
      (by
        intro t ht htP
        obtain ⟨m, _, rfl⟩ := mem_image.mp htP
        rw [bvec_restr hemb hlow, dot_extZ hemb]
        have h1 : (fun x' => extZ emb y' (emb x')) = y' := funext fun x' => extZ_apply hemb y' x'
        rw [h1]
        exact hy' m ((mem_kept_restr blk w hemb hlow).mpr ht))
    refine ⟨z, mem_enlF.mpr hz2, ?_⟩
    funext x'
    rw [LinearMap.funLeft_apply, hz1 _ (mem_image_of_mem _ (mem_univ _)), extZ_apply hemb]
  · rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, mem_enlF] at hy
    rw [mem_enlF]
    intro m hm
    have := hy (emb m) ((mem_kept_restr blk w hemb hlow).mp hm)
    rw [bvec_restr hemb hlow, dot_extZ hemb] at this
    exact this

end Prefix

end AffineMemory
