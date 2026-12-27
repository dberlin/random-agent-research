module

public import Mathlib

/-! # Checks on an ordered coordinate set (linear algebra over `ZMod 2`)

`X` is a finite linearly ordered set of binary coordinates, a code is a submodule of
`X → ZMod 2`, a check is a vector orthogonal to the code.  We construct the canonical
check basis in minimal-span form: for every coordinate `m` at which some check ends,
`bvec C m` is the unique check ending at `m` that vanishes at the first coordinates of
all checks ending before `m`.  Its first coordinate `fstc C m` is the largest possible. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace AffineMemory

open Finset Module

theorem zmod2_eq_one {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  revert a; decide

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

section Checks

variable {X : Type*} [Fintype X] [LinearOrder X]

/-- `c` has its last nonzero coordinate at `m`. -/
def EndsAt (c : X → ZMod 2) (m : X) : Prop := c m = 1 ∧ ∀ x, m < x → c x = 0

/-- `c` has its first nonzero coordinate at `f`. -/
def StartsAt (c : X → ZMod 2) (f : X) : Prop := c f = 1 ∧ ∀ x, x < f → c x = 0

theorem exists_endsAt {c : X → ZMod 2} (h : c ≠ 0) : ∃ m, EndsAt c m := by
  classical
  have hne : (univ.filter fun x => c x ≠ 0).Nonempty := by
    by_contra hh
    apply h
    funext x
    by_contra hx
    exact hh ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  refine ⟨_, zmod2_eq_one (mem_filter.mp (max'_mem _ hne)).2, fun x hx => ?_⟩
  by_contra hcx
  exact absurd (le_max' _ x (by simp [hcx])) (not_le.mpr hx)

theorem exists_startsAt {c : X → ZMod 2} (h : c ≠ 0) : ∃ f, StartsAt c f := by
  classical
  have hne : (univ.filter fun x => c x ≠ 0).Nonempty := by
    by_contra hh
    apply h
    funext x
    by_contra hx
    exact hh ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  refine ⟨_, zmod2_eq_one (mem_filter.mp (min'_mem _ hne)).2, fun x hx => ?_⟩
  by_contra hcx
  exact absurd (min'_le _ x (by simp [hcx])) (not_le.mpr hx)

theorem EndsAt.unique {c : X → ZMod 2} {m m' : X} (h : EndsAt c m) (h' : EndsAt c m') :
    m = m' := by
  rcases lt_trichotomy m m' with hlt | heq | hlt
  · have := h.2 m' hlt; rw [h'.1] at this; exact absurd this one_ne_zero
  · exact heq
  · have := h'.2 m hlt; rw [h.1] at this; exact absurd this one_ne_zero

theorem StartsAt.unique {c : X → ZMod 2} {f f' : X} (h : StartsAt c f) (h' : StartsAt c f') :
    f = f' := by
  rcases lt_trichotomy f f' with hlt | heq | hlt
  · have := h'.2 f hlt; rw [h.1] at this; exact absurd this one_ne_zero
  · exact heq
  · have := h.2 f' hlt; rw [h'.1] at this; exact absurd this one_ne_zero

theorem StartsAt.le_endsAt {c : X → ZMod 2} {f m : X} (h : StartsAt c f) (h' : EndsAt c m) :
    f ≤ m := by
  by_contra hlt
  have := h.2 m (not_le.mp hlt); rw [h'.1] at this; exact absurd this one_ne_zero

theorem EndsAt.ne_zero {c : X → ZMod 2} {m : X} (h : EndsAt c m) : c ≠ 0 := by
  intro h0; have := h.1; rw [h0] at this; exact zero_ne_one this

/-! ## Orthogonal complement for the dot product -/

/-- The checks of a code: vectors orthogonal to it. -/
def orth (P : Submodule (ZMod 2) (X → ZMod 2)) : Submodule (ZMod 2) (X → ZMod 2) where
  carrier := {c | ∀ y ∈ P, dotProduct c y = 0}
  add_mem' := by
    intro a b ha hb y hy
    rw [add_dotProduct, ha y hy, hb y hy, add_zero]
  zero_mem' := by intro y _; exact zero_dotProduct y
  smul_mem' := by
    intro t a ha y hy
    rw [smul_dotProduct, ha y hy, smul_zero]

theorem mem_orth {P : Submodule (ZMod 2) (X → ZMod 2)} {c : X → ZMod 2} :
    c ∈ orth P ↔ ∀ y ∈ P, dotProduct c y = 0 := Iff.rfl

theorem orth_anti {P Q : Submodule (ZMod 2) (X → ZMod 2)} (h : P ≤ Q) : orth Q ≤ orth P :=
  fun _ hc y hy => hc y (h hy)

theorem finrank_orth (P : Submodule (ZMod 2) (X → ZMod 2)) :
    finrank (ZMod 2) (orth P) + finrank (ZMod 2) P = Fintype.card X := by
  classical
  have h1 : orth P = P.dualAnnihilator.map (dotProductEquiv (ZMod 2) X).symm.toLinearMap := by
    ext c
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, Submodule.mem_dualAnnihilator]
    rfl
  have h2 : finrank (ZMod 2) (orth P) = finrank (ZMod 2) P.dualAnnihilator := by
    rw [h1]; exact LinearEquiv.finrank_map_eq _ _
  have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq P
  rw [h2, add_comm, h3, Module.finrank_fintype_fun_eq_card]

theorem le_orth_orth (P : Submodule (ZMod 2) (X → ZMod 2)) : P ≤ orth (orth P) := by
  intro y hy c hc
  rw [dotProduct_comm]; exact hc y hy

theorem orth_orth (P : Submodule (ZMod 2) (X → ZMod 2)) : orth (orth P) = P := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (le_orth_orth P)
  have h1 := finrank_orth P
  have h2 := finrank_orth (orth P)
  omega

/-! ## Vectors with distinct ends -/

theorem linearIndependent_of_endsAt {T : Type*} (v : T → X → ZMod 2) (e : T → X)
    (he : Function.Injective e) (h : ∀ t, EndsAt (v t) (e t)) :
    LinearIndependent (ZMod 2) v := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hcon
  push Not at hcon
  obtain ⟨i0, hi0, hg0⟩ := hcon
  obtain ⟨t, ht, hmax⟩ := (s.filter fun i => g i ≠ 0).exists_max_image e
    ⟨i0, mem_filter.mpr ⟨hi0, hg0⟩⟩
  obtain ⟨hts, hgt⟩ := mem_filter.mp ht
  have hev := congrFun hsum (e t)
  rw [Finset.sum_apply, Finset.sum_eq_single t] at hev
  · simp only [Pi.smul_apply, smul_eq_mul, (h t).1, mul_one, Pi.zero_apply] at hev
    exact hgt hev
  · intro i his hit
    by_cases hgi : g i = 0
    · simp [hgi]
    · have hle := hmax i (mem_filter.mpr ⟨his, hgi⟩)
      have hlt : e i < e t := lt_of_le_of_ne hle (fun heq => hit (he heq))
      simp [(h i).2 (e t) hlt]
  · intro hn; exact absurd hts hn

open Classical in
/-- The coordinates at which some vector of `W` ends. -/
noncomputable def ends (W : Submodule (ZMod 2) (X → ZMod 2)) : Finset X :=
  univ.filter fun m => ∃ c ∈ W, EndsAt c m

theorem mem_ends {W : Submodule (ZMod 2) (X → ZMod 2)} {m : X} :
    m ∈ ends W ↔ ∃ c ∈ W, EndsAt c m := by
  simp [ends]

theorem card_ends (W : Submodule (ZMod 2) (X → ZMod 2)) :
    (ends W).card = finrank (ZMod 2) W := by
  classical
  apply le_antisymm
  · have hch : ∀ m : ends W, ∃ c ∈ W, EndsAt c m := fun m => mem_ends.mp m.2
    choose v hvW hv using hch
    have hli : LinearIndependent (ZMod 2) v :=
      linearIndependent_of_endsAt v (fun m => (m : X)) Subtype.val_injective hv
    have hli' : LinearIndependent (ZMod 2) (fun m : ends W => (⟨v m, hvW m⟩ : W)) := by
      apply LinearIndependent.of_comp W.subtype
      exact hli
    have := hli'.fintype_card_le_finrank
    simpa using this
  · let φ : W →ₗ[ZMod 2] (ends W → ZMod 2) :=
      { toFun := fun c m => (c : X → ZMod 2) m
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      by_contra hne
      have hne' : (c : X → ZMod 2) ≠ 0 := fun h => hne (Subtype.ext h)
      obtain ⟨m, hm⟩ := exists_endsAt hne'
      have hmem : m ∈ ends W := mem_ends.mpr ⟨c, c.2, hm⟩
      have := congrFun (LinearMap.mem_ker.mp hc) ⟨m, hmem⟩
      change (c : X → ZMod 2) m = 0 at this
      rw [hm.1] at this
      exact one_ne_zero this
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simpa using this

/-! ## The canonical check basis -/

variable (C : Submodule (ZMod 2) (X → ZMod 2))

/-- The canonical check ending at `m`: it vanishes at the first coordinate of every check
ending before `m`. -/
def Canon (m : X) (c : X → ZMod 2) : Prop :=
  c ∈ orth C ∧ EndsAt c m ∧
    ∀ d ∈ orth C, ∀ f m', StartsAt d f → EndsAt d m' → m' < m → c f = 0

variable {C}

theorem Canon.unique {m : X} {c c' : X → ZMod 2} (h : Canon C m c) (h' : Canon C m c') :
    c = c' := by
  by_contra hne
  have hd : c + c' ∈ orth C := (orth C).add_mem h.1 h'.1
  have hne' : c + c' ≠ 0 := by
    intro h0
    apply hne
    funext x
    have := congrFun h0 x
    simp only [Pi.add_apply, Pi.zero_apply] at this
    have h2 := zmod2_add_self (c' x)
    calc c x = c x + (c' x + c' x) := by rw [h2, add_zero]
      _ = (c x + c' x) + c' x := by ring
      _ = c' x := by rw [this, zero_add]
  obtain ⟨f, hf⟩ := exists_startsAt hne'
  obtain ⟨m', hm'⟩ := exists_endsAt hne'
  have hlt : m' < m := by
    rcases lt_trichotomy m' m with hlt | heq | hgt
    · exact hlt
    · exfalso
      have := hm'.1
      rw [heq, Pi.add_apply, h.2.1.1, h'.2.1.1] at this
      exact absurd this (by decide)
    · exfalso
      have := hm'.1
      rw [Pi.add_apply, h.2.1.2 m' hgt, h'.2.1.2 m' hgt] at this
      exact absurd this (by decide)
  have h1 := h.2.2 _ hd f m' hf hm' hlt
  have h2 := h'.2.2 _ hd f m' hf hm' hlt
  have := hf.1
  rw [Pi.add_apply, h1, h2] at this
  exact absurd this (by decide)

theorem canon_exists {m : X} (hm : m ∈ ends (orth C)) : ∃ c, Canon C m c := by
  classical
  obtain ⟨c0, hc0, he0⟩ := mem_ends.mp hm
  have key : ∀ s : Finset X, ∃ c ∈ orth C, EndsAt c m ∧
      ∀ f ∈ s, ∀ d ∈ orth C, ∀ m', StartsAt d f → EndsAt d m' → m' < m → c f = 0 := by
    intro s
    refine Finset.induction_on_max s ⟨c0, hc0, he0, by simp⟩ ?_
    intro a s hs ih
    obtain ⟨c, hc, he, hz⟩ := ih
    by_cases hbad : c a = 0 ∨ ¬ ∃ d ∈ orth C, ∃ m', StartsAt d a ∧ EndsAt d m' ∧ m' < m
    · refine ⟨c, hc, he, fun f hf d hd m' hsd hed hlt => ?_⟩
      rcases mem_insert.mp hf with rfl | hf
      · rcases hbad with h | h
        · exact h
        · exact (h ⟨d, hd, m', hsd, hed, hlt⟩).elim
      · exact hz f hf d hd m' hsd hed hlt
    · push Not at hbad
      obtain ⟨hca, d, hd, m', hsd, hed, hlt⟩ := hbad
      refine ⟨c + d, (orth C).add_mem hc hd, ⟨?_, ?_⟩, ?_⟩
      · rw [Pi.add_apply, he.1, hed.2 m hlt, add_zero]
      · intro x hx
        rw [Pi.add_apply, he.2 x hx, hed.2 x (hlt.trans hx), add_zero]
      · intro f hf d' hd' m'' hsd' hed' hlt'
        rcases mem_insert.mp hf with rfl | hf
        · rw [Pi.add_apply, zmod2_eq_one hca, hsd.1]; decide
        · rw [Pi.add_apply, hsd.2 f (hs f hf), hz f hf d' hd' m'' hsd' hed' hlt', add_zero]
  obtain ⟨c, hc, he, hz⟩ := key univ
  exact ⟨c, hc, he, fun d hd f m' hs he' hlt => hz f (mem_univ _) d hd m' hs he' hlt⟩

variable (C)

open Classical in
/-- The canonical basis check ending at `m` (zero if no check ends at `m`). -/
noncomputable def bvec (m : X) : X → ZMod 2 :=
  if h : ∃ c, Canon C m c then Classical.choose h else 0

open Classical in
/-- The first coordinate of the canonical check ending at `m` (`m` itself by convention if
no check ends at `m`). -/
noncomputable def fstc (m : X) : X :=
  if h : ∃ f, StartsAt (bvec C m) f then Classical.choose h else m

variable {C}

theorem bvec_canon {m : X} (hm : m ∈ ends (orth C)) : Canon C m (bvec C m) := by
  have h := canon_exists hm
  rw [bvec, dite_eq_left h]
  exact Classical.choose_spec h

theorem bvec_eq_of_canon {m : X} {c : X → ZMod 2} (h : Canon C m c) : bvec C m = c := by
  have hm : m ∈ ends (orth C) := mem_ends.mpr ⟨c, h.1, h.2.1⟩
  exact (bvec_canon hm).unique h

theorem bvec_mem (m : X) : bvec C m ∈ orth C := by
  by_cases h : ∃ c, Canon C m c
  · rw [bvec, dite_eq_left h]; exact (Classical.choose_spec h).1
  · rw [bvec, dite_eq_right h]; exact (orth C).zero_mem

theorem bvec_endsAt {m : X} (hm : m ∈ ends (orth C)) : EndsAt (bvec C m) m :=
  (bvec_canon hm).2.1

theorem fstc_spec {m : X} (hm : m ∈ ends (orth C)) : StartsAt (bvec C m) (fstc C m) := by
  have h := exists_startsAt (bvec_endsAt hm).ne_zero
  rw [fstc, dite_eq_left h]
  exact Classical.choose_spec h

theorem fstc_eq_of_startsAt {m f : X} (h : StartsAt (bvec C m) f) : fstc C m = f := by
  have h' : ∃ f, StartsAt (bvec C m) f := ⟨f, h⟩
  have := Classical.choose_spec h'
  rw [fstc, dite_eq_left h']
  exact this.unique h

theorem fstc_le (m : X) : fstc C m ≤ m := by
  by_cases h : ∃ f, StartsAt (bvec C m) f
  · by_cases hm : m ∈ ends (orth C)
    · exact (fstc_spec hm).le_endsAt (bvec_endsAt hm)
    · exfalso
      obtain ⟨f, hf⟩ := h
      have hne : ¬ ∃ c, Canon C m c := fun ⟨c, hc⟩ => hm (mem_ends.mpr ⟨c, hc.1, hc.2.1⟩)
      rw [bvec, dite_eq_right hne] at hf
      exact zero_ne_one hf.1
  · rw [fstc, dite_eq_right h]

theorem bvec_support {m x : X} (hx : bvec C m x ≠ 0) : fstc C m ≤ x ∧ x ≤ m := by
  have hm : m ∈ ends (orth C) := by
    by_contra hm
    have hne : ¬ ∃ c, Canon C m c := fun ⟨c, hc⟩ => hm (mem_ends.mpr ⟨c, hc.1, hc.2.1⟩)
    rw [bvec, dite_eq_right hne] at hx
    exact hx rfl
  constructor
  · by_contra hlt
    exact hx ((fstc_spec hm).2 x (not_le.mp hlt))
  · by_contra hlt
    exact hx ((bvec_endsAt hm).2 x (not_le.mp hlt))

/-- Minimal span: no check ending at `m` starts later than the canonical one. -/
theorem le_fstc {m f : X} {c : X → ZMod 2} (hc : c ∈ orth C) (he : EndsAt c m)
    (hs : StartsAt c f) : f ≤ fstc C m := by
  have hm : m ∈ ends (orth C) := mem_ends.mpr ⟨c, hc, he⟩
  have hb := bvec_canon hm
  have hg := fstc_spec hm
  by_contra hlt
  have hlt : fstc C m < f := not_le.mp hlt
  set d := bvec C m + c with hd
  have hdm : d ∈ orth C := (orth C).add_mem hb.1 hc
  have hds : StartsAt d (fstc C m) := by
    refine ⟨?_, fun x hx => ?_⟩
    · rw [hd, Pi.add_apply, hg.1, hs.2 _ hlt, add_zero]
    · rw [hd, Pi.add_apply, hg.2 x hx, hs.2 x (hx.trans hlt), add_zero]
  have hne : d ≠ 0 := by
    intro h0; have := hds.1; rw [h0] at this; exact zero_ne_one this
  obtain ⟨m', hm'⟩ := exists_endsAt hne
  have hlt' : m' < m := by
    rcases lt_trichotomy m' m with h | h | h
    · exact h
    · exfalso
      have := hm'.1
      rw [h, hd, Pi.add_apply, hb.2.1.1, he.1] at this
      exact absurd this (by decide)
    · exfalso
      have := hm'.1
      rw [hd, Pi.add_apply, hb.2.1.2 m' h, he.2 m' h] at this
      exact absurd this (by decide)
  have := hb.2.2 d hdm _ m' hds hm' hlt'
  rw [hg.1] at this
  exact one_ne_zero this

/-! ## Counting the canonical checks inside a convex set of coordinates -/

/-- Vectors vanishing on the coordinates satisfying `p`. -/
def zeroOn (p : X → Prop) : Submodule (ZMod 2) (X → ZMod 2) where
  carrier := {v | ∀ x, p x → v x = 0}
  add_mem' := by intro a b ha hb x hx; rw [Pi.add_apply, ha x hx, hb x hx, add_zero]
  zero_mem' := by intro x _; rfl
  smul_mem' := by intro t a ha x hx; rw [Pi.smul_apply, ha x hx, smul_zero]

theorem mem_zeroOn {p : X → Prop} {v : X → ZMod 2} : v ∈ zeroOn p ↔ ∀ x, p x → v x = 0 :=
  Iff.rfl

theorem orth_sup_zeroOn (C : Submodule (ZMod 2) (X → ZMod 2)) (p : X → Prop) :
    orth (C ⊔ zeroOn p) = orth C ⊓ zeroOn (fun x => ¬ p x) := by
  classical
  ext c
  constructor
  · intro hc
    refine ⟨orth_anti le_sup_left hc, fun x hx => ?_⟩
    have hmem : (Pi.single x 1 : X → ZMod 2) ∈ C ⊔ zeroOn p := by
      apply Submodule.mem_sup_right
      intro x' hx'
      have : x' ≠ x := fun h => hx (h ▸ hx')
      simp [this]
    have := hc _ hmem
    rwa [dotProduct_single, mul_one] at this
  · rintro ⟨hc, hz⟩ y hy
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.mp hy
    rw [dotProduct_add, hc y1 hy1, zero_add]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : p x
    · rw [hy2 x hx, mul_zero]
    · rw [hz x hx, zero_mul]

theorem card_ends_orth (C : Submodule (ZMod 2) (X → ZMod 2)) :
    (ends (orth C)).card + finrank (ZMod 2) C = Fintype.card X := by
  rw [card_ends, finrank_orth]

/-- The canonical checks with both end points inside a convex set `p` of coordinates are
counted by the checks supported in `p`. -/
theorem card_inside (C : Submodule (ZMod 2) (X → ZMod 2)) (p : X → Prop) [DecidablePred p]
    (hp : ∀ x y z, x ≤ y → y ≤ z → p x → p z → p y) :
    ((ends (orth C)).filter fun m => p (fstc C m) ∧ p m).card +
      finrank (ZMod 2) (C ⊔ zeroOn p : Submodule (ZMod 2) (X → ZMod 2)) = Fintype.card X := by
  have hset : ((ends (orth C)).filter fun m => p (fstc C m) ∧ p m) =
      ends (orth (C ⊔ zeroOn p)) := by
    ext m
    rw [orth_sup_zeroOn]
    simp only [mem_filter, mem_ends]
    constructor
    · rintro ⟨hm', hf, hpm⟩
      have hm : m ∈ ends (orth C) := mem_ends.mpr hm'
      refine ⟨bvec C m, ⟨bvec_mem m, fun x hx => ?_⟩, bvec_endsAt hm⟩
      by_contra hne
      obtain ⟨h1, h2⟩ := bvec_support hne
      exact hx (hp _ _ _ h1 h2 hf hpm)
    · rintro ⟨c, ⟨hc, hz⟩, he⟩
      have hm : m ∈ ends (orth C) := mem_ends.mpr ⟨c, hc, he⟩
      obtain ⟨f, hf⟩ := exists_startsAt he.ne_zero
      have hpf : p f := by
        by_contra hn
        have := hz f hn
        rw [hf.1] at this
        exact one_ne_zero this
      have hpm : p m := by
        by_contra hn
        have := hz m hn
        rw [he.1] at this
        exact one_ne_zero this
      exact ⟨mem_ends.mp hm, hp _ _ _ (le_fstc hc he hf) (fstc_le m) hpf hpm, hpm⟩
  rw [hset, card_ends, finrank_orth]

/-! ## Extending a solution past a lower set of coordinates -/

/-- Checks with distinct last coordinates can be satisfied one coordinate at a time: a
vector satisfying the checks ending inside a lower set `P` can be changed outside `P` so
as to satisfy all of them. -/
theorem exists_extension (T : Finset X) (b : X → X → ZMod 2) (hb : ∀ t ∈ T, EndsAt (b t) t)
    (P : Finset X) (hP : ∀ x ∈ P, ∀ u, u ≤ x → u ∈ P) (y : X → ZMod 2)
    (hy : ∀ t ∈ T, t ∈ P → dotProduct (b t) y = 0) :
    ∃ z : X → ZMod 2, (∀ x ∈ P, z x = y x) ∧ ∀ t ∈ T, dotProduct (b t) z = 0 := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Pᶜ.card = n := ⟨_, rfl⟩
  induction n generalizing P y with
  | zero =>
    have hall : ∀ x, x ∈ P := by
      intro x
      by_contra hx
      have : x ∈ Pᶜ := mem_compl.mpr hx
      rw [card_eq_zero.mp hn] at this
      exact absurd this (notMem_empty x)
    exact ⟨y, fun _ _ => rfl, fun t ht => hy t ht (hall t)⟩
  | succ n ih =>
    have hne : Pᶜ.Nonempty := card_pos.mp (by omega)
    set x := Pᶜ.min' hne with hx
    have hxP : x ∉ P := mem_compl.mp (min'_mem _ hne)
    have hmin : ∀ u, u ∉ P → x ≤ u := fun u hu => min'_le _ u (mem_compl.mpr hu)
    set a : ZMod 2 := if x ∈ T then dotProduct (b x) y else 0 with ha
    set y1 : X → ZMod 2 := y + Pi.single x a with hy1
    have hP1 : ∀ v ∈ insert x P, ∀ u, u ≤ v → u ∈ insert x P := by
      intro v hv u huv
      rcases mem_insert.mp hv with rfl | hv
      · by_cases hu : u ∈ P
        · exact mem_insert_of_mem hu
        · exact mem_insert.mpr (Or.inl (le_antisymm huv (hmin u hu)))
      · exact mem_insert_of_mem (hP v hv u huv)
    have hcard : (insert x P)ᶜ.card = n := by
      have : (insert x P)ᶜ = Pᶜ.erase x := by
        ext u; simp only [mem_compl, mem_insert, mem_erase, not_or]
      rw [this, card_erase_of_mem (min'_mem _ hne), hn]; rfl
    have hy1' : ∀ t ∈ T, t ∈ insert x P → dotProduct (b t) y1 = 0 := by
      intro t ht htP
      rw [hy1, dotProduct_add, dotProduct_single]
      rcases mem_insert.mp htP with rfl | htP
      · rw [ha, ite_eq_left ht, (hb _ ht).1, one_mul]
        exact zmod2_add_self _
      · have hlt : t < x := by
          by_contra hle
          exact hxP (hP t htP x (not_lt.mp hle))
        rw [hy t ht htP, (hb t ht).2 x hlt, zero_mul, add_zero]
    obtain ⟨z, hz1, hz2⟩ := ih (insert x P) hP1 y1 hy1' hcard
    refine ⟨z, fun u hu => ?_, hz2⟩
    rw [hz1 u (mem_insert_of_mem hu), hy1, Pi.add_apply]
    have : u ≠ x := fun h => hxP (h ▸ hu)
    simp [this]

end Checks

end AffineMemory
