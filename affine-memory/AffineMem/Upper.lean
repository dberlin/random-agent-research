module

public import AffineMem.UpperPack
public import AffineMem.UpperTrellis

/-! # The upper bound of Theorem 1: the uniform affine enlargement

The binary coordinates `Σ i, κ i` are ordered block by block (inside block `i` by
`Fintype.equivFin (κ i)`).  The canonical check basis of `C` is packed greedily into the
cut budgets; `enlargement C w` is the common kernel of the kept checks.

Main results: `le_enlargement`, `finrank_enlargement`, `enlargement_mem_chainLaws`,
`enlargement_prefix`. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace AffineMemory

open Finset Module

section Upper

variable {s : ℕ} {κ : Fin s → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-! ## Coordinates -/

/-- The binary coordinates of a block word. -/
abbrev Coord (κ : Fin s → Type) : Type := Σ i, κ i

/-- The ordering key of a coordinate: its block, then its position inside the block. -/
noncomputable def coordKey (x : Coord κ) : ℕ ×ₗ ℕ :=
  toLex ((x.1 : ℕ), (Fintype.equivFin (κ x.1) x.2 : ℕ))

theorem coordKey_injective : Function.Injective (coordKey (κ := κ)) := by
  rintro ⟨i, a⟩ ⟨i', a'⟩ h
  have h' : ((i : ℕ), (Fintype.equivFin (κ i) a : ℕ)) =
      ((i' : ℕ), (Fintype.equivFin (κ i') a' : ℕ)) := toLex.injective h
  rw [Prod.mk.injEq] at h'
  obtain ⟨h1, h2⟩ := h'
  have hi : i = i' := Fin.ext h1
  subst hi
  have ha : a = a' := (Fintype.equivFin (κ i)).injective (Fin.ext h2)
  rw [ha]

/-- The order of the coordinates: block by block. -/
@[reducible] noncomputable def coordOrder : LinearOrder (Coord κ) :=
  LinearOrder.lift' coordKey coordKey_injective

attribute [local instance] coordOrder

theorem coord_le_iff {x y : Coord κ} : x ≤ y ↔ coordKey x ≤ coordKey y := Iff.rfl

theorem coord_lt_iff {x y : Coord κ} : x < y ↔ coordKey x < coordKey y := Iff.rfl

/-- The block of a coordinate. -/
def blkC (x : Coord κ) : ℕ := (x.1 : ℕ)

theorem blkC_mono : Monotone (blkC (κ := κ)) := by
  intro x y hxy
  rw [coord_le_iff, coordKey, coordKey, Prod.Lex.toLex_le_toLex] at hxy
  unfold blkC
  rcases hxy with h | h
  · exact h.le
  · exact h.1.le

/-- Block words as vectors on the coordinates. -/
def flat (κ : Fin s → Type) : Blocks κ ≃ₗ[ZMod 2] (Coord κ → ZMod 2) where
  toFun y x := y x.1 x.2
  invFun v i a := v ⟨i, a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv v := by funext ⟨i, a⟩; rfl

theorem flat_apply (y : Blocks κ) (x : Coord κ) : flat κ y x = y x.1 x.2 := rfl

/-! ## The enlargement -/

/-- The uniform affine enlargement of `C` for the budgets `w`: the common kernel of the
greedily kept canonical checks. -/
noncomputable def enlargement (C : Submodule (ZMod 2) (Blocks κ)) (w : ℕ → ℕ) :
    Submodule (ZMod 2) (Blocks κ) :=
  (enlF (C.map (flat κ).toLinearMap) blkC w).comap (flat κ).toLinearMap

variable (C : Submodule (ZMod 2) (Blocks κ)) (w : ℕ → ℕ)

theorem mem_enlargement {y : Blocks κ} :
    y ∈ enlargement C w ↔ flat κ y ∈ enlF (C.map (flat κ).toLinearMap) blkC w := Iff.rfl

theorem le_enlargement : C ≤ enlargement C w := by
  intro y hy
  rw [mem_enlargement]
  exact le_enlF (Submodule.mem_map_of_mem hy)

/-! ## Parts and the gap -/

/-- No cut of `J` separates blocks `a` and `b`. -/
def sameSide (J : Finset ℕ) (a b : ℕ) : Prop := ∀ j ∈ J, ¬ (min a b < j ∧ j ≤ max a b)

theorem mem_part {J : Finset ℕ} {i i' : Fin s} : i' ∈ part J i ↔ sameSide J i i' := by
  simp [part, sameSide]

theorem sameSide_refl (J : Finset ℕ) (a : ℕ) : sameSide J a a := by
  intro j _ h
  rw [min_self, max_self] at h
  omega

theorem sameSide_symm {J : Finset ℕ} {a b : ℕ} (h : sameSide J a b) : sameSide J b a := by
  intro j hj
  rw [min_comm, max_comm]
  exact h j hj

theorem sameSide_trans {J : Finset ℕ} {a b c : ℕ} (h1 : sameSide J a b) (h2 : sameSide J b c) :
    sameSide J a c := by
  intro j hj h
  have h1' := h1 j hj
  have h2' := h2 j hj
  simp only [min_def, max_def] at h h1' h2'
  split_ifs at h h1' h2' <;> omega

theorem sameSide_between {J : Finset ℕ} {a x y z : ℕ} (hx : sameSide J a x) (hz : sameSide J a z)
    (hxy : x ≤ y) (hyz : y ≤ z) : sameSide J a y := by
  intro j hj h
  have h1' := hx j hj
  have h2' := hz j hj
  simp only [min_def, max_def] at h h1' h2'
  split_ifs at h h1' h2' <;> omega

theorem self_mem_part (J : Finset ℕ) (i : Fin s) : i ∈ part J i :=
  mem_part.mpr (sameSide_refl J i)

theorem part_eq_of_mem {J : Finset ℕ} {i i' : Fin s} (h : i' ∈ part J i) :
    part J i' = part J i := by
  ext k
  rw [mem_part, mem_part]
  rw [mem_part] at h
  exact ⟨fun hk => sameSide_trans h hk, fun hk => sameSide_trans (sameSide_symm h) hk⟩

theorem filter_part_eq {J : Finset ℕ} {B : Finset (Fin s)} (hB : B ∈ parts s J) :
    (univ.filter fun i => part J i = B) = B := by
  obtain ⟨i0, _, rfl⟩ := mem_image.mp hB
  ext i
  rw [mem_filter]
  constructor
  · rintro ⟨_, h⟩
    rw [← h]; exact self_mem_part J i
  · intro h
    exact ⟨mem_univ _, part_eq_of_mem h⟩

theorem sum_parts_card (J : Finset ℕ) :
    ∑ B ∈ parts s J, ∑ i ∈ B, Fintype.card (κ i) = Fintype.card (Coord κ) := by
  rw [Fintype.card_sigma]
  have h := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin s))) (t := parts s J)
    (g := part J) (fun i _ => mem_image_of_mem _ (mem_univ i)) (fun i => Fintype.card (κ i))
  rw [← h]
  apply Finset.sum_congr rfl
  intro B hB
  rw [filter_part_eq hB]

/-! ## Ranks -/

theorem finrank_blocks : finrank (ZMod 2) (Blocks κ) = Fintype.card (Coord κ) := by
  rw [LinearEquiv.finrank_eq (flat κ), Module.finrank_fintype_fun_eq_card]

theorem projB_surjective (B : Finset (Fin s)) : Function.Surjective (projB κ B) := by
  intro z
  refine ⟨fun i => if h : i ∈ B then z ⟨i, h⟩ else 0, ?_⟩
  funext i
  change (if h : (i : Fin s) ∈ B then z ⟨i, h⟩ else 0) = z i
  rw [dite_eq_left i.2]

theorem finrank_ker_projB (B : Finset (Fin s)) :
    finrank (ZMod 2) (LinearMap.ker (projB κ B)) + ∑ i ∈ B, Fintype.card (κ i) =
      Fintype.card (Coord κ) := by
  have h := LinearMap.finrank_range_add_finrank_ker (projB κ B)
  rw [LinearMap.range_eq_top.mpr (projB_surjective B), finrank_top, finrank_blocks] at h
  have h2 : finrank (ZMod 2) (∀ i : B, κ i → ZMod 2) = ∑ i ∈ B, Fintype.card (κ i) := by
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_fintype_fun_eq_card]
    exact Finset.sum_coe_sort B (fun i => Fintype.card (κ i))
  omega

theorem finrank_sup_ker_projB (B : Finset (Fin s)) :
    finrank (ZMod 2) (C ⊔ LinearMap.ker (projB κ B) : Submodule (ZMod 2) (Blocks κ)) =
      rankB B C + finrank (ZMod 2) (LinearMap.ker (projB κ B)) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq C (LinearMap.ker (projB κ B))
  have h2 := LinearMap.finrank_range_add_finrank_ker ((projB κ B).domRestrict C)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h2
  have h3 := Submodule.finrank_map_subtype_eq C
    (Submodule.comap C.subtype (LinearMap.ker (projB κ B)))
  rw [Submodule.map_comap_subtype] at h3
  unfold rankB
  omega

theorem map_flat_ker_projB (B : Finset (Fin s)) :
    (LinearMap.ker (projB κ B)).map (flat κ).toLinearMap = zeroOn fun x : Coord κ => x.1 ∈ B := by
  ext v
  constructor
  · rintro ⟨y, hy, rfl⟩ x hx
    have h1 : projB κ B y = 0 := hy
    have h2 := congrFun h1 ⟨x.1, hx⟩
    exact congrFun h2 x.2
  · intro hv
    refine ⟨(flat κ).symm v, ?_, (flat κ).apply_symm_apply v⟩
    change projB κ B ((flat κ).symm v) = 0
    funext i a
    exact hv ⟨i, a⟩ i.2

theorem finrank_flat_sup (B : Finset (Fin s)) :
    finrank (ZMod 2) (C.map (flat κ).toLinearMap ⊔ zeroOn (fun x : Coord κ => x.1 ∈ B) :
      Submodule (ZMod 2) (Coord κ → ZMod 2)) =
      rankB B C + finrank (ZMod 2) (LinearMap.ker (projB κ B)) := by
  rw [← map_flat_ker_projB, ← Submodule.map_sup, LinearEquiv.finrank_map_eq,
    finrank_sup_ker_projB]

/-! ## The canonical checks meeting a cut set -/

theorem cutIcc_subset (m : Coord κ) :
    cutIcc (C.map (flat κ).toLinearMap) blkC m ⊆ Finset.Icc 1 (s - 1) := by
  intro j hj
  rw [cutIcc, mem_Icc] at hj
  have := m.1.2
  rw [mem_Icc]
  unfold blkC at hj
  omega

theorem meets_iff (J : Finset ℕ) (m : Coord κ) :
    (J ∩ cutIcc (C.map (flat κ).toLinearMap) blkC m).Nonempty ↔
      ¬ sameSide J (fstc (C.map (flat κ).toLinearMap) m).1 m.1 := by
  have hle : ((fstc (C.map (flat κ).toLinearMap) m).1 : ℕ) ≤ m.1 := blkC_mono (fstc_le m)
  unfold sameSide
  rw [min_eq_left hle, max_eq_right hle]
  push Not
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨h1, h2⟩ := mem_inter.mp hj
    rw [cutIcc, mem_Icc] at h2
    exact ⟨j, h1, by unfold blkC at h2; omega, by unfold blkC at h2; omega⟩
  · rintro ⟨j, h1, h2, h3⟩
    refine ⟨j, mem_inter.mpr ⟨h1, ?_⟩⟩
    rw [cutIcc, mem_Icc]
    unfold blkC
    omega

/-- Exactly `g_J(C)` canonical checks occupy a cut of `J`. -/
theorem hits_eq_gapJ (J : Finset ℕ) :
    (hits (cutIcc (C.map (flat κ).toLinearMap) blkC)
      (ends (orth (C.map (flat κ).toLinearMap))) J : ℤ) = gapJ J C := by
  classical
  set Cf := C.map (flat κ).toLinearMap with hCf
  set L := ends (orth Cf) with hL
  -- split the checks into those meeting `J` and the others
  have h1 : hits (cutIcc Cf blkC) L J +
      (L.filter fun m => sameSide J (fstc Cf m).1 m.1).card = L.card := by
    have := Finset.card_filter_add_card_filter_not (s := L)
      (fun m => (J ∩ cutIcc Cf blkC m).Nonempty)
    rw [← this]
    unfold hits
    congr 2
    apply Finset.filter_congr
    intro m _
    rw [meets_iff, not_not]
  -- the others are distributed over the parts
  have h2 : (L.filter fun m => sameSide J (fstc Cf m).1 m.1).card =
      ∑ B ∈ parts s J, (L.filter fun m => (fstc Cf m).1 ∈ B ∧ m.1 ∈ B).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun m : Coord κ => part J m.1)
      (t := parts s J) (fun m _ => mem_image_of_mem _ (mem_univ _))]
    apply Finset.sum_congr rfl
    intro B hB
    obtain ⟨i0, _, rfl⟩ := mem_image.mp hB
    congr 1
    ext m
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hm, hs⟩, hp⟩
      refine ⟨hm, ?_, ?_⟩
      · rw [← hp, mem_part]; exact sameSide_symm hs
      · rw [← hp]; exact self_mem_part J _
    · rintro ⟨hm, hf, hb⟩
      refine ⟨⟨hm, ?_⟩, part_eq_of_mem hb⟩
      rw [mem_part] at hf hb
      exact sameSide_trans (sameSide_symm hf) hb
  -- the checks inside a part
  have h3 : ∀ B ∈ parts s J, (L.filter fun m => (fstc Cf m).1 ∈ B ∧ m.1 ∈ B).card + rankB B C =
      ∑ i ∈ B, Fintype.card (κ i) := by
    intro B hB
    obtain ⟨i0, _, rfl⟩ := mem_image.mp hB
    have hconv : ∀ x y z : Coord κ, x ≤ y → y ≤ z → x.1 ∈ part J i0 → z.1 ∈ part J i0 →
        y.1 ∈ part J i0 := by
      intro x y z hxy hyz hx hz
      rw [mem_part] at hx hz ⊢
      exact sameSide_between hx hz (blkC_mono hxy) (blkC_mono hyz)
    have hc := card_inside Cf (fun x : Coord κ => x.1 ∈ part J i0) hconv
    rw [finrank_flat_sup] at hc
    have hc' : (L.filter fun m => (fstc Cf m).1 ∈ part J i0 ∧ m.1 ∈ part J i0).card +
        (rankB (part J i0) C + finrank (ZMod 2) (LinearMap.ker (projB κ (part J i0)))) =
        Fintype.card (Coord κ) := hc
    have hk := finrank_ker_projB (κ := κ) (part J i0)
    omega
  have h4 := sum_parts_card (κ := κ) J
  have h5 : L.card + finrank (ZMod 2) C = Fintype.card (Coord κ) := by
    have := card_ends_orth Cf
    rw [hCf, LinearEquiv.finrank_map_eq] at this
    exact this
  have h6 : ∑ B ∈ parts s J, (L.filter fun m => (fstc Cf m).1 ∈ B ∧ m.1 ∈ B).card +
      ∑ B ∈ parts s J, rankB B C = Fintype.card (Coord κ) := by
    rw [← Finset.sum_add_distrib, ← h4]
    exact Finset.sum_congr rfl h3
  unfold gapJ
  rw [← Nat.cast_sum]
  omega

/-! ## The dimension of the enlargement -/

theorem finrank_enlargement :
    (finrank (ZMod 2) (enlargement C w) : ℤ) = finrank (ZMod 2) C + priceD C w := by
  classical
  set Cf := C.map (flat κ).toLinearMap with hCf
  set L := ends (orth Cf) with hL
  have hE : finrank (ZMod 2) (enlargement C w) = finrank (ZMod 2) (enlF Cf blkC w) := by
    unfold enlargement
    rw [Submodule.comap_equiv_eq_map_symm]
    exact LinearEquiv.finrank_map_eq _ _
  have hF := finrank_enlF (C := Cf) (blk := blkC) (w := w)
  have h5 : L.card + finrank (ZMod 2) C = Fintype.card (Coord κ) := by
    have := card_ends_orth Cf
    rw [hCf, LinearEquiv.finrank_map_eq] at this
    exact this
  obtain ⟨J0, cert⟩ := kept_certificate Cf blkC w blkC_mono
  have hrej : (L \ kept Cf blkC w).card + (kept Cf blkC w).card = L.card :=
    Finset.card_sdiff_add_card_eq_card cert.accepted
  have hprice : priceD C w = ((L \ kept Cf blkC w).card : ℤ) := by
    unfold priceD
    apply le_antisymm
    · apply Finset.sup'_le
      intro J _
      rw [← hits_eq_gapJ]
      have := hits_sub_le cert.accepted cert.feasible J
      have hw : ((wsum w J : ℕ) : ℤ) = ∑ x ∈ J, (w x : ℤ) := by
        unfold wsum; push_cast; rfl
      rw [hw]
      exact this
    · have hJ0 : J0 ∈ cutSets s := by
        unfold cutSets
        rw [mem_powerset]
        intro j hj
        obtain ⟨m, _, hm⟩ := mem_biUnion.mp (cert.selected hj)
        exact cutIcc_subset C m hm
      have hb := cert.balance
      have hle := Finset.le_sup' (fun J => gapJ J C - (wsum w J : ℤ)) hJ0
      refine le_trans (le_of_eq ?_) hle
      rw [← hits_eq_gapJ, hb]
      unfold wsum
      push_cast
      ring
  rw [hprice]
  omega

/-! ## The chain -/

/-- The number of states of the enlargement at boundary `j` is within the budget. -/
theorem stateNum_enlargement_le (j : ℕ) : stateNum (enlargement C w) j ≤ 2 ^ w j := by
  classical
  set Cf := C.map (flat κ).toLinearMap with hCf
  obtain ⟨J0, cert⟩ := kept_certificate Cf blkC w blkC_mono
  set Kj := (kept Cf blkC w).filter fun m => j ∈ cutIcc Cf blkC m with hKj
  have hKj_le : Kj.card ≤ w j := cert.feasible j
  have htr : ∀ e : Blocks κ, flat κ (truncLT κ j e) =
      fun x : Coord κ => if blkC x < j then flat κ e x else 0 := by
    intro e
    funext x
    change (if (x.1 : ℕ) < j then e x.1 else 0) x.2 = if (x.1 : ℕ) < j then e x.1 x.2 else 0
    split <;> rfl
  -- the partial parities of the kept checks crossing the cut
  let φ : enlargement C w → (Kj → ZMod 2) :=
    fun e m => dotProduct (bvec Cf (m : Coord κ)) (flat κ (truncLT κ j (e : Blocks κ)))
  have hφ : ∀ e e' : enlargement C w, φ e = φ e' →
      (e - e' : enlargement C w) ∈ stateKer (enlargement C w) j := by
    intro e e' hee
    change truncLT κ j ((e - e' : enlargement C w) : Blocks κ) ∈ enlargement C w
    rw [mem_enlargement, htr]
    have hmem : flat κ ((e - e' : enlargement C w) : Blocks κ) ∈ enlF Cf blkC w :=
      (e - e').2
    apply trunc_mem_enlF blkC_mono j hmem
    intro m hm hj
    rw [← htr]
    have h1 := congrFun hee ⟨m, mem_filter.mpr ⟨hm, hj⟩⟩
    change dotProduct (bvec Cf m) (flat κ (truncLT κ j (e : Blocks κ))) =
      dotProduct (bvec Cf m) (flat κ (truncLT κ j (e' : Blocks κ))) at h1
    have h2 : flat κ (truncLT κ j ((e - e' : enlargement C w) : Blocks κ)) =
        flat κ (truncLT κ j (e : Blocks κ)) - flat κ (truncLT κ j (e' : Blocks κ)) := by
      rw [Submodule.coe_sub, map_sub, map_sub]
    rw [h2, dotProduct_sub, h1, sub_self]
  -- hence the states are images of parity vectors
  let g : (Kj → ZMod 2) → (enlargement C w ⧸ stateKer (enlargement C w) j) :=
    fun v => if h : ∃ e, φ e = v then Submodule.Quotient.mk (Classical.choose h) else 0
  have hg : Function.Surjective g := by
    intro q
    obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨φ e, ?_⟩
    have h : ∃ e', φ e' = φ e := ⟨e, rfl⟩
    change (if h : ∃ e', φ e' = φ e then Submodule.Quotient.mk (Classical.choose h) else 0) = _
    rw [dite_eq_left h, Submodule.Quotient.eq]
    exact hφ _ _ (Classical.choose_spec h)
  have hcard := Nat.card_le_card_of_surjective g hg
  have hfun : Nat.card (Kj → ZMod 2) = 2 ^ Kj.card := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_coe]
  unfold stateNum
  rw [hfun] at hcard
  exact hcard.trans (Nat.pow_le_pow_right (by norm_num) hKj_le)

/-- The uniform law on the enlargement is generated by a chain with budgets `w`. -/
theorem enlargement_mem_chainLaws :
    unifOn (enlargement C w : Set (Blocks κ)) ∈ chainLaws (Blk κ) w :=
  unifOn_mem_chainLaws_of_stateNum (enlargement C w) w
    (fun j _ _ => stateNum_enlargement_le C w j)

end Upper

/-! ## Prefix consistency -/

section PrefixBlocks

variable {s : ℕ}

/-- Restriction of a block word to its first `s'` blocks. -/
def prefixProj (κ : Fin s → Type) {s' : ℕ} (h : s' ≤ s) :
    Blocks κ →ₗ[ZMod 2] Blocks (fun i : Fin s' => κ (Fin.castLE h i)) where
  toFun y := fun i => y (Fin.castLE h i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {κ : Fin s → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

attribute [local instance] coordOrder

/-- The coordinates of the prefix inside all coordinates. -/
def prefixEmb (κ : Fin s → Type) {s' : ℕ} (h : s' ≤ s) :
    Coord (fun i : Fin s' => κ (Fin.castLE h i)) → Coord κ :=
  fun x => ⟨Fin.castLE h x.1, x.2⟩

theorem coordKey_prefixEmb {s' : ℕ} (h : s' ≤ s)
    (x : Coord (fun i : Fin s' => κ (Fin.castLE h i))) :
    coordKey (prefixEmb κ h x) = coordKey x := rfl

theorem prefixEmb_strictMono {s' : ℕ} (h : s' ≤ s) : StrictMono (prefixEmb κ h) := by
  intro x y hxy
  rw [coord_lt_iff] at hxy ⊢
  rw [coordKey_prefixEmb, coordKey_prefixEmb]
  exact hxy

theorem prefixEmb_lower {s' : ℕ} (h : s' ≤ s) (x : Coord κ)
    (x' : Coord (fun i : Fin s' => κ (Fin.castLE h i))) (hx : x ≤ prefixEmb κ h x') :
    ∃ x'', prefixEmb κ h x'' = x := by
  have hb := blkC_mono hx
  obtain ⟨i, a⟩ := x
  have hlt : (i : ℕ) < s' := by
    have := x'.1.2
    change (i : ℕ) ≤ ((Fin.castLE h x'.1 : Fin s) : ℕ) at hb
    rw [Fin.val_castLE] at hb
    omega
  have hi : i = Fin.castLE h ⟨i, hlt⟩ := Fin.ext rfl
  revert a hx
  rw [hi]
  intro a
  intros
  exact ⟨⟨⟨i, hlt⟩, a⟩, rfl⟩

variable (C : Submodule (ZMod 2) (Blocks κ)) (w : ℕ → ℕ)

/-- Prefix consistency: the enlargement of the list truncated to its first `s'` blocks is
the projection of the enlargement of the whole list. -/
theorem enlargement_prefix {s' : ℕ} (h : s' ≤ s) :
    enlargement (C.map (prefixProj κ h)) w = (enlargement C w).map (prefixProj κ h) := by
  have hcomm : (flat (fun i : Fin s' => κ (Fin.castLE h i))).toLinearMap ∘ₗ prefixProj κ h =
      LinearMap.funLeft (ZMod 2) (ZMod 2) (prefixEmb κ h) ∘ₗ (flat κ).toLinearMap := rfl
  have hcode : (C.map (prefixProj κ h)).map
      (flat (fun i : Fin s' => κ (Fin.castLE h i))).toLinearMap =
      restr (C.map (flat κ).toLinearMap) (prefixEmb κ h) := by
    unfold restr
    rw [← Submodule.map_comp, ← Submodule.map_comp, hcomm]
  have hblk : (blkC : Coord (fun i : Fin s' => κ (Fin.castLE h i)) → ℕ) =
      fun x' => blkC (prefixEmb κ h x') := rfl
  have hpre := enlF_prefix (C := C.map (flat κ).toLinearMap) blkC w
    (prefixEmb_strictMono h) (prefixEmb_lower h)
  ext y'
  rw [mem_enlargement, hcode, hblk, hpre]
  constructor
  · rintro ⟨v, hv, hvy⟩
    refine ⟨(flat κ).symm v, ?_, ?_⟩
    · change flat κ ((flat κ).symm v) ∈ enlF (C.map (flat κ).toLinearMap) blkC w
      rw [LinearEquiv.apply_symm_apply]
      exact hv
    · apply (flat (fun i : Fin s' => κ (Fin.castLE h i))).injective
      rw [← hvy]
      rfl
  · rintro ⟨y, hy, rfl⟩
    exact ⟨flat κ y, hy, rfl⟩

end PrefixBlocks

end AffineMemory
