import Mathlib
import Hypercube

/-!
# A second family of tight covers (Section 9)

The graph `Hx j` has the vertices `(q, r)`, `q ∈ Cube j`, `r ∈ Fin 6`, hence `6 · 2^j` of them.
With `k = j + 2` this is `3 · 2^(k-1)`. Two vertices are adjacent if

* `r = r'` and `q`, `q'` differ in one coordinate (a *vertical* edge), or
* `q = q'` and `r r'` is an edge of the six-cycle `hexL (wt q)` (a *layer* edge); there is one
  six-cycle for the layers `q` of even weight and another one for the layers of odd weight.

The value `hexL s r r'` is `none` if `r r'` is not an edge and `some a` if it is an edge with
label `a ∈ Fin 4`. The `2 j + 4 = 2 k` matchings are `vM i p` (`i : Fin j`, `p : Bool`), the
vertical edges in direction `i` whose endpoint on the shore `shore = false` has `q i = p`, and
`hM a` (`a : Fin 4`), the layer edges with label `a`.

* `Hx_card`, `Hx_degree`, `Hx_colorable`: order `6 · 2^j`, regular of degree `j + 2`, bipartite.
* `Hx_isList`: the `2 j + 4` matchings are induced and partition the edges.
* `Hx_class_card`: for `j ≥ 1` every matching has `n / 4` edges, `n` the order.
* `second_family`: the statement in terms of `k ≥ 2` and `ℓ`, with every matching repeated `ℓ`
  times.
-/

namespace InducedMatchingCovers

open Finset

set_option linter.unusedSectionVars false

/-- The labelled six-cycles of the layers of even weight (`false`) and of odd weight (`true`). -/
def hexL : Bool → Fin 6 → Fin 6 → Option (Fin 4)
  | false => ![![none, some 0, none, none, none, some 3],
               ![some 0, none, some 1, none, none, none],
               ![none, some 1, none, some 2, none, none],
               ![none, none, some 2, none, some 0, none],
               ![none, none, none, some 0, none, some 1],
               ![some 3, none, none, none, some 1, none]]
  | true  => ![![none, some 2, none, some 1, none, none],
               ![some 2, none, some 3, none, none, none],
               ![none, some 3, none, none, none, some 0],
               ![some 1, none, none, none, some 3, none],
               ![none, none, none, some 3, none, some 2],
               ![none, none, some 0, none, some 2, none]]

/-- Parity of an element of `Fin 6`. -/
def par6 (r : Fin 6) : Bool := r.val.bodd

/-- The neighbouring index of the same pair `{0,1}`, `{2,3}`, `{4,5}`. -/
def sw6 : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]

lemma hexL_symm : ∀ s r r', hexL s r r' = hexL s r' r := by decide
lemma hexL_irrefl : ∀ s r, hexL s r r = none := by decide
lemma hexL_par : ∀ s r r', hexL s r r' ≠ none → par6 r' = !par6 r := by decide
lemma hexL_unique : ∀ s r r' r'' a, hexL s r r' = some a → hexL s r r'' = some a → r' = r'' := by
  decide
/-- In a layer, two adjacent vertices covered by a label are joined by an edge of that label. -/
lemma hexL_induced : ∀ s r r', hexL s r r' ≠ none → ∀ a, (∃ x, hexL s r x = some a) →
    (∃ y, hexL s r' y = some a) → hexL s r r' = some a := by decide
/-- The labels at `r` in the two kinds of layers are complementary. -/
lemma hexL_compl : ∀ r a, (∃ x, hexL false r x = some a) → ¬ ∃ y, hexL true r y = some a := by
  decide
lemma hexL_deg : ∀ s r, (univ.filter (fun r' => hexL s r r' ≠ none)).card = 2 := by decide
lemma sw6_sw6 : ∀ r, sw6 (sw6 r) = r := by decide
lemma par6_sw6 : ∀ r, par6 (sw6 r) = !par6 r := by decide
lemma hexL_count : ∀ a,
    (univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2 ∧ hexL false p.1 p.2 = some a)).card +
    (univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2 ∧ hexL true p.1 p.2 = some a)).card = 3 := by
  decide

variable {j : ℕ}

/-- The shore of a vertex. -/
def shore (x : Cube j × Fin 6) : Bool := xor (wt x.1) (par6 x.2)

/-- Move in the cube direction `i`. -/
def mv (x : Cube j × Fin 6) (i : Fin j) : Cube j × Fin 6 := (flp x.1 i, x.2)

@[simp] lemma mv_mv (x : Cube j × Fin 6) (i : Fin j) : mv (mv x i) i = x := by simp [mv]

lemma mv_ne (x : Cube j × Fin 6) (i : Fin j) : mv x i ≠ x :=
  fun h => flp_ne_self x.1 i (congrArg Prod.fst h)

lemma shore_mv (x : Cube j × Fin 6) (i : Fin j) : shore (mv x i) = !shore x := by
  unfold shore mv
  rw [wt_flp]; cases wt x.1 <;> cases par6 x.2 <;> rfl

/-- The graph of order `6 · 2^j`. -/
def Hx (j : ℕ) : SimpleGraph (Cube j × Fin 6) where
  Adj x y := (∃ i, y = mv x i) ∨ (x.1 = y.1 ∧ hexL (wt x.1) x.2 y.2 ≠ none)
  symm := ⟨fun x y => by
    rintro (⟨i, rfl⟩ | ⟨h, h'⟩)
    · exact Or.inl ⟨i, (mv_mv x i).symm⟩
    · exact Or.inr ⟨h.symm, by rw [← h, hexL_symm]; exact h'⟩⟩
  loopless := ⟨fun x => by
    rintro (⟨i, h⟩ | ⟨-, h⟩)
    · exact mv_ne x i h.symm
    · exact h (hexL_irrefl _ _)⟩

instance (j : ℕ) : DecidableRel (Hx j).Adj := fun x y =>
  inferInstanceAs (Decidable ((∃ i, y = mv x i) ∨ (x.1 = y.1 ∧ hexL (wt x.1) x.2 y.2 ≠ none)))

theorem Hx_card (j : ℕ) : Fintype.card (Cube j × Fin 6) = 6 * 2 ^ j := by
  simp [mul_comm]

lemma shore_adj {x y : Cube j × Fin 6} (h : (Hx j).Adj x y) : shore y = !shore x := by
  rcases h with ⟨i, rfl⟩ | ⟨h, h'⟩
  · exact shore_mv x i
  · unfold shore
    rw [← h, hexL_par _ _ _ h']; cases wt x.1 <;> cases par6 x.2 <;> rfl

theorem Hx_colorable : (Hx j).Colorable 2 := by
  have C : (Hx j).Coloring Bool := SimpleGraph.Coloring.mk (fun x => shore x) (by
    intro x y h
    rw [shore_adj h]; cases shore x <;> simp)
  simpa using C.colorable

theorem Hx_degree (x : Cube j × Fin 6) : (Hx j).degree x = j + 2 := by
  have hN : (Hx j).neighborFinset x = (univ.image (fun i => mv x i)) ∪
      ((univ.filter (fun r' => hexL (wt x.1) x.2 r' ≠ none)).image (fun r' => (x.1, r'))) := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨h, h'⟩)
      · exact Or.inl ⟨i, Finset.mem_univ _, rfl⟩
      · exact Or.inr ⟨y.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩, Prod.ext h rfl⟩
    · rintro (⟨i, -, rfl⟩ | ⟨r', h, rfl⟩)
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨rfl, (Finset.mem_filter.mp h).2⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hN, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective, Finset.card_image_of_injective, hexL_deg]
  · simp
  · intro a b h; exact congrArg Prod.snd h
  · intro a b h; exact flp_index_inj (congrArg Prod.fst h)
  · rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r', -, h⟩ := Finset.mem_image.mp hy'
    exact flp_ne_self x.1 i (congrArg Prod.fst h).symm

/-! ## The matchings -/

/-- `vc x i`: the value of coordinate `i` at the end on the shore `false` of the edge `x (mv x i)`. -/
def vc (x : Cube j × Fin 6) (i : Fin j) : Bool := xor (x.1 i) (shore x)

lemma vc_mv_self (x : Cube j × Fin 6) (i : Fin j) : vc (mv x i) i = vc x i := by
  unfold vc
  rw [shore_mv]; simp only [mv, flp_self]
  cases x.1 i <;> cases shore x <;> rfl

/-- The vertical edges in direction `i` whose end on the shore `false` has coordinate `i` equal
to `p`. -/
def vM (i : Fin j) (p : Bool) : Finset (Sym2 (Cube j × Fin 6)) :=
  (univ.filter (fun x : Cube j × Fin 6 => vc x i = p)).image (fun x => s(x, mv x i))

/-- The layer edges with label `a`. -/
def hM (j : ℕ) (a : Fin 4) : Finset (Sym2 (Cube j × Fin 6)) :=
  (univ.filter (fun z : Cube j × Fin 6 × Fin 6 => hexL (wt z.1) z.2.1 z.2.2 = some a)).image
    (fun z => s((z.1, z.2.1), (z.1, z.2.2)))

lemma mem_vM {i : Fin j} {p : Bool} {e : Sym2 (Cube j × Fin 6)} :
    e ∈ vM i p ↔ ∃ x, vc x i = p ∧ s(x, mv x i) = e := by
  simp [vM]

lemma mem_hM {a : Fin 4} {e : Sym2 (Cube j × Fin 6)} :
    e ∈ hM j a ↔ ∃ q r r', hexL (wt q) r r' = some a ∧ s((q, r), (q, r')) = e := by
  simp [hM]

/-- An edge of `vM i p` through `x` is `x (mv x i)`, and `vc x i = p`. -/
lemma vM_at {i : Fin j} {p : Bool} {e : Sym2 (Cube j × Fin 6)} {x : Cube j × Fin 6}
    (he : e ∈ vM i p) (hx : x ∈ e) : e = s(x, mv x i) ∧ vc x i = p := by
  obtain ⟨z, hz, rfl⟩ := mem_vM.mp he
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact ⟨rfl, hz⟩
  · exact ⟨by rw [mv_mv, Sym2.eq_swap], by rw [vc_mv_self, hz]⟩

/-- An edge of `hM a` through `x` joins `x` to a vertex of the same layer. -/
lemma hM_at {a : Fin 4} {e : Sym2 (Cube j × Fin 6)} {x : Cube j × Fin 6}
    (he : e ∈ hM j a) (hx : x ∈ e) :
    ∃ r', hexL (wt x.1) x.2 r' = some a ∧ e = s(x, (x.1, r')) := by
  obtain ⟨q, r, r', h, rfl⟩ := mem_hM.mp he
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact ⟨r', h, rfl⟩
  · exact ⟨r, by rw [hexL_symm]; exact h, Sym2.eq_swap⟩

/-- The family of `2 j + 4` matchings. -/
def HxM (j : ℕ) : (Fin j × Bool) ⊕ Fin 4 → Finset (Sym2 (Cube j × Fin 6))
  | .inl c => vM c.1 c.2
  | .inr a => hM j a

/-- **The second family.** The `2 j + 4` matchings are induced matchings of `Hx j` partitioning
its edges. -/
theorem Hx_isList (j : ℕ) : IsInducedList (Hx j) (HxM j) where
  sub c e he := by
    rcases c with ⟨i, p⟩ | a
    · obtain ⟨x, -, rfl⟩ := mem_vM.mp he
      exact Or.inl ⟨i, rfl⟩
    · obtain ⟨q, r, r', h, rfl⟩ := mem_hM.mp he
      refine Or.inr ⟨rfl, ?_⟩
      simp only [h]; simp
  matching c e he f hf x hxe hxf := by
    rcases c with ⟨i, p⟩ | a
    · rw [(vM_at he hxe).1, (vM_at hf hxf).1]
    · obtain ⟨r, h, rfl⟩ := hM_at he hxe
      obtain ⟨r', h', rfl⟩ := hM_at hf hxf
      rw [hexL_unique _ _ _ _ _ h h']
  induced c u w hadj hu hw := by
    rcases c with ⟨i, p⟩ | a
    · obtain ⟨e, he, hue⟩ := hu
      obtain ⟨f, hf, hwf⟩ := hw
      have h1 := (vM_at he hue).2
      have h2 := (vM_at hf hwf).2
      have hs := shore_adj hadj
      have hne : w.1 i ≠ u.1 i := by
        intro h
        unfold vc at h1 h2
        rw [hs, h, ← h1] at h2
        revert h2
        cases u.1 i <;> cases shore u <;> simp
      rcases hadj with ⟨i', rfl⟩ | ⟨h, -⟩
      · have : i' = i := by
          by_contra hii
          exact hne (flp_of_ne (Ne.symm hii))
        subst this
        exact mem_vM.mpr ⟨u, h1, rfl⟩
      · exact absurd (by rw [h]) hne
    · obtain ⟨e, he, hue⟩ := hu
      obtain ⟨f, hf, hwf⟩ := hw
      obtain ⟨r, h, -⟩ := hM_at he hue
      obtain ⟨r', h', -⟩ := hM_at hf hwf
      rcases hadj with ⟨i, rfl⟩ | ⟨hq, hL⟩
      · exfalso
        have h'' : hexL (!wt u.1) u.2 r' = some a := by rw [← wt_flp u.1 i]; exact h'
        cases hwt : wt u.1 <;> rw [hwt] at h h''
        · exact hexL_compl _ _ ⟨r, h⟩ ⟨r', h''⟩
        · exact hexL_compl _ _ ⟨r', h''⟩ ⟨r, h⟩
      · rw [← hq] at h'
        exact mem_hM.mpr ⟨u.1, u.2, w.2, hexL_induced _ _ _ hL a ⟨r, h⟩ ⟨r', h'⟩,
          by rw [show ((u.1, w.2) : Cube j × Fin 6) = w from Prod.ext hq rfl]⟩
  part e he := by
    induction e using Sym2.ind with
    | _ u w =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases he with ⟨i, rfl⟩ | ⟨hq, hL⟩
      · refine ⟨.inl (i, vc u i), mem_vM.mpr ⟨u, rfl, rfl⟩, fun c hc => ?_⟩
        rcases c with ⟨i', p⟩ | a
        · obtain ⟨h1, h2⟩ := vM_at hc (Sym2.mem_mk_left _ _)
          have : i = i' := flp_index_inj (congrArg Prod.fst (Sym2.congr_right.mp h1))
          subst this
          rw [h2]
        · obtain ⟨r, -, h⟩ := hM_at hc (Sym2.mem_mk_left _ _)
          exact absurd (congrArg Prod.fst (Sym2.congr_right.mp h)) (flp_ne_self u.1 i)
      · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hL
        have hw : w = (u.1, w.2) := Prod.ext hq.symm rfl
        refine ⟨.inr a, mem_hM.mpr ⟨u.1, u.2, w.2, ha, by rw [← hw]⟩, fun c hc => ?_⟩
        rcases c with ⟨i, p⟩ | b
        · obtain ⟨h1, -⟩ := vM_at hc (Sym2.mem_mk_left _ _)
          have := congrArg Prod.fst (Sym2.congr_right.mp h1)
          rw [← hq] at this
          exact absurd this.symm (flp_ne_self u.1 i)
        · obtain ⟨r, h, h'⟩ := hM_at hc (Sym2.mem_mk_left _ _)
          have := congrArg Prod.snd (Sym2.congr_right.mp h')
          simp only at this
          rw [← this, ha] at h
          rw [Option.some.inj h]

/-! ## Sizes -/

lemma vM_card (i : Fin j) (p : Bool) : 4 * (vM i p).card = 6 * 2 ^ j := by
  have himg : vM i p = (univ.filter (fun x : Cube j × Fin 6 => x.1 i = false ∧ shore x = p)).image
      (fun x => s(x, mv x i)) := by
    ext e
    rw [mem_vM, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases h0 : x.1 i = false
      · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, by
          rw [← hx]; unfold vc; rw [h0]; simp⟩, rfl⟩
      · have h1 : (mv x i).1 i = false := by simp only [mv, flp_self]; simpa using h0
        refine ⟨mv x i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩, ?_⟩
        · rw [← hx, ← vc_mv_self]; unfold vc; rw [h1]; simp
        · rw [mv_mv, Sym2.eq_swap]
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨-, h0, h1⟩ := Finset.mem_filter.mp hx
      exact ⟨x, by unfold vc; rw [h0, h1]; simp, rfl⟩
  rw [himg, Finset.card_image_of_injOn, ← Finset.filter_filter]
  · have h1 := card_halve (univ : Finset (Cube j × Fin 6)) (fun x => x.1 i = false)
      (fun x => mv x i) (fun _ _ => Finset.mem_univ _) (fun x => mv_mv x i)
      (fun x _ => by simp only [mv, flp_self]; cases x.1 i <;> simp)
    have h2 := card_halve (univ.filter (fun x : Cube j × Fin 6 => x.1 i = false))
      (fun x => shore x = p) (fun x => (x.1, sw6 x.2))
      (fun x hx => by simpa using hx) (fun x => by simp [sw6_sw6])
      (fun x _ => by
        simp only [shore, par6_sw6]; cases wt x.1 <;> cases par6 x.2 <;> cases p <;> simp)
    rw [Finset.card_univ, Hx_card] at h1
    omega
  · intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    rcases Sym2.eq_iff.mp hxy with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · have := congrArg (fun z => z.1 i) h
      simp only [mv, flp_self] at this
      rw [hx.2.1, hy.2.1] at this
      simp at this

lemma hM_card (hj : 1 ≤ j) (a : Fin 4) : 4 * (hM j a).card = 6 * 2 ^ j := by
  set T : Bool → Finset (Fin 6 × Fin 6) := fun s =>
    univ.filter (fun p => p.1 < p.2 ∧ hexL s p.1 p.2 = some a) with hT
  have himg : hM j a = ((univ : Finset (Cube j)).sigma (fun q => T (wt q))).image
      (fun z => s((z.1, z.2.1), (z.1, z.2.2))) := by
    ext e
    rw [mem_hM, Finset.mem_image]
    constructor
    · rintro ⟨q, r, r', h, rfl⟩
      rcases lt_trichotomy r r' with hr | hr | hr
      · exact ⟨⟨q, (r, r')⟩, by simp [hT, hr, h], rfl⟩
      · subst hr; rw [hexL_irrefl] at h; simp at h
      · exact ⟨⟨q, (r', r)⟩, by simp [hT, hr, hexL_symm _ r' r, h], Sym2.eq_swap⟩
    · rintro ⟨⟨q, r, r'⟩, h, rfl⟩
      simp only [hT, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact ⟨q, r, r', h.2, rfl⟩
  rw [himg, Finset.card_image_of_injOn, Finset.card_sigma]
  · have hsplit : ∑ q : Cube j, (T (wt q)).card =
        (univ.filter (fun q : Cube j => wt q = false)).card * (T false).card +
        (univ.filter (fun q : Cube j => ¬ wt q = false)).card * (T true).card := by
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun q : Cube j => wt q = false)]
      congr 1
      · rw [Finset.sum_congr rfl (fun q hq => by rw [(Finset.mem_filter.mp hq).2]),
          Finset.sum_const, smul_eq_mul]
      · rw [Finset.sum_congr rfl (fun q hq => by
          rw [show wt q = true by simpa using (Finset.mem_filter.mp hq).2]),
          Finset.sum_const, smul_eq_mul]
    have h1 := card_halve (univ : Finset (Cube j)) (fun q => wt q = false)
      (fun q => flp q ⟨0, hj⟩) (fun _ _ => Finset.mem_univ _) (fun q => flp_flp q _)
      (fun q _ => by rw [wt_flp]; cases wt q <;> simp)
    have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Cube j)))
      (fun q => wt q = false)
    rw [card_cube] at h1 h2
    have h3 : (T false).card + (T true).card = 3 := hexL_count a
    have h4 : (univ.filter (fun q : Cube j => ¬ wt q = false)).card =
        (univ.filter (fun q : Cube j => wt q = false)).card := by omega
    rw [hsplit, h4, ← mul_add, h3]
    omega
  · rintro ⟨q, r, r'⟩ hz ⟨q', s, s'⟩ hz' h
    simp only [hT, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and] at hz hz'
    simp only at h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      obtain ⟨-, rfl⟩ := Prod.mk.inj h2
      rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      obtain ⟨-, rfl⟩ := Prod.mk.inj h2
      exact absurd hz.1 (not_lt.mpr hz'.1.le)

/-- For `j ≥ 1` every matching has `n / 4` edges, `n = 6 · 2^j`. -/
theorem Hx_class_card (hj : 1 ≤ j) (c : (Fin j × Bool) ⊕ Fin 4) :
    4 * (HxM j c).card = 6 * 2 ^ j := by
  rcases c with ⟨i, p⟩ | a
  · exact vM_card i p
  · exact hM_card hj a

/-! ## Repetition and the statement in terms of `k` -/

/-- Repeating every class of an induced matching partition `ℓ` times. -/
lemma IsInducedList.repeat_cover {V ι : Type*} [DecidableEq V] [Fintype ι] {G : SimpleGraph V}
    {N : ι → Finset (Sym2 V)} (h : IsInducedList G N) {ℓ r : ℕ} (σ : Fin r ≃ ι × Fin ℓ)
    (e : Sym2 V) (he : e ∈ G.edgeSet) :
    (univ.filter (fun c => e ∈ N (σ c).1)).card = ℓ := by
  classical
  obtain ⟨c0, hc0, hu⟩ := h.part e he
  have h1 : (univ.filter (fun c => e ∈ N (σ c).1)) =
      (univ : Finset (Fin ℓ)).image (fun i => σ.symm (c0, i)) := by
    ext c
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, hc⟩
      exact ⟨(σ c).2, Finset.mem_univ _, by rw [← hu _ hc]; exact σ.symm_apply_apply c⟩
    · rintro ⟨i, -, rfl⟩
      exact ⟨Finset.mem_univ _, by rw [Equiv.apply_symm_apply]; exact hc0⟩
  rw [h1, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro a b hab
  exact congrArg Prod.snd (σ.symm.injective hab)

/-- **The second family, for every `k ≥ 2` and `ℓ`.** There is a bipartite `k`-regular graph on
`3 · 2^(k-1)` vertices with a list of `2 k ℓ` induced matchings covering every edge exactly `ℓ`
times. For `k ≥ 3` all matchings can be taken of size `n / 4`, `n = 3 · 2^(k-1)`. -/
theorem second_family (k ℓ : ℕ) (hk : 2 ≤ k) :
    ∃ (G : SimpleGraph (Cube (k - 2) × Fin 6)) (_ : DecidableRel G.Adj)
      (M : Fin (2 * k * ℓ) → Finset (Sym2 (Cube (k - 2) × Fin 6))),
      Fintype.card (Cube (k - 2) × Fin 6) = 3 * 2 ^ (k - 1) ∧
      G.Colorable 2 ∧ (∀ x, G.degree x = k) ∧
      (∀ c, M c ⊆ G.edgeFinset) ∧
      (∀ c, ∀ e ∈ M c, ∀ f ∈ M c, ∀ x, x ∈ e → x ∈ f → e = f) ∧
      (∀ c u w, G.Adj u w → (∃ e ∈ M c, u ∈ e) → (∃ f ∈ M c, w ∈ f) → s(u, w) ∈ M c) ∧
      (∀ e ∈ G.edgeFinset, (univ.filter (fun c => e ∈ M c)).card = ℓ) ∧
      (3 ≤ k → ∀ c, 4 * (M c).card = 3 * 2 ^ (k - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hn : 6 * 2 ^ j = 3 * 2 ^ (j + 2 - 1) := by
    rw [show j + 2 - 1 = j + 1 by omega, pow_succ]; ring
  have hcard : Fintype.card (Fin (2 * (j + 2) * ℓ)) =
      Fintype.card (((Fin j × Bool) ⊕ Fin 4) × Fin ℓ) := by
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool]
    ring
  let σ := Fintype.equivOfCardEq hcard
  have h := Hx_isList j
  refine ⟨Hx j, inferInstance, fun c => HxM j (σ c).1, ?_, Hx_colorable, fun x => Hx_degree x,
    fun c e he => ?_, fun c => h.matching _, fun c => h.induced _, fun e he => ?_, fun hk3 c => ?_⟩
  · rw [← hn]; exact Hx_card j
  · exact SimpleGraph.mem_edgeFinset.mpr (h.sub _ e he)
  · exact h.repeat_cover σ e (SimpleGraph.mem_edgeFinset.mp he)
  · rw [← hn]; exact Hx_class_card (by omega) _

end InducedMatchingCovers

#print axioms InducedMatchingCovers.Hx_isList
#print axioms InducedMatchingCovers.Hx_class_card
#print axioms InducedMatchingCovers.second_family
