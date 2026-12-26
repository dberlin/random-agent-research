module

public import AdjacentReversal.ProbeAssembly
import Mathlib.Data.Sym.Card

namespace Multi.AdjacentReversal.Histogram
noncomputable section
open Finset Classical

attribute [local instance] tableEq

variable {D E α : Type} {k p m r : ℕ} {η : Bool} {U : Finset (Table D)}

section Merge
variable [DecidableEq α] (edges : Finset E) (left right : Bool → Finset D → E → α)
    (a : α → α → Word D k) (ha : ∀ x y i, Has U (a x y i))
    (ea : ∀ x y b R, wordNat (a x y) b R =
      #{e ∈ edges | left b R e = x ∧ right b R e = y})
    (hk : edges.card < 2 ^ k)

include ha ea hk in
private theorem merge_one (z : Sym2 α) :
    ∃ w : Word D k,
      FitsExt U (wordSet w) (if z.IsDiag then 0 else if edges.card = 0 then 0 else 11 * k + 2) ∧
      ∀ b R, wordNat w b R = #{e ∈ edges | s(left b R e, right b R e) = z} := by
  induction z using Sym2.inductionOn with
  | _ x y =>
    have free : FitsExt U (wordSet (a x y)) 0 := by
      apply FitsExt.refl
      intro g hg
      obtain ⟨i, _, rfl⟩ := mem_image.mp hg
      exact ha x y i
    by_cases heq : x = y
    · subst y
      refine ⟨a x x, by simpa using free, fun b R => ?_⟩
      simp only [ea, Sym2.eq_iff, or_self]
    by_cases hem : edges.card = 0
    · refine ⟨a x y, by simpa [hem] using free, fun b R => ?_⟩
      simp [ea, card_eq_zero.mp hem]
    obtain ⟨w, hw, ew⟩ := addWord_fits (a x y) (a y x) (ha x y) (ha y x)
    refine ⟨w, by simpa [Sym2.mk_isDiag_iff, heq, hem] using hw, fun b R => ?_⟩
    have hdisj : Disjoint (edges.filter fun e => left b R e = x ∧ right b R e = y)
        (edges.filter fun e => left b R e = y ∧ right b R e = x) := by
      exact disjoint_left.mpr fun _ hs ht =>
        heq ((mem_filter.mp hs).2.1.symm.trans (mem_filter.mp ht).2.1)
    have hsum : wordNat (a x y) b R + wordNat (a y x) b R =
        #{e ∈ edges | s(left b R e, right b R e) = s(x, y)} := by
      simp only [ea, Sym2.eq_iff, filter_or, card_union_of_disjoint hdisj]
    have h := ew b R
    unfold wordZMod at h
    rw [← Nat.cast_add, hsum] at h
    have hval := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (wordNat_lt _ _ _),
      ZMod.val_natCast_of_lt (lt_of_le_of_lt (card_filter_le _ _) hk)] at hval

include ha ea hk in
/-- Merge a one-direction histogram, counting each record once. Equal labels use
    the original bin. Each unordered pair of distinct labels needs only one adder;
    with no records all outputs can reuse input words, even at width zero. -/
public theorem unordered_histogram_fits [Fintype α] :
    ∃ out : Sym2 α → Word D k,
      FitsExt U (univ.biUnion fun z => wordSet (out z))
        ((Fintype.card α).choose 2 * (if edges.card = 0 then 0 else 11 * k + 2)) ∧
      ∀ z b R, wordNat (out z) b R = #{e ∈ edges | s(left b R e, right b R e) = z} := by
  choose out ho eo using merge_one edges left right a ha ea hk
  refine ⟨out, ?_, eo⟩
  let diag := univ.filter fun z : Sym2 α => z.IsDiag
  let off := univ.filter fun z : Sym2 α => ¬z.IsDiag
  have hc : off.card = (Fintype.card α).choose 2 := by
    rw [← Sym2.card_subtype_not_diag, Fintype.card_of_subtype off (by simp [off])]
  have hd := FitsExt.fold_finset (U := U) diag (fun z => wordSet (out z)) 0 (by
    intro z hz V hV
    simpa only [ite_eq_left (mem_filter.mp hz).2] using (ho z).mono_base hV)
  have hf := FitsExt.fold_finset (U := U) off (fun z => wordSet (out z))
    (if edges.card = 0 then 0 else 11 * k + 2) (by
      intro z hz V hV
      simpa only [ite_eq_right (mem_filter.mp hz).2] using (ho z).mono_base hV)
  have hall : (univ : Finset (Sym2 α)) = diag ∪ off := by
    ext z; simp [diag, off, Classical.em]
  rw [hall, union_biUnion]
  simpa only [mul_zero, zero_add, hc] using hd.trans (hf.mono_base subset_union_left)

end Merge

/-- A vertex label is the support of its probe string, without orientation data. -/
@[expose] public def vertexSupport (A : ColourArrays m p D) (cell : Vertex r η → Grid m) :=
  probeSupport (fun v => vertexProbe A (colour v) (cell v))

private def pack (x y : Finset (Fin p)) : Finset (Bool × Fin p) :=
  univ.filter fun i => i.2 ∈ if i.1 then y else x

private def side (s : Finset (Bool × Fin p)) (d : Bool) : Finset (Fin p) :=
  univ.filter fun i => (d, i) ∈ s

private theorem eq_pack (s : Finset (Bool × Fin p)) (x y : Finset (Fin p)) :
    s = pack x y ↔ side s false = x ∧ side s true = y := by
  constructor
  · rintro rfl
    constructor <;> ext i <;> simp [side, pack]
  · rintro ⟨rfl, rfl⟩
    ext ⟨d, i⟩
    rw [pack, mem_filter]
    cases d <;> simp [side]

variable {G : Finset (Finset (Vertex r η))}
    (A : ColourArrays m p D) (cell : Vertex r η → Grid m)
    (swap : Fin 4 → Fin 4 → Bool) (dir : Bool)

private theorem sides_image (hg : Graph G) (hp : Proper G) (b : Bool) (R : Finset D)
    (e : Finset (Vertex r η)) (he : e ∈ G) :
    let s := probeSupport (orientedBits A cell swap) b R (dir, e)
    s(side s false, side s true).toFinset = e.image (vertexSupport A cell b R) := by
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (hg e he)
  have hne := hp _ he u (by simp) v (by simp) huv
  intro s
  have hside (d : Bool) : side s d =
      if takeRight swap dir d (colour u) (colour v) then vertexSupport A cell b R v
      else vertexSupport A cell b R u := by
    ext i
    cases h : takeRight swap dir d (colour u) (colour v) <;>
      simp [side, s, vertexSupport, probeSupport, orientedBits_pair A cell swap dir u v hne, h]
  have hflip : takeRight swap dir true (colour u) (colour v) =
      !takeRight swap dir false (colour u) (colour v) := by
    unfold takeRight
    split <;> simp
  rw [Sym2.toFinset_mk_eq, hside, hside, hflip, image_insert, image_singleton]
  cases takeRight swap dir false (colour u) (colour v) <;> simp
  ext x; simp [or_comm]

/-- Merge the exact support bins supplied by `theorem_11_probe_graph` for either
    singleton direction. The result depends only on the edge's vertex labels,
    not on the colour convention. A singleton image represents two equal labels. -/
public theorem unordered_probe_histogram_fits (hg : Graph G) (hp : Proper G)
    (hk : G.card < 2 ^ k) (ord : Finset (Bool × Fin p) → Word D k)
    (ha : ∀ s i, Has U (ord s i))
    (ea : ∀ s b R, wordNat (ord s) b R =
      #{e ∈ ({dir} : Finset Bool) ×ˢ G | probeSupport (orientedBits A cell swap) b R e = s}) :
    ∃ out : Sym2 (Finset (Fin p)) → Word D k,
      FitsExt U (univ.biUnion fun z => wordSet (out z))
        ((2 ^ p).choose 2 * (if G.card = 0 then 0 else 11 * k + 2)) ∧
      ∀ z b R, wordNat (out z) b R =
        #{e ∈ G | e.image (vertexSupport A cell b R) = z.toFinset} := by
  let bits (d : Bool) (b : Bool) (R : Finset D) (e : Finset (Vertex r η)) :=
    side (probeSupport (orientedBits A cell swap) b R (dir, e)) d
  have eord (x y : Finset (Fin p)) (b : Bool) (R : Finset D) :
      wordNat (ord (pack x y)) b R = #{e ∈ G | bits false b R e = x ∧ bits true b R e = y} := by
    rw [ea, card_filter, sum_product, sum_singleton, card_filter]
    simp only [eq_pack, bits]
  obtain ⟨out, ho, eo⟩ := unordered_histogram_fits G (bits false) (bits true)
    (fun x y => ord (pack x y)) (fun x y => ha _) eord hk
  refine ⟨out, by simpa only [Fintype.card_finset, Fintype.card_fin] using ho, ?_⟩
  intro z b R
  rw [eo]
  congr 1
  refine filter_congr fun e he => ?_
  have hs : s(bits false b R e, bits true b R e).toFinset = e.image (vertexSupport A cell b R) :=
    sides_image A cell swap dir hg hp b R e he
  rw [← hs]
  exact ⟨congrArg Sym2.toFinset, fun h => Sym2.ext fun x => by
    rw [← Sym2.mem_toFinset, h, Sym2.mem_toFinset]⟩

private theorem cubic_width (hr : r + 6 ≤ 4 ^ m * 4 ^ m) (hk : 6 * m + 4 ≤ k)
    (hg : Graph G) (hdeg : ∀ v : Vertex r η, #{e ∈ G | v ∈ e} = 3) :
    G.card < 2 ^ k := by
  have hsub : G ⊆ univ.biUnion (fun v : Vertex r η => G.filter fun e => v ∈ e) := by
    intro e he
    obtain ⟨v, hv⟩ := card_pos.mp (by rw [hg e he]; decide : 0 < e.card)
    exact mem_biUnion.mpr ⟨v, mem_univ _, mem_filter.mpr ⟨he, hv⟩⟩
  have hc := (card_le_card hsub).trans card_biUnion_le
  simp only [hdeg, sum_const, card_univ, card_vertex, smul_eq_mul] at hc
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2 * m + 2 * m + 4 ≤ k by omega))
  rw [pow_add, pow_add, ← four_pow_eq_two_pow]
  have h6 : (if η then 6 else 0) ≤ 6 := by cases η <;> simp
  omega

/-- Theorem 11, unordered variant. The fixed higher-cover graph precedes all
    array and processor choices. Generate one orientation, merge once per
    off-diagonal unordered bin and make the resulting words available jointly. -/
public theorem theorem_11_unordered_probe_graph (η : Bool)
    (hm : 2 ≤ m) (hrlo : 4 * 4 ^ m ≤ r) (hr : r + 6 ≤ 4 ^ m * 4 ^ m) :
    let n := 4 * r + if η then 6 else 0
    ∃ cell : Vertex r η → Grid m, ValidCells cell ∧
      ∀ d < n / 6, let l := 2 * r + (if η then 3 else 0) + d
        ∃ G : Finset (Finset (Vertex r η)),
          Graph G ∧ Prism.Connected G ∧ Proper G ∧
          (∀ v : Vertex r η, #{e ∈ G | v ∈ e} = 3) ∧ ExactCover G (l + 1) ∧
          (∀ s, Fits (Multi.targets (label cell) (auxGrid cell) G) s ↔
            (auxGrid cell).card + G.card + (l + 1) ≤ s) ∧
          (∀ H ∈ familyY r η d, ∀ s, Fits (Multi.targets (label cell) (auxGrid cell) H) s ↔
            (auxGrid cell).card + H.card + l ≤ s) ∧
          ∀ {D : Type} {p k gen : ℕ}, 6 * m + 4 ≤ k → p ≤ k →
            ∀ (A : ColourArrays m p D) (U : Finset (Table D)),
              FitsExt ∅ U gen → (∀ c t x i, Has U (A c t x i)) →
            ∃ out : Sym2 (Finset (Fin p)) → Word D k,
              (∀ z b R, wordNat (out z) b R =
                #{e ∈ G | e.image (vertexSupport A cell b R) = z.toFinset}) ∧
              ∀ (T : Finset (Table D)) (post : ℕ),
                FitsExt (U ∪ univ.biUnion fun z => wordSet (out z)) T post →
                Fits T (gen + 4 ^ p * ((1 + 6396 * 4 ^ m) * (100 * (k + 1) ^ 2)) +
                  (2 ^ p).choose 2 * (11 * k + 2) + post) := by
  intro n
  obtain ⟨cell, hv, hlevel⟩ := theorem_11_probe_graph η hm hrlo hr
  refine ⟨cell, hv, ?_⟩
  intro d hd l
  obtain ⟨G, hg, hconn, hp, hdeg, hcover, hG, hY, hhist⟩ := hlevel d hd
  refine ⟨G, hg, hconn, hp, hdeg, hcover, hG, hY, ?_⟩
  intro D p k gen hk hpk A U hu hA
  obtain ⟨ord, eo, hpost⟩ := hhist hk hpk A (fun _ _ => false) {false} U hu hA
  let V := U ∪ univ.biUnion fun s => wordSet (ord s)
  have hav (s i) : Has V (ord s i) := .inr (mem_union_right _
    (mem_biUnion.mpr ⟨s, mem_univ _, mem_image_of_mem _ (mem_univ i)⟩))
  obtain ⟨out, ho, eh⟩ := unordered_probe_histogram_fits A cell (fun _ _ => false) false
    hg hp (cubic_width hr hk hg hdeg) ord hav eo
  refine ⟨out, eh, ?_⟩
  intro T post hT
  have hmrg := ho.mono_len (Nat.mul_le_mul_left _ (show
    (if G.card = 0 then 0 else 11 * k + 2) ≤ 11 * k + 2 by split <;> omega))
  have h := hpost T _ (hmrg.trans' (hT.mono_base (union_subset_union subset_union_left
    (Subset.refl _))))
  simpa only [card_singleton, one_mul, add_assoc] using h

end
end Multi.AdjacentReversal.Histogram
