module

public import AdjacentReversal.Base
public import AdjacentReversal.ExactGraph
public import AdjacentReversal.Counting
public import AdjacentReversal.WHT

@[expose] public section
namespace Multi.AdjacentReversal
noncomputable section
open Finset Classical

attribute [local instance] tableEq

/-! ### 4.5 Cheap Circuit Upper Bound for `exactGraph` & Theorem 11 Assembly -/

/-- All 12 inner dictionaries (containing every `mono (innerLabel m c t x)`) can be computed
    from scratch in at most `6144 * 4^m` gates. -/
theorem allInnerDicts_fits {m : ℕ} (hm : 1 ≤ m) :
    ∃ U : Finset (Table (GridBit m)),
      FitsExt ∅ U (6144 * 4 ^ m) ∧
      ∀ (c : Fin 4) (t : Fin 3) (x : Fin (4 ^ m)), Has U (mono (innerLabel m c t x)) := by
  have hspec := innerDict_spec hm
  have hD := hspec.1
  have hcard := hspec.2
  let emb (c : Fin 4) (t : Fin 3) : CodeBit (4 ^ m) → GridBit m := fun b => (c, t, b)
  have hemb_inj (c : Fin 4) (t : Fin 3) : Function.Injective (emb c t) := by
    intro _ _ h; injection h with _ h'; injection h'
  let A : Finset (Finset (GridBit m)) :=
    (univ : Finset (Fin 4 × Fin 3)).biUnion fun ct => innerDict m ct.1 ct.2
  have hA_card : A.card ≤ 6144 * 4 ^ m := by
    calc A.card ≤ (univ : Finset (Fin 4 × Fin 3)).card * (512 * 4 ^ m) :=
          card_biUnion_le_card_mul _ _ _ fun ct _ => card_image_le.trans hcard
      _ = 6144 * 4 ^ m := by simp; ring
  have hA_split : ∀ a ∈ A, ∃ b d, b ∪ d = a ∧ b.card < a.card ∧ d.card < a.card ∧
      (b.card ≤ 1 ∨ b ∈ A) ∧ (d.card ≤ 1 ∨ d ∈ A) := by
    intro a ha
    simp only [A, mem_biUnion, mem_univ, true_and, innerDict, mem_image] at ha
    rcases ha with ⟨⟨c, t⟩, s, hs, rfl⟩
    obtain ⟨b, d, hbd, hb, hd, hbm, hdm⟩ := hD.split s hs
    have hmem_s : ∀ x, x ∈ s ↔ x ∈ b ∨ x ∈ d := fun x => by
      rw [← hbd]
      let _ : DecidableEq (CodeBit (4 ^ m)) := fun x y => Classical.propDecidable (x = y)
      exact mem_union
    refine ⟨b.image (emb c t), d.image (emb c t), ?_, ?_, ?_, ?_, ?_⟩
    · ext z; simp only [mem_union, mem_image]
      constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact ⟨x, (hmem_s x).mpr (.inl hx), rfl⟩
        · exact ⟨x, (hmem_s x).mpr (.inr hx), rfl⟩
      · rintro ⟨x, hx, rfl⟩
        rcases (hmem_s x).mp hx with hxb | hxd
        · exact .inl ⟨x, hxb, rfl⟩
        · exact .inr ⟨x, hxd, rfl⟩
    · rw [card_image_of_injective _ (hemb_inj c t), card_image_of_injective _ (hemb_inj c t)]; exact hb
    · rw [card_image_of_injective _ (hemb_inj c t), card_image_of_injective _ (hemb_inj c t)]; exact hd
    · rcases hbm with h1 | h2
      · left; rw [card_image_of_injective _ (hemb_inj c t)]; exact h1
      · right; exact mem_biUnion.mpr ⟨(c, t), mem_univ _, mem_image_of_mem _ h2⟩
    · rcases hdm with h1 | h2
      · left; rw [card_image_of_injective _ (hemb_inj c t)]; exact h1
      · right; exact mem_biUnion.mpr ⟨(c, t), mem_univ _, mem_image_of_mem _ h2⟩
  have hsched : ∀ B : Finset (Finset (GridBit m)),
      (∀ a ∈ B, ∃ b d, b ∪ d = a ∧ b.card < a.card ∧ d.card < a.card ∧
        (b.card ≤ 1 ∨ b ∈ B) ∧ (d.card ≤ 1 ∨ d ∈ B)) →
      ∃ l : List (Table (GridBit m)), ProgFrom ∅ l ∧ l.length ≤ B.card ∧
        ∀ a ∈ B, a.Nonempty → mono a ∈ l.toFinset := by
    intro B
    induction hcardB : B.card using Nat.strong_induction_on generalizing B with
    | _ k ih =>
      intro hsp
      by_cases hBe : B.Nonempty
      · obtain ⟨a, haB, hmax⟩ := B.exists_max_image Finset.card hBe
        obtain ⟨b, d, hbd, hb, hd, hbm, hdm⟩ := hsp a haB
        have ha_ne : a.Nonempty := card_pos.mp (by omega)
        have hB' : (B.erase a).card < k := by rw [← hcardB]; exact card_erase_lt_of_mem haB
        have hsp' : ∀ x ∈ B.erase a, ∃ b' d', b' ∪ d' = x ∧ b'.card < x.card ∧ d'.card < x.card ∧
            (b'.card ≤ 1 ∨ b' ∈ B.erase a) ∧ (d'.card ≤ 1 ∨ d' ∈ B.erase a) := by
          intro x hx
          obtain ⟨hxne, hxB⟩ := mem_erase.mp hx
          obtain ⟨b', d', h1, h2, h3, h4, h5⟩ := hsp x hxB
          have hxa : x.card ≤ a.card := hmax x hxB
          refine ⟨b', d', h1, h2, h3, ?_, ?_⟩
          · rcases h4 with h4 | h4
            · exact .inl h4
            · exact .inr (mem_erase.mpr ⟨fun heq => by subst heq; omega, h4⟩)
          · rcases h5 with h5 | h5
            · exact .inl h5
            · exact .inr (mem_erase.mpr ⟨fun heq => by subst heq; omega, h5⟩)
        obtain ⟨l, hl, llen, hmem⟩ := ih _ hB' (B.erase a) rfl hsp'
        have has_part : ∀ s : Finset (GridBit m), s.Nonempty → s.card < a.card →
            (s.card ≤ 1 ∨ s ∈ B) → Has (∅ ∪ l.toFinset) (mono s) := by
          intro s hne hlt hs
          rcases hs with h1 | hB
          · obtain ⟨x, rfl⟩ := card_eq_one.mp (le_antisymm h1 (card_pos.mpr hne))
            exact .inl (.inr ⟨x, rfl⟩)
          · exact .inr (mem_union_right _ (hmem s (mem_erase.mpr ⟨fun h => by subst h; omega, hB⟩) hne))
        have hstep : Step (∅ ∪ l.toFinset) (mono a) := by
          by_cases hbe : b.Nonempty
          · by_cases hde : d.Nonempty
            · have heq : mono a = both (mono b) (mono d) := by
                funext bg rg; apply propext; simp only [both, mono, ← hbd, union_subset_iff]
              rw [heq]; exact .conj (has_part b hbe hb hbm) (has_part d hde hd hdm)
            · have hd0 : d = ∅ := not_nonempty_iff_eq_empty.mp hde
              subst hd0; rw [union_empty] at hbd; subst hbd; omega
          · have hb0 : b = ∅ := not_nonempty_iff_eq_empty.mp hbe
            subst hb0; rw [empty_union] at hbd; subst hbd; omega
        refine ⟨mono a :: l, .cons hl hstep, ?_, ?_⟩
        · rw [List.length_cons]
          have hcard1 := card_erase_add_one haB
          omega
        · intro x hx hne
          rw [List.toFinset_cons, mem_insert]
          by_cases hxa : x = a
          · exact .inl (hxa ▸ rfl)
          · exact .inr (hmem x (mem_erase.mpr ⟨hxa, hx⟩) hne)
      · exact ⟨[], .nil, by simp, fun _ h => (hBe ⟨_, h⟩).elim⟩
  obtain ⟨l, hl, llen, hmem⟩ := hsched A hA_split
  refine ⟨l.toFinset, ⟨l, hl, llen.trans hA_card, fun g hg => .inr (mem_union_right _ hg)⟩, ?_⟩
  intro c t x
  have hcode_mem : code (4 ^ m) x ∈ dictionary (code (4 ^ m)) 128 := by
    have hge := code_card_ge x
    rcases hD.complete x with h1 | h2
    · omega
    · exact h2
  have hinA : innerLabel m c t x ∈ A :=
    mem_biUnion.mpr ⟨(c, t), mem_univ _, mem_image_of_mem _ hcode_mem⟩
  have hne : (innerLabel m c t x).Nonempty := card_pos.mp (by have := innerLabel_card_ge c t x; omega)
  exact .inr (hmem _ hinA hne)

/-- Indicator table of a single edge `e` under cell assignment `cell`. -/
def edgeInd {r m : ℕ} {η : Bool} (cell : Vertex r η → Grid m) (e : Finset (Vertex r η)) :
    Table (GridBit m) :=
  fun _ rg => e.biUnion (label cell) ⊆ rg

/-- Computing `edgeInd cell e` for a 2-element edge from `U_inner` takes at most `5` AND gates. -/
theorem edgeInd_fits {r m : ℕ} {η : Bool} {U : Finset (Table (GridBit m))}
    (hU : ∀ (c : Fin 4) (t : Fin 3) (x : Fin (4 ^ m)), Has U (mono (innerLabel m c t x)))
    (cell : Vertex r η → Grid m) (e : Finset (Vertex r η)) (he : e.card = 2) :
    FitsExt U {edgeInd cell e} 5 := by
  obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp he
  have hver : ∀ w : Vertex r η, FitsExt U {mono (label cell w)} 2 := by
    intro w
    have h1 : FitsExt U {mono (pqLabel cell w)} 1 := by
      have heq : mono (pqLabel cell w) =
          both (mono (innerLabel m (colour w) 0 (cell w).1))
               (mono (innerLabel m (colour w) 1 (cell w).2)) := by
        funext bg rg; apply propext; simp only [both, mono, pqLabel, union_subset_iff]
      exact FitsExt.step (heq ▸ .conj (hU _ 0 _) (hU _ 1 _))
    have h2 : FitsExt (U ∪ {mono (pqLabel cell w)}) {mono (label cell w)} 1 := by
      have heq : mono (label cell w) =
          both (mono (pqLabel cell w))
               (mono (innerLabel m (colour w) 2 (xorFin (cell w).1 (cell w).2))) := by
        funext bg rg; apply propext; simp only [both, mono, label, pqLabel, union_subset_iff]
      exact FitsExt.step (heq ▸ .conj (.inr (mem_union_right _ (mem_singleton_self _)))
        ((hU _ 2 _).mono subset_union_left))
    exact FitsExt.trans' h1 h2
  have hu := hver u
  have hv := (hver v).mono_base (subset_union_left : U ⊆ U ∪ {mono (label cell u)})
  have huv := FitsExt.trans hu hv
  have hedge : FitsExt (U ∪ ({mono (label cell u)} ∪ {mono (label cell v)})) {edgeInd cell {u, v}} 1 := by
    have heq : edgeInd cell {u, v} = both (mono (label cell u)) (mono (label cell v)) := by
      funext bg rg; apply propext
      simp only [edgeInd, both, mono, biUnion_insert, singleton_biUnion, union_subset_iff]
    exact FitsExt.step (heq ▸ .conj
      (.inr (mem_union_right _ (mem_union_left _ (mem_singleton_self _))))
      (.inr (mem_union_right _ (mem_union_right _ (mem_singleton_self _)))))
  exact (FitsExt.trans' huv hedge).mono_len (by omega)

/-- Adding or subtracting the sum of `edgeInd cell e` over a set `S` of 2-element edges into a
    `k`-bit accumulator costs `S.card * (12 * k + 9)` gates. -/
theorem accumEdgeSet_fits {r m k : ℕ} {η : Bool} (hk : 1 ≤ k) {U : Finset (Table (GridBit m))}
    (hU : ∀ (c : Fin 4) (t : Fin 3) (x : Fin (4 ^ m)), Has U (mono (innerLabel m c t x)))
    (cell : Vertex r η → Grid m) (S : Finset (Finset (Vertex r η)))
    (hS : ∀ e ∈ S, e.card = 2) (isAdd : Bool) (acc : Word (GridBit m) k)
    (hacc : ∀ i, Has U (acc i)) :
    ∃ out : Word (GridBit m) k,
      FitsExt U (wordSet out) (S.card * (12 * k + 9)) ∧
      ∀ bg rg, wordZMod out bg rg = wordZMod acc bg rg +
        (if isAdd then (1 : ZMod (2 ^ k)) else -1) *
          ∑ e ∈ S, if edgeInd cell e bg rg then (1 : ZMod (2 ^ k)) else 0 := by
  induction S using Finset.induction_on generalizing acc U with
  | empty =>
    exact ⟨acc, (FitsExt.refl (fun g hg => by
      rcases mem_image.mp hg with ⟨i, _, rfl⟩; exact hacc i)).mono_len (by simp), fun bg rg => by simp⟩
  | @insert e S heS ih =>
    have he2 : e.card = 2 := hS e (mem_insert_self _ _)
    have hS' : ∀ e' ∈ S, e'.card = 2 := fun e' he' => hS e' (mem_insert_of_mem he')
    obtain ⟨w1, hw1_fit, hw1_val⟩ := ih hU hS' acc hacc
    have hU1 : ∀ c t x, Has (U ∪ wordSet w1) (mono (innerLabel m c t x)) :=
      fun c t x => (hU c t x).mono subset_union_left
    have he_fit := edgeInd_fits hU1 cell e he2
    obtain ⟨bw, hbw_fit, hbw_val⟩ := bitToWord_fits hk
      (U := U ∪ (wordSet w1 ∪ {edgeInd cell e}))
      (edgeInd cell e) (.inr (mem_union_right _ (mem_union_right _ (mem_singleton_self _))))
    have hstep1 := FitsExt.trans hw1_fit he_fit
    have hstep2 := FitsExt.trans hstep1 hbw_fit
    have h_w1 : ∀ i, Has (U ∪ (wordSet w1 ∪ {edgeInd cell e} ∪ wordSet bw)) (w1 i) := fun i =>
      .inr (mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))))
    have h_bw : ∀ i, Has (U ∪ (wordSet w1 ∪ {edgeInd cell e} ∪ wordSet bw)) (bw i) := fun i =>
      .inr (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
    cases isAdd with
    | true =>
      obtain ⟨out, hout_fit, hout_val⟩ := addWord_fits w1 bw h_w1 h_bw
      refine ⟨out, (FitsExt.trans' hstep2 hout_fit).mono_len ?_, fun bg rg => ?_⟩
      · rw [card_insert_of_notMem heS]; ring_nf; omega
      · rw [hout_val, hw1_val]; simp only [wordZMod, hbw_val, sum_insert heS]
        by_cases he' : edgeInd cell e bg rg
        · simp [he']; ring
        · simp [he']
    | false =>
      obtain ⟨out, hout_fit, hout_val⟩ := subWord_fits w1 bw h_w1 h_bw
      refine ⟨out, (FitsExt.trans' hstep2 hout_fit).mono_len ?_, fun bg rg => ?_⟩
      · rw [card_insert_of_notMem heS]; ring_nf; omega
      · rw [hout_val, hw1_val]; simp only [wordZMod, hbw_val, sum_insert heS]
        by_cases he' : edgeInd cell e bg rg
        · simp [he']; ring
        · simp [he']

/-- One bulk description on an aligned square `(j, hx, hy)` (`1 ≤ j ≤ m`) via `tripleXorCount_fits`:
    computes the exact `k`-bit count of active `(a, b) ∈ Fin (4^j) × Fin (4^j)` pairs. -/
theorem bulkDesc_fits {m j k : ℕ} (_hj1 : 1 ≤ j) (hjm : j ≤ m) (hk : 6 * j + 1 ≤ k)
    {U : Finset (Table (GridBit m))}
    (hU : ∀ (c : Fin 4) (t : Fin 3) (x : Fin (4 ^ m)), Has U (mono (innerLabel m c t x)))
    (hx hy : Fin (4 ^ (m - j))) (ff : FFSquare j)
    (c₁ c₂ : Fin 4) (isNext : Bool) (maskA : Fin (4 ^ j) → Bool) :
    ∃ out : Word (GridBit m) k,
      FitsExt U (wordSet out) (4 ^ j * (24 * k ^ 2 + (72 * j + 19) * k + 12 * j + 15) + 10) ∧
      ∀ bg rg, wordNat out bg rg =
        #{ab : Fin (4 ^ j) × Fin (4 ^ j) |
          maskA ab.1 = true ∧
          let x₁ : Fin (4 ^ m) := ⟨hx.val * 4 ^ j + ab.1.val, by
            have h1 : hx.val + 1 ≤ 4 ^ (m - j) := hx.isLt
            have h2 := ab.1.isLt
            have hp : 4 ^ (m - j) * 4 ^ j = 4 ^ m := by rw [← pow_add, Nat.sub_add_cancel hjm]
            nlinarith⟩
          let y₁ : Fin (4 ^ m) := ⟨hy.val * 4 ^ j + ab.2.val, by
            have h1 : hy.val + 1 ≤ 4 ^ (m - j) := hy.isLt
            have h2 := ab.2.isLt
            have hp : 4 ^ (m - j) * 4 ^ j = 4 ^ m := by rw [← pow_add, Nat.sub_add_cancel hjm]
            nlinarith⟩
          let x₂ : Fin (4 ^ m) := if isNext then ⟨hx.val * 4 ^ j + (ff.mulγ ab.1).val, by
            have h1 : hx.val + 1 ≤ 4 ^ (m - j) := hx.isLt
            have h2 := (ff.mulγ ab.1).isLt
            have hp : 4 ^ (m - j) * 4 ^ j = 4 ^ m := by rw [← pow_add, Nat.sub_add_cancel hjm]
            nlinarith⟩ else x₁
          let y₂ : Fin (4 ^ m) := if isNext then ⟨hy.val * 4 ^ j + (ff.mulγ ab.2).val, by
            have h1 : hy.val + 1 ≤ 4 ^ (m - j) := hy.isLt
            have h2 := (ff.mulγ ab.2).isLt
            have hp : 4 ^ (m - j) * 4 ^ j = 4 ^ m := by rw [← pow_add, Nat.sub_add_cancel hjm]
            nlinarith⟩ else y₁
          innerLabel m c₁ 0 x₁ ∪ innerLabel m c₁ 1 y₁ ∪ innerLabel m c₁ 2 (xorFin x₁ y₁) ⊆ rg ∧
          innerLabel m c₂ 0 x₂ ∪ innerLabel m c₂ 1 y₂ ∪ innerLabel m c₂ 2 (xorFin x₂ y₂) ⊆ rg} := by
  have hp : 4 ^ (m - j) * 4 ^ j = 4 ^ m := by rw [← pow_add, Nat.sub_add_cancel hjm]
  let xOf (a : Fin (4 ^ j)) : Fin (4 ^ m) :=
    ⟨hx.val * 4 ^ j + a.val, by have h1 : hx.val + 1 ≤ 4 ^ (m - j) := hx.isLt; have := a.isLt; nlinarith⟩
  let yOf (b : Fin (4 ^ j)) : Fin (4 ^ m) :=
    ⟨hy.val * 4 ^ j + b.val, by have h1 : hy.val + 1 ≤ 4 ^ (m - j) := hy.isLt; have := b.isLt; nlinarith⟩
  let hz : Fin (4 ^ (m - j)) := xorFin hx hy
  let zOf (c : Fin (4 ^ j)) : Fin (4 ^ m) :=
    ⟨hz.val * 4 ^ j + c.val, by have h1 : hz.val + 1 ≤ 4 ^ (m - j) := hz.isLt; have := c.isLt; nlinarith⟩
  have hxor_xy : ∀ a b : Fin (4 ^ j), xorFin (xOf a) (yOf b) = zOf (xorFin a b) := fun a b => by
    apply Fin.ext
    simpa only [xOf, yOf, zOf, hz] using xorFin_aligned m j hjm hx hy a b
  let e24 : Fin (2 ^ (2 * j)) ≃ Fin (4 ^ j) := finCongr (four_pow_eq_two_pow j).symm
  let f (i : Fin (2 ^ (2 * j))) : Table (GridBit m) :=
    let a := e24 i
    if maskA a then
      both (mono (innerLabel m c₁ 0 (xOf a)))
           (mono (innerLabel m c₂ 0 (xOf (if isNext then ff.mulγ a else a))))
    else constFalse (GridBit m)
  let g (i : Fin (2 ^ (2 * j))) : Table (GridBit m) :=
    let b := e24 i
    both (mono (innerLabel m c₁ 1 (yOf b)))
         (mono (innerLabel m c₂ 1 (yOf (if isNext then ff.mulγ b else b))))
  let h (i : Fin (2 ^ (2 * j))) : Table (GridBit m) :=
    let c := e24 i
    both (mono (innerLabel m c₁ 2 (zOf c)))
         (mono (innerLabel m c₂ 2 (zOf (if isNext then ff.mulγ c else c))))
  -- Build `constFalse` and all `f, g, h` tables in `3 * 4^j + 2` gates
  have hcf : FitsExt U {constFalse (GridBit m)} 2 := FitsExt.constFalse U
  let U0 := U ∪ {constFalse (GridBit m)}
  have hU0 : ∀ c t x, Has U0 (mono (innerLabel m c t x)) := fun c t x => (hU c t x).mono subset_union_left
  have hU0_cf : Has U0 (constFalse (GridBit m)) := .inr (mem_union_right _ (mem_singleton_self _))
  have hbi : ∀ (F : Fin (2 ^ (2 * j)) → Table (GridBit m)),
      (univ : Finset (Fin (2 ^ (2 * j)))).biUnion (fun i => {F i}) = univ.image F := fun F => by
    ext x; simp only [mem_biUnion, mem_univ, true_and, mem_singleton, mem_image, eq_comm]
  have hf_fit : FitsExt U0 (univ.image f) (2 ^ (2 * j)) := by
    have hfold := FitsExt.fold_finset (U := U0) (univ : Finset (Fin (2 ^ (2 * j)))) (fun i => {f i}) 1
      (fun i _ U' hsub => by
        by_cases hmA : maskA (e24 i) = true
        · have hfeq : f i = both (mono (innerLabel m c₁ 0 (xOf (e24 i))))
              (mono (innerLabel m c₂ 0 (xOf (if isNext then ff.mulγ (e24 i) else e24 i)))) := by
            dsimp only [f]; rw [ite_eq_left hmA]
          exact FitsExt.step (hfeq ▸ .conj ((hU0 _ 0 _).mono hsub) ((hU0 _ 0 _).mono hsub))
        · have hfeq : f i = constFalse (GridBit m) := by dsimp only [f]; rw [ite_eq_right hmA]
          exact (FitsExt.refl (fun x hx => by
            rw [mem_singleton.mp hx, hfeq]; exact hU0_cf.mono hsub)).mono_len (by omega))
    rw [hbi, card_univ, Fintype.card_fin, mul_one] at hfold; exact hfold
  have hg_fit : FitsExt U0 (univ.image g) (2 ^ (2 * j)) := by
    have hfold := FitsExt.fold_finset (U := U0) (univ : Finset (Fin (2 ^ (2 * j)))) (fun i => {g i}) 1
      (fun i _ U' hsub => FitsExt.step (.conj ((hU0 _ 1 _).mono hsub) ((hU0 _ 1 _).mono hsub)))
    rw [hbi, card_univ, Fintype.card_fin, mul_one] at hfold; exact hfold
  have hh_fit : FitsExt U0 (univ.image h) (2 ^ (2 * j)) := by
    have hfold := FitsExt.fold_finset (U := U0) (univ : Finset (Fin (2 ^ (2 * j)))) (fun i => {h i}) 1
      (fun i _ U' hsub => FitsExt.step (.conj ((hU0 _ 2 _).mono hsub) ((hU0 _ 2 _).mono hsub)))
    rw [hbi, card_univ, Fintype.card_fin, mul_one] at hfold; exact hfold
  have hprep : FitsExt U (univ.image f ∪ univ.image g ∪ univ.image h) (3 * 4 ^ j + 2) := by
    have h1 := FitsExt.trans hcf hf_fit
    have h2 := FitsExt.trans h1 (hg_fit.mono_base (by
      intro x hx; rcases mem_union.mp hx with hxU | hxC
      · exact mem_union_left _ hxU
      · exact mem_union_right _ (mem_union_left _ hxC)))
    have h3 := FitsExt.trans h2 (hh_fit.mono_base (by
      intro x hx; rcases mem_union.mp hx with hxU | hxC
      · exact mem_union_left _ hxU
      · exact mem_union_right _ (mem_union_left _ (mem_union_left _ hxC))))
    refine (h3.mono_target ?_).mono_len ?_
    · intro x hx
      rcases mem_union.mp hx with hfg | hh'
      · rcases mem_union.mp hfg with hf' | hg'
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hf'))
        · exact mem_union_left _ (mem_union_right _ hg')
      · exact mem_union_right _ hh'
    · have h42 : 2 ^ (2 * j) = 4 ^ j := (four_pow_eq_two_pow j).symm
      omega
  let U1 := U ∪ (univ.image f ∪ univ.image g ∪ univ.image h)
  have hf1 : ∀ i, Has U1 (f i) := fun i =>
    .inr (mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))))
  have hg1 : ∀ i, Has U1 (g i) := fun i =>
    .inr (mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))))
  have hh1 : ∀ i, Has U1 (h i) := fun i =>
    .inr (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
  obtain ⟨out, hout_fit, hout_val⟩ := tripleXorCount_fits (b := 2 * j) (k := k) (by omega) f g h hf1 hg1 hh1
  refine ⟨out, (FitsExt.trans' hprep hout_fit).mono_len ?_, fun bg rg => ?_⟩
  · have h42 : 2 ^ (2 * j) = 4 ^ j := (four_pow_eq_two_pow j).symm
    rw [h42]
    have heq : 3 * 4 ^ j + 2 + (4 ^ j * (24 * k ^ 2 + (36 * (2 * j) + 19) * k + 6 * (2 * j) + 12) + 8) =
        4 ^ j * (24 * k ^ 2 + (72 * j + 19) * k + 12 * j + 15) + 10 := by ring
    omega
  · rw [hout_val, ← Fintype.sum_prod_type', ← card_filter]
    have h4j_ne : 0 < 4 ^ j := by positivity
    -- Bijection between `(Fin (2^(2*j)) × Fin (2^(2*j)))` and `(Fin (4^j) × Fin (4^j))` via `e24`
    refine card_bij (fun (p : Fin (2 ^ (2 * j)) × Fin (2 ^ (2 * j))) _ => (e24 p.1, e24 p.2)) ?_ ?_ ?_
    · rintro ⟨i₁, i₂⟩ hp
      obtain ⟨_, hf_t, hg_t, hh_t⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have he_xor : e24 (xor2 i₁ i₂) = xorFin (e24 i₁) (e24 i₂) := by
        apply Fin.ext; simp [e24, xor2_val, xorFin_val]
      have hmask : maskA (e24 i₁) = true := by
        by_contra hfl
        have hfl' : maskA (e24 i₁) = false := Bool.eq_false_iff.mpr hfl
        simp [f, hfl', constFalse] at hf_t
      dsimp only [f] at hf_t; rw [ite_eq_left hmask] at hf_t
      simp only [both, mono] at hf_t
      simp only [g, both, mono] at hg_t
      simp only [h, he_xor, both, mono] at hh_t
      refine ⟨hmask, ?_, ?_⟩
      · rw [union_subset_iff, union_subset_iff, hxor_xy]
        exact ⟨⟨hf_t.1, hg_t.1⟩, hh_t.1⟩
      · cases isNext
        · simp only [Bool.false_eq_true, ↓reduceIte] at hf_t hg_t hh_t ⊢
          rw [union_subset_iff, union_subset_iff, hxor_xy]
          exact ⟨⟨hf_t.2, hg_t.2⟩, hh_t.2⟩
        · simp only [↓reduceIte] at hf_t hg_t hh_t ⊢
          rw [union_subset_iff, union_subset_iff, hxor_xy, ← ff.mulγ_xor]
          exact ⟨⟨hf_t.2, hg_t.2⟩, hh_t.2⟩
    · rintro ⟨i₁, i₂⟩ _ ⟨j₁, j₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (e24.injective heq.1) (e24.injective heq.2)
    · rintro ⟨a, b⟩ hab
      obtain ⟨_, hmask, h1, h2⟩ := mem_filter.mp hab
      refine ⟨(e24.symm a, e24.symm b), mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩,
        Prod.ext (e24.apply_symm_apply a) (e24.apply_symm_apply b)⟩
      · have h1' : innerLabel m c₁ 0 (xOf a) ⊆ rg :=
          (union_subset_iff.mp (union_subset_iff.mp h1).1).1
        have h2' : innerLabel m c₂ 0 (xOf (if isNext then ff.mulγ a else a)) ⊆ rg := by
          cases isNext <;> simpa [xOf] using (union_subset_iff.mp (union_subset_iff.mp h2).1).1
        simpa [f, e24.apply_symm_apply, hmask, both, mono] using ⟨h1', h2'⟩
      · have h1' : innerLabel m c₁ 1 (yOf b) ⊆ rg :=
          (union_subset_iff.mp (union_subset_iff.mp h1).1).2
        have h2' : innerLabel m c₂ 1 (yOf (if isNext then ff.mulγ b else b)) ⊆ rg := by
          cases isNext <;> simpa [yOf] using (union_subset_iff.mp (union_subset_iff.mp h2).1).2
        simpa [g, e24.apply_symm_apply, both, mono] using ⟨h1', h2'⟩
      · have he_xor : e24 (xor2 (e24.symm a) (e24.symm b)) = xorFin a b := by
          apply Fin.ext
          simp [e24, xor2_val, xorFin_val]
        have h1' : innerLabel m c₁ 2 (zOf (xorFin a b)) ⊆ rg := by
          rw [← hxor_xy]; exact (union_subset_iff.mp h1).2
        have h2' : innerLabel m c₂ 2 (zOf (if isNext then ff.mulγ (xorFin a b) else xorFin a b)) ⊆ rg := by
          cases isNext
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [← hxor_xy]; exact (union_subset_iff.mp h2).2
          · simp only [↓reduceIte, ff.mulγ_xor, ← hxor_xy]
            exact (union_subset_iff.mp h2).2
        simpa [h, he_xor, both, mono] using ⟨h1', h2'⟩

/-- Permuting ordinary blocks of `exactGraph` by any `π : Equiv.Perm (Fin r)` preserves
    all structural properties (`Graph`, `Prism.Connected`, `Proper`, 3-regularity, `ExactCover`). -/
theorem exactGraph_perm_props {r : ℕ} {η : Bool} {D : ℕ} (hr : 4 ≤ r)
    (hD : D ≤ (4 * r + if η then 6 else 0) / 6) (π : Equiv.Perm (Fin r)) :
    let pos := (canonPos r η).trans (permVertex (fun _ => π))
    let G := cycleMatchingGraph pos (exactMatching hr hD)
    Graph G ∧ Prism.Connected G ∧ Proper G ∧ (∀ v : Vertex r η, #{e ∈ G | v ∈ e} = 3) ∧
    ExactCover G (2 * r + (if η then 3 else 0) + D) := by
  let φ : Equiv.Perm (Vertex r η) := permVertex (fun _ => π)
  have hcol : ∀ v, colour (φ v) = colour v := fun v => by cases v <;> rfl
  let pos := (canonPos r η).trans φ
  let M := exactMatching hr hD
  have hvm0 := exactMatching_valid hr hD
  have hvm : ValidMatching pos M :=
    { involution := hvm0.involution
      no_fix := hvm0.no_fix
      no_next := hvm0.no_next
      no_prev := hvm0.no_prev
      proper_match := fun i => by simpa [pos, hcol] using hvm0.proper_match i }
  have hcyc : ∀ i : Fin (4 * r + if η then 6 else 0),
      colour (pos i) ≠ colour (pos ⟨(i.val + 1) % (4 * r + if η then 6 else 0),
        Nat.mod_lt _ (by omega)⟩) := fun i => by
    simpa [pos, hcol] using canonPos_cycle_proper (η := η) (by omega : 1 ≤ r) i
  have hprops := cycleMatchingGraph_props (by omega : 3 ≤ 4 * r + if η then 6 else 0) pos M hcyc hvm
  refine ⟨hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2, ?_⟩
  have hcov0 := exactGraph_cover hr hD
  have hG_eq : cycleMatchingGraph pos M = (exactGraph hr hD).image (fun e => e.image φ) := by
    ext ed
    simp only [cycleMatchingGraph, exactGraph, mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨cycleEdge (canonPos r η) i, .inl ⟨i, rfl⟩,
          by ext v; simp [cycleEdge, pos, Equiv.trans_apply]⟩
      · exact ⟨matchEdge (canonPos r η) M i, .inr ⟨i, rfl⟩,
          by ext v; simp [matchEdge, pos, M, Equiv.trans_apply]⟩
    · rintro ⟨e0, ⟨i, rfl⟩ | ⟨i, rfl⟩, rfl⟩
      · exact .inl ⟨i, by ext v; simp [cycleEdge, pos, Equiv.trans_apply]⟩
      · exact .inr ⟨i, by ext v; simp [matchEdge, pos, M, Equiv.trans_apply]⟩
  constructor
  · obtain ⟨C, hC_cov, hC_card⟩ := hcov0.1
    refine ⟨C.image φ, ?_, by rw [card_image_of_injective _ φ.injective, hC_card]⟩
    intro ed hed
    rw [hG_eq] at hed
    rcases mem_image.mp hed with ⟨e0, he0, rfl⟩
    obtain ⟨v, hve, hvC⟩ := hC_cov e0 he0
    exact ⟨φ v, mem_image_of_mem _ hve, mem_image_of_mem _ hvC⟩
  · intro C hC_cov
    have hC0 : Cover (exactGraph hr hD) (C.image φ.symm) := by
      intro e0 he0
      have hed : e0.image φ ∈ cycleMatchingGraph pos M := hG_eq ▸ mem_image_of_mem _ he0
      obtain ⟨w, hw_ed, hwC⟩ := hC_cov _ hed
      rcases mem_image.mp hw_ed with ⟨v, hve, rfl⟩
      exact ⟨v, hve, by simpa using mem_image_of_mem φ.symm hwC⟩
    have hle := hcov0.2 (C.image φ.symm) hC0
    rwa [card_image_of_injective _ φ.symm.injective] at hle

/-- Bulk edge descriptions for a scale-`j ≥ 1` aligned square `(reg, j, q)`:
    each entry `(c₁, c₂, isNext, maskA)` specifies edges `{(p, c₁), (p', c₂)}` with
    `p' = p + 1` if `isNext` else `p`, active on `a = (ff.order loc).1` with `maskA a = true`. -/
private def bulkDescs (reg : Fin 3) (j q : ℕ)
    (f3 : Fin (4 ^ j) → Fin 3) (isEnd : Fin (4 ^ j) → Bool) :
    List (Fin 4 × Fin 4 × Bool × (Fin (4 ^ j) → Bool)) :=
  let nz (a : Fin (4 ^ j)) : Bool := decide (a.val ≠ 0)
  let nzN (a : Fin (4 ^ j)) : Bool := decide (a.val ≠ 0) && !isEnd a
  let m0 (a : Fin (4 ^ j)) : Bool := nz a && decide ((q + (f3 a).val) % 3 = 0)
  let m2 (a : Fin (4 ^ j)) : Bool := nz a && decide ((q + (f3 a).val) % 3 = 2)
  let m0N (a : Fin (4 ^ j)) : Bool := nzN a && decide ((q + (f3 a).val) % 3 = 0)
  let m1N (a : Fin (4 ^ j)) : Bool := nzN a && decide ((q + (f3 a).val) % 3 = 1)
  let cyc := [(0, 1, false, nz), (1, 2, false, nz), (2, 3, false, nz), (3, 0, true, nzN)]
  match reg.val with
  | 0 => cyc ++ [(0, 2, false, m0), (1, 3, false, m2),
                 (1, 0, true, m0N), (3, 1, true, m0N),
                 (2, 0, true, m1N), (3, 2, true, m1N)]
  | 1 => cyc ++ [(0, 2, false, nz), (1, 3, false, nz)]
  | _ => cyc ++ [(0, 1, true, nzN), (2, 3, true, nzN)]

private theorem bulkDescs_length_le (reg : Fin 3) (j q : ℕ)
    (f3 : Fin (4 ^ j) → Fin 3) (isEnd : Fin (4 ^ j) → Bool) :
    (bulkDescs reg j q f3 isEnd).length ≤ 10 := by
  fin_cases reg <;> simp [bulkDescs]

private theorem bulkDescs_mask_props (reg : Fin 3) (j q : ℕ)
    (f3 : Fin (4 ^ j) → Fin 3) (isEnd : Fin (4 ^ j) → Bool)
    (desc : Fin 4 × Fin 4 × Bool × (Fin (4 ^ j) → Bool))
    (hdesc : desc ∈ bulkDescs reg j q f3 isEnd) (a : Fin (4 ^ j))
    (hact : desc.2.2.2 a = true) :
    a.val ≠ 0 ∧ (desc.2.2.1 = true → isEnd a = false) := by
  fin_cases reg <;>
    simp only [bulkDescs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hdesc
  · rcases hdesc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all
  · rcases hdesc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all
  · rcases hdesc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all

private theorem sum_four_pow_le (m : ℕ) :
    ∑ j ∈ Icc 1 m, 4 ^ j ≤ 2 * 4 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [h1, sum_insert (by simp)]
    have hpow : 4 ^ (m + 1) = 4 * 4 ^ m := by rw [pow_succ']
    omega

set_option maxHeartbeats 40000000 in
/-- Main cheap-circuit upper bound for Theorem 11: given the fixed cell assignment `cell` from
    `exists_cheapCells` (independent of `d`), for every `0 ≤ d < n / 6` there exists a connected
    simple cubic properly-4-coloured graph `G_hi` of exact cover size `k + 1` (with `D = d + 1`)
    whose `edgeOr` has circuit size at most `3500000 * 4^m * (m + 1)^2` and whose `maskedEdgeOr`
    has circuit size at most `3500000 * 4^m * (m + 1)^2 + Fintype.card (GridBit m)`. -/
theorem cheap_edgeOr_fits {r m d : ℕ} {η : Bool}
    (hm : 2 ≤ m) (hr_lo : 4 * 4 ^ m ≤ r) (hr_hi : r + 6 ≤ 4 ^ m * 4 ^ m)
    (hd : d < (4 * r + if η then 6 else 0) / 6)
    (cell : Vertex r η → Grid m)
    (hcell_blk : ∀ (p : Fin r) (c : Fin 4), cell (.inl (p, c)) = cell (.inl (p, 0)))
    (hcell_disp : #{p : Fin r | cell (.inl (p, 0)) ≠ quadOrder m ⟨p.val, by omega⟩} ≤ 4 * 4 ^ m) :
    ∃ G_hi : Finset (Finset (Vertex r η)),
      Graph G_hi ∧ Prism.Connected G_hi ∧ Proper G_hi ∧
      (∀ v : Vertex r η, #{e ∈ G_hi | v ∈ e} = 3) ∧
      ExactCover G_hi (2 * r + (if η then 3 else 0) + (d + 1)) ∧
      Fits {edgeOr (label cell) G_hi} (3500000 * 4 ^ m * (m + 1) ^ 2) ∧
      Fits {maskedEdgeOr (label cell) G_hi}
        (3500000 * 4 ^ m * (m + 1) ^ 2 + Fintype.card (GridBit m)) := by
  have hr4 : 4 ≤ r := by
    have : 4 ≤ 4 ^ m := by
      calc 4 ≤ 4 ^ 2 := by norm_num
        _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  set b := if η then 6 else 0
  set n := 4 * r + b
  have hD1 : d + 1 ≤ n / 6 := by omega
  have hspec := exactParams_spec hr4 hD1
  rcases hpar : exactParams r η (d + 1) with ⟨e, t, h, s⟩
  rw [hpar] at hspec
  obtain ⟨_, _, hsum, _, hs⟩ := hspec
  -- Decompose `[0, 3*t)`, `[3*t, 3*t + 2*h)`, `[3*t + 2*h, r)` into aligned squares
  obtain ⟨sqs0, hdisj0, hunion0, hcnt0⟩ := interval_quad_decomp m 0 (3 * t) (by omega) (by omega)
  obtain ⟨sqs1, hdisj1, hunion1, hcnt1⟩ := interval_quad_decomp m (3 * t) (3 * t + 2 * h) (by omega) (by omega)
  obtain ⟨sqs2, hdisj2, hunion2, hcnt2⟩ := interval_quad_decomp m (3 * t + 2 * h) r (by omega) (by omega)
  let SqTy := Σ j : Fin (m + 1), Fin (4 ^ (m - j.val) * 4 ^ (m - j.val))
  let sqIco (sq : SqTy) : Finset ℕ :=
    Ico (sq.2.val * (4 ^ sq.1.val * 4 ^ sq.1.val))
        ((sq.2.val + 1) * (4 ^ sq.1.val * 4 ^ sq.1.val))
  have hmem_sqIco : ∀ (sq : SqTy) (x : ℕ),
      x ∈ sqIco sq ↔ sq.2.val * (4 ^ sq.1.val * 4 ^ sq.1.val) ≤ x ∧
        x < sq.2.val * (4 ^ sq.1.val * 4 ^ sq.1.val) + 4 ^ sq.1.val * 4 ^ sq.1.val := fun sq x => by
    dsimp only [sqIco]; rw [mem_Ico, Nat.succ_mul]
  let allSqs : Finset (Fin 3 × SqTy) :=
    (sqs0.image (fun sq => ((0 : Fin 3), sq))) ∪
    (sqs1.image (fun sq => ((1 : Fin 3), sq))) ∪
    (sqs2.image (fun sq => ((2 : Fin 3), sq)))
  have hall_range : ∀ rs ∈ allSqs,
      sqIco rs.2 ⊆ match rs.1.val with
        | 0 => Ico 0 (3 * t)
        | 1 => Ico (3 * t) (3 * t + 2 * h)
        | _ => Ico (3 * t + 2 * h) r := by
    intro ⟨reg, sq⟩ hrs
    simp only [allSqs, mem_union, mem_image] at hrs
    rcases hrs with (⟨sq', hsq', heq⟩ | ⟨sq', hsq', heq⟩) | ⟨sq', hsq', heq⟩
    · injection heq with h1 h2; subst h1; subst h2
      intro x hx; rw [← hunion0]; exact mem_biUnion.mpr ⟨sq', hsq', hx⟩
    · injection heq with h1 h2; subst h1; subst h2
      intro x hx; rw [← hunion1]; exact mem_biUnion.mpr ⟨sq', hsq', hx⟩
    · injection heq with h1 h2; subst h1; subst h2
      intro x hx; rw [← hunion2]; exact mem_biUnion.mpr ⟨sq', hsq', hx⟩
  have hall_disj : ∀ rs₁ ∈ allSqs, ∀ rs₂ ∈ allSqs, rs₁ ≠ rs₂ → Disjoint (sqIco rs₁.2) (sqIco rs₂.2) := by
    intro rs₁ h₁ rs₂ h₂ hne
    by_cases hreg : rs₁.1 = rs₂.1
    · have hsq_ne : rs₁.2 ≠ rs₂.2 := fun h => hne (Prod.ext hreg h)
      rcases rs₁ with ⟨r₁, s₁⟩; rcases rs₂ with ⟨r₂, s₂⟩; dsimp only at hreg hsq_ne; subst hreg
      fin_cases r₁
      · have hs1 : s₁ ∈ sqs0 := by simp [allSqs] at h₁; exact h₁
        have hs2 : s₂ ∈ sqs0 := by simp [allSqs] at h₂; exact h₂
        exact hdisj0 s₁ hs1 s₂ hs2 hsq_ne
      · have hs1 : s₁ ∈ sqs1 := by simp [allSqs] at h₁; exact h₁
        have hs2 : s₂ ∈ sqs1 := by simp [allSqs] at h₂; exact h₂
        exact hdisj1 s₁ hs1 s₂ hs2 hsq_ne
      · have hs1 : s₁ ∈ sqs2 := by simp [allSqs] at h₁; exact h₁
        have hs2 : s₂ ∈ sqs2 := by simp [allSqs] at h₂; exact h₂
        exact hdisj2 s₁ hs1 s₂ hs2 hsq_ne
    · refine disjoint_left.mpr fun x hx1 hx2 => ?_
      have hr1 := hall_range rs₁ h₁ hx1
      have hr2 := hall_range rs₂ h₂ hx2
      rcases rs₁ with ⟨r₁, _⟩; rcases rs₂ with ⟨r₂, _⟩
      fin_cases r₁ <;> fin_cases r₂ <;> simp_all [mem_Ico] <;> omega
  have hall_cover : ∀ p : Fin r, ∃! rs ∈ allSqs, p.val ∈ sqIco rs.2 := by
    intro p
    have hex : ∃ rs ∈ allSqs, p.val ∈ sqIco rs.2 := by
      by_cases h1 : p.val < 3 * t
      · have hp : p.val ∈ Ico 0 (3 * t) := mem_Ico.mpr ⟨Nat.zero_le _, h1⟩
        rw [← hunion0] at hp
        rcases mem_biUnion.mp hp with ⟨sq, hsq, hpx⟩
        exact ⟨(0, sq), mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hsq)), hpx⟩
      · by_cases h2 : p.val < 3 * t + 2 * h
        · have hp : p.val ∈ Ico (3 * t) (3 * t + 2 * h) := mem_Ico.mpr ⟨by omega, h2⟩
          rw [← hunion1] at hp
          rcases mem_biUnion.mp hp with ⟨sq, hsq, hpx⟩
          exact ⟨(1, sq), mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hsq)), hpx⟩
        · have hp : p.val ∈ Ico (3 * t + 2 * h) r := mem_Ico.mpr ⟨by omega, p.isLt⟩
          rw [← hunion2] at hp
          rcases mem_biUnion.mp hp with ⟨sq, hsq, hpx⟩
          exact ⟨(2, sq), mem_union_right _ (mem_image_of_mem _ hsq), hpx⟩
    obtain ⟨rs, hrs, hpx⟩ := hex
    refine ⟨rs, ⟨hrs, hpx⟩, fun rs' ⟨hrs', hpx'⟩ => ?_⟩
    by_contra hne
    exact disjoint_left.mp (hall_disj rs' hrs' rs hrs hne) hpx' hpx
  have hall_cnt : ∀ j : Fin (m + 1), #{rs ∈ allSqs | rs.2.1 = j} ≤ 90 := by
    intro j
    have hsub : {rs ∈ allSqs | rs.2.1 = j} ⊆
        ({sq ∈ sqs0 | sq.1 = j}.image (fun sq => ((0 : Fin 3), sq))) ∪
        ({sq ∈ sqs1 | sq.1 = j}.image (fun sq => ((1 : Fin 3), sq))) ∪
        ({sq ∈ sqs2 | sq.1 = j}.image (fun sq => ((2 : Fin 3), sq))) := by
      intro ⟨reg, sq⟩ hrs
      obtain ⟨hmem, hj⟩ := mem_filter.mp hrs
      simp only [allSqs, mem_union, mem_image] at hmem
      rcases hmem with (⟨sq', hsq', heq⟩ | ⟨sq', hsq', heq⟩) | ⟨sq', hsq', heq⟩
      · injection heq with h1 h2; subst h1; subst h2
        exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hsq', hj⟩)))
      · injection heq with h1 h2; subst h1; subst h2
        exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hsq', hj⟩)))
      · injection heq with h1 h2; subst h1; subst h2
        exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hsq', hj⟩))
    have hc0 := hcnt0 j; have hc1 := hcnt1 j; have hc2 := hcnt2 j
    calc #{rs ∈ allSqs | rs.2.1 = j}
        ≤ _ := card_le_card hsub
      _ ≤ ({sq ∈ sqs0 | sq.1 = j}.image (fun sq => ((0 : Fin 3), sq))).card +
          ({sq ∈ sqs1 | sq.1 = j}.image (fun sq => ((1 : Fin 3), sq))).card +
          ({sq ∈ sqs2 | sq.1 = j}.image (fun sq => ((2 : Fin 3), sq))).card :=
            (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      _ ≤ #{sq ∈ sqs0 | sq.1 = j} + #{sq ∈ sqs1 | sq.1 = j} + #{sq ∈ sqs2 | sq.1 = j} :=
            Nat.add_le_add (Nat.add_le_add card_image_le card_image_le) card_image_le
      _ ≤ 90 := by omega
  -- Choose `FFSquare j` for every `j ≥ 1`
  let ffOf (j : ℕ) (hj : 1 ≤ j) : FFSquare j := Classical.choice (exists_ffSquare hj)
  -- Local permutation on each big square (`j ≥ 1`)
  let sqPerm (j : ℕ) (hj : 1 ≤ j) : Equiv.Perm (Fin (4 ^ j * 4 ^ j)) :=
    (ffOf j hj).order.trans (quadOrder j).symm
  -- Global block permutation `π : Equiv.Perm (Fin r)`
  let sqOf (p : Fin r) : Fin 3 × SqTy := Classical.choose (hall_cover p)
  have hsqOf_spec (p : Fin r) : sqOf p ∈ allSqs ∧ p.val ∈ sqIco (sqOf p).2 :=
    (Classical.choose_spec (hall_cover p)).1
  have hsqOf_uniq (p : Fin r) (rs : Fin 3 × SqTy) (hrs : rs ∈ allSqs) (hp : p.val ∈ sqIco rs.2) :
      sqOf p = rs := ((Classical.choose_spec (hall_cover p)).2 rs ⟨hrs, hp⟩).symm
  have hsq_lt_r : ∀ rs ∈ allSqs, ∀ x ∈ sqIco rs.2, x < r := by
    intro rs hrs x hx
    have hsub := hall_range rs hrs hx
    rcases rs with ⟨reg, sq⟩
    fin_cases reg <;> (simp only [mem_Ico] at hsub; omega)
  let πFun (p : Fin r) : Fin r :=
    let rs := sqOf p
    if hj : 1 ≤ rs.2.1.val then
      let S := 4 ^ rs.2.1.val * 4 ^ rs.2.1.val
      let base := rs.2.2.val * S
      let loc : Fin S := ⟨p.val - base, by
        have hmem := (hmem_sqIco rs.2 p.val).mp (hsqOf_spec p).2
        dsimp only [S, base] at hmem ⊢; omega⟩
      ⟨base + (sqPerm rs.2.1.val hj loc).val, by
        exact hsq_lt_r rs (hsqOf_spec p).1 _
          ((hmem_sqIco rs.2 _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (sqPerm rs.2.1.val hj loc).isLt _⟩)⟩
    else p
  let πInv (p : Fin r) : Fin r :=
    let rs := sqOf p
    if hj : 1 ≤ rs.2.1.val then
      let S := 4 ^ rs.2.1.val * 4 ^ rs.2.1.val
      let base := rs.2.2.val * S
      let loc : Fin S := ⟨p.val - base, by
        have hmem := (hmem_sqIco rs.2 p.val).mp (hsqOf_spec p).2
        dsimp only [S, base] at hmem ⊢; omega⟩
      ⟨base + ((sqPerm rs.2.1.val hj).symm loc).val, by
        exact hsq_lt_r rs (hsqOf_spec p).1 _
          ((hmem_sqIco rs.2 _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ((sqPerm rs.2.1.val hj).symm loc).isLt _⟩)⟩
    else p
  have hπ_same_sq : ∀ p : Fin r, sqOf (πFun p) = sqOf p := by
    intro p
    dsimp only [πFun]
    split_ifs with hj
    · refine hsqOf_uniq _ (sqOf p) (hsqOf_spec p).1 ((hmem_sqIco (sqOf p).2 _).mpr ?_)
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (sqPerm (sqOf p).2.1.val hj _).isLt _⟩
    · rfl
  have hπ_inv_same_sq : ∀ p : Fin r, sqOf (πInv p) = sqOf p := by
    intro p
    dsimp only [πInv]
    split_ifs with hj
    · refine hsqOf_uniq _ (sqOf p) (hsqOf_spec p).1 ((hmem_sqIco (sqOf p).2 _).mpr ?_)
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ((sqPerm (sqOf p).2.1.val hj).symm _).isLt _⟩
    · rfl
  have hπFun_val : ∀ (p : Fin r) (rs : Fin 3 × SqTy) (hrs : sqOf p = rs) (hj : 1 ≤ rs.2.1.val),
      let S := 4 ^ rs.2.1.val * 4 ^ rs.2.1.val
      let base := rs.2.2.val * S
      (πFun p).val = base + (sqPerm rs.2.1.val hj ⟨p.val - base, by
        have hmem := (hmem_sqIco rs.2 p.val).mp (hrs ▸ (hsqOf_spec p).2)
        dsimp only [S, base] at hmem ⊢; omega⟩).val := by
    intro p rs hrs hj
    subst hrs
    dsimp only [πFun]
    rw [dite_eq_left hj]
  have hπInv_val : ∀ (p : Fin r) (rs : Fin 3 × SqTy) (hrs : sqOf p = rs) (hj : 1 ≤ rs.2.1.val),
      let S := 4 ^ rs.2.1.val * 4 ^ rs.2.1.val
      let base := rs.2.2.val * S
      (πInv p).val = base + ((sqPerm rs.2.1.val hj).symm ⟨p.val - base, by
        have hmem := (hmem_sqIco rs.2 p.val).mp (hrs ▸ (hsqOf_spec p).2)
        dsimp only [S, base] at hmem ⊢; omega⟩).val := by
    intro p rs hrs hj
    subst hrs
    dsimp only [πInv]
    rw [dite_eq_left hj]
  let π : Equiv.Perm (Fin r) :=
    { toFun := πFun
      invFun := πInv
      left_inv := fun p => by
        apply Fin.ext
        by_cases hj : 1 ≤ (sqOf p).2.1.val
        · have h1 := hπInv_val (πFun p) (sqOf p) (hπ_same_sq p) hj
          have h2 := hπFun_val p (sqOf p) rfl hj
          dsimp only at h1 h2
          rw [h1]
          have hlt1 : (πFun p).val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val) <
              4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val := by
            have := (hmem_sqIco (sqOf p).2 (πFun p).val).mp (by rw [← hπ_same_sq p]; exact (hsqOf_spec (πFun p)).2)
            omega
          have hlt2 : p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val) <
              4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val := by
            have := (hmem_sqIco (sqOf p).2 p.val).mp (hsqOf_spec p).2
            omega
          have hfin : (⟨(πFun p).val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val), hlt1⟩ :
              Fin (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val)) =
              sqPerm (sqOf p).2.1.val hj ⟨p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val), hlt2⟩ := by
            apply Fin.ext; dsimp only; rw [h2]; exact Nat.add_sub_cancel_left _ _
          rw [hfin, Equiv.symm_apply_apply]
          have hlo := ((hmem_sqIco (sqOf p).2 p.val).mp (hsqOf_spec p).2).1
          dsimp only; omega
        · have hf : πFun p = p := by dsimp only [πFun]; rw [dite_eq_right hj]
          rw [hf]; dsimp only [πInv]; rw [dite_eq_right hj]
      right_inv := fun p => by
        apply Fin.ext
        by_cases hj : 1 ≤ (sqOf p).2.1.val
        · have h1 := hπFun_val (πInv p) (sqOf p) (hπ_inv_same_sq p) hj
          have h2 := hπInv_val p (sqOf p) rfl hj
          dsimp only at h1 h2
          rw [h1]
          have hlt1 : (πInv p).val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val) <
              4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val := by
            have := (hmem_sqIco (sqOf p).2 (πInv p).val).mp (by rw [← hπ_inv_same_sq p]; exact (hsqOf_spec (πInv p)).2)
            omega
          have hlt2 : p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val) <
              4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val := by
            have := (hmem_sqIco (sqOf p).2 p.val).mp (hsqOf_spec p).2
            omega
          have hfin : (⟨(πInv p).val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val), hlt1⟩ :
              Fin (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val)) =
              (sqPerm (sqOf p).2.1.val hj).symm ⟨p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val), hlt2⟩ := by
            apply Fin.ext; dsimp only; rw [h2]; exact Nat.add_sub_cancel_left _ _
          rw [hfin, Equiv.apply_symm_apply]
          have hlo := ((hmem_sqIco (sqOf p).2 p.val).mp (hsqOf_spec p).2).1
          dsimp only; omega
        · have hf : πInv p = p := by dsimp only [πInv]; rw [dite_eq_right hj]
          rw [hf]; dsimp only [πFun]; rw [dite_eq_right hj] }
  -- Define `G_hi` and get all structural properties immediately!
  let pos := (canonPos r η).trans (permVertex (fun _ => π))
  let M := exactMatching hr4 hD1
  let G_hi := cycleMatchingGraph pos M
  have hprops := exactGraph_perm_props hr4 hD1 π
  have hfits : Fits {edgeOr (label cell) G_hi} (3500000 * 4 ^ m * (m + 1) ^ 2) := by
    -- Un-displaced cell assignment `qCell`
    let qCell : Vertex r η → Grid m
      | .inl (p, _) => quadOrder m ⟨p.val, by omega⟩
      | .inr k => cell (.inr k)
    -- Big squares `S_big = {rs ∈ allSqs | 1 ≤ rs.2.1.val}`
    let S_big : Finset (Fin 3 × SqTy) := allSqs.filter fun rs => 1 ≤ rs.2.1.val
    -- Key formula for `qCell (.inl (π p, c))` on a big square `rs ∈ S_big`
    have hqCell_sq : ∀ (rs : Fin 3 × SqTy) (hrs : rs ∈ S_big)
        (loc : Fin (4 ^ rs.2.1.val * 4 ^ rs.2.1.val)) (c : Fin 4),
        let hj : 1 ≤ rs.2.1.val := (mem_filter.mp hrs).2
        let p_val := rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val) + loc.val
        have hp_lt : p_val < r := hsq_lt_r rs (mem_filter.mp hrs).1 p_val
          ((hmem_sqIco rs.2 p_val).mpr ⟨by omega, by have := loc.isLt; dsimp only [p_val]; omega⟩)
        let hx := (quadOrder (m - rs.2.1.val) rs.2.2).1
        let hy := (quadOrder (m - rs.2.1.val) rs.2.2).2
        let ab := (ffOf rs.2.1.val hj).order loc
        (qCell (.inl (π ⟨p_val, hp_lt⟩, c))).1.val = hx.val * 4 ^ rs.2.1.val + ab.1.val ∧
        (qCell (.inl (π ⟨p_val, hp_lt⟩, c))).2.val = hy.val * 4 ^ rs.2.1.val + ab.2.val := by
      intro rs hrs loc c
      have hj : 1 ≤ rs.2.1.val := (mem_filter.mp hrs).2
      have hrs_all : rs ∈ allSqs := (mem_filter.mp hrs).1
      set p_val := rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val) + loc.val
      have hp_lt : p_val < r := hsq_lt_r rs hrs_all p_val
        ((hmem_sqIco rs.2 p_val).mpr ⟨by omega, by have := loc.isLt; omega⟩)
      have hsq_eq : sqOf ⟨p_val, hp_lt⟩ = rs :=
        hsqOf_uniq ⟨p_val, hp_lt⟩ rs hrs_all ((hmem_sqIco rs.2 p_val).mpr ⟨by omega, by have := loc.isLt; omega⟩)
      have hπ_val : (π ⟨p_val, hp_lt⟩).val =
          rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val) + (sqPerm rs.2.1.val hj loc).val := by
        have hv := hπFun_val ⟨p_val, hp_lt⟩ rs hsq_eq hj
        dsimp only at hv
        change (πFun ⟨p_val, hp_lt⟩).val = _
        rw [hv]
        congr 1; congr 1; congr 1
        exact Fin.ext (Nat.add_sub_cancel_left _ _)
      have haligned := quadOrder_aligned m rs.2.1.val (by omega) rs.2.2 (sqPerm rs.2.1.val hj loc)
      dsimp only at haligned
      have hfin : (⟨(π ⟨p_val, hp_lt⟩).val, by omega⟩ : Fin (4 ^ m * 4 ^ m)) =
          ⟨rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val) + (sqPerm rs.2.1.val hj loc).val, by
            have := hπ_val; omega⟩ := Fin.ext hπ_val
      have hord : quadOrder rs.2.1.val (sqPerm rs.2.1.val hj loc) = (ffOf rs.2.1.val hj).order loc := by
        simp [sqPerm]
      change (quadOrder m ⟨(π ⟨p_val, hp_lt⟩).val, by omega⟩).1.val = _ ∧
             (quadOrder m ⟨(π ⟨p_val, hp_lt⟩).val, by omega⟩).2.val = _
      rw [hfin, haligned.1, haligned.2, hord]
      exact ⟨rfl, rfl⟩
    -- For each `rs ∈ S_big`, construct its bulk edge set `bulkSq rs` and show `bulkSq rs ⊆ G_hi`
    -- and that `bulkSq rs` is computed by the sum of `bulkDescs` on `rs`!
    let f3Of (j : ℕ) (hj : 1 ≤ j) : Fin (4 ^ j) → Fin 3 := Classical.choose (ffOf j hj).mod3_of_fst
    have hf3_spec (j : ℕ) (hj : 1 ≤ j) := Classical.choose_spec (ffOf j hj).mod3_of_fst
    let isEndOf (j : ℕ) (hj : 1 ≤ j) : Fin (4 ^ j) → Bool := Classical.choose (ffOf j hj).run_end_of_fst
    have hisEnd_spec (j : ℕ) (hj : 1 ≤ j) := Classical.choose_spec (ffOf j hj).run_end_of_fst
    -- Build the edge produced by `(rs, desc, loc)` when active
    let mkBulkEdge (rs : Fin 3 × SqTy) (hrs : rs ∈ S_big)
        (desc : Fin 4 × Fin 4 × Bool × (Fin (4 ^ rs.2.1.val) → Bool))
        (loc : Fin (4 ^ rs.2.1.val * 4 ^ rs.2.1.val)) : Finset (Vertex r η) :=
      let S := 4 ^ rs.2.1.val * 4 ^ rs.2.1.val
      let base := rs.2.2.val * S
      let p1 : Fin r := ⟨base + loc.val, hsq_lt_r rs (mem_filter.mp hrs).1 _
        ((hmem_sqIco rs.2 _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left loc.isLt _⟩)⟩
      let p2 : Fin r :=
        if h : desc.2.2.1 ∧ loc.val + 1 < S then
          ⟨base + (loc.val + 1), hsq_lt_r rs (mem_filter.mp hrs).1 _
            ((hmem_sqIco rs.2 _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left h.2 _⟩)⟩
        else p1
      {.inl (π p1, desc.1), .inl (π p2, desc.2.1)}
    -- Helper: `4^j * 4^j % 3 = 1`
    have h16_mod3 : ∀ j : ℕ, (4 ^ j * 4 ^ j) % 3 = 1 := by
      intro j
      have h4 : ∀ k : ℕ, 4 ^ k % 3 = 1 := fun k => by
        induction k with | zero => simp | succ k ih => rw [pow_succ]; omega
      have h := h4 j
      rw [Nat.mul_mod, h]
    -- Helper: `pos i = .inl (π p', c)` whenever `i.val = b + 4 * p'.val + c.val`
    have hpos_ord : ∀ (i : Fin n) (p' : Fin r) (c : Fin 4),
        i.val = b + 4 * p'.val + c.val → pos i = .inl (π p', c) := by
      intro i p' c hi
      have hnb : ¬ i.val < (if η then 6 else 0) := by dsimp only [b] at hi; omega
      dsimp only [pos, Equiv.trans_apply, canonPos, Equiv.coe_fn_mk]
      rw [dite_eq_right hnb]
      dsimp only [permVertex]; rw [Equiv.sumCongr_apply]; dsimp only [Sum.map_inl, Equiv.coe_fn_mk]
      exact congrArg Sum.inl (Prod.ext (congrArg π (Fin.ext (by dsimp only [b] at hi ⊢; omega)))
        (Fin.ext (by dsimp only [b] at hi ⊢; omega)))
    -- Show every active `(rs, loc, desc)` gives an edge in `G_hi`
    have hbulk_mem_G : ∀ (rs : Fin 3 × SqTy) (hrs : rs ∈ S_big)
        (loc : Fin (4 ^ rs.2.1.val * 4 ^ rs.2.1.val))
        (desc : Fin 4 × Fin 4 × Bool × (Fin (4 ^ rs.2.1.val) → Bool)),
        desc ∈ bulkDescs rs.1 rs.2.1.val rs.2.2.val
          (f3Of rs.2.1.val (mem_filter.mp hrs).2) (isEndOf rs.2.1.val (mem_filter.mp hrs).2) →
        desc.2.2.2 ((ffOf rs.2.1.val (mem_filter.mp hrs).2).order loc).1 = true →
        mkBulkEdge rs hrs desc loc ∈ G_hi := by
      intro ⟨reg, sq⟩ hrs loc desc hdesc hmask
      have hj : 1 ≤ sq.1.val := (mem_filter.mp hrs).2
      have hrs_all : (reg, sq) ∈ allSqs := (mem_filter.mp hrs).1
      let j := sq.1.val
      let q := sq.2.val
      let S := 4 ^ j * 4 ^ j
      let base := q * S
      let p := base + loc.val
      have hp_lt : p < r := hsq_lt_r (reg, sq) hrs_all p
        ((hmem_sqIco sq p).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left loc.isLt _⟩)
      have hreg3 : reg = 0 ∨ reg = 1 ∨ reg = 2 := by fin_cases reg <;> simp
      have hloc_nz : loc.val < 4 ^ j * (4 ^ j - 1) := by
        by_contra hge
        have ha0 : ((ffOf j hj).order loc).1.val = 0 := ((ffOf j hj).zero_row_iff loc).mpr (Nat.le_of_not_lt hge)
        exact (bulkDescs_mask_props reg j q _ _ desc hdesc _ hmask).1 ha0
      have hcyc_edge : ∀ (p' : Fin r) (c1 c2 : Fin 4), c2.val = c1.val + 1 →
          ({.inl (π p', c1), .inl (π p', c2)} : Finset (Vertex r η)) ∈ G_hi := by
        intro p' c1 c2 hc
        refine mem_union_left _ (mem_image.mpr ⟨⟨b + 4 * p'.val + c1.val, by omega⟩, mem_univ _, ?_⟩)
        dsimp only [cycleEdge]
        rw [hpos_ord _ p' c1 rfl]
        have hlt : b + 4 * p'.val + c1.val + 1 < n := by omega
        rw [hpos_ord _ p' c2 (by dsimp only; rw [Nat.mod_eq_of_lt hlt]; omega)]
      have hcyc_next : ∀ (loc' : Fin S) (hnext : loc'.val + 1 < S),
          let p1 : Fin r := ⟨base + loc'.val, hsq_lt_r (reg, sq) hrs_all _
            ((hmem_sqIco sq _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left loc'.isLt _⟩)⟩
          let p2 : Fin r := ⟨base + (loc'.val + 1), hsq_lt_r (reg, sq) hrs_all _
            ((hmem_sqIco sq _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hnext _⟩)⟩
          ({.inl (π p1, 3), .inl (π p2, 0)} : Finset (Vertex r η)) ∈ G_hi := by
        intro loc' hnext p1 p2
        have hp12 : p1.val + 1 = p2.val := by dsimp only [p1, p2]; omega
        have hp2_lt : p2.val < r := p2.isLt
        refine mem_union_left _ (mem_image.mpr ⟨⟨b + 4 * p1.val + 3, by omega⟩, mem_univ _, ?_⟩)
        dsimp only [cycleEdge]
        rw [hpos_ord _ p1 3 rfl]
        have hlt : b + 4 * p1.val + 3 + 1 < n := by omega
        rw [hpos_ord _ p2 0 (by dsimp only; rw [Nat.mod_eq_of_lt hlt]; omega)]
      have hmat_edge : ∀ (p1 p2 : Fin r) (c1 c2 : Fin 4),
          exactMatchFun r η (d + 1) (b + 4 * p1.val + c1.val) = b + 4 * p2.val + c2.val →
          ({.inl (π p1, c1), .inl (π p2, c2)} : Finset (Vertex r η)) ∈ G_hi := by
        intro p1 p2 c1 c2 hmeq
        refine mem_union_right _ (mem_image.mpr ⟨⟨b + 4 * p1.val + c1.val, by omega⟩, mem_univ _, ?_⟩)
        dsimp only [matchEdge]
        rw [hpos_ord _ p1 c1 rfl, hpos_ord _ p2 c2 hmeq]
      have hloc_next_of_nend : isEndOf j hj ((ffOf j hj).order loc).1 = false → loc.val + 1 < S := by
        intro _
        have h4ge2 : 2 ≤ 4 ^ j := by
          calc 2 ≤ 4 ^ 1 := by norm_num
            _ ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hj
        have hmul : 4 ^ j * (4 ^ j - 1) + 4 ^ j = S := by
          dsimp only [S]; rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
        calc loc.val + 1 ≤ 4 ^ j * (4 ^ j - 1) := hloc_nz
          _ < 4 ^ j * (4 ^ j - 1) + 4 ^ j := by omega
          _ = S := hmul
      have hreg_range := hall_range (reg, sq) hrs_all
        ((hmem_sqIco sq p).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left loc.isLt _⟩)
      have hf3_eq : (f3Of j hj ((ffOf j hj).order loc).1).val = loc.val % 3 := hf3_spec j hj loc hloc_nz
      have hp_mod3 : p % 3 = (q + (f3Of j hj ((ffOf j hj).order loc).1).val) % 3 := by
        have h16 : S % 3 = 1 := h16_mod3 j
        dsimp only [p, base]
        rw [Nat.add_mod, Nat.mul_mod, h16, mul_one, Nat.mod_mod, ← hf3_eq, Nat.mod_add_mod]
      have hdesc' : desc ∈ bulkDescs reg j q (f3Of j hj) (isEndOf j hj) := hdesc
      rcases hreg3 with hreg0 | hreg1 | hreg2
      · -- Region 0: `[0, 3*t)` (triangle groups)
        rw [hreg0] at hdesc' hreg_range
        have hp_tri : p < 3 * t := (mem_Ico.mp hreg_range).2
        simp only [bulkDescs, Fin.val_zero, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hdesc'
        rcases hdesc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]; exact hcyc_edge ⟨p, hp_lt⟩ 0 1 rfl
        · dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]; exact hcyc_edge ⟨p, hp_lt⟩ 1 2 rfl
        · dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]; exact hcyc_edge ⟨p, hp_lt⟩ 2 3 rfl
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmask
          have hnx := hloc_next_of_nend hmask.2
          dsimp only [mkBulkEdge]; rw [dite_eq_left ⟨rfl, hnx⟩]; exact hcyc_next loc hnx
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hmask
          have hm3 : p % 3 = 0 := hp_mod3.trans hmask.2
          dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]
          refine hmat_edge ⟨p, hp_lt⟩ ⟨p, hp_lt⟩ 0 2 ?_
          dsimp only [exactMatchFun]; rw [hpar]
          have hb_eq : (if η then 6 else 0) = b := rfl
          simp only [hb_eq, Fin.val_zero, Fin.val_two]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          have hm12 : (b + 4 * p + 0 - b) % 12 = 0 := by omega
          have hd12 : (b + 4 * p + 0 - b) / 12 = p / 3 := by omega
          rw [hm12, hd12]; change b + 12 * (p / 3) + 2 = _; omega
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hmask
          have hm3 : p % 3 = 2 := hp_mod3.trans hmask.2
          dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]
          refine hmat_edge ⟨p, hp_lt⟩ ⟨p, hp_lt⟩ 1 3 ?_
          dsimp only [exactMatchFun]; rw [hpar]
          have hb_eq : (if η then 6 else 0) = b := rfl
          simp only [hb_eq, Fin.val_one, show (3 : Fin 4).val = 3 from rfl]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          have hm12 : (b + 4 * p + 1 - b) % 12 = 9 := by omega
          have hd12 : (b + 4 * p + 1 - b) / 12 = p / 3 := by omega
          rw [hm12, hd12]; change b + 12 * (p / 3) + 11 = _; omega
        · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmask
          have hnx := hloc_next_of_nend hmask.1.2
          have hm3 : p % 3 = 0 := hp_mod3.trans hmask.2
          dsimp only [mkBulkEdge]; rw [dite_eq_left ⟨rfl, hnx⟩]
          refine hmat_edge ⟨p, hp_lt⟩ ⟨base + (loc.val + 1),
            hsq_lt_r (reg, sq) hrs_all _ ((hmem_sqIco sq _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hnx _⟩)⟩ 1 0 ?_
          dsimp only [exactMatchFun]; rw [hpar]
          have hb_eq : (if η then 6 else 0) = b := rfl
          simp only [hb_eq, Fin.val_zero, Fin.val_one]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          have hm12 : (b + 4 * p + 1 - b) % 12 = 1 := by omega
          have hd12 : (b + 4 * p + 1 - b) / 12 = p / 3 := by omega
          rw [hm12, hd12]; change b + 12 * (p / 3) + 4 = _; dsimp only [p]; omega
        · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmask
          have hnx := hloc_next_of_nend hmask.1.2
          have hm3 : p % 3 = 0 := hp_mod3.trans hmask.2
          dsimp only [mkBulkEdge]; rw [dite_eq_left ⟨rfl, hnx⟩]
          refine hmat_edge ⟨p, hp_lt⟩ ⟨base + (loc.val + 1),
            hsq_lt_r (reg, sq) hrs_all _ ((hmem_sqIco sq _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hnx _⟩)⟩ 3 1 ?_
          dsimp only [exactMatchFun]; rw [hpar]
          have hb_eq : (if η then 6 else 0) = b := rfl
          simp only [hb_eq, Fin.val_one, show (3 : Fin 4).val = 3 from rfl]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          have hm12 : (b + 4 * p + 3 - b) % 12 = 3 := by omega
          have hd12 : (b + 4 * p + 3 - b) / 12 = p / 3 := by omega
          rw [hm12, hd12]; change b + 12 * (p / 3) + 5 = _; dsimp only [p]; omega
        · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmask
          have hnx := hloc_next_of_nend hmask.1.2
          have hm3 : p % 3 = 1 := hp_mod3.trans hmask.2
          dsimp only [mkBulkEdge]; rw [dite_eq_left ⟨rfl, hnx⟩]
          refine hmat_edge ⟨p, hp_lt⟩ ⟨base + (loc.val + 1),
            hsq_lt_r (reg, sq) hrs_all _ ((hmem_sqIco sq _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hnx _⟩)⟩ 2 0 ?_
          dsimp only [exactMatchFun]; rw [hpar]
          have hb_eq : (if η then 6 else 0) = b := rfl
          simp only [hb_eq, Fin.val_zero, Fin.val_two]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          have hm12 : (b + 4 * p + 2 - b) % 12 = 6 := by omega
          have hd12 : (b + 4 * p + 2 - b) / 12 = p / 3 := by omega
          rw [hm12, hd12]; change b + 12 * (p / 3) + 8 = _; dsimp only [p]; omega
        · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmask
          have hnx := hloc_next_of_nend hmask.1.2
          have hm3 : p % 3 = 1 := hp_mod3.trans hmask.2
          dsimp only [mkBulkEdge]; rw [dite_eq_left ⟨rfl, hnx⟩]
          refine hmat_edge ⟨p, hp_lt⟩ ⟨base + (loc.val + 1),
            hsq_lt_r (reg, sq) hrs_all _ ((hmem_sqIco sq _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hnx _⟩)⟩ 3 2 ?_
          dsimp only [exactMatchFun]; rw [hpar]
          have hb_eq : (if η then 6 else 0) = b := rfl
          simp only [hb_eq, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          have hm12 : (b + 4 * p + 3 - b) % 12 = 7 := by omega
          have hd12 : (b + 4 * p + 3 - b) / 12 = p / 3 := by omega
          rw [hm12, hd12]; change b + 12 * (p / 3) + 10 = _; dsimp only [p]; omega
      · -- Region 1: `[3*t, 3*t + 2*h)` (diamond pairs)
        rw [hreg1] at hdesc' hreg_range
        have hp_dia := mem_Ico.mp hreg_range
        simp only [bulkDescs, Fin.val_one, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hdesc'
        rcases hdesc' with rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]; exact hcyc_edge ⟨p, hp_lt⟩ 0 1 rfl
        · dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]; exact hcyc_edge ⟨p, hp_lt⟩ 1 2 rfl
        · dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]; exact hcyc_edge ⟨p, hp_lt⟩ 2 3 rfl
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmask
          have hnx := hloc_next_of_nend hmask.2
          dsimp only [mkBulkEdge]; rw [dite_eq_left ⟨rfl, hnx⟩]; exact hcyc_next loc hnx
        · dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]
          refine hmat_edge ⟨p, hp_lt⟩ ⟨p, hp_lt⟩ 0 2 ?_
          dsimp only [exactMatchFun]; rw [hpar]
          have hb_eq : (if η then 6 else 0) = b := rfl
          simp only [hb_eq, Fin.val_zero, Fin.val_two]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          have hm4 : (b + 4 * p + 0 - b - 12 * t) % 4 = 0 := by omega
          have hd4 : (b + 4 * p + 0 - b - 12 * t) / 4 = p - 3 * t := by omega
          rw [hm4, hd4]; norm_num; omega
        · dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]
          refine hmat_edge ⟨p, hp_lt⟩ ⟨p, hp_lt⟩ 1 3 ?_
          dsimp only [exactMatchFun]; rw [hpar]
          have hb_eq : (if η then 6 else 0) = b := rfl
          simp only [hb_eq, Fin.val_one, show (3 : Fin 4).val = 3 from rfl]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          have hm4 : (b + 4 * p + 1 - b - 12 * t) % 4 = 1 := by omega
          have hd4 : (b + 4 * p + 1 - b - 12 * t) / 4 = p - 3 * t := by omega
          rw [hm4, hd4]; norm_num; omega
      · -- Region 2: `[3*t + 2*h, r)` (suffix)
        rw [hreg2] at hdesc' hreg_range
        have hp_suf := mem_Ico.mp hreg_range
        simp only [bulkDescs, Fin.val_two, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hdesc'
        rcases hdesc' with rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]; exact hcyc_edge ⟨p, hp_lt⟩ 0 1 rfl
        · dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]; exact hcyc_edge ⟨p, hp_lt⟩ 1 2 rfl
        · dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp)]; exact hcyc_edge ⟨p, hp_lt⟩ 2 3 rfl
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmask
          have hnx := hloc_next_of_nend hmask.2
          dsimp only [mkBulkEdge]; rw [dite_eq_left ⟨rfl, hnx⟩]; exact hcyc_next loc hnx
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmask
          have hnx := hloc_next_of_nend hmask.2
          have hp1_lt : base + (loc.val + 1) < r :=
            hsq_lt_r (reg, sq) hrs_all _ ((hmem_sqIco sq _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hnx _⟩)
          dsimp only [mkBulkEdge]; rw [dite_eq_left ⟨rfl, hnx⟩]
          refine hmat_edge ⟨p, hp_lt⟩ ⟨base + (loc.val + 1), hp1_lt⟩ 0 1 ?_
          dsimp only [exactMatchFun]; rw [hpar]
          have hb_eq : (if η then 6 else 0) = b := rfl
          simp only [hb_eq, Fin.val_zero, Fin.val_one]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          have hm4 : (b + 4 * p + 0 - b - 12 * t - 8 * h) % 4 = 0 := by omega
          have hd4 : (b + 4 * p + 0 - b - 12 * t - 8 * h) / 4 = p - 3 * t - 2 * h := by omega
          have hlt_s : p - 3 * t - 2 * h + 1 < s := by dsimp only [p]; omega
          rw [hm4, hd4, ite_eq_left rfl, Nat.mod_eq_of_lt hlt_s]; dsimp only [p]; omega
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmask
          have hnx := hloc_next_of_nend hmask.2
          have hp1_lt : base + (loc.val + 1) < r :=
            hsq_lt_r (reg, sq) hrs_all _ ((hmem_sqIco sq _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hnx _⟩)
          dsimp only [mkBulkEdge]; rw [dite_eq_left ⟨rfl, hnx⟩]
          refine hmat_edge ⟨p, hp_lt⟩ ⟨base + (loc.val + 1), hp1_lt⟩ 2 3 ?_
          dsimp only [exactMatchFun]; rw [hpar]
          have hb_eq : (if η then 6 else 0) = b := rfl
          simp only [hb_eq, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          have hm4 : (b + 4 * p + 2 - b - 12 * t - 8 * h) % 4 = 2 := by omega
          have hd4 : (b + 4 * p + 2 - b - 12 * t - 8 * h) / 4 = p - 3 * t - 2 * h := by omega
          have hlt_s : p - 3 * t - 2 * h + 1 < s := by dsimp only [p]; omega
          rw [hm4, hd4, ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_left rfl, Nat.mod_eq_of_lt hlt_s]; dsimp only [p]; omega
    -- Now collect the bulk edge multiset/finset: every active `(rs, idx, loc)` maps injectively to `G_hi`!
    let BulkIdx := Σ (rs : {x // x ∈ S_big}),
      Fin (bulkDescs rs.val.1 rs.val.2.1.val rs.val.2.2.val
        (f3Of rs.val.2.1.val (mem_filter.mp rs.property).2)
        (isEndOf rs.val.2.1.val (mem_filter.mp rs.property).2)).length ×
      Fin (4 ^ rs.val.2.1.val * 4 ^ rs.val.2.1.val)
    let isAct (x : BulkIdx) : Bool :=
      let rs := x.1.val
      let hj := (mem_filter.mp x.1.property).2
      let desc := (bulkDescs rs.1 rs.2.1.val rs.2.2.val (f3Of rs.2.1.val hj) (isEndOf rs.2.1.val hj)).get x.2.1
      desc.2.2.2 ((ffOf rs.2.1.val hj).order x.2.2).1
    let toEdge (x : BulkIdx) : Finset (Vertex r η) :=
      let rs := x.1.val
      let hj := (mem_filter.mp x.1.property).2
      let desc := (bulkDescs rs.1 rs.2.1.val rs.2.2.val (f3Of rs.2.1.val hj) (isEndOf rs.2.1.val hj)).get x.2.1
      mkBulkEdge rs x.1.property desc x.2.2
    have htoEdge_inj : ∀ x₁ x₂ : BulkIdx, isAct x₁ = true → isAct x₂ = true →
        toEdge x₁ = toEdge x₂ → x₁ = x₂ := by
      intro ⟨⟨rs₁, hrs₁⟩, ⟨i₁, loc₁⟩⟩ ⟨⟨rs₂, hrs₂⟩, ⟨i₂, loc₂⟩⟩ ha₁ ha₂ heq
      have hj₁ := (mem_filter.mp hrs₁).2
      have hj₂ := (mem_filter.mp hrs₂).2
      set d₁ := (bulkDescs rs₁.1 rs₁.2.1.val rs₁.2.2.val (f3Of _ hj₁) (isEndOf _ hj₁)).get i₁
      set d₂ := (bulkDescs rs₂.1 rs₂.2.1.val rs₂.2.2.val (f3Of _ hj₂) (isEndOf _ hj₂)).get i₂
      -- Extract the two endpoints `(p₁, c₁), (p₁', c₁')` and `(p₂, c₂), (p₂', c₂')`
      -- Every `desc` in `bulkDescs` has either `isNext = false ∧ c₁ < c₂` or `isNext = true` (so `p₁ < p₁'`)!
      have hdesc_ord : ∀ (reg : Fin 3) (j q : ℕ) f3 ie (i : Fin (bulkDescs reg j q f3 ie).length),
          let d := (bulkDescs reg j q f3 ie).get i
          (d.2.2.1 = false → d.1.val < d.2.1.val) := by
        intro reg j q f3 ie i
        fin_cases reg <;> (fin_cases i <;> simp [bulkDescs])
      have hdesc_inj : ∀ (reg : Fin 3) (j q : ℕ) f3 ie (i a : Fin (bulkDescs reg j q f3 ie).length),
          let di := (bulkDescs reg j q f3 ie).get i
          let da := (bulkDescs reg j q f3 ie).get a
          di.1 = da.1 → di.2.1 = da.2.1 → di.2.2.1 = da.2.2.1 → i = a := by
        intro reg j q f3 ie i a
        fin_cases reg <;> (fin_cases i <;> fin_cases a <;> simp [bulkDescs])
      have hnx_of_act : ∀ (rs : Fin 3 × SqTy) (hrs : rs ∈ S_big)
          (i : Fin (bulkDescs rs.1 rs.2.1.val rs.2.2.val (f3Of _ (mem_filter.mp hrs).2) (isEndOf _ (mem_filter.mp hrs).2)).length)
          (loc : Fin (4 ^ rs.2.1.val * 4 ^ rs.2.1.val)),
          ((bulkDescs rs.1 rs.2.1.val rs.2.2.val (f3Of _ (mem_filter.mp hrs).2) (isEndOf _ (mem_filter.mp hrs).2)).get i).2.2.2
            ((ffOf _ (mem_filter.mp hrs).2).order loc).1 = true →
          ((bulkDescs rs.1 rs.2.1.val rs.2.2.val (f3Of _ (mem_filter.mp hrs).2) (isEndOf _ (mem_filter.mp hrs).2)).get i).2.2.1 = true →
          loc.val + 1 < 4 ^ rs.2.1.val * 4 ^ rs.2.1.val := by
        intro ⟨reg, sq⟩ hrs i loc hact _
        have hj := (mem_filter.mp hrs).2
        have hloc_nz : loc.val < 4 ^ sq.1.val * (4 ^ sq.1.val - 1) := by
          by_contra hge
          have ha0 : ((ffOf _ hj).order loc).1.val = 0 := ((ffOf _ hj).zero_row_iff loc).mpr (Nat.le_of_not_lt hge)
          exact (bulkDescs_mask_props reg sq.1.val sq.2.val _ _ _ (List.get_mem _ i) _ hact).1 ha0
        have h4ge2 : 2 ≤ 4 ^ sq.1.val := by
          calc 2 ≤ 4 ^ 1 := by norm_num
            _ ≤ 4 ^ sq.1.val := Nat.pow_le_pow_right (by norm_num) hj
        have hmul : 4 ^ sq.1.val * (4 ^ sq.1.val - 1) + 4 ^ sq.1.val = 4 ^ sq.1.val * 4 ^ sq.1.val := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
        calc loc.val + 1 ≤ 4 ^ sq.1.val * (4 ^ sq.1.val - 1) := hloc_nz
          _ < 4 ^ sq.1.val * (4 ^ sq.1.val - 1) + 4 ^ sq.1.val := by omega
          _ = 4 ^ sq.1.val * 4 ^ sq.1.val := hmul
      let S₁ := 4 ^ rs₁.2.1.val * 4 ^ rs₁.2.1.val
      let S₂ := 4 ^ rs₂.2.1.val * 4 ^ rs₂.2.1.val
      let p₁ : Fin r := ⟨rs₁.2.2.val * S₁ + loc₁.val, hsq_lt_r rs₁ (mem_filter.mp hrs₁).1 _
        ((hmem_sqIco rs₁.2 _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left loc₁.isLt _⟩)⟩
      let p₂ : Fin r := ⟨rs₂.2.2.val * S₂ + loc₂.val, hsq_lt_r rs₂ (mem_filter.mp hrs₂).1 _
        ((hmem_sqIco rs₂.2 _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left loc₂.isLt _⟩)⟩
      let p₁' : Fin r := if h : d₁.2.2.1 ∧ loc₁.val + 1 < S₁ then
          ⟨rs₁.2.2.val * S₁ + (loc₁.val + 1), hsq_lt_r rs₁ (mem_filter.mp hrs₁).1 _
            ((hmem_sqIco rs₁.2 _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left h.2 _⟩)⟩ else p₁
      let p₂' : Fin r := if h : d₂.2.2.1 ∧ loc₂.val + 1 < S₂ then
          ⟨rs₂.2.2.val * S₂ + (loc₂.val + 1), hsq_lt_r rs₂ (mem_filter.mp hrs₂).1 _
            ((hmem_sqIco rs₂.2 _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left h.2 _⟩)⟩ else p₂
      have hp1_le : p₁.val ≤ p₁'.val := by dsimp only [p₁', p₁]; split_ifs <;> dsimp only <;> omega
      have hp2_le : p₂.val ≤ p₂'.val := by dsimp only [p₂', p₂]; split_ifs <;> dsimp only <;> omega
      have hp1_eq_iff : p₁'.val = p₁.val + (if d₁.2.2.1 then 1 else 0) := by
        cases hd1 : d₁.2.2.1
        · simp [p₁', hd1]
        · have hnx := hnx_of_act rs₁ hrs₁ i₁ loc₁ ha₁ hd1
          dsimp only [p₁', p₁]; rw [dite_eq_left ⟨hd1, hnx⟩]; simp only [ite_true]; omega
      have hp2_eq_iff : p₂'.val = p₂.val + (if d₂.2.2.1 then 1 else 0) := by
        cases hd2 : d₂.2.2.1
        · simp [p₂', hd2]
        · have hnx := hnx_of_act rs₂ hrs₂ i₂ loc₂ ha₂ hd2
          dsimp only [p₂', p₂]; rw [dite_eq_left ⟨hd2, hnx⟩]; simp only [ite_true]; omega
      have heq_set : ({.inl (π p₁, d₁.1), .inl (π p₁', d₁.2.1)} : Finset (Vertex r η)) =
          {.inl (π p₂, d₂.1), .inl (π p₂', d₂.2.1)} := heq
      have hmem1 : (Sum.inl (π p₁, d₁.1) : Vertex r η) ∈ ({.inl (π p₂, d₂.1), .inl (π p₂', d₂.2.1)} : Finset (Vertex r η)) := by
        rw [← heq_set]; exact mem_insert_self _ _
      have hmem2 : (Sum.inl (π p₁', d₁.2.1) : Vertex r η) ∈ ({.inl (π p₂, d₂.1), .inl (π p₂', d₂.2.1)} : Finset (Vertex r η)) := by
        rw [← heq_set]; exact mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at hmem1 hmem2
      have hpair_eq : p₁ = p₂ ∧ p₁' = p₂' ∧ d₁.1 = d₂.1 ∧ d₁.2.1 = d₂.2.1 := by
        rcases hmem1 with ⟨h11, hc11⟩ | ⟨h12, hc12⟩
        · have hp12 : p₁ = p₂ := π.injective h11
          rcases hmem2 with ⟨h21, hc21⟩ | ⟨h22, hc22⟩
          · have hp1'2 : p₁' = p₂ := π.injective h21
            exfalso
            have hp_eq : p₁'.val = p₁.val := by rw [hp1'2, hp12]
            have hf1 : d₁.2.2.1 = false := by
              cases h : d₁.2.2.1
              · rfl
              · rw [h] at hp1_eq_iff; simp only [ite_true] at hp1_eq_iff; omega
            have hlt : d₁.1.val < d₁.2.1.val := hdesc_ord rs₁.1 _ _ _ _ i₁ hf1
            have hc := congrArg Fin.val (hc11.trans hc21.symm)
            omega
          · exact ⟨hp12, π.injective h22, hc11, hc22⟩
        · have hp12' : p₁ = p₂' := π.injective h12
          rcases hmem2 with ⟨h21, hc21⟩ | ⟨h22, hc22⟩
          · have hp1'2 : p₁' = p₂ := π.injective h21
            exfalso
            have h1 := congrArg Fin.val hp12'
            have h2 := congrArg Fin.val hp1'2
            have hp_eq : p₁'.val = p₁.val := by omega
            have hp2_eq : p₂'.val = p₂.val := by omega
            have hf1 : d₁.2.2.1 = false := by
              cases h : d₁.2.2.1
              · rfl
              · rw [h] at hp1_eq_iff; simp only [ite_true] at hp1_eq_iff; omega
            have hf2 : d₂.2.2.1 = false := by
              cases h : d₂.2.2.1
              · rfl
              · rw [h] at hp2_eq_iff; simp only [ite_true] at hp2_eq_iff; omega
            have hlt1 : d₁.1.val < d₁.2.1.val := hdesc_ord rs₁.1 _ _ _ _ i₁ hf1
            have hlt2 : d₂.1.val < d₂.2.1.val := hdesc_ord rs₂.1 _ _ _ _ i₂ hf2
            have h1c := congrArg Fin.val hc12
            have h2c := congrArg Fin.val hc21
            omega
          · have hp1'2' : p₁' = p₂' := π.injective h22
            exfalso
            have hp_eq : p₁'.val = p₁.val := by rw [hp1'2', hp12']
            have hf1 : d₁.2.2.1 = false := by
              cases h : d₁.2.2.1
              · rfl
              · rw [h] at hp1_eq_iff; simp only [ite_true] at hp1_eq_iff; omega
            have hlt : d₁.1.val < d₁.2.1.val := hdesc_ord rs₁.1 _ _ _ _ i₁ hf1
            have hc := congrArg Fin.val (hc12.trans hc22.symm)
            omega
      obtain ⟨hp12, hp12', hc1, hc2⟩ := hpair_eq
      have hrs_eq : rs₁ = rs₂ := by
        have h1 := hsqOf_uniq p₁ rs₁ (mem_filter.mp hrs₁).1
          ((hmem_sqIco rs₁.2 _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left loc₁.isLt _⟩)
        have h2 := hsqOf_uniq p₂ rs₂ (mem_filter.mp hrs₂).1
          ((hmem_sqIco rs₂.2 _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left loc₂.isLt _⟩)
        rw [hp12] at h1; exact h1.symm.trans h2
      subst hrs_eq
      have hloc_eq : loc₁ = loc₂ := Fin.ext (by
        have hv := congrArg Fin.val hp12; dsimp only [p₁, p₂, S₁, S₂] at hv; exact Nat.add_left_cancel hv)
      have hnx_eq : d₁.2.2.1 = d₂.2.2.1 := by
        have hv1 := congrArg Fin.val hp12
        have hv2 := congrArg Fin.val hp12'
        cases h1 : d₁.2.2.1 <;> cases h2 : d₂.2.2.1
        · rfl
        · rw [h1] at hp1_eq_iff; rw [h2] at hp2_eq_iff; simp only [Bool.false_eq_true, ite_false, ite_true] at hp1_eq_iff hp2_eq_iff; omega
        · rw [h1] at hp1_eq_iff; rw [h2] at hp2_eq_iff; simp only [Bool.false_eq_true, ite_false, ite_true] at hp1_eq_iff hp2_eq_iff; omega
        · rfl
      have hi_eq : i₁ = i₂ := hdesc_inj rs₁.1 _ _ _ _ i₁ i₂ hc1 hc2 hnx_eq
      subst hloc_eq; subst hi_eq; rfl
    let actIdx : Finset BulkIdx := univ.filter fun x => isAct x = true
    let E_bulk : Finset (Finset (Vertex r η)) := actIdx.image toEdge
    have hE_bulk_sub : E_bulk ⊆ G_hi := by
      intro ed hed
      rcases mem_image.mp hed with ⟨x, hx, rfl⟩
      exact hbulk_mem_G x.1.val x.1.property x.2.2 _ (List.get_mem _ _) (mem_filter.mp hx).2
    let E_disp : Finset (Finset (Vertex r η)) := E_bulk.filter fun ed => ∃ v ∈ ed, cell v ≠ qCell v
    let E_rem : Finset (Finset (Vertex r η)) := G_hi \ E_bulk
    -- Bound `E_disp.card ≤ 48 * 4^m`
    have hE_disp_card : E_disp.card ≤ 48 * 4 ^ m := by
      let dispBlk : Finset (Fin r) := univ.filter fun p : Fin r => cell (.inl (p, 0)) ≠ quadOrder m ⟨p.val, by omega⟩
      let dispV : Finset (Vertex r η) := (dispBlk ×ˢ (univ : Finset (Fin 4))).image Sum.inl
      have hdispV_card : dispV.card ≤ 16 * 4 ^ m := by
        calc dispV.card ≤ (dispBlk ×ˢ (univ : Finset (Fin 4))).card := card_image_le
          _ = dispBlk.card * 4 := by rw [card_product, card_univ, Fintype.card_fin]
          _ ≤ 4 * 4 ^ m * 4 := Nat.mul_le_mul_right 4 hcell_disp
          _ = 16 * 4 ^ m := by ring
      have hsub : E_disp ⊆ dispV.biUnion fun v => G_hi.filter fun ed => v ∈ ed := by
        intro ed hed
        obtain ⟨hbul, v, hve, hne⟩ := mem_filter.mp hed
        have hv_disp : v ∈ dispV := by
          cases v with
          | inl pc =>
            refine mem_image.mpr ⟨pc, mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩, rfl⟩
            simpa only [hcell_blk pc.1 pc.2, qCell] using hne
          | inr k => exact (hne rfl).elim
        exact mem_biUnion.mpr ⟨v, hv_disp, mem_filter.mpr ⟨hE_bulk_sub hbul, hve⟩⟩
      calc E_disp.card
          ≤ (dispV.biUnion fun v => G_hi.filter fun ed => v ∈ ed).card := card_le_card hsub
        _ ≤ ∑ v ∈ dispV, #{ed ∈ G_hi | v ∈ ed} := card_biUnion_le
        _ = ∑ _v ∈ dispV, 3 := Finset.sum_congr rfl fun v _ => hprops.2.2.2.1 v
        _ = dispV.card * 3 := by simp
        _ ≤ 16 * 4 ^ m * 3 := Nat.mul_le_mul_right 3 hdispV_card
        _ = 48 * 4 ^ m := by ring
    -- Bound `E_rem.card ≤ 4500 * 4^m`
    have hE_rem_card : E_rem.card ≤ 4500 * 4 ^ m := by
      -- Boundary blocks: unit squares (`j = 0`), plus zero-row and run-end blocks in `S_big`
      let unitBlk : Finset (Fin r) := univ.filter fun p : Fin r => (sqOf p).2.1.val = 0
      let sqBdryBlk : Finset (Fin r) := univ.filter fun p : Fin r =>
        let rs := sqOf p
        1 ≤ rs.2.1.val ∧
        let loc := p.val - rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val)
        let Mj := 4 ^ rs.2.1.val - 1
        4 ^ rs.2.1.val * Mj ≤ loc ∨ loc % Mj + 1 = Mj
      let bdryBlk : Finset (Fin r) := unitBlk ∪ sqBdryBlk
      let bdryV : Finset (Vertex r η) :=
        ((bdryBlk ×ˢ (univ : Finset (Fin 4))).image (fun pc => Sum.inl (π pc.1, pc.2))) ∪
        (univ.image Sum.inr)
      have hunit_card : unitBlk.card ≤ 90 := by
        have hinj : Set.InjOn (fun p : Fin r => sqOf p) (unitBlk : Set (Fin r)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          dsimp only at heq
          have hj1 : (sqOf p₁).2.1.val = 0 := (mem_filter.mp hp₁).2
          have hm1 := (hmem_sqIco (sqOf p₁).2 p₁.val).mp (hsqOf_spec p₁).2
          have hm2 := (hmem_sqIco (sqOf p₂).2 p₂.val).mp (hsqOf_spec p₂).2
          rw [← heq] at hm2
          simp only [hj1, pow_zero, mul_one] at hm1 hm2
          exact Fin.ext (by omega)
        have hsub : unitBlk.image sqOf ⊆ {rs ∈ allSqs | rs.2.1 = ⟨0, by omega⟩} := by
          intro rs hrs
          rcases mem_image.mp hrs with ⟨p, hp, rfl⟩
          exact mem_filter.mpr ⟨(hsqOf_spec p).1, Fin.ext (mem_filter.mp hp).2⟩
        calc unitBlk.card = (unitBlk.image sqOf).card := (card_image_of_injOn hinj).symm
          _ ≤ #{rs ∈ allSqs | rs.2.1 = ⟨0, by omega⟩} := card_le_card hsub
          _ ≤ 90 := hall_cnt ⟨0, by omega⟩
      have hsqBdry_card : sqBdryBlk.card ≤ 360 * 4 ^ m := by
        have hsub : sqBdryBlk ⊆ S_big.biUnion fun rs =>
            univ.filter fun p : Fin r =>
              sqOf p = rs ∧
              let loc := p.val - rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val)
              let Mj := 4 ^ rs.2.1.val - 1
              4 ^ rs.2.1.val * Mj ≤ loc ∨ loc % Mj + 1 = Mj := by
          intro p hp
          obtain ⟨_, hj, hcond⟩ := mem_filter.mp hp
          exact mem_biUnion.mpr ⟨sqOf p, mem_filter.mpr ⟨(hsqOf_spec p).1, hj⟩,
            mem_filter.mpr ⟨mem_univ _, rfl, hcond⟩⟩
        have hper_sq : ∀ rs ∈ S_big,
            #{p : Fin r | sqOf p = rs ∧
              let loc := p.val - rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val)
              let Mj := 4 ^ rs.2.1.val - 1
              4 ^ rs.2.1.val * Mj ≤ loc ∨ loc % Mj + 1 = Mj} ≤ 2 * 4 ^ rs.2.1.val := by
          intro rs hrs
          set j := rs.2.1.val
          have hj1 : 1 ≤ j := (mem_filter.mp hrs).2
          set L := 4 ^ j
          set Mj := L - 1
          have hL4 : 4 ≤ L := by
            calc 4 = 4 ^ 1 := by norm_num
              _ ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
          have hMj_pos : 0 < Mj := by omega
          have hLM : L * Mj + L = L * L := by
            calc L * Mj + L = L * (Mj + 1) := by ring
              _ = L * L := by rw [show Mj + 1 = L by omega]
          let S_z := univ.filter fun p : Fin r => sqOf p = rs ∧ L * Mj ≤ p.val - rs.2.2.val * (L * L)
          let S_e := univ.filter fun p : Fin r => sqOf p = rs ∧
            p.val - rs.2.2.val * (L * L) < L * Mj ∧ (p.val - rs.2.2.val * (L * L)) % Mj + 1 = Mj
          have hsub' : (univ.filter fun p : Fin r => sqOf p = rs ∧
              (L * Mj ≤ p.val - rs.2.2.val * (L * L) ∨ (p.val - rs.2.2.val * (L * L)) % Mj + 1 = Mj)) ⊆
              S_z ∪ S_e := by
            intro p hp
            obtain ⟨_, hsq, h1 | h2⟩ := mem_filter.mp hp
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hsq, h1⟩)
            · by_cases hlt : p.val - rs.2.2.val * (L * L) < L * Mj
              · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hsq, hlt, h2⟩)
              · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hsq, by omega⟩)
          have hL_eq : 4 ^ rs.2.1.val = L := rfl
          have hSz_le : S_z.card ≤ L := by
            let f (p : Fin r) : ℕ := p.val - rs.2.2.val * (L * L) - L * Mj
            have hinj : Set.InjOn f (S_z : Set (Fin r)) := by
              intro p₁ hp₁ p₂ hp₂ heq
              have h1 := (mem_filter.mp hp₁).2; have h2 := (mem_filter.mp hp₂).2
              have h1s := (hsqOf_spec p₁).2; rw [h1.1] at h1s
              have h2s := (hsqOf_spec p₂).2; rw [h2.1] at h2s
              have hm1 := (hmem_sqIco rs.2 p₁.val).mp h1s; rw [hL_eq] at hm1
              have hm2 := (hmem_sqIco rs.2 p₂.val).mp h2s; rw [hL_eq] at hm2
              dsimp only [f] at heq; exact Fin.ext (by omega)
            have himg : S_z.image f ⊆ range L := by
              intro x hx
              rcases mem_image.mp hx with ⟨p, hp, rfl⟩
              have h1 := (mem_filter.mp hp).2
              have h1s := (hsqOf_spec p).2; rw [h1.1] at h1s
              have hm1 := (hmem_sqIco rs.2 p.val).mp h1s; rw [hL_eq] at hm1
              exact mem_range.mpr (by dsimp only [f]; omega)
            calc S_z.card = (S_z.image f).card := (card_image_of_injOn hinj).symm
              _ ≤ (range L).card := card_le_card himg
              _ = L := card_range L
          have hSe_le : S_e.card ≤ L := by
            let f (p : Fin r) : ℕ := (p.val - rs.2.2.val * (L * L)) / Mj
            have hinj : Set.InjOn f (S_e : Set (Fin r)) := by
              intro p₁ hp₁ p₂ hp₂ heq
              have h1 := (mem_filter.mp hp₁).2; have h2 := (mem_filter.mp hp₂).2
              have h1s := (hsqOf_spec p₁).2; rw [h1.1] at h1s
              have h2s := (hsqOf_spec p₂).2; rw [h2.1] at h2s
              have hm1 := (hmem_sqIco rs.2 p₁.val).mp h1s
              have hm2 := (hmem_sqIco rs.2 p₂.val).mp h2s
              have hd1 := Nat.div_add_mod (p₁.val - rs.2.2.val * (L * L)) Mj
              have hd2 := Nat.div_add_mod (p₂.val - rs.2.2.val * (L * L)) Mj
              dsimp only [f] at heq
              have hm_eq : (p₁.val - rs.2.2.val * (L * L)) % Mj = (p₂.val - rs.2.2.val * (L * L)) % Mj := by omega
              have hsub_eq : p₁.val - rs.2.2.val * (L * L) = p₂.val - rs.2.2.val * (L * L) := by
                rw [← hd1, ← hd2, heq, hm_eq]
              exact Fin.ext (by omega)
            have himg : S_e.image f ⊆ range L := by
              intro x hx
              rcases mem_image.mp hx with ⟨p, hp, rfl⟩
              have h1 := (mem_filter.mp hp).2
              exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hMj_pos).mpr h1.2.1)
            calc S_e.card = (S_e.image f).card := (card_image_of_injOn hinj).symm
              _ ≤ (range L).card := card_le_card himg
              _ = L := card_range L
          calc _ ≤ (S_z ∪ S_e).card := card_le_card hsub'
            _ ≤ S_z.card + S_e.card := card_union_le _ _
            _ ≤ 2 * L := by omega
        calc sqBdryBlk.card
            ≤ ∑ rs ∈ S_big, 2 * 4 ^ rs.2.1.val :=
              (card_le_card hsub).trans (card_biUnion_le.trans (Finset.sum_le_sum hper_sq))
          _ = ∑ j ∈ Icc 1 m, ∑ rs ∈ S_big.filter (fun rs => rs.2.1.val = j), 2 * 4 ^ rs.2.1.val := by
              rw [← Finset.sum_biUnion]
              · congr 1; ext rs
                simp only [mem_biUnion, mem_Icc, mem_filter, S_big]
                constructor
                · intro ⟨ha, hj⟩; exact ⟨rs.2.1.val, ⟨hj, by omega⟩, ⟨ha, hj⟩, rfl⟩
                · rintro ⟨_, _, ⟨ha, hj⟩, _⟩; exact ⟨ha, hj⟩
              · intro j₁ _ j₂ _ hne
                exact disjoint_left.mpr fun rs h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
          _ ≤ ∑ j ∈ Icc 1 m, 90 * (2 * 4 ^ j) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj_lt : j < m + 1 := by have := (mem_Icc.mp hj).2; omega
              calc ∑ rs ∈ S_big.filter (fun rs => rs.2.1.val = j), 2 * 4 ^ rs.2.1.val
                  = ∑ _rs ∈ S_big.filter (fun rs => rs.2.1.val = j), 2 * 4 ^ j :=
                    Finset.sum_congr rfl fun rs hrs => by rw [(mem_filter.mp hrs).2]
                _ = #{rs ∈ S_big | rs.2.1.val = j} * (2 * 4 ^ j) := by simp
                _ ≤ 90 * (2 * 4 ^ j) := by
                    apply Nat.mul_le_mul_right
                    calc #{rs ∈ S_big | rs.2.1.val = j}
                        ≤ #{rs ∈ allSqs | rs.2.1 = ⟨j, hj_lt⟩} := card_le_card fun rs hrs => by
                          obtain ⟨hbig, hjeq⟩ := mem_filter.mp hrs
                          exact mem_filter.mpr ⟨(mem_filter.mp hbig).1, Fin.ext hjeq⟩
                      _ ≤ 90 := hall_cnt ⟨j, hj_lt⟩
          _ = 180 * ∑ j ∈ Icc 1 m, 4 ^ j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ 180 * (2 * 4 ^ m) := Nat.mul_le_mul_left 180 (sum_four_pow_le m)
          _ = 360 * 4 ^ m := by ring
      have hbdryV_card : bdryV.card ≤ 1500 * 4 ^ m := by
        have h4m : 16 ≤ 4 ^ m := by
          calc 16 = 4 ^ 2 := by norm_num
            _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
        calc bdryV.card
            ≤ (bdryBlk ×ˢ (univ : Finset (Fin 4))).card + (univ : Finset (Fin b)).card :=
              (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
          _ ≤ (unitBlk.card + sqBdryBlk.card) * 4 + 6 := by
              rw [card_product, card_univ, Fintype.card_fin, card_univ, Fintype.card_fin]
              have h1 : bdryBlk.card ≤ unitBlk.card + sqBdryBlk.card := card_union_le unitBlk sqBdryBlk
              have hb6 : b ≤ 6 := by dsimp only [b]; cases η <;> simp
              omega
          _ ≤ (90 + 360 * 4 ^ m) * 4 + 6 := by omega
          _ ≤ 1500 * 4 ^ m := by omega
      -- Every edge in `E_rem = G_hi \ E_bulk` is incident to some vertex in `bdryV`!
      have hrem_inc : E_rem ⊆ bdryV.biUnion fun v => G_hi.filter fun ed => v ∈ ed := by
        intro ed hed
        obtain ⟨hedG, hedNot⟩ := mem_sdiff.mp hed
        by_contra hnot
        have hno_bdry : ∀ v ∈ ed, v ∉ bdryV := fun v hve hvb =>
          hnot (mem_biUnion.mpr ⟨v, hvb, mem_filter.mpr ⟨hedG, hve⟩⟩)
        have hnot_extra : ∀ i : Fin n, pos i ∈ ed → b ≤ i.val := by
          intro i hi
          by_contra hlt
          have hvinr : pos i = .inr ⟨i.val, by omega⟩ := by
            dsimp only [pos, Equiv.trans_apply, canonPos, Equiv.coe_fn_mk]
            rw [dite_eq_left (by dsimp only [b] at hlt; omega : i.val < if η then 6 else 0)]
            rfl
          exact hno_bdry (pos i) hi (mem_union_right _ (by rw [hvinr]; exact mem_image_of_mem _ (mem_univ _)))
        have hgood_blk : ∀ (p : Fin r) (c : Fin 4), .inl (π p, c) ∈ ed →
            let rs := sqOf p
            1 ≤ rs.2.1.val ∧
            let S := 4 ^ rs.2.1.val * 4 ^ rs.2.1.val
            let loc := p.val - rs.2.2.val * S
            let Mj := 4 ^ rs.2.1.val - 1
            loc < 4 ^ rs.2.1.val * Mj ∧ loc % Mj + 1 < Mj := by
          intro p c hmem
          have hnb : p ∉ bdryBlk := fun hpb =>
            hno_bdry (.inl (π p, c)) hmem
              (mem_union_left _ (mem_image.mpr ⟨(p, c), mem_product.mpr ⟨hpb, mem_univ _⟩, rfl⟩))
          have hnu : p ∉ unitBlk := fun h => hnb (mem_union_left _ h)
          have hns : p ∉ sqBdryBlk := fun h => hnb (mem_union_right _ h)
          have hj1 : 1 ≤ (sqOf p).2.1.val := by
            by_contra h0; exact hnu (mem_filter.mpr ⟨mem_univ _, by omega⟩)
          have hnot_cond : ¬ (4 ^ (sqOf p).2.1.val * (4 ^ (sqOf p).2.1.val - 1) ≤
              p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val) ∨
              (p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val)) %
                (4 ^ (sqOf p).2.1.val - 1) + 1 = 4 ^ (sqOf p).2.1.val - 1) := fun h =>
            hns (mem_filter.mpr ⟨mem_univ _, hj1, h⟩)
          push Not at hnot_cond
          have hMj_pos : 0 < 4 ^ (sqOf p).2.1.val - 1 := by
            have : 4 ≤ 4 ^ (sqOf p).2.1.val := by
              calc 4 = 4 ^ 1 := by norm_num
                _ ≤ 4 ^ (sqOf p).2.1.val := Nat.pow_le_pow_right (by norm_num) hj1
            omega
          have hmod_lt := Nat.mod_lt (p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val)) hMj_pos
          exact ⟨hj1, hnot_cond.1, by omega⟩
        -- Helper to show `ed ∈ E_bulk` from a witness `(p, c₁, c₂, isNext)`
        have hin_bulk : ∀ (p : Fin r) (c₁ c₂ : Fin 4) (isNext : Bool)
            (hmem : .inl (π p, c₁) ∈ ed),
            (let rs := sqOf p
             have hj : 1 ≤ rs.2.1.val := (hgood_blk p c₁ hmem).1
             have hrs_big : rs ∈ S_big := mem_filter.mpr ⟨(hsqOf_spec p).1, hj⟩
             let S := 4 ^ rs.2.1.val * 4 ^ rs.2.1.val
             let loc : Fin S := ⟨p.val - rs.2.2.val * S, by
               have := (hmem_sqIco rs.2 p.val).mp (hsqOf_spec p).2; dsimp only [S] at this ⊢; omega⟩
             ∃ desc ∈ bulkDescs rs.1 rs.2.1.val rs.2.2.val (f3Of _ hj) (isEndOf _ hj),
               desc.1 = c₁ ∧ desc.2.1 = c₂ ∧ desc.2.2.1 = isNext ∧
               desc.2.2.2 ((ffOf _ hj).order loc).1 = true ∧
               mkBulkEdge rs hrs_big desc loc = ed) → False := by
          intro p c₁ c₂ isNext hmem hex
          have hj := (hgood_blk p c₁ hmem).1
          have hrs_big : sqOf p ∈ S_big := mem_filter.mpr ⟨(hsqOf_spec p).1, hj⟩
          let S := 4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val
          let loc : Fin S := ⟨p.val - (sqOf p).2.2.val * S, by
            have := (hmem_sqIco (sqOf p).2 p.val).mp (hsqOf_spec p).2; dsimp only [S] at this ⊢; omega⟩
          obtain ⟨desc, hdesc_mem, _, _, _, hact, hmk_eq⟩ := hex
          obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hdesc_mem
          apply hedNot
          refine mem_image.mpr ⟨⟨⟨sqOf p, hrs_big⟩, ⟨idx, loc⟩⟩,
            mem_filter.mpr ⟨mem_univ _, by dsimp only [isAct]; rw [hidx]; exact hact⟩, ?_⟩
          dsimp only [toEdge]; rw [hidx]; exact hmk_eq
        -- Helper: for a good block `p`, `nz = true` and `nzN = true`
        have hgood_masks : ∀ (p : Fin r) (c : Fin 4) (hmem : .inl (π p, c) ∈ ed),
            let rs := sqOf p
            let hj : 1 ≤ rs.2.1.val := (hgood_blk p c hmem).1
            let j := rs.2.1.val
            let S := 4 ^ j * 4 ^ j
            let loc : Fin S := ⟨p.val - rs.2.2.val * S, by
              have := (hmem_sqIco rs.2 p.val).mp (hsqOf_spec p).2; dsimp only [S, j] at this ⊢; omega⟩
            ((ffOf j hj).order loc).1.val ≠ 0 ∧
            isEndOf j hj ((ffOf j hj).order loc).1 = false ∧
            loc.val + 1 < S ∧
            (rs.2.2.val + (f3Of j hj ((ffOf j hj).order loc).1).val) % 3 = p.val % 3 := by
          intro p c hmem
          obtain ⟨hj, hlt1, hlt2⟩ := hgood_blk p c hmem
          set j := (sqOf p).2.1.val
          set S := 4 ^ j * 4 ^ j
          set loc : Fin S := ⟨p.val - (sqOf p).2.2.val * S, by
            have := (hmem_sqIco (sqOf p).2 p.val).mp (hsqOf_spec p).2; dsimp only [S, j] at this ⊢; omega⟩
          have hnz : ((ffOf j hj).order loc).1.val ≠ 0 := by
            intro h0; have := ((ffOf j hj).zero_row_iff loc).mp h0
            dsimp only [loc, S, j] at this hlt1 ⊢; omega
          have hnend : isEndOf j hj ((ffOf j hj).order loc).1 = false := by
            rw [Bool.eq_false_iff]; intro ht
            have := (hisEnd_spec j hj loc hlt1).mp ht
            dsimp only [loc, S, j] at this hlt2 ⊢; omega
          have hnx : loc.val + 1 < S := by
            have h4ge2 : 2 ≤ 4 ^ j := by
              calc 2 ≤ 4 ^ 1 := by norm_num
                _ ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hj
            have hmul : 4 ^ j * (4 ^ j - 1) + 4 ^ j = S := by
              dsimp only [S]; rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
            have hlt1' : loc.val < 4 ^ j * (4 ^ j - 1) := hlt1
            calc loc.val + 1 ≤ 4 ^ j * (4 ^ j - 1) := hlt1'
              _ < 4 ^ j * (4 ^ j - 1) + 4 ^ j := by omega
              _ = S := hmul
          have hmod3 : ((sqOf p).2.2.val + (f3Of j hj ((ffOf j hj).order loc).1).val) % 3 = p.val % 3 := by
            have hf3 := hf3_spec j hj loc hlt1
            have h16 : S % 3 = 1 := h16_mod3 j
            have hlo := ((hmem_sqIco (sqOf p).2 p.val).mp (hsqOf_spec p).2).1
            have hp_eq : p.val = (sqOf p).2.2.val * S + loc.val := by dsimp only [loc, S, j] at hlo ⊢; omega
            conv_rhs => rw [hp_eq, Nat.add_mod, Nat.mul_mod, h16, mul_one, Nat.mod_mod, ← hf3]
            rw [Nat.mod_add_mod]
          exact ⟨hnz, hnend, hnx, hmod3⟩
        -- Membership helpers for `bulkDescs` (avoids uninstantiated metavariables in `simp`)
        have hcyc_in : ∀ (reg : Fin 3) (j q : ℕ) f3 ie,
            (0, 1, false, fun a => decide (a.val ≠ 0)) ∈ bulkDescs reg j q f3 ie ∧
            (1, 2, false, fun a => decide (a.val ≠ 0)) ∈ bulkDescs reg j q f3 ie ∧
            (2, 3, false, fun a => decide (a.val ≠ 0)) ∈ bulkDescs reg j q f3 ie ∧
            (3, 0, true, fun a => decide (a.val ≠ 0) && !ie a) ∈ bulkDescs reg j q f3 ie := by
          intro reg j q f3 ie; fin_cases reg <;> simp [bulkDescs]
        have hreg0_in : ∀ (j q : ℕ) f3 ie,
            (0, 2, false, fun a => decide (a.val ≠ 0) && decide ((q + (f3 a).val) % 3 = 0)) ∈ bulkDescs 0 j q f3 ie ∧
            (1, 3, false, fun a => decide (a.val ≠ 0) && decide ((q + (f3 a).val) % 3 = 2)) ∈ bulkDescs 0 j q f3 ie ∧
            (1, 0, true, fun a => decide (a.val ≠ 0) && !ie a && decide ((q + (f3 a).val) % 3 = 0)) ∈ bulkDescs 0 j q f3 ie ∧
            (3, 1, true, fun a => decide (a.val ≠ 0) && !ie a && decide ((q + (f3 a).val) % 3 = 0)) ∈ bulkDescs 0 j q f3 ie ∧
            (2, 0, true, fun a => decide (a.val ≠ 0) && !ie a && decide ((q + (f3 a).val) % 3 = 1)) ∈ bulkDescs 0 j q f3 ie ∧
            (3, 2, true, fun a => decide (a.val ≠ 0) && !ie a && decide ((q + (f3 a).val) % 3 = 1)) ∈ bulkDescs 0 j q f3 ie := by
          intro j q f3 ie; simp [bulkDescs]
        have hreg1_in : ∀ (j q : ℕ) f3 ie,
            (0, 2, false, fun a => decide (a.val ≠ 0)) ∈ bulkDescs 1 j q f3 ie ∧
            (1, 3, false, fun a => decide (a.val ≠ 0)) ∈ bulkDescs 1 j q f3 ie := by
          intro j q f3 ie; simp [bulkDescs]
        have hreg2_in : ∀ (j q : ℕ) f3 ie,
            (0, 1, true, fun a => decide (a.val ≠ 0) && !ie a) ∈ bulkDescs 2 j q f3 ie ∧
            (2, 3, true, fun a => decide (a.val ≠ 0) && !ie a) ∈ bulkDescs 2 j q f3 ie := by
          intro j q f3 ie; simp [bulkDescs]
        -- Now case-split on `ed ∈ G_hi`: cycle edge vs matching edge!
        rcases mem_union.mp hedG with hcyc | hmat
        · rcases mem_image.mp hcyc with ⟨i, _, rfl⟩
          have hi_ge : b ≤ i.val := hnot_extra i (mem_insert_self _ _)
          let i1 : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
          have hi1_ge : b ≤ i1.val := hnot_extra i1 (mem_insert_of_mem (mem_singleton_self _))
          set p : Fin r := ⟨(i.val - b) / 4, by omega⟩
          set c : Fin 4 := ⟨(i.val - b) % 4, Nat.mod_lt _ (by omega)⟩
          have hpos_i : pos i = .inl (π p, c) := hpos_ord i p c (by dsimp only [p, c]; omega)
          have hmem_p : .inl (π p, c) ∈ cycleEdge pos i := by rw [← hpos_i]; exact mem_insert_self _ _
          obtain ⟨hnz, hnend, hnx, _⟩ := hgood_masks p c hmem_p
          dsimp only at hnx
          have hlo := ((hmem_sqIco (sqOf p).2 p.val).mp (hsqOf_spec p).2).1
          have hbase_loc : (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val) +
              (p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val)) = p.val := by omega
          have hp1_lt : p.val + 1 < r := hsq_lt_r (sqOf p) (hsqOf_spec p).1 (p.val + 1)
            ((hmem_sqIco (sqOf p).2 _).mpr ⟨by omega, by rw [← hbase_loc, Nat.add_assoc]; exact Nat.add_lt_add_left hnx _⟩)
          have hp_fin : ∀ hlt, (⟨(sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val) +
              (p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val)), hlt⟩ : Fin r) = p :=
            fun _ => Fin.ext hbase_loc
          have hp1_fin : ∀ hlt, (⟨(sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val) +
              ((p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val)) + 1), hlt⟩ : Fin r) =
              ⟨p.val + 1, hp1_lt⟩ := fun _ => Fin.ext (by dsimp only; rw [← Nat.add_assoc, hbase_loc])
          have hlt_n : i.val + 1 < n := by
            by_contra hwrap
            have hlast : i.val + 1 = n := by omega
            have hi1_0 : i1.val = 0 := by dsimp only [i1]; rw [hlast, Nat.mod_self]
            have hp_last : p.val + 1 = r := by dsimp only [p]; omega
            omega
          have hi1_val : i1.val = i.val + 1 := Nat.mod_eq_of_lt hlt_n
          have hdm := Nat.div_add_mod (i.val - b) 4
          have hc4 := c.isLt
          interval_cases hcv : c.val
          · have hc0 : c = 0 := Fin.ext hcv; rw [hc0] at hpos_i hmem_p
            have hpos_i1 : pos i1 = .inl (π p, 1) := hpos_ord i1 p 1 (by rw [hi1_val]; dsimp only [p, c] at hcv ⊢; omega)
            refine hin_bulk p 0 1 false hmem_p ⟨_, (hcyc_in _ _ _ _ _).1, rfl, rfl, rfl, by simp [hnz], ?_⟩
            dsimp only [mkBulkEdge, cycleEdge]; rw [dite_eq_right (by simp), hpos_i, hpos_i1, hp_fin]
          · have hc1 : c = 1 := Fin.ext hcv; rw [hc1] at hpos_i hmem_p
            have hpos_i1 : pos i1 = .inl (π p, 2) := hpos_ord i1 p 2 (by rw [hi1_val]; dsimp only [p, c] at hcv ⊢; omega)
            refine hin_bulk p 1 2 false hmem_p ⟨_, (hcyc_in _ _ _ _ _).2.1, rfl, rfl, rfl, by simp [hnz], ?_⟩
            dsimp only [mkBulkEdge, cycleEdge]; rw [dite_eq_right (by simp), hpos_i, hpos_i1, hp_fin]
          · have hc2 : c = 2 := Fin.ext hcv; rw [hc2] at hpos_i hmem_p
            have hpos_i1 : pos i1 = .inl (π p, 3) := hpos_ord i1 p 3 (by rw [hi1_val]; dsimp only [p, c] at hcv ⊢; omega)
            refine hin_bulk p 2 3 false hmem_p ⟨_, (hcyc_in _ _ _ _ _).2.2.1, rfl, rfl, rfl, by simp [hnz], ?_⟩
            dsimp only [mkBulkEdge, cycleEdge]; rw [dite_eq_right (by simp), hpos_i, hpos_i1, hp_fin]
          · have hc3 : c = 3 := Fin.ext hcv; rw [hc3] at hpos_i hmem_p
            have hpos_i1 : pos i1 = .inl (π ⟨p.val + 1, hp1_lt⟩, 0) :=
              hpos_ord i1 ⟨p.val + 1, hp1_lt⟩ 0 (by rw [hi1_val]; dsimp only [p, c] at hcv ⊢; omega)
            refine hin_bulk p 3 0 true hmem_p ⟨_, (hcyc_in _ _ _ _ _).2.2.2, rfl, rfl, rfl, by simp [hnz, hnend], ?_⟩
            dsimp only [mkBulkEdge, cycleEdge]; rw [hpos_i, hpos_i1, dite_eq_left ⟨rfl, hnx⟩, hp_fin, hp1_fin]
        · rcases mem_image.mp hmat with ⟨i, _, rfl⟩
          have hi_ge : b ≤ i.val := hnot_extra i (mem_insert_self _ _)
          have hmi_ge : b ≤ (M i).val := hnot_extra (M i) (mem_insert_of_mem (mem_singleton_self _))
          -- Pick the smaller endpoint `i₀ := min i (M i)` so `matchEdge pos M i = matchEdge pos M i₀`
          let i₀ : Fin n := if i.val ≤ (M i).val then i else M i
          have hmeq_edge : matchEdge pos M i = matchEdge pos M i₀ := by
            by_cases hle : i.val ≤ (M i).val
            · simp only [i₀, hle, ↓reduceIte]
            · simp only [i₀, hle, ↓reduceIte]; dsimp only [matchEdge, M]
              rw [(exactMatching_valid hr4 hD1).involution, pair_comm]
          have hi0_le : i₀.val < (M i₀).val := by
            have hne := (exactMatching_valid hr4 hD1).no_fix i
            have hne' : i.val ≠ (M i).val := fun h => hne (Fin.ext h.symm)
            by_cases hle : i.val ≤ (M i).val
            · simp only [i₀, hle, ↓reduceIte]; omega
            · simp only [i₀, hle, ↓reduceIte]
              have hinv : M (M i) = i := (exactMatching_valid hr4 hD1).involution i
              rw [hinv]; omega
          have hi0_ge : b ≤ i₀.val := by
            by_cases hle : i.val ≤ (M i).val
            · simp only [i₀, hle, ↓reduceIte]; exact hi_ge
            · simp only [i₀, hle, ↓reduceIte]; exact hmi_ge
          set p : Fin r := ⟨(i₀.val - b) / 4, by omega⟩
          set c : Fin 4 := ⟨(i₀.val - b) % 4, Nat.mod_lt _ (by omega)⟩
          have hpos_i0 : pos i₀ = .inl (π p, c) := hpos_ord i₀ p c (by dsimp only [p, c]; omega)
          have hmem_p : .inl (π p, c) ∈ matchEdge pos M i := by
            rw [hmeq_edge, ← hpos_i0]; exact mem_insert_self _ _
          obtain ⟨hnz, hnend, hnx, hmod3⟩ := hgood_masks p c hmem_p
          dsimp only at hnx
          have hlo := ((hmem_sqIco (sqOf p).2 p.val).mp (hsqOf_spec p).2).1
          have hbase_loc : (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val) +
              (p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val)) = p.val := by omega
          have hp1_lt : p.val + 1 < r := hsq_lt_r (sqOf p) (hsqOf_spec p).1 (p.val + 1)
            ((hmem_sqIco (sqOf p).2 _).mpr ⟨by omega, by rw [← hbase_loc, Nat.add_assoc]; exact Nat.add_lt_add_left hnx _⟩)
          have hp_fin : ∀ hlt, (⟨(sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val) +
              (p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val)), hlt⟩ : Fin r) = p :=
            fun _ => Fin.ext hbase_loc
          have hp1_fin : ∀ hlt, (⟨(sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val) +
              ((p.val - (sqOf p).2.2.val * (4 ^ (sqOf p).2.1.val * 4 ^ (sqOf p).2.1.val)) + 1), hlt⟩ : Fin r) =
              ⟨p.val + 1, hp1_lt⟩ := fun _ => Fin.ext (by dsimp only; rw [← Nat.add_assoc, hbase_loc])
          have hreg_range := hall_range (sqOf p) (hsqOf_spec p).1 (hsqOf_spec p).2
          have hmi0_val : (M i₀).val = exactMatchFun r η (d + 1) i₀.val := rfl
          have hi0_eq : i₀.val = b + 4 * p.val + c.val := by dsimp only [p, c]; omega
          have hb_eq : (if η then 6 else 0) = b := rfl
          -- Case-split on the region of `sqOf p`!
          have hreg3 : (sqOf p).1 = 0 ∨ (sqOf p).1 = 1 ∨ (sqOf p).1 = 2 := by
            have := (sqOf p).1.isLt; omega
          rcases hreg3 with hsq_reg | hsq_reg | hsq_reg
          · -- Region 0: `[0, 3*t)`
            have hp_tri : p.val < 3 * t := by
              rw [hsq_reg] at hreg_range; exact (mem_Ico.mp hreg_range).2
            dsimp only [exactMatchFun] at hmi0_val
            rw [hpar, ite_eq_right (show ¬ i₀.val < (if η then 6 else 0) by rw [hb_eq]; omega),
              ite_eq_left (show i₀.val - (if η then 6 else 0) < 12 * t by rw [hb_eq]; omega)] at hmi0_val
            change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + _ at hmi0_val
            have hm12_lt : (i₀.val - b) % 12 < 12 := Nat.mod_lt _ (by omega)
            have hd12 : (i₀.val - b) / 12 = p.val / 3 := by omega
            have hm12_eq : (i₀.val - b) % 12 = 4 * (p.val % 3) + c.val := by omega
            -- Only 6 cases of `(i₀.val - b) % 12` satisfy `i₀.val < (M i₀).val`: `0, 1, 3, 6, 7, 9`!
            interval_cases hm12 : (i₀.val - b) % 12
            · -- `0 ↔ 2`: `(p, 0) ↔ (p, 2)`
              change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 2 at hmi0_val
              have hc0 : c = 0 := Fin.ext (by omega); rw [hc0] at hpos_i0 hmem_p
              have hm3 : p.val % 3 = 0 := by omega
              have hmi0_pos : pos (M i₀) = .inl (π p, 2) :=
                hpos_ord (M i₀) p 2 (by rw [hmi0_val]; omega)
              refine hin_bulk p 0 2 false hmem_p ⟨_, by rw [hsq_reg]; exact (hreg0_in _ _ _ _).1,
                rfl, rfl, rfl, by simp [hnz, hmod3, hm3], ?_⟩
              dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp), hmeq_edge]; dsimp only [matchEdge]
              rw [hpos_i0, hmi0_pos, hp_fin]
            · -- `1 ↔ 4`: `(p, 1) ↔ (p + 1, 0)`
              change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 4 at hmi0_val
              have hc1 : c = 1 := Fin.ext (by omega); rw [hc1] at hpos_i0 hmem_p
              have hm3 : p.val % 3 = 0 := by omega
              have hmi0_pos : pos (M i₀) = .inl (π ⟨p.val + 1, hp1_lt⟩, 0) :=
                hpos_ord (M i₀) ⟨p.val + 1, hp1_lt⟩ 0 (by rw [hmi0_val]; dsimp only; omega)
              refine hin_bulk p 1 0 true hmem_p ⟨_, by rw [hsq_reg]; exact (hreg0_in _ _ _ _).2.2.1,
                rfl, rfl, rfl, by simp [hnz, hnend, hmod3, hm3], ?_⟩
              dsimp only [mkBulkEdge]; rw [hmeq_edge]; dsimp only [matchEdge]
              rw [hpos_i0, hmi0_pos, dite_eq_left ⟨rfl, hnx⟩, hp_fin, hp1_fin]
            · change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 0 at hmi0_val; omega
            · -- `3 ↔ 5`: `(p, 3) ↔ (p + 1, 1)`
              change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 5 at hmi0_val
              have hc3 : c = 3 := Fin.ext (by omega); rw [hc3] at hpos_i0 hmem_p
              have hm3 : p.val % 3 = 0 := by omega
              have hmi0_pos : pos (M i₀) = .inl (π ⟨p.val + 1, hp1_lt⟩, 1) :=
                hpos_ord (M i₀) ⟨p.val + 1, hp1_lt⟩ 1 (by rw [hmi0_val]; dsimp only; omega)
              refine hin_bulk p 3 1 true hmem_p ⟨_, by rw [hsq_reg]; exact (hreg0_in _ _ _ _).2.2.2.1,
                rfl, rfl, rfl, by simp [hnz, hnend, hmod3, hm3], ?_⟩
              dsimp only [mkBulkEdge]; rw [hmeq_edge]; dsimp only [matchEdge]
              rw [hpos_i0, hmi0_pos, dite_eq_left ⟨rfl, hnx⟩, hp_fin, hp1_fin]
            · change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 1 at hmi0_val; omega
            · change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 3 at hmi0_val; omega
            · -- `6 ↔ 8`: `(p, 2) ↔ (p + 1, 0)`
              change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 8 at hmi0_val
              have hc2 : c = 2 := Fin.ext (by omega); rw [hc2] at hpos_i0 hmem_p
              have hm3 : p.val % 3 = 1 := by omega
              have hmi0_pos : pos (M i₀) = .inl (π ⟨p.val + 1, hp1_lt⟩, 0) :=
                hpos_ord (M i₀) ⟨p.val + 1, hp1_lt⟩ 0 (by rw [hmi0_val]; dsimp only; omega)
              refine hin_bulk p 2 0 true hmem_p ⟨_, by rw [hsq_reg]; exact (hreg0_in _ _ _ _).2.2.2.2.1,
                rfl, rfl, rfl, by simp [hnz, hnend, hmod3, hm3], ?_⟩
              dsimp only [mkBulkEdge]; rw [hmeq_edge]; dsimp only [matchEdge]
              rw [hpos_i0, hmi0_pos, dite_eq_left ⟨rfl, hnx⟩, hp_fin, hp1_fin]
            · -- `7 ↔ 10`: `(p, 3) ↔ (p + 1, 2)`
              change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 10 at hmi0_val
              have hc3 : c = 3 := Fin.ext (by omega); rw [hc3] at hpos_i0 hmem_p
              have hm3 : p.val % 3 = 1 := by omega
              have hmi0_pos : pos (M i₀) = .inl (π ⟨p.val + 1, hp1_lt⟩, 2) :=
                hpos_ord (M i₀) ⟨p.val + 1, hp1_lt⟩ 2 (by rw [hmi0_val]; dsimp only; omega)
              refine hin_bulk p 3 2 true hmem_p ⟨_, by rw [hsq_reg]; exact (hreg0_in _ _ _ _).2.2.2.2.2,
                rfl, rfl, rfl, by simp [hnz, hnend, hmod3, hm3], ?_⟩
              dsimp only [mkBulkEdge]; rw [hmeq_edge]; dsimp only [matchEdge]
              rw [hpos_i0, hmi0_pos, dite_eq_left ⟨rfl, hnx⟩, hp_fin, hp1_fin]
            · change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 6 at hmi0_val; omega
            · -- `9 ↔ 11`: `(p, 1) ↔ (p, 3)`
              change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 11 at hmi0_val
              have hc1 : c = 1 := Fin.ext (by omega); rw [hc1] at hpos_i0 hmem_p
              have hm3 : p.val % 3 = 2 := by omega
              have hmi0_pos : pos (M i₀) = .inl (π p, 3) :=
                hpos_ord (M i₀) p 3 (by rw [hmi0_val]; omega)
              refine hin_bulk p 1 3 false hmem_p ⟨_, by rw [hsq_reg]; exact (hreg0_in _ _ _ _).2.1,
                rfl, rfl, rfl, by simp [hnz, hmod3, hm3], ?_⟩
              dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp), hmeq_edge]; dsimp only [matchEdge]
              rw [hpos_i0, hmi0_pos, hp_fin]
            · change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 7 at hmi0_val; omega
            · change (M i₀).val = b + 12 * ((i₀.val - b) / 12) + 9 at hmi0_val; omega
          · -- Region 1: `[3*t, 3*t + 2*h)`
            have hp_dia : 3 * t ≤ p.val ∧ p.val < 3 * t + 2 * h := by
              rw [hsq_reg] at hreg_range; exact mem_Ico.mp hreg_range
            dsimp only [exactMatchFun] at hmi0_val
            rw [hpar, ite_eq_right (show ¬ i₀.val < (if η then 6 else 0) by rw [hb_eq]; omega),
              ite_eq_right (show ¬ i₀.val - (if η then 6 else 0) < 12 * t by rw [hb_eq]; omega),
              ite_eq_left (show i₀.val - (if η then 6 else 0) < 12 * t + 8 * h by rw [hb_eq]; omega)] at hmi0_val
            change (M i₀).val = b + 12 * t + 4 * ((i₀.val - b - 12 * t) / 4) +
              (if (i₀.val - b - 12 * t) % 4 < 2 then (i₀.val - b - 12 * t) % 4 + 2 else (i₀.val - b - 12 * t) % 4 - 2) at hmi0_val
            have hm4 : (i₀.val - b - 12 * t) % 4 = c.val := by omega
            have hd4 : (i₀.val - b - 12 * t) / 4 = p.val - 3 * t := by omega
            rw [hm4, hd4] at hmi0_val
            have hc4 := c.isLt
            interval_cases hcv : c.val
            · have hc0 : c = 0 := Fin.ext hcv; rw [hc0] at hpos_i0 hmem_p
              change (M i₀).val = b + 12 * t + 4 * (p.val - 3 * t) + 2 at hmi0_val
              have hmi0_pos : pos (M i₀) = .inl (π p, 2) :=
                hpos_ord (M i₀) p 2 (by rw [hmi0_val]; omega)
              refine hin_bulk p 0 2 false hmem_p ⟨_, by rw [hsq_reg]; exact (hreg1_in _ _ _ _).1,
                rfl, rfl, rfl, by simp [hnz], ?_⟩
              dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp), hmeq_edge]; dsimp only [matchEdge]
              rw [hpos_i0, hmi0_pos, hp_fin]
            · have hc1 : c = 1 := Fin.ext hcv; rw [hc1] at hpos_i0 hmem_p
              change (M i₀).val = b + 12 * t + 4 * (p.val - 3 * t) + 3 at hmi0_val
              have hmi0_pos : pos (M i₀) = .inl (π p, 3) :=
                hpos_ord (M i₀) p 3 (by rw [hmi0_val]; omega)
              refine hin_bulk p 1 3 false hmem_p ⟨_, by rw [hsq_reg]; exact (hreg1_in _ _ _ _).2,
                rfl, rfl, rfl, by simp [hnz], ?_⟩
              dsimp only [mkBulkEdge]; rw [dite_eq_right (by simp), hmeq_edge]; dsimp only [matchEdge]
              rw [hpos_i0, hmi0_pos, hp_fin]
            · change (M i₀).val = b + 12 * t + 4 * (p.val - 3 * t) + 0 at hmi0_val; omega
            · change (M i₀).val = b + 12 * t + 4 * (p.val - 3 * t) + 1 at hmi0_val; omega
          · -- Region 2: `[3*t + 2*h, r)`
            have hp_suf : 3 * t + 2 * h ≤ p.val ∧ p.val < r := by
              rw [hsq_reg] at hreg_range; exact mem_Ico.mp hreg_range
            dsimp only [exactMatchFun] at hmi0_val
            rw [hpar, ite_eq_right (show ¬ i₀.val < (if η then 6 else 0) by rw [hb_eq]; omega),
              ite_eq_right (show ¬ i₀.val - (if η then 6 else 0) < 12 * t by rw [hb_eq]; omega),
              ite_eq_right (show ¬ i₀.val - (if η then 6 else 0) < 12 * t + 8 * h by rw [hb_eq]; omega)] at hmi0_val
            change (M i₀).val =
              let base := b + 12 * t + 8 * h
              let blk := (i₀.val - b - 12 * t - 8 * h) / 4
              let c' := (i₀.val - b - 12 * t - 8 * h) % 4
              if c' = 0 then base + 4 * ((blk + 1) % s) + 1
              else if c' = 1 then base + 4 * ((blk + s - 1) % s) + 0
              else if c' = 2 then base + 4 * ((blk + 1) % s) + 3
              else base + 4 * ((blk + s - 1) % s) + 2 at hmi0_val
            have hm4 : (i₀.val - b - 12 * t - 8 * h) % 4 = c.val := by omega
            have hd4 : (i₀.val - b - 12 * t - 8 * h) / 4 = p.val - 3 * t - 2 * h := by omega
            have hlt_s : p.val - 3 * t - 2 * h + 1 < s := by omega
            dsimp only at hmi0_val; rw [hm4, hd4] at hmi0_val
            have hc4 := c.isLt
            interval_cases hcv : c.val
            · have hc0 : c = 0 := Fin.ext hcv; rw [hc0] at hpos_i0 hmem_p
              change (M i₀).val = b + 12 * t + 8 * h + 4 * ((p.val - 3 * t - 2 * h + 1) % s) + 1 at hmi0_val
              rw [Nat.mod_eq_of_lt hlt_s] at hmi0_val
              have hmi0_pos : pos (M i₀) = .inl (π ⟨p.val + 1, hp1_lt⟩, 1) :=
                hpos_ord (M i₀) ⟨p.val + 1, hp1_lt⟩ 1 (by rw [hmi0_val]; dsimp only; omega)
              refine hin_bulk p 0 1 true hmem_p ⟨_, by rw [hsq_reg]; exact (hreg2_in _ _ _ _).1,
                rfl, rfl, rfl, by simp [hnz, hnend], ?_⟩
              dsimp only [mkBulkEdge]; rw [hmeq_edge]; dsimp only [matchEdge]
              rw [hpos_i0, hmi0_pos, dite_eq_left ⟨rfl, hnx⟩, hp_fin, hp1_fin]
            · change (M i₀).val = b + 12 * t + 8 * h + 4 * ((p.val - 3 * t - 2 * h + s - 1) % s) + 0 at hmi0_val
              by_cases hblk0 : p.val - 3 * t - 2 * h = 0
              · have hm_last : (M i₀).val = b + 4 * (r - 1) + 0 := by
                  rw [hmi0_val, hblk0, zero_add, Nat.mod_eq_of_lt (by omega : s - 1 < s)]; omega
                have hr1 : r - 1 < r := by omega
                have hpos_last : pos (M i₀) = .inl (π ⟨r - 1, hr1⟩, 0) :=
                  hpos_ord (M i₀) ⟨r - 1, hr1⟩ 0 hm_last
                have hmem_last : .inl (π ⟨r - 1, hr1⟩, 0) ∈ matchEdge pos M i := by
                  rw [hmeq_edge, ← hpos_last]; exact mem_insert_of_mem (mem_singleton_self _)
                obtain ⟨_, _, hnx_last, _⟩ := hgood_masks ⟨r - 1, hr1⟩ 0 hmem_last
                dsimp only at hnx_last
                have hlo_last := ((hmem_sqIco (sqOf ⟨r - 1, hr1⟩).2 (r - 1)).mp (hsqOf_spec ⟨r - 1, hr1⟩).2).1
                have hbase_last : (sqOf ⟨r - 1, hr1⟩).2.2.val * (4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val * 4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val) +
                    (r - 1 - (sqOf ⟨r - 1, hr1⟩).2.2.val * (4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val * 4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val)) = r - 1 := by omega
                have hlt_r := hsq_lt_r (sqOf ⟨r - 1, hr1⟩) (hsqOf_spec ⟨r - 1, hr1⟩).1 r
                  ((hmem_sqIco (sqOf ⟨r - 1, hr1⟩).2 r).mpr ⟨by omega, by
                    have h1 : (sqOf ⟨r - 1, hr1⟩).2.2.val * (4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val * 4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val) +
                        ((r - 1 - (sqOf ⟨r - 1, hr1⟩).2.2.val * (4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val * 4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val)) + 1) = r := by
                      rw [← Nat.add_assoc, hbase_last]; omega
                    exact lt_of_eq_of_lt h1.symm (Nat.add_lt_add_left hnx_last _)⟩)
                omega
              · rw [show p.val - 3 * t - 2 * h + s - 1 = s + (p.val - 3 * t - 2 * h - 1) by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmi0_val
                omega
            · have hc2 : c = 2 := Fin.ext hcv; rw [hc2] at hpos_i0 hmem_p
              change (M i₀).val = b + 12 * t + 8 * h + 4 * ((p.val - 3 * t - 2 * h + 1) % s) + 3 at hmi0_val
              rw [Nat.mod_eq_of_lt hlt_s] at hmi0_val
              have hmi0_pos : pos (M i₀) = .inl (π ⟨p.val + 1, hp1_lt⟩, 3) :=
                hpos_ord (M i₀) ⟨p.val + 1, hp1_lt⟩ 3 (by rw [hmi0_val]; dsimp only; omega)
              refine hin_bulk p 2 3 true hmem_p ⟨_, by rw [hsq_reg]; exact (hreg2_in _ _ _ _).2,
                rfl, rfl, rfl, by simp [hnz, hnend], ?_⟩
              dsimp only [mkBulkEdge]; rw [hmeq_edge]; dsimp only [matchEdge]
              rw [hpos_i0, hmi0_pos, dite_eq_left ⟨rfl, hnx⟩, hp_fin, hp1_fin]
            · change (M i₀).val = b + 12 * t + 8 * h + 4 * ((p.val - 3 * t - 2 * h + s - 1) % s) + 2 at hmi0_val
              by_cases hblk0 : p.val - 3 * t - 2 * h = 0
              · have hm_last : (M i₀).val = b + 4 * (r - 1) + 2 := by
                  rw [hmi0_val, hblk0, zero_add, Nat.mod_eq_of_lt (by omega : s - 1 < s)]; omega
                have hr1 : r - 1 < r := by omega
                have hpos_last : pos (M i₀) = .inl (π ⟨r - 1, hr1⟩, 2) :=
                  hpos_ord (M i₀) ⟨r - 1, hr1⟩ 2 hm_last
                have hmem_last : .inl (π ⟨r - 1, hr1⟩, 2) ∈ matchEdge pos M i := by
                  rw [hmeq_edge, ← hpos_last]; exact mem_insert_of_mem (mem_singleton_self _)
                obtain ⟨_, _, hnx_last, _⟩ := hgood_masks ⟨r - 1, hr1⟩ 2 hmem_last
                dsimp only at hnx_last
                have hlo_last := ((hmem_sqIco (sqOf ⟨r - 1, hr1⟩).2 (r - 1)).mp (hsqOf_spec ⟨r - 1, hr1⟩).2).1
                have hbase_last : (sqOf ⟨r - 1, hr1⟩).2.2.val * (4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val * 4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val) +
                    (r - 1 - (sqOf ⟨r - 1, hr1⟩).2.2.val * (4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val * 4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val)) = r - 1 := by omega
                have hlt_r := hsq_lt_r (sqOf ⟨r - 1, hr1⟩) (hsqOf_spec ⟨r - 1, hr1⟩).1 r
                  ((hmem_sqIco (sqOf ⟨r - 1, hr1⟩).2 r).mpr ⟨by omega, by
                    have h1 : (sqOf ⟨r - 1, hr1⟩).2.2.val * (4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val * 4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val) +
                        ((r - 1 - (sqOf ⟨r - 1, hr1⟩).2.2.val * (4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val * 4 ^ (sqOf ⟨r - 1, hr1⟩).2.1.val)) + 1) = r := by
                      rw [← Nat.add_assoc, hbase_last]; omega
                    exact lt_of_eq_of_lt h1.symm (Nat.add_lt_add_left hnx_last _)⟩)
                omega
              · rw [show p.val - 3 * t - 2 * h + s - 1 = s + (p.val - 3 * t - 2 * h - 1) by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmi0_val
                omega
      calc E_rem.card
          ≤ (bdryV.biUnion fun v => G_hi.filter fun ed => v ∈ ed).card := card_le_card hrem_inc
        _ ≤ ∑ v ∈ bdryV, #{ed ∈ G_hi | v ∈ ed} := card_biUnion_le
        _ = ∑ _v ∈ bdryV, 3 := Finset.sum_congr rfl fun v _ => hprops.2.2.2.1 v
        _ = bdryV.card * 3 := by simp
        _ ≤ 1500 * 4 ^ m * 3 := Nat.mul_le_mul_right 3 hbdryV_card
        _ = 4500 * 4 ^ m := by ring
    -- Now assemble the `k`-bit circuit (`k = 6 * m + 4`)!
    let k := 6 * m + 4
    obtain ⟨U_in, hU_in_fit, hU_in⟩ := allInnerDicts_fits (m := m) (by omega)
    obtain ⟨w0, hw0_fit, hw0_val⟩ := zeroWord_fits (D := GridBit m) (k := k) (U := U_in)
    -- Step 1: accumulate all bulk descriptions across all `rs ∈ S_big`
    let descItems : Finset (Σ rs : {x // x ∈ S_big},
        Fin (bulkDescs rs.val.1 rs.val.2.1.val rs.val.2.2.val
          (f3Of rs.val.2.1.val (mem_filter.mp rs.property).2)
          (isEndOf rs.val.2.1.val (mem_filter.mp rs.property).2)).length) := univ
    let itemCount (it : Σ rs : {x // x ∈ S_big},
        Fin (bulkDescs rs.val.1 rs.val.2.1.val rs.val.2.2.val
          (f3Of rs.val.2.1.val (mem_filter.mp rs.property).2)
          (isEndOf rs.val.2.1.val (mem_filter.mp rs.property).2)).length)
        (bg : Bool) (rg : Finset (GridBit m)) : ℕ :=
      #{loc : Fin (4 ^ it.1.val.2.1.val * 4 ^ it.1.val.2.1.val) |
        isAct ⟨it.1, (it.2, loc)⟩ = true ∧ edgeInd qCell (toEdge ⟨it.1, (it.2, loc)⟩) bg rg}
    have hfold_bulk : ∀ T : Finset (Σ rs : {x // x ∈ S_big},
          Fin (bulkDescs rs.val.1 rs.val.2.1.val rs.val.2.2.val
            (f3Of rs.val.2.1.val (mem_filter.mp rs.property).2)
            (isEndOf rs.val.2.1.val (mem_filter.mp rs.property).2)).length),
        ∃ w : Word (GridBit m) k,
          FitsExt U_in (wordSet w)
            (2 + ∑ it ∈ T, (4 ^ it.1.val.2.1.val * (24 * k ^ 2 + (72 * it.1.val.2.1.val + 19) * k +
              12 * it.1.val.2.1.val + 15) + 11 * k + 12)) ∧
          ∀ bg rg, wordZMod w bg rg = ((∑ it ∈ T, itemCount it bg rg : ℕ) : ZMod (2 ^ k)) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        exact ⟨w0, hw0_fit, fun bg rg => by simp [wordZMod, hw0_val]⟩
      | @insert it T hit ih =>
        obtain ⟨w_prev, hw_fit, hw_val⟩ := ih
        set rs := it.1.val
        have hj1 : 1 ≤ rs.2.1.val := (mem_filter.mp it.1.property).2
        have hjm : rs.2.1.val ≤ m := by omega
        set desc := (bulkDescs rs.1 rs.2.1.val rs.2.2.val (f3Of _ hj1) (isEndOf _ hj1)).get it.2
        have hU_prev : ∀ c t x, Has (U_in ∪ wordSet w_prev) (mono (innerLabel m c t x)) :=
          fun c t x => (hU_in c t x).mono subset_union_left
        obtain ⟨w_it, hw_it_fit, hw_it_val⟩ := bulkDesc_fits (m := m) (j := rs.2.1.val) (k := k)
          hj1 hjm (by dsimp only [k]; omega) hU_prev
          (quadOrder (m - rs.2.1.val) rs.2.2).1 (quadOrder (m - rs.2.1.val) rs.2.2).2
          (ffOf rs.2.1.val hj1) desc.1 desc.2.1 desc.2.2.1 desc.2.2.2
        have hstep1 := FitsExt.trans hw_fit hw_it_fit
        obtain ⟨w_next, hw_next_fit, hw_next_val⟩ := addWord_fits (U := U_in ∪ (wordSet w_prev ∪ wordSet w_it)) w_prev w_it
          (fun i => .inr (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))))
          (fun i => .inr (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))))
        refine ⟨w_next, (FitsExt.trans' hstep1 hw_next_fit).mono_len ?_, fun bg rg => ?_⟩
        · rw [sum_insert hit]; dsimp only [rs]; omega
        · rw [hw_next_val, hw_val, wordZMod, hw_it_val, sum_insert hit, Nat.cast_add, add_comm]
          congr 2
          -- Bijection between `ab : Fin (4^j) × Fin (4^j)` and `loc : Fin (4^j * 4^j)` via `(ffOf j hj1).order`
          refine card_bij (fun ab _ => (ffOf rs.2.1.val hj1).order.symm ab) ?_ ?_ ?_
          · intro ab hab
            obtain ⟨_, hmask, h1, h2⟩ := mem_filter.mp hab
            set loc := (ffOf rs.2.1.val hj1).order.symm ab
            have hord : (ffOf rs.2.1.val hj1).order loc = ab := Equiv.apply_symm_apply _ _
            have hact_loc : desc.2.2.2 ((ffOf rs.2.1.val hj1).order loc).1 = true := by rw [hord]; exact hmask
            refine mem_filter.mpr ⟨mem_univ _, hact_loc, ?_⟩
            -- Relate `qCell` of the two endpoints to `x₁, y₁, x₂, y₂`!
            have hq1 := hqCell_sq rs it.1.property loc desc.1
            dsimp only at hq1
            rw [hord] at hq1
            have hp_loc1 : (qCell (.inl (π ⟨rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val) + loc.val, _⟩, desc.1))) =
                (⟨(quadOrder (m - rs.2.1.val) rs.2.2).1.val * 4 ^ rs.2.1.val + ab.1.val, by rw [← hq1.1]; exact Fin.isLt _⟩,
                 ⟨(quadOrder (m - rs.2.1.val) rs.2.2).2.val * 4 ^ rs.2.1.val + ab.2.val, by rw [← hq1.2]; exact Fin.isLt _⟩) :=
              Prod.ext (Fin.ext hq1.1) (Fin.ext hq1.2)
            dsimp only [rs, desc] at hp_loc1
            simp only [edgeInd, toEdge, mkBulkEdge, biUnion_insert, singleton_biUnion, union_subset_iff]
            refine ⟨?_, ?_⟩
            · simp only [label, colour, hp_loc1]; exact h1
            · cases hnx : desc.2.2.1
              · simp only [Bool.false_eq_true, false_and, ↓reduceDIte]
                have hq1' := hqCell_sq rs it.1.property loc desc.2.1
                dsimp only at hq1'; rw [hord] at hq1'
                have hp_loc1' : qCell (.inl (π ⟨rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val) + loc.val, _⟩, desc.2.1)) =
                    (⟨(quadOrder (m - rs.2.1.val) rs.2.2).1.val * 4 ^ rs.2.1.val + ab.1.val, by rw [← hq1'.1]; exact Fin.isLt _⟩,
                     ⟨(quadOrder (m - rs.2.1.val) rs.2.2).2.val * 4 ^ rs.2.1.val + ab.2.val, by rw [← hq1'.2]; exact Fin.isLt _⟩) :=
                  Prod.ext (Fin.ext hq1'.1) (Fin.ext hq1'.2)
                dsimp only [rs, desc] at hp_loc1'
                simp only [hnx, Bool.false_eq_true, ↓reduceIte] at h2
                simp only [label, colour, hp_loc1']; exact h2
              · have hmp := bulkDescs_mask_props rs.1 rs.2.1.val rs.2.2.val (f3Of _ hj1) (isEndOf _ hj1)
                  desc (List.get_mem _ it.2) ab.1 hmask
                have hloc_nz : loc.val < 4 ^ rs.2.1.val * (4 ^ rs.2.1.val - 1) := by
                  by_contra hge
                  have ha0 : ab.1.val = 0 := by rw [← hord]; exact ((ffOf _ hj1).zero_row_iff loc).mpr (by omega)
                  exact hmp.1 ha0
                have hloc_nend : loc.val % (4 ^ rs.2.1.val - 1) + 1 < 4 ^ rs.2.1.val - 1 := by
                  have hne_end : isEndOf rs.2.1.val hj1 ab.1 = false := hmp.2 hnx
                  have hMj_pos : 0 < 4 ^ rs.2.1.val - 1 := by
                    have : 4 ≤ 4 ^ rs.2.1.val := by
                      calc 4 = 4 ^ 1 := by norm_num
                        _ ≤ 4 ^ rs.2.1.val := Nat.pow_le_pow_right (by norm_num) hj1
                    omega
                  have hlt_m := Nat.mod_lt loc.val hMj_pos
                  by_contra hge
                  have heq_m : loc.val % (4 ^ rs.2.1.val - 1) + 1 = 4 ^ rs.2.1.val - 1 := by omega
                  have ht := (hisEnd_spec rs.2.1.val hj1 loc hloc_nz).mpr heq_m
                  change isEndOf rs.2.1.val hj1 ((ffOf rs.2.1.val hj1).order loc).1 = true at ht
                  rw [hord, hne_end] at ht; contradiction
                have hloc1_lt : loc.val + 1 < 4 ^ rs.2.1.val * 4 ^ rs.2.1.val := by
                  have h4ge2 : 2 ≤ 4 ^ rs.2.1.val := by
                    calc 2 ≤ 4 ^ 1 := by norm_num
                      _ ≤ 4 ^ rs.2.1.val := Nat.pow_le_pow_right (by norm_num) hj1
                  have hmul : 4 ^ rs.2.1.val * (4 ^ rs.2.1.val - 1) + 4 ^ rs.2.1.val =
                      4 ^ rs.2.1.val * 4 ^ rs.2.1.val := by
                    rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
                  calc loc.val + 1 ≤ 4 ^ rs.2.1.val * (4 ^ rs.2.1.val - 1) := hloc_nz
                    _ < 4 ^ rs.2.1.val * (4 ^ rs.2.1.val - 1) + 4 ^ rs.2.1.val := by omega
                    _ = 4 ^ rs.2.1.val * 4 ^ rs.2.1.val := hmul
                rw [dite_eq_left ⟨rfl, hloc1_lt⟩]
                have hstep := (ffOf rs.2.1.val hj1).run_step loc hloc_nz hloc_nend
                rw [hord] at hstep
                have hq2 := hqCell_sq rs it.1.property ⟨loc.val + 1, hloc1_lt⟩ desc.2.1
                dsimp only at hq2; rw [hstep] at hq2
                have hp_loc2 : qCell (.inl (π ⟨rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val) + (loc.val + 1), _⟩, desc.2.1)) =
                    (⟨(quadOrder (m - rs.2.1.val) rs.2.2).1.val * 4 ^ rs.2.1.val + ((ffOf rs.2.1.val hj1).mulγ ab.1).val, by rw [← hq2.1]; exact Fin.isLt _⟩,
                     ⟨(quadOrder (m - rs.2.1.val) rs.2.2).2.val * 4 ^ rs.2.1.val + ((ffOf rs.2.1.val hj1).mulγ ab.2).val, by rw [← hq2.2]; exact Fin.isLt _⟩) :=
                  Prod.ext (Fin.ext hq2.1) (Fin.ext hq2.2)
                dsimp only [rs, desc] at hp_loc2
                simp only [hnx, ↓reduceIte] at h2
                simp only [label, colour, hp_loc2]; exact h2
          · intro ab₁ _ ab₂ _ heq; exact (ffOf rs.2.1.val hj1).order.symm.injective heq
          · intro loc hloc
            obtain ⟨_, hact_loc, hedge_loc⟩ := mem_filter.mp hloc
            set ab := (ffOf rs.2.1.val hj1).order loc
            refine ⟨ab, mem_filter.mpr ⟨mem_univ _, hact_loc, ?_, ?_⟩, Equiv.symm_apply_apply _ _⟩
            · simp only [edgeInd, toEdge, mkBulkEdge, biUnion_insert, singleton_biUnion, union_subset_iff] at hedge_loc
              have hq1 := hqCell_sq rs it.1.property loc desc.1
              dsimp only at hq1
              have hp_loc1 : qCell (.inl (π ⟨rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val) + loc.val, _⟩, desc.1)) =
                  (⟨(quadOrder (m - rs.2.1.val) rs.2.2).1.val * 4 ^ rs.2.1.val + ab.1.val, by rw [← hq1.1]; exact Fin.isLt _⟩,
                   ⟨(quadOrder (m - rs.2.1.val) rs.2.2).2.val * 4 ^ rs.2.1.val + ab.2.val, by rw [← hq1.2]; exact Fin.isLt _⟩) :=
                Prod.ext (Fin.ext hq1.1) (Fin.ext hq1.2)
              dsimp only [rs, desc] at hp_loc1
              simpa only [label, colour, hp_loc1] using hedge_loc.1
            · simp only [edgeInd, toEdge, mkBulkEdge, biUnion_insert, singleton_biUnion, union_subset_iff] at hedge_loc
              cases hnx : desc.2.2.1
              · rw [dite_eq_right (by intro h; exact absurd (h.1.symm.trans hnx) (by decide))] at hedge_loc
                have hq1' := hqCell_sq rs it.1.property loc desc.2.1
                dsimp only at hq1'
                have hp_loc1' : qCell (.inl (π ⟨rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val) + loc.val, _⟩, desc.2.1)) =
                    (⟨(quadOrder (m - rs.2.1.val) rs.2.2).1.val * 4 ^ rs.2.1.val + ab.1.val, by rw [← hq1'.1]; exact Fin.isLt _⟩,
                     ⟨(quadOrder (m - rs.2.1.val) rs.2.2).2.val * 4 ^ rs.2.1.val + ab.2.val, by rw [← hq1'.2]; exact Fin.isLt _⟩) :=
                  Prod.ext (Fin.ext hq1'.1) (Fin.ext hq1'.2)
                dsimp only [rs, desc] at hp_loc1'
                simp only [Bool.false_eq_true, ↓reduceIte]
                simpa only [label, colour, hp_loc1'] using hedge_loc.2
              · have hmp := bulkDescs_mask_props rs.1 rs.2.1.val rs.2.2.val (f3Of _ hj1) (isEndOf _ hj1)
                  desc (List.get_mem _ it.2) ab.1 hact_loc
                have hloc_nz : loc.val < 4 ^ rs.2.1.val * (4 ^ rs.2.1.val - 1) := by
                  by_contra hge
                  have ha0 : ab.1.val = 0 := ((ffOf _ hj1).zero_row_iff loc).mpr (Nat.le_of_not_lt hge)
                  exact hmp.1 ha0
                have hloc_nend : loc.val % (4 ^ rs.2.1.val - 1) + 1 < 4 ^ rs.2.1.val - 1 := by
                  have hne_end : isEndOf rs.2.1.val hj1 ab.1 = false := hmp.2 hnx
                  have hMj_pos : 0 < 4 ^ rs.2.1.val - 1 := by
                    have : 4 ≤ 4 ^ rs.2.1.val := by
                      calc 4 = 4 ^ 1 := by norm_num
                        _ ≤ 4 ^ rs.2.1.val := Nat.pow_le_pow_right (by norm_num) hj1
                    omega
                  have hlt_m := Nat.mod_lt loc.val hMj_pos
                  by_contra hge
                  have heq_m : loc.val % (4 ^ rs.2.1.val - 1) + 1 = 4 ^ rs.2.1.val - 1 := by omega
                  have ht := (hisEnd_spec rs.2.1.val hj1 loc hloc_nz).mpr heq_m
                  change isEndOf rs.2.1.val hj1 ab.1 = true at ht
                  rw [hne_end] at ht; contradiction
                have hloc1_lt : loc.val + 1 < 4 ^ rs.2.1.val * 4 ^ rs.2.1.val := by
                  have h4ge2 : 2 ≤ 4 ^ rs.2.1.val := by
                    calc 2 ≤ 4 ^ 1 := by norm_num
                      _ ≤ 4 ^ rs.2.1.val := Nat.pow_le_pow_right (by norm_num) hj1
                  have hmul : 4 ^ rs.2.1.val * (4 ^ rs.2.1.val - 1) + 4 ^ rs.2.1.val =
                      4 ^ rs.2.1.val * 4 ^ rs.2.1.val := by
                    rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
                  calc loc.val + 1 ≤ 4 ^ rs.2.1.val * (4 ^ rs.2.1.val - 1) := hloc_nz
                    _ < 4 ^ rs.2.1.val * (4 ^ rs.2.1.val - 1) + 4 ^ rs.2.1.val := by omega
                    _ = 4 ^ rs.2.1.val * 4 ^ rs.2.1.val := hmul
                rw [dite_eq_left ⟨hnx, hloc1_lt⟩] at hedge_loc
                have hstep := (ffOf rs.2.1.val hj1).run_step loc hloc_nz hloc_nend
                have hq2 := hqCell_sq rs it.1.property ⟨loc.val + 1, hloc1_lt⟩ desc.2.1
                dsimp only at hq2; rw [hstep] at hq2
                have hp_loc2 : qCell (.inl (π ⟨rs.2.2.val * (4 ^ rs.2.1.val * 4 ^ rs.2.1.val) + (loc.val + 1), _⟩, desc.2.1)) =
                    (⟨(quadOrder (m - rs.2.1.val) rs.2.2).1.val * 4 ^ rs.2.1.val + ((ffOf rs.2.1.val hj1).mulγ ab.1).val, by rw [← hq2.1]; exact Fin.isLt _⟩,
                     ⟨(quadOrder (m - rs.2.1.val) rs.2.2).2.val * 4 ^ rs.2.1.val + ((ffOf rs.2.1.val hj1).mulγ ab.2).val, by rw [← hq2.2]; exact Fin.isLt _⟩) :=
                  Prod.ext (Fin.ext hq2.1) (Fin.ext hq2.2)
                dsimp only [rs, desc] at hp_loc2
                simp only [↓reduceIte]
                simpa only [label, colour, hp_loc2] using hedge_loc.2
    obtain ⟨w_bulk, hw_bulk_fit, hw_bulk_val⟩ := hfold_bulk descItems
    -- Relate `∑ it ∈ descItems, itemCount it bg rg` to `∑ ed ∈ E_bulk, if edgeInd qCell ed bg rg then 1 else 0`
    have hbulk_sum_eq : ∀ bg rg,
        ((∑ it ∈ descItems, itemCount it bg rg : ℕ) : ZMod (2 ^ k)) =
        ∑ ed ∈ E_bulk, if edgeInd qCell ed bg rg then (1 : ZMod (2 ^ k)) else 0 := by
      intro bg rg
      have hcard_eq : ∑ it ∈ descItems, itemCount it bg rg =
          #{ed ∈ E_bulk | edgeInd qCell ed bg rg} := by
        have hact_eq : ∑ it ∈ descItems, itemCount it bg rg =
            #{x ∈ actIdx | edgeInd qCell (toEdge x) bg rg} := by
          rw [← card_sigma]
          refine card_bij (fun p _ => ⟨p.1.1, (p.1.2, p.2)⟩) ?_ ?_ ?_
          · rintro ⟨it, loc⟩ hp
            obtain ⟨_, hact, hedge⟩ := mem_filter.mp (mem_sigma.mp hp).2
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hact⟩, hedge⟩
          · rintro ⟨⟨rs₁, i₁⟩, loc₁⟩ _ ⟨⟨rs₂, i₂⟩, loc₂⟩ _ heq
            cases heq; rfl
          · rintro ⟨rs, ⟨i, loc⟩⟩ hx
            obtain ⟨hact, hedge⟩ := mem_filter.mp hx
            exact ⟨⟨⟨rs, i⟩, loc⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hact).2, hedge⟩⟩, rfl⟩
        rw [hact_eq]
        refine card_bij (fun x _ => toEdge x) ?_ ?_ ?_
        · intro x hx
          obtain ⟨hact, hedge⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨mem_image_of_mem _ hact, hedge⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          exact htoEdge_inj x₁ x₂ (mem_filter.mp (mem_filter.mp hx₁).1).2 (mem_filter.mp (mem_filter.mp hx₂).1).2 heq
        · intro ed hed
          obtain ⟨hedB, hedge⟩ := mem_filter.mp hed
          rcases mem_image.mp hedB with ⟨x, hx, rfl⟩
          exact ⟨x, mem_filter.mpr ⟨hx, hedge⟩, rfl⟩
      rw [hcard_eq, card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun ed _ => by split_ifs <;> simp
    -- Step 2: subtract `E_disp` under `qCell`, add `E_disp` under `cell`, add `E_rem` under `cell`
    have hE_disp_2 : ∀ ed ∈ E_disp, ed.card = 2 := fun ed hed => hprops.1 ed (hE_bulk_sub (mem_filter.mp hed).1)
    have hE_rem_2 : ∀ ed ∈ E_rem, ed.card = 2 := fun ed hed => hprops.1 ed (mem_sdiff.mp hed).1
    let U1 := U_in ∪ wordSet w_bulk
    have hU1 : ∀ c t x, Has U1 (mono (innerLabel m c t x)) := fun c t x => (hU_in c t x).mono subset_union_left
    have hk1 : 1 ≤ k := by dsimp only [k]; omega
    obtain ⟨w_sub, hw_sub_fit, hw_sub_val⟩ := accumEdgeSet_fits hk1 hU1 qCell E_disp hE_disp_2 false w_bulk
      (fun i => .inr (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
    let U2 := U1 ∪ wordSet w_sub
    have hU2 : ∀ c t x, Has U2 (mono (innerLabel m c t x)) := fun c t x => (hU1 c t x).mono subset_union_left
    obtain ⟨w_add1, hw_add1_fit, hw_add1_val⟩ := accumEdgeSet_fits hk1 hU2 cell E_disp hE_disp_2 true w_sub
      (fun i => .inr (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
    let U3 := U2 ∪ wordSet w_add1
    have hU3 : ∀ c t x, Has U3 (mono (innerLabel m c t x)) := fun c t x => (hU2 c t x).mono subset_union_left
    obtain ⟨w_tot, hw_tot_fit, hw_tot_val⟩ := accumEdgeSet_fits hk1 hU3 cell E_rem hE_rem_2 true w_add1
      (fun i => .inr (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
    -- Step 3: `wordNonZero_fits` + AND with `guard`
    let U4 := U3 ∪ wordSet w_tot
    obtain ⟨nzTab, hnz_fit, hnz_val⟩ := wordNonZero_fits (U := U4) w_tot
      (fun i => .inr (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
    have htot_count : ∀ bg rg, wordNat w_tot bg rg = #{ed ∈ G_hi | edgeInd cell ed bg rg} := by
      intro bg rg
      have hG_card_lt : G_hi.card < 2 ^ k := by
        have hG_le : G_hi.card ≤ 2 * n := by
          have h1 : G_hi.card ≤ n + n := by
            dsimp only [G_hi, cycleMatchingGraph]
            exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (by simp [n, b]))
              (card_image_le.trans (by simp [n, b])))
          omega
        have hn_le : n ≤ 4 * (4 ^ m * 4 ^ m) := by
          have hb6 : b ≤ 6 := by dsimp only [b]; cases η <;> simp
          dsimp only [n]; omega
        have h2k : 2 ^ k = 16 * (4 ^ m * 4 ^ m * 4 ^ m) := by
          dsimp only [k]
          rw [pow_add, show 2 ^ 4 = 16 by norm_num, show 6 * m = 2 * m + 2 * m + 2 * m by ring,
            pow_add, pow_add, ← four_pow_eq_two_pow]; ring
        have h4m_pos : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
        nlinarith
      have hcnt_lt : #{ed ∈ G_hi | edgeInd cell ed bg rg} < 2 ^ k :=
        lt_of_le_of_lt (card_filter_le _ _) hG_card_lt
      have hz_eq : wordZMod w_tot bg rg = (#{ed ∈ G_hi | edgeInd cell ed bg rg} : ZMod (2 ^ k)) := by
        rw [hw_tot_val, hw_add1_val, hw_sub_val, hw_bulk_val, hbulk_sum_eq]
        simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul]
        have hbulk_split :
            (∑ ed ∈ E_bulk, if edgeInd qCell ed bg rg then (1 : ZMod (2 ^ k)) else 0) +
            -(∑ ed ∈ E_disp, if edgeInd qCell ed bg rg then (1 : ZMod (2 ^ k)) else 0) +
            (∑ ed ∈ E_disp, if edgeInd cell ed bg rg then (1 : ZMod (2 ^ k)) else 0) =
            ∑ ed ∈ E_bulk, if edgeInd cell ed bg rg then (1 : ZMod (2 ^ k)) else 0 := by
          have h1 : E_bulk = (E_bulk \ E_disp) ∪ E_disp := (sdiff_union_of_subset (filter_subset _ _)).symm
          have hdj : Disjoint (E_bulk \ E_disp) E_disp := sdiff_disjoint
          have hagree : ∑ ed ∈ E_bulk \ E_disp, (if edgeInd qCell ed bg rg then (1 : ZMod (2 ^ k)) else 0) =
              ∑ ed ∈ E_bulk \ E_disp, (if edgeInd cell ed bg rg then (1 : ZMod (2 ^ k)) else 0) := by
            refine Finset.sum_congr rfl fun ed hed => ?_
            have hnd : ¬ ∃ v ∈ ed, cell v ≠ qCell v := fun h =>
              (mem_sdiff.mp hed).2 (mem_filter.mpr ⟨(mem_sdiff.mp hed).1, h⟩)
            push Not at hnd
            have heq_ind : edgeInd qCell ed bg rg ↔ edgeInd cell ed bg rg := by
              simp only [edgeInd]
              have : ed.biUnion (label qCell) = ed.biUnion (label cell) := by
                refine biUnion_congr rfl fun v hv => ?_
                simp only [label, hnd v hv]
              rw [this]
            simp only [heq_ind]
          conv_lhs => rw [h1, sum_union hdj]
          conv_rhs => rw [h1, sum_union hdj]
          rw [hagree]; ring
        rw [hbulk_split]
        have hG_split : G_hi = E_bulk ∪ E_rem := (union_sdiff_of_subset hE_bulk_sub).symm
        have hG_dj : Disjoint E_bulk E_rem := disjoint_sdiff
        rw [card_filter, Nat.cast_sum, hG_split, sum_union hG_dj]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp)
          (Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp)
      have hmod : wordNat w_tot bg rg % 2 ^ k = #{ed ∈ G_hi | edgeInd cell ed bg rg} % 2 ^ k := by
        have := congrArg ZMod.val hz_eq
        simpa only [wordZMod, ZMod.val_natCast] using this
      rwa [Nat.mod_eq_of_lt (wordNat_lt w_tot bg rg), Nat.mod_eq_of_lt hcnt_lt] at hmod
    have hfinal_eq : edgeOr (label cell) G_hi = both (guard (GridBit m)) nzTab := by
      funext bg rg; apply propext
      simp only [edgeOr, both, guard, hnz_val, htot_count]
      rw [Finset.card_ne_zero]
      constructor
      · intro ⟨hbg, ed, hedG, hsub⟩
        exact ⟨hbg, ed, mem_filter.mpr ⟨hedG, by dsimp only [edgeInd]; convert hsub⟩⟩
      · intro ⟨hbg, ed, hed⟩
        obtain ⟨hedG, hsub⟩ := mem_filter.mp hed
        exact ⟨hbg, ed, hedG, by dsimp only [edgeInd] at hsub; convert hsub⟩
    have hfinal_step : FitsExt (U4 ∪ {nzTab}) {edgeOr (label cell) G_hi} 1 :=
      FitsExt.step (hfinal_eq ▸ .conj (.inl (.inl rfl)) (.inr (mem_union_right _ (mem_singleton_self _))))
    -- Chain all `FitsExt` steps and bound the total gate count!
    have hc1 := FitsExt.trans hU_in_fit (hw_bulk_fit.mono_base (by simp))
    have hc2 := FitsExt.trans hc1 (hw_sub_fit.mono_base (by simp [U1]))
    have hc3 := FitsExt.trans hc2 (hw_add1_fit.mono_base (by simp [U2, U1, union_assoc]))
    have hc4 := FitsExt.trans hc3 (hw_tot_fit.mono_base (by simp [U3, U2, U1, union_assoc]))
    have hc5 := FitsExt.trans hc4 (hnz_fit.mono_base (by simp [U4, U3, U2, U1, union_assoc]))
    have hchain := FitsExt.trans' hc5 (hfinal_step.mono_base (by simp [U4, U3, U2, U1, union_assoc]))
    have hbulk_gates :
        ∑ it ∈ descItems, (4 ^ it.1.val.2.1.val * (24 * k ^ 2 + (72 * it.1.val.2.1.val + 19) * k +
          12 * it.1.val.2.1.val + 15) + 11 * k + 12) ≤ 2800000 * 4 ^ m * (m + 1) ^ 2 := by
      have hk_le : k ≤ 6 * (m + 1) := by dsimp only [k]; omega
      have hper_it : ∀ it ∈ descItems,
          4 ^ it.1.val.2.1.val * (24 * k ^ 2 + (72 * it.1.val.2.1.val + 19) * k +
            12 * it.1.val.2.1.val + 15) + 11 * k + 12 ≤ 1550 * 4 ^ it.1.val.2.1.val * (m + 1) ^ 2 := by
        intro it _
        have hjm : it.1.val.2.1.val ≤ m := by omega
        have h4pos : 1 ≤ 4 ^ it.1.val.2.1.val := Nat.one_le_pow _ 4 (by norm_num)
        have h1 : 24 * k ^ 2 + (72 * it.1.val.2.1.val + 19) * k + 12 * it.1.val.2.1.val + 15 + 11 * k + 12 ≤
            1550 * (m + 1) ^ 2 := by nlinarith
        nlinarith
      calc ∑ it ∈ descItems, _
          ≤ ∑ it ∈ descItems, 1550 * 4 ^ it.1.val.2.1.val * (m + 1) ^ 2 := Finset.sum_le_sum hper_it
        _ = ∑ rs ∈ S_big.attach, ∑ _i : Fin (bulkDescs rs.val.1 rs.val.2.1.val rs.val.2.2.val
              (f3Of _ (mem_filter.mp rs.property).2) (isEndOf _ (mem_filter.mp rs.property).2)).length,
              1550 * 4 ^ rs.val.2.1.val * (m + 1) ^ 2 := by
            rw [Fintype.sum_sigma]
            refine Finset.sum_congr rfl fun rs _ => rfl
        _ ≤ ∑ rs ∈ S_big.attach, 10 * (1550 * 4 ^ rs.val.2.1.val * (m + 1) ^ 2) := by
            refine Finset.sum_le_sum fun rs _ => ?_
            simp only [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
            exact Nat.mul_le_mul_right _ (bulkDescs_length_le _ _ _ _ _)
        _ = ∑ rs ∈ S_big, 15500 * 4 ^ rs.2.1.val * (m + 1) ^ 2 := by
            rw [← Finset.sum_attach S_big]; refine Finset.sum_congr rfl fun rs _ => by ring
        _ = ∑ j ∈ Icc 1 m, ∑ rs ∈ S_big.filter (fun rs => rs.2.1.val = j), 15500 * 4 ^ rs.2.1.val * (m + 1) ^ 2 := by
            rw [← Finset.sum_biUnion]
            · congr 1; ext rs
              simp only [mem_biUnion, mem_Icc, mem_filter, S_big]
              constructor
              · intro ⟨ha, hj⟩; exact ⟨rs.2.1.val, ⟨hj, by omega⟩, ⟨ha, hj⟩, rfl⟩
              · rintro ⟨_, _, ⟨ha, hj⟩, _⟩; exact ⟨ha, hj⟩
            · intro j₁ _ j₂ _ hne
              exact disjoint_left.mpr fun rs h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
        _ ≤ ∑ j ∈ Icc 1 m, 90 * (15500 * 4 ^ j * (m + 1) ^ 2) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_lt : j < m + 1 := by have := (mem_Icc.mp hj).2; omega
            calc ∑ rs ∈ S_big.filter (fun rs => rs.2.1.val = j), 15500 * 4 ^ rs.2.1.val * (m + 1) ^ 2
                = ∑ _rs ∈ S_big.filter (fun rs => rs.2.1.val = j), 15500 * 4 ^ j * (m + 1) ^ 2 :=
                  Finset.sum_congr rfl fun rs hrs => by rw [(mem_filter.mp hrs).2]
              _ = #{rs ∈ S_big | rs.2.1.val = j} * (15500 * 4 ^ j * (m + 1) ^ 2) := by simp
              _ ≤ 90 * (15500 * 4 ^ j * (m + 1) ^ 2) := by
                  apply Nat.mul_le_mul_right
                  calc #{rs ∈ S_big | rs.2.1.val = j}
                      ≤ #{rs ∈ allSqs | rs.2.1 = ⟨j, hj_lt⟩} := card_le_card fun rs hrs => by
                        obtain ⟨hbig, hjeq⟩ := mem_filter.mp hrs
                        exact mem_filter.mpr ⟨(mem_filter.mp hbig).1, Fin.ext hjeq⟩
                    _ ≤ 90 := hall_cnt ⟨j, hj_lt⟩
        _ = 1395000 * (∑ j ∈ Icc 1 m, 4 ^ j) * (m + 1) ^ 2 := by
            rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ 1395000 * (2 * 4 ^ m) * (m + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (sum_four_pow_le m))
        _ ≤ 2800000 * 4 ^ m * (m + 1) ^ 2 := by nlinarith
    have htotal_le :
        6144 * 4 ^ m +
        (2 + ∑ it ∈ descItems, (4 ^ it.1.val.2.1.val * (24 * k ^ 2 + (72 * it.1.val.2.1.val + 19) * k +
          12 * it.1.val.2.1.val + 15) + 11 * k + 12)) +
        E_disp.card * (12 * k + 9) +
        E_disp.card * (12 * k + 9) +
        E_rem.card * (12 * k + 9) +
        (k + 2) + 1 ≤
        3500000 * 4 ^ m * (m + 1) ^ 2 := by
      have h4m_pos : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
      have hm1_pos : 1 ≤ (m + 1) ^ 2 := by nlinarith
      have h12k : 12 * k + 9 ≤ 81 * (m + 1) ^ 2 := by dsimp only [k]; nlinarith
      have hd1 : E_disp.card * (12 * k + 9) ≤ 48 * 4 ^ m * (81 * (m + 1) ^ 2) :=
        Nat.mul_le_mul hE_disp_card h12k
      have hr1 : E_rem.card * (12 * k + 9) ≤ 4500 * 4 ^ m * (81 * (m + 1) ^ 2) :=
        Nat.mul_le_mul hE_rem_card h12k
      have hk3 : k + 5 ≤ 11 * (m + 1) ^ 2 := by dsimp only [k]; nlinarith
      nlinarith
    exact (hchain.mono_len htotal_le).to_fits
  exact ⟨G_hi, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1, hprops.2.2.2.2,
    hfits, maskTable_fits hfits⟩

/-- **Theorem 11 (Adjacent-cover OR reversal).**
    For every `m ≥ 2`, `η : Bool`, and `r` with `4 * 4^m ≤ r` and `r + 6 ≤ 4^m * 4^m`
    (so `n = 4*r + (if η then 6 else 0)` and `4^m = Θ(√n)`), assuming the input-length fit
    `2 * |GridBit m| + 1 + 2 * n ≤ 4 * n`, there exists a fixed XOR-grid vertex label assignment
    `cell : Vertex r η → Grid m` (independent of `d`) such that:
    1. `ValidCells cell`, `Sep2 (label cell)`, and the auxiliary dictionary `auxGrid cell`
       satisfies `Dictionary (label cell) (auxGrid cell)` with
       `(auxGrid cell).card ≤ 2 * n + 6144 * 4^m`.
    2. Both `edgeOr (label cell)` and `maskedEdgeOr (label cell)` recover any simple properly
       4-coloured graph (`edgeOr_injective`, `maskedEdgeOr_injective`), and `maskedEdgeOr` has
       all `2^|GridBit m|` bit-mask cofactors (`maskedEdgeOr_cofactor`).
    3. For every simple graph `G`, the joint cost of `{U_e : e ∈ G}` equals `minCover G`
       (`joint_cost_sep2`), and any cover `C` of `G` yields single-output circuits of size
       `|G| + |C| + |auxGrid cell| + 1` for `edgeOr` (`edgeOr_fits_joint`) and
       `+ |GridBit m|` for `maskedEdgeOr` (`maskTable_fits`).
    4. For every `0 ≤ d < n / 6`, letting `k = 2*r + (if η then 3 else 0) + d`:
       - *(Upper bound at `k + 1`)*: there exists a connected simple cubic properly-4-coloured
         graph `G_hi` of exact cover size `k + 1` whose `edgeOr` has circuit size at most
         `3500000 * 4^m * (m + 1)^2` and whose `maskedEdgeOr` has circuit size at most
         `3500000 * 4^m * (m + 1)^2 + |GridBit m|`.
       - *(Lower tail at `k`)*: every `G ∈ familyY r η d` is a connected simple cubic
         properly-4-coloured graph of exact cover size `k`, and for every threshold
         `s ≤ B_bound n d - 80082 * n / log₂ n`, the fraction of `G ∈ familyY r η d` with
         `Fits {edgeOr (label cell) G} s ∨ Fits {maskedEdgeOr (label cell) G} s` is at most
         `2 ^ (-n)`. -/
theorem theorem_11_adjacent_reversal {r m : ℕ} {η : Bool}
    (hm : 2 ≤ m) (hr_lo : 4 * 4 ^ m ≤ r) (hr_hi : r + 6 ≤ 4 ^ m * 4 ^ m)
    (hm_fit : 2 * Fintype.card (GridBit m) + 1 + 2 * (4 * r + if η then 6 else 0) ≤
      4 * (4 * r + if η then 6 else 0)) :
    let n := 4 * r + if η then 6 else 0
    ∃ cell : Vertex r η → Grid m,
      ValidCells cell ∧
      Sep2 (label cell) ∧
      Dictionary (label cell) (auxGrid cell) ∧
      (auxGrid cell).card ≤ 2 * n + 6144 * 4 ^ m ∧
      (∀ G₁ G₂ : Finset (Finset (Vertex r η)),
        Graph G₁ → Proper G₁ → Graph G₂ → Proper G₂ →
        edgeOr (label cell) G₁ = edgeOr (label cell) G₂ → G₁ = G₂) ∧
      (∀ G₁ G₂ : Finset (Finset (Vertex r η)),
        Graph G₁ → Proper G₁ → Graph G₂ → Proper G₂ →
        maskedEdgeOr (label cell) G₁ = maskedEdgeOr (label cell) G₂ → G₁ = G₂) ∧
      (∀ (G : Finset (Finset (Vertex r η))),
        Graph G → Proper G → ∀ e ∈ G, ∀ b X,
        maskedEdgeOr (label cell) G b
          (X.image (Sum.inl (β := GridBit m)) ∪ (e.biUnion (label cell)).image (Sum.inr (α := GridBit m))) ↔
          edge (label cell) e b X) ∧
      (∀ (G : Finset (Finset (Vertex r η))) (s : ℕ),
        Graph G → Proper G →
        (Fits (targets (label cell) (auxGrid cell) G) s ↔
          ∃ C : Finset (Vertex r η), Cover G C ∧ (auxGrid cell).card + G.card + C.card ≤ s)) ∧
      (∀ (d : ℕ), d < n / 6 →
        let k := 2 * r + (if η then 3 else 0) + d
        (∃ G_hi : Finset (Finset (Vertex r η)),
          Graph G_hi ∧ Prism.Connected G_hi ∧ Proper G_hi ∧
          (∀ v : Vertex r η, #{e ∈ G_hi | v ∈ e} = 3) ∧
          ExactCover G_hi (k + 1) ∧
          Fits {edgeOr (label cell) G_hi} (3500000 * 4 ^ m * (m + 1) ^ 2) ∧
          Fits {maskedEdgeOr (label cell) G_hi}
            (3500000 * 4 ^ m * (m + 1) ^ 2 + Fintype.card (GridBit m))) ∧
        (∀ G ∈ familyY r η d,
          Graph G ∧ Prism.Connected G ∧ Proper G ∧
          (∀ v : Vertex r η, #{e ∈ G | v ∈ e} = 3) ∧ ExactCover G k) ∧
        (∀ (s : ℕ),
          (s : ℝ) ≤ B_bound n d - 80082 * (n : ℝ) / Real.logb 2 (n : ℝ) →
          let Y := familyY r η d
          let Bad := Y.filter fun G =>
            Fits {edgeOr (label cell) G} s ∨ Fits {maskedEdgeOr (label cell) G} s
          (Bad.card : ℝ) ≤ (Y.card : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))) := by
  have hr4 : 4 ≤ r := by
    have : 4 ≤ 4 ^ m := by
      calc 4 ≤ 4 ^ 2 := by norm_num
        _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  obtain ⟨cell, hvalid, _, hblk, hdisp⟩ := exists_cheapCells (η := η) hm hr_lo hr_hi
  have hsep : Sep2 (label cell) := label_sep2 hvalid
  have hdict : Dictionary (label cell) (auxGrid cell) := auxGrid_dictionary (by omega) cell
  have haux_card : (auxGrid cell).card ≤ 2 * (4 * r + if η then 6 else 0) + 6144 * 4 ^ m := by
    have := auxGrid_card_le (by omega) cell
    rwa [card_vertex r η] at this
  refine ⟨cell, hvalid, hsep, hdict, haux_card,
    fun _ _ h1 h2 h3 h4 => edgeOr_injective hsep h1 h2 h3 h4,
    fun _ _ h1 h2 h3 h4 => maskedEdgeOr_injective hsep h1 h2 h3 h4,
    fun G hG hP e he b X => by convert maskedEdgeOr_cofactor hsep hG hP he b X,
    fun G s hG hP => joint_cost_sep2 hsep hG hP hdict s,
    fun d hd => ⟨cheap_edgeOr_fits hm hr_lo hr_hi hd cell hblk hdisp,
      fun G hG => (mem_filter.mp hG).2,
      fun s hs => adjacent_lower_tail hr4 hd hm_fit cell hvalid s hs⟩⟩

end
end Multi.AdjacentReversal
