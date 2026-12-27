import Mathlib
import Switching.Defs

/-!
# Razborov's encoding of restrictions with a deep canonical tree

A restriction `ρ` whose canonical tree has depth at least `s` is recovered by the decoder `Dec`
from a restriction `ρ'` with `j` fewer live positions, `s ≤ j ≤ s + u - 1`, and a string of
`j` symbols `(index in the term, answered letter, bit)`.
-/

namespace DepthThree
namespace Switching

open Classical

variable {ι α : Type}

/-- A code symbol: index of a queried position inside its term, the letter answered on the
path, and a bit that is `true` on the first query of every batch. -/
abbrev Code (α : Type) := ℕ × α × Bool

/-- The positions and answers named by a batch of code symbols. -/
noncomputable def decPos (t : Term ι α) (b : List (Code α)) : List (ι × α) :=
  (b.map (fun e => (e.1, e.2.1))).filterMap (fun e => (t[e.1]?).map (fun x => (x.1, e.2)))

/-- The decoder. -/
noncomputable def Dec : DNF ι α → (ι → Option α) → List (Code α) → (ι → Option α)
  | [], ρ', _ => ρ'
  | _ :: _, ρ', [] => ρ'
  | t :: F, ρ', e :: c =>
    if Term.fals t ρ' then Dec F ρ' (e :: c) else
      clearL (Dec F (setL ρ' (decPos t (e :: c.takeWhile (fun x => !x.2.2))))
          (c.dropWhile (fun x => !x.2.2)))
        ((decPos t (e :: c.takeWhile (fun x => !x.2.2))).map Prod.fst)

theorem Dec_nil (F : DNF ι α) (ρ : ι → Option α) : Dec F ρ [] = ρ := by
  cases F <;> rfl

theorem liveCount_ovr [Fintype ι] (ρ : ι → Option α) (ps : List ι) (g : ι → α)
    (hnd : ps.Nodup) (hlive : ∀ p ∈ ps, ρ p = none) :
    liveCount (ovr ρ ps g) + ps.length = liveCount ρ := by
  unfold liveCount
  have h1 : Finset.univ.filter (fun p => ovr ρ ps g p = none)
      = (Finset.univ.filter (fun p => ρ p = none)).filter (fun p => ¬ p ∈ ps) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hp : p ∈ ps <;> simp [ovr, hp]
  have h2 : (Finset.univ.filter (fun p => ρ p = none)).filter (fun p => p ∈ ps)
      = ps.toFinset := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hlive p h, h⟩⟩
  have h3 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun p => ρ p = none)) (fun p => p ∈ ps)
  rw [h2, List.toFinset_card_of_nodup hnd] at h3
  rw [h1]
  omega

theorem takeWhile_batch {β : Type} (f : β → Code α) (hf : ∀ y, (f y).2.2 = false)
    (ys : List β) (c₁ : List (Code α)) (hc₁ : ∀ e, c₁.head? = some e → e.2.2 = true) :
    (ys.map f ++ c₁).takeWhile (fun x => !x.2.2) = ys.map f ∧
      (ys.map f ++ c₁).dropWhile (fun x => !x.2.2) = c₁ := by
  induction ys with
  | nil =>
    cases c₁ with
    | nil => simp
    | cons e c =>
      have := hc₁ e rfl
      simp [this]
  | cons y ys ih =>
    simp [hf y, ih.1, ih.2]

theorem liveConds_eq_zipIdx (t : Term ι α) (ρ : ι → Option α) :
    liveConds t ρ = (t.zipIdx.filter (fun y => ρ y.1.1 = none)).map Prod.fst := by
  unfold liveConds
  conv_lhs => rw [← List.zipIdx_map_fst 0 t]
  rw [List.filter_map]
  rfl

theorem decPos_batch (t : Term ι α) (g : ι → α)
    (y₀ : (ι × α) × ℕ) (ys : List ((ι × α) × ℕ)) (hY : ∀ y ∈ y₀ :: ys, t[y.2]? = some y.1) :
    decPos t ((y₀.2, g y₀.1.1, true) :: ys.map (fun y => (y.2, g y.1.1, false)))
      = (y₀ :: ys).map (fun y => (y.1.1, g y.1.1)) := by
  unfold decPos
  have e : ((y₀.2, g y₀.1.1, true) :: ys.map (fun y => ((y.2, g y.1.1, false) : Code α))).map
      (fun e => (e.1, e.2.1)) = (y₀ :: ys).map (fun y => (y.2, g y.1.1)) := by
    simp [List.map_map, Function.comp_def]
  rw [e, List.filterMap_map]
  rw [← List.filterMap_eq_map]
  apply List.filterMap_congr
  intro y hy
  simp [hY y hy]

/-- **The encoding.**  If the canonical tree of `F` under `ρ` has depth at least `s`, then `ρ`
is decoded from a restriction `ρ'` with `c.length` fewer live positions and a code `c` with
`s ≤ c.length ≤ s + u - 1`. -/
theorem exists_code [Fintype ι] [Fintype α] [Nonempty α] (u : ℕ) (F : DNF ι α)
    (hF : ∀ t ∈ F, (t.map Prod.fst).Nodup ∧ t.length ≤ u) (ρ : ι → Option α) (s : ℕ)
    (hs : s ≤ (CT F ρ).depth) :
    ∃ (ρ' : ι → Option α) (c : List (Code α)), Dec F ρ' c = ρ ∧ s ≤ c.length ∧
      c.length ≤ s + (u - 1) ∧ (s = 0 → c = []) ∧ (∀ p a, ρ p = some a → ρ' p = some a) ∧
      liveCount ρ' + c.length = liveCount ρ ∧ (∀ e, c.head? = some e → e.2.2 = true) ∧
      (∀ e ∈ c, e.1 < u) := by
  have triv : ∀ (F : DNF ι α) (ρ : ι → Option α),
      ∃ (ρ' : ι → Option α) (c : List (Code α)), Dec F ρ' c = ρ ∧ 0 ≤ c.length ∧
      c.length ≤ 0 + (u - 1) ∧ ((0:ℕ) = 0 → c = []) ∧ (∀ p a, ρ p = some a → ρ' p = some a) ∧
      liveCount ρ' + c.length = liveCount ρ ∧ (∀ e, c.head? = some e → e.2.2 = true) ∧
      (∀ e ∈ c, e.1 < u) := fun F ρ =>
    ⟨ρ, [], Dec_nil F ρ, by simp, by simp, fun _ => rfl, fun _ _ h => h, by simp, by simp,
      by simp⟩
  induction F generalizing ρ s with
  | nil =>
    have : s = 0 := by simpa [CT, LTree.depth] using hs
    subst this
    exact triv _ _
  | cons t F ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hspos
    · exact triv _ _
    have hF' : ∀ t' ∈ F, (t'.map Prod.fst).Nodup ∧ t'.length ≤ u :=
      fun t' ht' => hF t' (List.mem_cons_of_mem _ ht')
    obtain ⟨htnd, htu⟩ := hF t List.mem_cons_self
    by_cases hf : Term.fals t ρ
    · have hCT : CT (t :: F) ρ = CT F ρ := by simp only [CT, hf, ↓reduceIte]
      rw [hCT] at hs
      obtain ⟨ρ', c, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih hF' ρ s hs
      refine ⟨ρ', c, ?_, h2, h3, h4, h5, h6, h7, h8⟩
      cases c with
      | nil => rw [Dec_nil] at h1 ⊢; exact h1
      | cons e c =>
        simp only [Dec, Term.fals_mono h5 hf, ↓reduceIte]
        exact h1
    · -- the first term is not falsified: it is queried
      set Q := liveConds t ρ with hQ
      set ps := Q.map Prod.fst with hps
      have hnd : ps.Nodup :=
        htnd.sublist (List.Sublist.map _ List.filter_sublist)
      have hlive : ∀ p ∈ ps, ρ p = none := liveConds_live t ρ
      set k : (ι → Option α) → LTree ι α :=
        fun ρ₂ => if Term.fals t ρ₂ then CT F ρ₂ else LTree.leaf true with hk
      have hCT : CT (t :: F) ρ = ask ps ρ k := by simp only [CT, hf, ↓reduceIte, hk, hps, hQ]
      obtain ⟨g, hg⟩ := ask_depth ps hnd ρ k
      rw [hCT, hg] at hs
      set ρ₂ := ovr ρ ps g with hρ₂
      have inner : ∃ (ρ₁ : ι → Option α) (c₁ : List (Code α)), Dec F ρ₁ c₁ = ρ₂ ∧
          s - ps.length ≤ c₁.length ∧ c₁.length ≤ (s - ps.length) + (u - 1) ∧
          (s ≤ ps.length → c₁ = []) ∧ (∀ p a, ρ₂ p = some a → ρ₁ p = some a) ∧
          liveCount ρ₁ + c₁.length = liveCount ρ₂ ∧ (∀ e, c₁.head? = some e → e.2.2 = true) ∧
          (∀ e ∈ c₁, e.1 < u) := by
        by_cases hk2 : Term.fals t ρ₂
        · have hkk : k ρ₂ = CT F ρ₂ := by simp only [hk, hk2, ↓reduceIte]
          rw [hkk] at hs
          obtain ⟨ρ₁, c₁, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
            ih hF' ρ₂ (s - ps.length) (by omega)
          exact ⟨ρ₁, c₁, h1, h2, h3, fun h => h4 (by omega), h5, h6, h7, h8⟩
        · have hkk : k ρ₂ = LTree.leaf true := by simp only [hk, hk2, ↓reduceIte]
          rw [hkk] at hs
          simp only [LTree.depth, add_zero] at hs
          exact ⟨ρ₂, [], Dec_nil F ρ₂, by simp; omega, by simp, fun _ => rfl, fun _ _ h => h,
            by simp, by simp, by simp⟩
      obtain ⟨ρ₁, c₁, h1, h2, h3, h4, h5, h6, h7, h8⟩ := inner
      -- the batch is nonempty
      have hpsne : ps ≠ [] := by
        intro hnil
        have hρ₂' : ρ₂ = ρ := by funext p; simp [hρ₂, ovr, hnil]
        have hkk : k ρ₂ = LTree.leaf true := by
          rw [hρ₂']; simp only [hk, hf, ↓reduceIte]
        rw [hkk, hnil] at hs
        simp [LTree.depth] at hs
        omega
      have hQz : Q = (t.zipIdx.filter (fun y => ρ y.1.1 = none)).map Prod.fst :=
        liveConds_eq_zipIdx t ρ
      obtain ⟨y₀, ys, hY⟩ : ∃ y₀ ys, t.zipIdx.filter (fun y => ρ y.1.1 = none) = y₀ :: ys := by
        cases hYY : t.zipIdx.filter (fun y => ρ y.1.1 = none) with
        | nil => rw [hYY] at hQz; simp [hps, hQz] at hpsne
        | cons y₀ ys => exact ⟨y₀, ys, rfl⟩
      have hYmem : ∀ y ∈ y₀ :: ys, t[y.2]? = some y.1 := by
        intro y hy
        rw [← hY] at hy
        exact List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 hy).1
      have hQ' : Q = (y₀ :: ys).map Prod.fst := by rw [hQz, hY]
      have hlen : ps.length = ys.length + 1 := by simp [hps, hQ']
      -- demands
      set ρ' := setL ρ₁ Q with hρ'
      have hρ'mem : ∀ x ∈ t, ρ' x.1 = some x.2 := by
        intro x hx
        by_cases hl : ρ x.1 = none
        · have hxQ : x ∈ Q := List.mem_filter.2 ⟨hx, by simpa using hl⟩
          exact setL_of_mem ρ₁ Q hnd x hxQ
        · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hl
          have hbx : b = x.2 := by
            by_contra hne
            exact hf ⟨x, hx, b, hb, hne⟩
          have hxps : x.1 ∉ ps := fun h => hl (hlive _ h)
          rw [hρ', setL_of_not_mem ρ₁ Q _ hxps]
          apply h5
          rw [hρ₂, ovr_of_not_mem hxps, hb, hbx]
      have hnf' : ¬ Term.fals t ρ' := by
        rintro ⟨x, hx, b, hb, hne⟩
        rw [hρ'mem x hx] at hb
        exact hne (Option.some.inj hb).symm
      have hρ₁ps : ∀ p ∈ ps, ρ₁ p = some (g p) := fun p hp =>
        h5 p _ (by rw [hρ₂, ovr_of_mem hp])
      refine ⟨ρ', (y₀.2, g y₀.1.1, true) :: (ys.map (fun y => ((y.2, g y.1.1, false) : Code α))
        ++ c₁), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Dec, hnf', ↓reduceIte]
        obtain ⟨htw, hdw⟩ := takeWhile_batch (fun y : (ι × α) × ℕ => ((y.2, g y.1.1, false) : Code α))
          (fun _ => rfl) ys c₁ h7
        rw [htw, hdw, decPos_batch t g y₀ ys hYmem]
        have e1 : (y₀ :: ys).map (fun y => (y.1.1, g y.1.1))
            = Q.map (fun x => (x.1, g x.1)) := by
          rw [hQ', List.map_map]; rfl
        rw [e1, setL_map]
        have e2 : (Q.map (fun x => (x.1, g x.1))).map Prod.fst = ps := by
          rw [hps, List.map_map]; rfl
        rw [e2]
        have e3 : ovr ρ' ps g = ρ₁ := by
          funext p
          by_cases hp : p ∈ ps
          · rw [ovr_of_mem hp, hρ₁ps p hp]
          · rw [ovr_of_not_mem hp, hρ', setL_of_not_mem ρ₁ Q p hp]
        rw [e3, h1]
        funext p
        by_cases hp : p ∈ ps
        · simp [clearL, hp, hlive p hp]
        · simp [clearL, hp, hρ₂, ovr]
      · simp only [List.length_cons, List.length_append, List.length_map]; omega
      · have hQlen : ps.length ≤ u := by
          have : ps.length ≤ t.length := by
            rw [hps, List.length_map]; exact List.length_filter_le _ _
          omega
        simp only [List.length_cons, List.length_append, List.length_map]
        by_cases hsp : s ≤ ps.length
        · rw [h4 hsp]; simp; omega
        · omega
      · intro h; omega
      · intro p a hpa
        have hp : p ∉ ps := fun h => by rw [hlive p h] at hpa; cases hpa
        rw [hρ', setL_of_not_mem ρ₁ Q p hp]
        apply h5
        rw [hρ₂, ovr_of_not_mem hp, hpa]
      · have hcount : liveCount ρ' = liveCount ρ₁ := by
          unfold liveCount
          congr 1
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hp : p ∈ ps
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
            rw [hρ', setL_of_mem ρ₁ Q hnd x hx, hρ₁ps _ hp]
            simp
          · rw [hρ', setL_of_not_mem ρ₁ Q p hp]
        have := liveCount_ovr ρ ps g hnd hlive
        rw [← hρ₂] at this
        simp only [List.length_cons, List.length_append, List.length_map]
        rw [hcount]; omega
      · intro e he; simp at he; rw [← he]
      · intro e he
        have hyu : ∀ y ∈ y₀ :: ys, y.2 < u := by
          intro y hy
          have := hYmem y hy
          have : y.2 < t.length := by
            by_contra hcon
            rw [List.getElem?_eq_none (by omega)] at this
            cases this
          omega
        simp only [List.mem_cons, List.mem_append, List.mem_map] at he
        rcases he with rfl | ⟨y, hy, rfl⟩ | he
        · exact hyu y₀ List.mem_cons_self
        · exact hyu y (List.mem_cons_of_mem _ hy)
        · exact h8 e he

end Switching
end DepthThree
