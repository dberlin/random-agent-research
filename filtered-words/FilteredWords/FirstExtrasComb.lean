module

public import FilteredWords.Basic

@[expose] public section

/-! # Antichain sums (last paragraph of note §4)

Abstract form of the final counting step of §4. `D g` is the set of eligible plants strictly below
`g` (a strict partial order: irreflexive and transitive), descendant sets of incomparable elements
are disjoint, and `X` is downward closed. Then the antichains `A ⊆ X` satisfy
`∑_A r^|A| ∏_{g∈A} (1+r)^|D g| ≤ (1+r)^|X|`. -/

set_option linter.unusedSectionVars false

namespace FilteredWords

open Finset

/-- `A` is an antichain for the strict order "below" given by `D`. -/
abbrev IsAnti {G : Type*} (D : G → Finset G) (A : Finset G) : Prop :=
  ∀ g ∈ A, ∀ g' ∈ A, g ∉ D g'

/-- The weight of an antichain. -/
noncomputable def antiWt {G : Type*} [DecidableEq G] (D : G → Finset G) (r : ℝ) (A : Finset G) :
    ℝ :=
  if IsAnti D A then r ^ A.card * ∏ g ∈ A, (1 + r) ^ (D g).card else 0

theorem antiWt_nonneg {G : Type*} [DecidableEq G] (D : G → Finset G) {r : ℝ} (hr : 0 ≤ r)
    (A : Finset G) : 0 ≤ antiWt D r A := by
  unfold antiWt
  split_ifs
  · exact mul_nonneg (pow_nonneg hr _) (prod_nonneg fun _ _ => pow_nonneg (by linarith) _)
  · exact le_rfl

theorem antichain_sum_le {G : Type*} [DecidableEq G] (D : G → Finset G) {r : ℝ} (hr : 0 ≤ r)
    (hirr : ∀ g, g ∉ D g) (htr : ∀ g d, d ∈ D g → D d ⊆ D g) (Y : Finset G)
    (hdis : ∀ g ∈ Y, ∀ g' ∈ Y, g ≠ g' → g ∉ D g' → g' ∉ D g → Disjoint (D g) (D g'))
    (X : Finset G) (hXY : X ⊆ Y) (hX : ∀ g ∈ X, D g ⊆ X) :
    ∑ A ∈ X.powerset, antiWt D r A ≤ (1 + r) ^ X.card := by
  induction hc : X.card using Nat.strong_induction_on generalizing X with
  | _ n ih =>
  subst hc
  rcases X.eq_empty_or_nonempty with rfl | hne
  · simp only [powerset_empty, sum_singleton, card_empty, pow_zero, antiWt]
    split_ifs <;> norm_num
  obtain ⟨m, hmX, hmax⟩ := X.exists_max_image (fun g => (D g).card) hne
  have hm : ∀ g ∈ X, m ∉ D g := by
    intro g hg hmg
    have h1 := htr g m hmg
    have hss : D m ⊂ D g := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨h1, fun h => hirr m (h ▸ hmg)⟩
    have := card_lt_card hss
    exact absurd (hmax g hg) (not_le.2 this)
  set X' := X.erase m with hX'
  have hmX' : m ∉ X' := notMem_erase m X
  have hXins : X = insert m X' := (insert_erase hmX).symm
  have hcard : X.card = X'.card + 1 := by rw [hXins, card_insert_of_notMem hmX']
  have hDm : D m ⊆ X' := by
    intro d hd
    exact mem_erase.2 ⟨fun h => hirr m (h ▸ hd), hX m hmX hd⟩
  -- first part
  have h1 : ∑ A ∈ X'.powerset, antiWt D r A ≤ (1 + r) ^ X'.card := by
    refine ih X'.card (by omega) X' ((erase_subset m X).trans hXY) ?_ rfl
    intro g hg d hd
    exact mem_erase.2 ⟨fun h => hm g (mem_of_mem_erase hg) (h ▸ hd),
      hX g (mem_of_mem_erase hg) hd⟩
  -- second part
  set X'' := X' \ D m with hX''
  have hcard'' : X''.card + (D m).card = X'.card := by
    rw [hX'', card_sdiff_of_subset hDm]
    have := card_le_card hDm
    omega
  have h2 : ∑ A ∈ X''.powerset, antiWt D r A ≤ (1 + r) ^ X''.card := by
    refine ih X''.card (by omega) X'' ((sdiff_subset.trans (erase_subset m X)).trans hXY) ?_ rfl
    intro g hg d hd
    have hgX' := (mem_sdiff.1 hg).1
    have hgX := mem_of_mem_erase hgX'
    refine mem_sdiff.2 ⟨mem_erase.2 ⟨fun h => hm g hgX (h ▸ hd), hX g hgX hd⟩, ?_⟩
    intro hdm
    have hne : g ≠ m := fun h => hmX' (h ▸ hgX')
    have := hdis g (hXY hgX) m (hXY hmX) hne (mem_sdiff.1 hg).2 (hm g hgX)
    exact disjoint_left.1 this hd hdm
  have h3 : ∑ A ∈ X'.powerset, antiWt D r (insert m A) ≤
      r * (1 + r) ^ (D m).card * ∑ A ∈ X''.powerset, antiWt D r A := by
    rw [← sum_subset (powerset_mono.2 (sdiff_subset : X'' ⊆ X'))]
    · rw [mul_sum]
      refine sum_le_sum fun A hA => ?_
      have hA' : A ⊆ X'' := mem_powerset.1 hA
      have hmA : m ∉ A := fun h => hmX' ((mem_sdiff.1 (hA' h)).1)
      unfold antiWt
      by_cases hanti : IsAnti D (insert m A)
      · have hanti' : IsAnti D A := fun g hg g' hg' =>
          hanti g (mem_insert_of_mem hg) g' (mem_insert_of_mem hg')
        split_ifs
        rw [card_insert_of_notMem hmA, prod_insert hmA, pow_succ]
        ring_nf
        exact le_rfl
      · simp only [hanti, ite_false]
        split_ifs
        · exact mul_nonneg (mul_nonneg hr (pow_nonneg (by linarith) _))
            (mul_nonneg (pow_nonneg hr _) (prod_nonneg fun _ _ => pow_nonneg (by linarith) _))
        · simp
    · intro A hA hA''
      have hA' : A ⊆ X' := mem_powerset.1 hA
      obtain ⟨a, haA, haD⟩ : ∃ a ∈ A, a ∈ D m := by
        by_contra hcon
        push Not at hcon
        exact hA'' (mem_powerset.2 fun x hx => mem_sdiff.2 ⟨hA' hx, hcon x hx⟩)
      unfold antiWt
      have : ¬ IsAnti D (insert m A) := fun h =>
        h a (mem_insert_of_mem haA) m (mem_insert_self m A) haD
      simp [this]
  rw [hXins, sum_powerset_insert hmX', ← hXins, hcard, pow_succ]
  have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hr (pow_nonneg (by linarith : 0 ≤ 1 + r) (D m).card))
  have e : (1 + r) ^ (D m).card * (1 + r) ^ X''.card = (1 + r) ^ X'.card := by
    rw [← pow_add]; congr 1; omega
  nlinarith
