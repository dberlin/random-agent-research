module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Partition Rank Rigidity in FP^NP (PEER41)

Machine-checked Lean 4.36 formalization of the core combinatorial, probabilistic,
and quantitative exponent theorems for PEER41:
1. Lemma 1: Complete classification of subsets `S ⊆ {0,1}⁴` without a covering
   antipodal pair or distinct covering triple (`covering_classification_iff`).
2. Lemma 2: Quantitative heavy-atom contradiction bounds sharp at `γ* = 1/4`,
   including the weighted Hamming-ball expectation bound.
3. 4-Way sum exponent, description-budget fit (`2α < γ`), Case 1 vs Case 2
   comparison, and concrete rates at `γ = 1/2` (Pass / Strassen) and `γ = 1/3`
   (tree centroid edge).
4. ROABP cut-balance and single-bit-flip invariance lemmas.
-/

namespace PartitionRankRigidityFpnp

open scoped BigOperators

/-! ## Section 1: Lemma 1 — Hypercube Covering Classification on `{0, 1}⁴` -/

abbrev W := Fin 4 → Bool

def complement (w : W) : W := fun i => !(w i)

def hamDist (u v : W) : ℕ :=
  (Finset.univ.filter fun i : Fin 4 => u i ≠ v i).card

def HasCoveringPair (S : Finset W) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, v = complement u

def HasDistinctCoveringTriple (S : Finset W) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ i : Fin 4, ¬(a i = b i ∧ b i = c i)

def InHalfCube (S : Finset W) : Prop :=
  ∃ i : Fin 4, ∃ b : Bool, ∀ w ∈ S, w i = b

def InRadiusOneBall (S : Finset W) : Prop :=
  ∃ v : W, ∀ w ∈ S, hamDist w v ≤ 1

private lemma hamDist_symm (u v : W) : hamDist u v = hamDist v u := by
  unfold hamDist
  congr 1
  ext i
  simp [ne_comm]

private lemma hamDist_le_four (u v : W) : hamDist u v ≤ 4 := by
  unfold hamDist
  calc
    (Finset.univ.filter fun i : Fin 4 => u i ≠ v i).card
        ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_filter_le _ _
    _ = 4 := by decide

private lemma hamDist_complement (u : W) : hamDist u (complement u) = 4 := by
  unfold hamDist complement
  have h : (Finset.univ.filter fun i : Fin 4 => u i ≠ !(u i)) = Finset.univ := by
    ext i
    simp
  rw [h]
  decide

private lemma hamDist_eq_four_iff (u v : W) : hamDist u v = 4 ↔ v = complement u := by
  constructor
  · intro h
    unfold hamDist at h
    have hcard : (Finset.univ.filter fun i : Fin 4 => u i ≠ v i).card =
        (Finset.univ : Finset (Fin 4)).card := by
      simpa using h
    have heq : (Finset.univ.filter fun i : Fin 4 => u i ≠ v i) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by omega)
    funext i
    have hi : i ∈ Finset.univ.filter (fun i : Fin 4 => u i ≠ v i) := by
      rw [heq]; exact Finset.mem_univ i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    unfold complement
    cases h1 : u i <;> cases h2 : v i <;> simp_all
  · rintro rfl
    exact hamDist_complement u

private lemma hamDist_triangle (u v w : W) : hamDist u w ≤ hamDist u v + hamDist v w := by
  unfold hamDist
  have hsub :
      (Finset.univ.filter fun i : Fin 4 => u i ≠ w i) ⊆
      (Finset.univ.filter fun i : Fin 4 => u i ≠ v i) ∪
      (Finset.univ.filter fun i : Fin 4 => v i ≠ w i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_cases huv : u i = v i
    · right; rwa [← huv]
    · left; exact huv
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma hamDist_eq_zero_iff (u v : W) : hamDist u v = 0 ↔ u = v := by
  unfold hamDist
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    have hi := h (Finset.mem_univ i)
    simpa using hi
  · rintro rfl i _
    simp

private lemma hamDist_add_pair_eq (u v w : W) (huv : hamDist u v = 2) :
    hamDist w u + hamDist w v =
      2 + 2 * (Finset.univ.filter fun i : Fin 4 => u i = v i ∧ w i ≠ u i).card := by
  unfold hamDist at huv ⊢
  have hdisj :
      ∀ (p q : Fin 4 → Prop) [DecidablePred p] [DecidablePred q],
        (Finset.univ.filter p).card =
          (Finset.univ.filter fun i => p i ∧ q i).card +
          (Finset.univ.filter fun i => p i ∧ ¬ q i).card := by
    intro p q _ _
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      tauto
    · rw [Finset.disjoint_filter]
      intro i _ h1 h2
      exact h2.2 h1.2
  have hu := hdisj (fun i => w i ≠ u i) (fun i => u i = v i)
  have hv := hdisj (fun i => w i ≠ v i) (fun i => u i = v i)
  have hE :
      (Finset.univ.filter fun i : Fin 4 => w i ≠ v i ∧ u i = v i) =
      (Finset.univ.filter fun i : Fin 4 => u i = v i ∧ w i ≠ u i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by rwa [h2]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rwa [← h1], h1⟩
  have hE' :
      (Finset.univ.filter fun i : Fin 4 => w i ≠ u i ∧ u i = v i) =
      (Finset.univ.filter fun i : Fin 4 => u i = v i ∧ w i ≠ u i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  have hD :
      (Finset.univ.filter fun i : Fin 4 => w i ≠ u i ∧ ¬ u i = v i).card +
      (Finset.univ.filter fun i : Fin 4 => w i ≠ v i ∧ ¬ u i = v i).card =
      (Finset.univ.filter fun i : Fin 4 => u i ≠ v i).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      cases h1 : u i <;> cases h2 : v i <;> cases h3 : w i <;> decide
    · rw [Finset.disjoint_filter]
      intro i _ h1 h2
      cases h1' : u i <;> cases h2' : v i <;> cases h3' : w i <;> simp_all
  rw [hu, hv, hE, hE']
  omega

/-- Theorem 1: Any subset contained in a half-cube has neither a covering pair
nor a distinct covering triple. -/
theorem halfCube_no_cover (S : Finset W) :
    InHalfCube S → ¬ HasCoveringPair S ∧ ¬ HasDistinctCoveringTriple S := by
  rintro ⟨i, b, hS⟩
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    have h1 := hS u hu
    have h2 := hS (complement u) hv
    unfold complement at h2
    cases h3 : u i <;> simp_all
  · rintro ⟨a, ha, b', hb', c, hc, _, _, _, hcov⟩
    exact hcov i ⟨(hS a ha).trans (hS b' hb').symm, (hS b' hb').trans (hS c hc).symm⟩

/-- Theorem 2: Any subset contained in a Hamming ball of radius 1 has neither
a covering pair nor a distinct covering triple. -/
theorem ball_no_cover (S : Finset W) :
    InRadiusOneBall S → ¬ HasCoveringPair S ∧ ¬ HasDistinctCoveringTriple S := by
  rintro ⟨v, hS⟩
  constructor
  · rintro ⟨u, hu, u', hu', rfl⟩
    have h1 := hS u hu
    have h2 := hS (complement u) hu'
    have htri := hamDist_triangle u v (complement u)
    rw [hamDist_complement, hamDist_symm v (complement u)] at htri
    omega
  · rintro ⟨a, ha, b, hb, c, hc, _, _, _, hcov⟩
    let Da := Finset.univ.filter fun i : Fin 4 => a i ≠ v i
    let Db := Finset.univ.filter fun i : Fin 4 => b i ≠ v i
    let Dc := Finset.univ.filter fun i : Fin 4 => c i ≠ v i
    have hcard : (Da ∪ Db ∪ Dc).card < (Finset.univ : Finset (Fin 4)).card := by
      have ha' : Da.card ≤ 1 := hS a ha
      have hb' : Db.card ≤ 1 := hS b hb
      have hc' : Dc.card ≤ 1 := hS c hc
      have hu1 : (Da ∪ Db ∪ Dc).card ≤ (Da ∪ Db).card + Dc.card := Finset.card_union_le _ _
      have hu2 : (Da ∪ Db).card ≤ Da.card + Db.card := Finset.card_union_le _ _
      have huniv : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
      omega
    have hne : (Finset.univ \ (Da ∪ Db ∪ Dc)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset (Fin 4)) ⊆ Da ∪ Db ∪ Dc :=
        Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      omega
    rcases hne with ⟨i, hi⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      not_or, Da, Db, Dc, Finset.mem_filter, not_not] at hi
    rcases hi with ⟨⟨hai, hbi⟩, hci⟩
    exact hcov i ⟨hai.trans hbi.symm, hbi.trans hci.symm⟩

/-- Theorem 3: Every subset of `{0,1}⁴` outside all half-cubes and radius-1
Hamming balls contains either a covering antipodal pair or a distinct covering triple. -/
theorem covering_dichotomy (S : Finset W) :
    ¬ InHalfCube S → ¬ InRadiusOneBall S → HasCoveringPair S ∨ HasDistinctCoveringTriple S := by
  intro hnh hnb
  by_contra h
  push Not at h
  rcases h with ⟨hnp, hnt⟩
  have hS_ne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hnh
    exact ⟨0, false, by simp [hemp]⟩
  have hle3 : ∀ u ∈ S, ∀ v ∈ S, hamDist u v ≤ 3 := by
    intro u hu v hv
    have h4 := hamDist_le_four u v
    by_contra hgt
    have heq4 : hamDist u v = 4 := by omega
    rw [hamDist_eq_four_iff] at heq4
    exact hnp ⟨u, hu, v, hv, heq4⟩
  by_cases h3 : ∃ u ∈ S, ∃ v ∈ S, hamDist u v = 3
  · rcases h3 with ⟨u, hu, v, hv, huv3⟩
    have hcompl_card : (Finset.univ.filter fun i : Fin 4 => u i = v i).card = 1 := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
        (p := fun i : Fin 4 => u i = v i)
      have huniv : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
      unfold hamDist at huv3
      change (Finset.univ.filter fun i : Fin 4 => ¬ u i = v i).card = 3 at huv3
      omega
    rcases Finset.card_eq_one.mp hcompl_card with ⟨i₀, hi₀⟩
    have hui₀ : u i₀ = v i₀ := by
      have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin 4 => u i = v i) := by
        rw [hi₀]; exact Finset.mem_singleton_self i₀
      simpa using hmem
    have hneq_other : ∀ j : Fin 4, j ≠ i₀ → u j ≠ v j := by
      intro j hj heq
      have hmem : j ∈ Finset.univ.filter (fun i : Fin 4 => u i = v i) := by
        simpa using heq
      rw [hi₀, Finset.mem_singleton] at hmem
      exact hj hmem
    have hw_ex : ∃ w ∈ S, w i₀ ≠ u i₀ := by
      by_contra hall
      push Not at hall
      exact hnh ⟨i₀, u i₀, hall⟩
    rcases hw_ex with ⟨w, hw, hwi₀⟩
    apply hnt
    refine ⟨u, hu, v, hv, w, hw, ?_, ?_, ?_, ?_⟩
    · intro heq
      rw [heq] at huv3
      have : hamDist v v = 0 := (hamDist_eq_zero_iff v v).mpr rfl
      omega
    · intro heq; exact hwi₀ (by rw [heq])
    · intro heq; exact hwi₀ (by rw [← heq, hui₀])
    · intro i ⟨huv_i, hvw_i⟩
      by_cases hi : i = i₀
      · subst hi; exact hwi₀ (hvw_i.symm.trans hui₀.symm)
      · exact hneq_other i hi huv_i
  · push Not at h3
    have hle2 : ∀ u ∈ S, ∀ v ∈ S, hamDist u v ≤ 2 := by
      intro u hu v hv
      have := hle3 u hu v hv
      have := h3 u hu v hv
      omega
    by_cases h2 : ∃ u ∈ S, ∃ v ∈ S, hamDist u v = 2
    · rcases h2 with ⟨u, hu, v, hv, huv2⟩
      have hE_card : (Finset.univ.filter fun i : Fin 4 => u i = v i).card = 2 := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
          (p := fun i : Fin 4 => u i = v i)
        have huniv : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
        unfold hamDist at huv2
        change (Finset.univ.filter fun i : Fin 4 => ¬ u i = v i).card = 2 at huv2
        omega
      rcases Finset.card_eq_two.mp hE_card with ⟨k₁, k₂, hk12, hEeq⟩
      have hk1_mem : u k₁ = v k₁ := by
        have : k₁ ∈ Finset.univ.filter (fun i : Fin 4 => u i = v i) := by
          rw [hEeq]; simp
        simpa using this
      have hk2_mem : u k₂ = v k₂ := by
        have : k₂ ∈ Finset.univ.filter (fun i : Fin 4 => u i = v i) := by
          rw [hEeq]; simp
        simpa using this
      have hE_iff : ∀ i : Fin 4, u i = v i ↔ i = k₁ ∨ i = k₂ := by
        intro i
        have := Finset.ext_iff.mp hEeq i
        simpa using this
      have h_at_most_one_E : ∀ w ∈ S, ¬(w k₁ ≠ u k₁ ∧ w k₂ ≠ u k₂) := by
        intro w hw ⟨h1, h2'⟩
        have hsum := hamDist_add_pair_eq u v w huv2
        have hwu := hle2 w hw u hu
        have hwv := hle2 w hw v hv
        have hsub : {k₁, k₂} ⊆ Finset.univ.filter (fun i : Fin 4 => u i = v i ∧ w i ≠ u i) := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hi with rfl | rfl
          · exact ⟨hk1_mem, h1⟩
          · exact ⟨hk2_mem, h2'⟩
        have hcard2 : 2 ≤ (Finset.univ.filter fun i : Fin 4 => u i = v i ∧ w i ≠ u i).card := by
          have := Finset.card_le_card hsub
          rwa [Finset.card_pair hk12] at this
        omega
      have hw1_ex : ∃ w₁ ∈ S, w₁ k₁ ≠ u k₁ := by
        by_contra hall; push Not at hall; exact hnh ⟨k₁, u k₁, hall⟩
      have hw2_ex : ∃ w₂ ∈ S, w₂ k₂ ≠ u k₂ := by
        by_contra hall; push Not at hall; exact hnh ⟨k₂, u k₂, hall⟩
      rcases hw1_ex with ⟨w₁, hw₁, hw1_k1⟩
      rcases hw2_ex with ⟨w₂, hw₂, hw2_k2⟩
      have hw1_k2 : w₁ k₂ = u k₂ := by
        by_contra hne; exact h_at_most_one_E w₁ hw₁ ⟨hw1_k1, hne⟩
      have hw2_k1 : w₂ k₁ = u k₁ := by
        by_contra hne; exact h_at_most_one_E w₂ hw₂ ⟨hne, hw2_k2⟩
      have h_agree_D_of_diff_E :
          ∀ x ∈ S, ∀ y ∈ S, x k₁ ≠ y k₁ → x k₂ ≠ y k₂ →
            ∀ i : Fin 4, u i ≠ v i → x i = y i := by
        intro x hx y hy hdk1 hdk2 i hiD
        by_contra hxy
        have hi_ne_k1 : i ≠ k₁ := fun h => hiD (h ▸ hk1_mem)
        have hi_ne_k2 : i ≠ k₂ := fun h => hiD (h ▸ hk2_mem)
        have hsub : ({k₁, k₂, i} : Finset (Fin 4)) ⊆
            Finset.univ.filter (fun j : Fin 4 => x j ≠ y j) := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hj with rfl | rfl | rfl
          · exact hdk1
          · exact hdk2
          · exact hxy
        have h3card : ({k₁, k₂, i} : Finset (Fin 4)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hi_ne_k2)]
          simp [hk12, Ne.symm hi_ne_k1]
        have hle := hle2 x hx y hy
        unfold hamDist at hle
        have := Finset.card_le_card hsub
        omega
      have hw12_D : ∀ i : Fin 4, u i ≠ v i → w₁ i = w₂ i :=
        h_agree_D_of_diff_E w₁ hw₁ w₂ hw₂
          (by rwa [hw2_k1]) (by rw [hw1_k2]; exact Ne.symm hw2_k2)
      let center : W := fun i => if u i = v i then u i else w₁ i
      apply hnb
      refine ⟨center, fun w hw => ?_⟩
      by_cases hwk1 : w k₁ = u k₁
      · by_cases hwk2 : w k₂ = u k₂
        · -- w agrees with center on both k₁ and k₂; can differ on at most 1 coord of D
          by_contra hgt
          have hcard2 : 2 ≤ (Finset.univ.filter fun i : Fin 4 => w i ≠ center i).card := by
            unfold hamDist at hgt; omega
          have hsub :
              insert k₁ (Finset.univ.filter fun i : Fin 4 => w i ≠ center i) ⊆
              Finset.univ.filter (fun i : Fin 4 => w i ≠ w₁ i) := by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            rcases hi with rfl | hwc
            · rw [hwk1]; exact Ne.symm hw1_k1
            · have hiD : u i ≠ v i := by
                intro heq
                rcases (hE_iff i).mp heq with rfl | rfl
                · apply hwc; simp [center, hk1_mem, hwk1]
                · apply hwc; simp [center, hk2_mem, hwk2]
              simpa [center, hiD] using hwc
          have hk1_not : k₁ ∉ Finset.univ.filter (fun i : Fin 4 => w i ≠ center i) := by
            simp [center, hk1_mem, hwk1]
          have h3le : 3 ≤ hamDist w w₁ := by
            unfold hamDist
            have := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hk1_not] at this
            omega
          have := hle2 w hw w₁ hw₁
          omega
        · -- w agrees on k₁, differs on k₂ → agrees with w₁ (= center) on D
          have hD_eq : ∀ i : Fin 4, u i ≠ v i → w i = w₁ i :=
            h_agree_D_of_diff_E w hw w₁ hw₁
              (by rw [hwk1]; exact Ne.symm hw1_k1) (by rwa [hw1_k2])
          have hsub : (Finset.univ.filter fun i : Fin 4 => w i ≠ center i) ⊆ {k₂} := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
            by_cases hiE : u i = v i
            · rcases (hE_iff i).mp hiE with rfl | rfl
              · exfalso; apply hi; simp [center, hk1_mem, hwk1]
              · rfl
            · exfalso; apply hi; simp [center, hiE, hD_eq i hiE]
          unfold hamDist
          exact (Finset.card_le_card hsub).trans (by simp)
      · -- w differs on k₁ → agrees on k₂ → agrees with w₂ (= w₁ = center) on D
        have hwk2 : w k₂ = u k₂ := by
          by_contra hne; exact h_at_most_one_E w hw ⟨hwk1, hne⟩
        have hD_eq : ∀ i : Fin 4, u i ≠ v i → w i = w₂ i :=
          h_agree_D_of_diff_E w hw w₂ hw₂
            (by rwa [hw2_k1]) (by rw [hwk2]; exact Ne.symm hw2_k2)
        have hsub : (Finset.univ.filter fun i : Fin 4 => w i ≠ center i) ⊆ {k₁} := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
          by_cases hiE : u i = v i
          · rcases (hE_iff i).mp hiE with rfl | rfl
            · rfl
            · exfalso; apply hi; simp [center, hk2_mem, hwk2]
          · exfalso; apply hi
            simp [center, hiE, hD_eq i hiE, hw12_D i hiE]
        unfold hamDist
        exact (Finset.card_le_card hsub).trans (by simp)
    · push Not at h2
      rcases hS_ne with ⟨v, hv⟩
      apply hnb
      refine ⟨v, fun w hw => ?_⟩
      have := hle2 w hw v hv
      have := h2 w hw v hv
      omega

/-- Theorem 4 (Lemma 1): Complete iff classification of subsets of `{0,1}⁴`
avoiding both a covering antipodal pair and a distinct covering triple. -/
theorem covering_classification_iff (S : Finset W) :
    (¬ HasCoveringPair S ∧ ¬ HasDistinctCoveringTriple S) ↔
      (InHalfCube S ∨ InRadiusOneBall S) := by
  constructor
  · intro ⟨hnp, hnt⟩
    by_contra h
    push Not at h
    rcases covering_dichotomy S h.1 h.2 with hp | ht
    · exact hnp hp
    · exact hnt ht
  · rintro (hh | hb)
    · exact halfCube_no_cover S hh
    · exact ball_no_cover S hb

/-! ## Section 2: Lemma 2 — Quantitative Heavy-Atom Contradiction Inequalities -/

/-- Theorem 5: The complement of any half-cube in `{0,1}⁴` has cardinality 8. -/
theorem halfCube_card_compl (i : Fin 4) (b : Bool) :
    (Finset.univ.filter fun w : W => w i ≠ b).card = 8 := by
  revert i b
  decide

/-- Theorem 6: The complement of any radius-1 Hamming ball in `{0,1}⁴` has cardinality 11. -/
theorem ball_card_compl (v : W) :
    (Finset.univ.filter fun w : W => ¬ hamDist w v ≤ 1).card = 11 := by
  revert v
  decide

/-- Theorem 7: Half-cube marginal contradiction inequality for `γ > 1/4`. -/
theorem halfCube_marginal_contradiction {γ n : ℝ}
    (hγ : γ > 1 / 4) (hn : n > 136 / (4 * γ - 1)) :
    8 * ((4 * γ - 1) / 34) < γ - 1 / n := by
  have hpos : 4 * γ - 1 > 0 := by linarith
  have hn_pos : n > 0 := by
    have : 136 / (4 * γ - 1) > 0 := div_pos (by norm_num) hpos
    linarith
  have hinv : 1 / n < (4 * γ - 1) / 136 := by
    rw [div_lt_div_iff₀ hn_pos (by norm_num : (136 : ℝ) > 0)]
    have hmul : 136 < n * (4 * γ - 1) := (div_lt_iff₀ hpos).mp hn
    linarith
  linarith

/-- Theorem 8: Radius-1 Hamming ball expectation contradiction inequality for `γ > 1/4`. -/
theorem ball_expectation_contradiction {γ n : ℝ}
    (hγ : γ > 1 / 4) (hn : n > 136 / (4 * γ - 1)) :
    1 + 33 * ((4 * γ - 1) / 34) < 4 * (γ - 1 / n) := by
  have hpos : 4 * γ - 1 > 0 := by linarith
  have hn_pos : n > 0 := by
    have : 136 / (4 * γ - 1) > 0 := div_pos (by norm_num) hpos
    linarith
  have hinv : 1 / n < (4 * γ - 1) / 136 := by
    rw [div_lt_div_iff₀ hn_pos (by norm_num : (136 : ℝ) > 0)]
    have hmul : 136 < n * (4 * γ - 1) := (div_lt_iff₀ hpos).mp hn
    linarith
  linarith

/-- Theorem 9: Weighted Hamming-ball expectation bound: if every point outside
the radius-1 ball around `v` has probability `< ε`, then the expected Hamming
distance to `v` is strictly less than `1 + 33 ε`. -/
theorem weighted_hamming_ball_bound (p : W → ℝ) (v : W) (ε : ℝ)
    (hp_nonneg : ∀ w, 0 ≤ p w)
    (hp_sum : ∑ w : W, p w = 1)
    (hlight : ∀ w, ¬ hamDist w v ≤ 1 → p w < ε) :
    ∑ w : W, (hamDist w v : ℝ) * p w < 1 + 33 * ε := by
  let B := Finset.univ.filter fun w : W => hamDist w v ≤ 1
  let Bc := Finset.univ.filter fun w : W => ¬ hamDist w v ≤ 1
  have hsplit :
      ∑ w : W, (hamDist w v : ℝ) * p w =
        (∑ w ∈ B, (hamDist w v : ℝ) * p w) + (∑ w ∈ Bc, (hamDist w v : ℝ) * p w) := by
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun w : W => hamDist w v ≤ 1) (fun w => (hamDist w v : ℝ) * p w)).symm
  have hp_split : (∑ w ∈ B, p w) + (∑ w ∈ Bc, p w) = 1 := by
    rw [← hp_sum]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : W => hamDist w v ≤ 1) p
  have hB_le : ∑ w ∈ B, (hamDist w v : ℝ) * p w ≤ ∑ w ∈ B, p w := by
    apply Finset.sum_le_sum
    intro w hw
    have hd : hamDist w v ≤ 1 := (Finset.mem_filter.mp hw).2
    have hdR : (hamDist w v : ℝ) ≤ 1 := by exact_mod_cast hd
    nlinarith [hp_nonneg w]
  have hBc_nonempty : Bc.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h11 := ball_card_compl v
    change Bc.card = 11 at h11
    rw [hemp] at h11
    norm_num at h11
  have hBc_lt : ∑ w ∈ Bc, (hamDist w v : ℝ) * p w < (∑ w ∈ Bc, p w) + 33 * ε := by
    have hstep1 : ∑ w ∈ Bc, (hamDist w v : ℝ) * p w ≤ ∑ w ∈ Bc, (p w + 3 * p w) := by
      apply Finset.sum_le_sum
      intro w _
      have hd : hamDist w v ≤ 4 := hamDist_le_four w v
      have hdR : (hamDist w v : ℝ) ≤ 4 := by exact_mod_cast hd
      nlinarith [hp_nonneg w]
    have hstep2 : ∑ w ∈ Bc, (3 : ℝ) * p w < ∑ _w ∈ Bc, (3 : ℝ) * ε := by
      apply Finset.sum_lt_sum_of_nonempty hBc_nonempty
      intro w hw
      have hpw : p w < ε := hlight w (Finset.mem_filter.mp hw).2
      linarith
    have hconst : ∑ _w ∈ Bc, (3 : ℝ) * ε = 33 * ε := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have h11 : Bc.card = 11 := ball_card_compl v
      rw [h11]
      push_cast
      ring
    rw [Finset.sum_add_distrib] at hstep1
    linarith
  linarith

/-! ## Section 3: 4-Way Sum Exponent, Description Budget, and Concrete Rates -/

/-- Theorem 10: Positivity of the saving exponent `δ(γ) = (3 - ω₀)(4γ - 1) / 34`. -/
theorem delta_gamma_pos {γ ω₀ : ℝ} (hγ : γ > 1 / 4) (hω : ω₀ < 3) :
    (3 - ω₀) * (4 * γ - 1) / 34 > 0 := by
  have h1 : 3 - ω₀ > 0 := by linarith
  have h2 : 4 * γ - 1 > 0 := by linarith
  have h3 : (3 - ω₀) * (4 * γ - 1) > 0 := mul_pos h1 h2
  linarith

/-- Theorem 11: Pure `L`-saving inequality: for `0 < α < δ / 4`, `4α + (1 - δ) < 1`. -/
theorem pure_L_saving {γ ω₀ α : ℝ}
    (_hγ : γ > 1 / 4) (_hω : ω₀ < 3) (_hα0 : 0 < α)
    (hα : α < ((3 - ω₀) * (4 * γ - 1) / 34) / 4) :
    4 * α + (1 - (3 - ω₀) * (4 * γ - 1) / 34) < 1 := by
  linarith

/-- Theorem 12: Description budget fits: `2α < γ` so `R² N^{1-γ} ≪ N`. -/
theorem description_budget_fits {γ ω₀ α : ℝ}
    (hγ : γ > 1 / 4) (hω : 2 ≤ ω₀)
    (hα : α < ((3 - ω₀) * (4 * γ - 1) / 34) / 4) :
    2 * α < γ := by
  have hpos : 4 * γ - 1 > 0 := by linarith
  have h1 : (3 - ω₀) * (4 * γ - 1) ≤ 1 * (4 * γ - 1) := by nlinarith
  linarith

/-- Theorem 13: Case 1 (antipodal covering pair) is at least as fast as Case 2
(fast matrix multiplication) whenever `ω₀ ≥ 2`. -/
theorem case1_faster_than_case2 {ω₀ ε : ℝ} (hω : 2 ≤ ω₀) (hε : 0 < ε) :
    1 - ε ≤ 1 - (3 - ω₀) * ε := by
  nlinarith

/-- Theorem 14: Exact rate at `γ = 1/2` with `ω₀ = 9/4` is `3 / 544`. -/
theorem pass_gamma_half_rate :
    ((3 : ℝ) - 9 / 4) * (4 * (1 / 2) - 1) / (4 * 34) = 3 / 544 := by
  norm_num

/-- Theorem 15: Strassen exponent (`ω₀ = 2.8074`) at `γ = 1/2` exceeds `0.0014`. -/
theorem strassen_gamma_half_pos :
    ((3 : ℝ) - 2.8074) * (4 * (1 / 2) - 1) / (4 * 34) > 0.0014 := by
  norm_num

/-! ## Section 4: Tree Centroid Edge Corollary (`γ = 1/3`) and ROABP Cut Lemmas -/

/-- Theorem 16: Exact rate at the tree centroid edge balance `γ = 1/3` with `ω₀ = 9/4`. -/
theorem tree_centroid_gamma_third_rate :
    ((3 : ℝ) - 9 / 4) * (4 * (1 / 3) - 1) / (4 * 34) = 1 / 544 := by
  norm_num

/-- Theorem 17: ROABP cut balance: for `n ≥ 2`, `⌊n / 2⌋` satisfies
`n / 2 - 1 ≤ ⌊n / 2⌋ ≤ n / 2` (and `n / 2` lies in `[n / 2 - 1, (n + 1) / 2]`). -/
theorem roabp_cut_balance (n : ℕ) (_hn : 2 ≤ n) :
    (1 / 2 : ℝ) * (n : ℝ) - 1 ≤ (⌊(n : ℝ) / 2⌋ : ℝ) ∧
      (⌊(n : ℝ) / 2⌋ : ℝ) ≤ (n : ℝ) / 2 := by
  constructor
  · have h := Int.sub_one_lt_floor ((n : ℝ) / 2)
    linarith
  · exact Int.floor_le ((n : ℝ) / 2)

/-- Single-coordinate bit flip on `{0,1}ⁿ`. -/
def flipBit {n : ℕ} (j : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => if i = j then !(x i) else x i

/-- Restriction of `x : Fin n → Bool` to coordinates in `S`. -/
def restrictCut {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    {i : Fin n // i ∈ S} → Bool :=
  fun i => x i.1

/-- Restriction of `x : Fin n → Bool` to coordinates outside `S`. -/
def restrictCompl {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    {i : Fin n // i ∉ S} → Bool :=
  fun i => x i.1

/-- Theorem 18: Single-bit-flip Beneš closure preserves every cut `S`: for any
factorized term `u (x|_S) * v (x|_{Sᶜ})`, composing with `flipBit j` yields a
factorized term `u' (x|_S) * v' (x|_{Sᶜ})` on the exact same cut `S`, modifying
only `u` when `j ∈ S` and only `v` when `j ∉ S`. -/
theorem bit_flip_preserves_cut {n : ℕ} {R : Type*} [Mul R]
    (j : Fin n) (S : Finset (Fin n))
    (u : ({i : Fin n // i ∈ S} → Bool) → R)
    (v : ({i : Fin n // i ∉ S} → Bool) → R) :
    ∃ (u' : ({i : Fin n // i ∈ S} → Bool) → R)
      (v' : ({i : Fin n // i ∉ S} → Bool) → R),
      (∀ x : Fin n → Bool,
        u (restrictCut S (flipBit j x)) * v (restrictCompl S (flipBit j x)) =
          u' (restrictCut S x) * v' (restrictCompl S x)) ∧
      (j ∈ S → v' = v) ∧
      (j ∉ S → u' = u) := by
  by_cases hj : j ∈ S
  · refine ⟨fun y => u (fun i => if i.1 = j then !(y i) else y i), v, ?_, fun _ => rfl,
      fun h => absurd hj h⟩
    intro x
    have hu : restrictCut S (flipBit j x) =
        fun i => if i.1 = j then !(restrictCut S x i) else restrictCut S x i := rfl
    have hv : restrictCompl S (flipBit j x) = restrictCompl S x := by
      funext i
      have hij : i.1 ≠ j := fun h => i.2 (h ▸ hj)
      simp [restrictCompl, flipBit, hij]
    rw [hu, hv]
  · refine ⟨u, fun y => v (fun i => if i.1 = j then !(y i) else y i), ?_,
      fun h => absurd h hj, fun _ => rfl⟩
    intro x
    have hu : restrictCut S (flipBit j x) = restrictCut S x := by
      funext i
      have hij : i.1 ≠ j := fun h => hj (h ▸ i.2)
      simp [restrictCut, flipBit, hij]
    have hv : restrictCompl S (flipBit j x) =
        fun i => if i.1 = j then !(restrictCompl S x i) else restrictCompl S x i := rfl
    rw [hu, hv]

end PartitionRankRigidityFpnp
