module

public import PachSwapAngle
public import PachRayLargest

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex.Parameters
open Finset
variable {n q : ℕ} {T : FacetSimplex n} (P : T.Parameters)
local notation "ι" => Fin (n+2)

/-- Minimize the omitted sum. An exchange proves that its complement
consists of the largest parameters, with no need for a tie-breaking order. -/
lemma largest_exists (hq : q ≤ n+1) : ∃ I : Finset ι, I.card = q ∧ P.largest I := by
  let S := (univ : Finset ι).powersetCard q
  have hne : S.Nonempty := by
    obtain ⟨I,hI,hq'⟩ := exists_subset_card_eq (s := (univ : Finset ι))
      (show q ≤ (univ : Finset ι).card by rw [card_univ,Fintype.card_fin]; omega)
    exact ⟨I,mem_powersetCard.mpr ⟨hI,hq'⟩⟩
  obtain ⟨I,hI,hm⟩ := exists_min_image S (fun I => ∑ i ∈ I, P.a i) hne
  have hc := (mem_powersetCard.mp hI).2
  refine ⟨I,hc,?_⟩
  intro i hi j hj
  have h' : j ∉ I.erase i := fun he => hj (mem_of_mem_erase he)
  have he := hm (insert j (I.erase i)) (mem_powersetCard.mpr ⟨subset_univ _,by
    rw [card_insert_of_notMem h',card_erase_of_mem hi]; have := card_pos.mpr ⟨i,hi⟩; omega⟩)
  rw [sum_insert h'] at he
  linarith only [he,sum_erase_add I P.a hi]

variable {P} {I J : Finset (Fin (n+2))}

lemma exchange_one {a b : ι} (ha : a ∈ J) (hb : b ∉ J) (hc : J.card < n+2)
    (hq : 2 ≤ J.card) (hmin : ∀ j ∉ J, P.a b ≤ P.a j) (hab : P.a b ≤ P.a a) :
    T.internalAngle (insert b (J.erase a)) ≤ T.internalAngle J ∧
    (P.a b < P.a a → T.internalAngle (insert b (J.erase a)) < T.internalAngle J) := by
  let F := Jᶜ.erase b
  have hne : a ≠ b := fun e => hb (e ▸ ha)
  have hfa : a ∉ F := fun h => mem_compl.mp (mem_of_mem_erase h) ha
  have hfb : b ∉ F := notMem_erase _ _
  have hpos : 0 < P.a a := by linarith only [hab,P.pair_pos hne]
  have hp (i : ι) (hi : i ∈ F) : 0 < P.a i := by
    obtain ⟨hib,hj⟩ := mem_erase.mp hi
    linarith only [hmin i (mem_compl.mp hj),P.pair_pos hib]
  have hF : (insert b (J.erase a))ᶜ = insert a F := by
    ext i
    by_cases hi : i = a
    · subst i; simp [hne]
    · simp [F,hi]
  exact P.exchange_angles ha hb hc hq (insert_erase (mem_compl.mpr hb)).symm hF hfa hfb hp hpos hab

lemma minimum_implies_largest (P : T.Parameters) (hc : J.card < n+2) (hq : 2 ≤ J.card)
    (hm : ∀ K : Finset ι, K.card = J.card → T.internalAngle J ≤ T.internalAngle K) : P.largest J := by
  obtain ⟨b,hb,hmin⟩ := exists_min_image Jᶜ P.a (complement_nonempty hc)
  have hb' := mem_compl.mp hb
  intro i hi j hj
  by_contra! he
  have h := (hmin j (mem_compl.mpr hj)).trans_lt he
  have hlt := (exchange_one (P := P) hi hb' hc hq (fun k hk => hmin k (mem_compl.mpr hk)) h.le).2 h
  apply hlt.not_ge
  apply hm
  rw [card_insert_of_notMem (fun h => hb' (mem_of_mem_erase h)),card_erase_of_mem hi]
  omega

/-- A best competitor with the fewest wrongly omitted vertices cannot
have any. Choosing the least misplaced included parameter ensures that
all common vertices are positive, even for an obtuse simplex. -/
theorem largest_minimizes (hl : P.largest I) (hc : I.card < n+2) (hq : 2 ≤ I.card)
    (hJ : J.card = I.card) : T.internalAngle I ≤ T.internalAngle J := by
  classical
  let S := ((univ : Finset ι).powersetCard I.card).filter fun K => T.internalAngle K ≤ T.internalAngle J
  have hne : S.Nonempty := ⟨J,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hJ⟩,le_rfl⟩⟩
  obtain ⟨K,hK,hm⟩ := exists_min_image S (fun K => (I \ K).card) hne
  obtain ⟨hK,hangle⟩ := mem_filter.mp hK
  have hk := (mem_powersetCard.mp hK).2
  by_cases h : I = K
  · rw [h]; exact hangle
  have hn : (I \ K).Nonempty := sdiff_nonempty.mpr fun hs => h (eq_of_subset_of_card_le hs hk.le)
  have hn' : (K \ I).Nonempty := sdiff_nonempty.mpr fun hs => h (eq_of_subset_of_card_le hs hk.ge).symm
  obtain ⟨b,hb,hbmin⟩ := exists_min_image (I \ K) P.a hn
  obtain ⟨a,ha⟩ := hn'
  obtain ⟨hbI,hbK⟩ := mem_sdiff.mp hb
  obtain ⟨haK,haI⟩ := mem_sdiff.mp ha
  have hmin (j : ι) (hj : j ∉ K) : P.a b ≤ P.a j := by
    by_cases hj' : j ∈ I
    · exact hbmin j (mem_sdiff.mpr ⟨hj',hj⟩)
    · exact hl b hbI j hj'
  have he := (exchange_one haK hbK (by omega) (by omega) hmin (hl b hbI a haI)).1
  have hmem : insert b (K.erase a) ∈ S := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,he.trans hangle⟩
    rw [card_insert_of_notMem (fun h => hbK (mem_of_mem_erase h)),card_erase_of_mem haK]; omega
  have hsub : I \ insert b (K.erase a) ⊂ I \ K := by
    constructor
    · intro i hi
      obtain ⟨hiI,hin⟩ := mem_sdiff.mp hi
      have hne : i ≠ a := fun e => haI (e ▸ hiI)
      exact mem_sdiff.mpr ⟨hiI,fun h' => hin (mem_insert_of_mem (mem_erase.mpr ⟨hne,h'⟩))⟩
    · exact fun hs => (mem_sdiff.mp (hs hb)).2 (mem_insert_self _ _)
  exact ((card_lt_card hsub).not_ge (hm _ hmem)).elim

end PachSelection.FacetSimplex.Parameters
