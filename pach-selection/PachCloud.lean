module

public import PachNearSelection

@[expose] public section
noncomputable section
namespace PachSelection
open Finset Metric Topology
variable {k : ℕ} {η : Type}

lemma disjoint_clouds (hk : 0 < k) (x : η → PachPoint k) (N : η → ℕ) {ε : ℝ} (hε : 0 < ε)
    (S : Finset η) : ∃ F : η → Finset (PachPoint k),
      (∀ i ∈ S, (F i).card = N i ∧ ∀ z ∈ F i, dist z (x i) < ε) ∧
      (S : Set η).PairwiseDisjoint F := by
  classical
  let : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨F,hF,hd⟩ := ih
    have hinf := infinite_of_mem_nhds (x i) (ball_mem_nhds _ hε)
    obtain ⟨B,hB,hc⟩ := (hinf.sdiff (S.biUnion F).finite_toSet).exists_subset_card_eq (N i)
    have hdis (j : η) (hj : j ∈ S) : Disjoint B (F j) := disjoint_left.mpr fun z hz hz' =>
      (hB hz).2 (mem_biUnion.mpr ⟨j,hj,hz'⟩)
    let G (j : η) := if j = i then B else F j
    refine ⟨G,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · simp only [G,ite_true]
        exact ⟨hc,fun z hz => mem_ball.mp (hB hz).1⟩
      · rw [show G j = F j from ite_eq_right (show j ≠ i from fun e => hi (e ▸ h))]
        exact hF j h
    · intro j hj l hl hne
      change Disjoint (G j) (G l)
      by_cases hj' : j = i
      · subst j
        simp only [G,ite_true,ite_eq_right (Ne.symm hne)]
        exact hdis l ((mem_insert.mp hl).resolve_left (Ne.symm hne))
      have hjS := (mem_insert.mp hj).resolve_left hj'
      by_cases hl' : l = i
      · subst l; simp only [G,ite_true,ite_eq_right hj']; exact (hdis j hjS).symm
      · simp only [G,ite_eq_right hj',ite_eq_right hl']
        exact hd hjS ((mem_insert.mp hl).resolve_left hl') hne

/-- Round down at denominator `n+M` and trim to exactly `n`. Every
selected subset is charged only to indices having a representative. -/
theorem rounded_cloud [Fintype η] (hk : 0 < k) (x : η → PachPoint k) (p : η → ℝ)
    (hp : ∀ j, 0 < p j) (hs : ∑ j, p j = 1) {ε : ℝ} (hε : 0 < ε)
    (n M : ℕ) (hM : Fintype.card η ≤ M) :
    ∃ X : Finset (PachPoint k), X.card = n ∧ ∀ Y : Finset (PachPoint k), Y ⊆ X →
      ∃ T : Finset η, (Y.card:ℝ) ≤ ((n:ℝ)+M)*∑ j ∈ T, p j ∧
        ∀ j ∈ T, ∃ y ∈ Y, dist y (x j) < ε := by
  classical
  let N := (n:ℝ)+M
  obtain ⟨F,hF,hd⟩ := disjoint_clouds hk x (fun j => ⌊N*p j⌋₊) hε univ
  have hcard (j : η) : (F j).card = ⌊N*p j⌋₊ := (hF j (mem_univ j)).1
  have hm : n ≤ (univ.biUnion F).card := by
    rw [card_biUnion hd]
    have h := sum_le_sum (s := univ) fun j _ => (Nat.lt_floor_add_one (N*p j)).le
    rw [← mul_sum,hs,mul_one,Finset.sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    have he : (n:ℝ) ≤ ∑ j, (⌊N*p j⌋₊:ℝ) := by
      unfold N at h ⊢
      linarith only [h,show (Fintype.card η:ℝ) ≤ M by exact_mod_cast hM]
    simp only [hcard]
    exact_mod_cast he
  obtain ⟨X,hX,hc⟩ := exists_subset_card_eq hm
  refine ⟨X,hc,?_⟩
  intro Y hY
  let T := univ.filter fun j => ∃ y ∈ Y, y ∈ F j
  have hsub : Y ⊆ T.biUnion F := by
    intro y hy
    obtain ⟨j,hj,hjy⟩ := mem_biUnion.mp (hX (hY hy))
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,y,hy,hjy⟩,hjy⟩
  refine ⟨T,?_,?_⟩
  · apply (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    rw [card_biUnion (fun _ _ _ _ h => hd (mem_univ _) (mem_univ _) h),Nat.cast_sum,mul_sum]
    apply sum_le_sum
    intro j _
    rw [hcard]
    exact Nat.floor_le (mul_nonneg (by unfold N; positivity) (hp j).le)
  · intro j hj
    obtain ⟨y,hy,hy'⟩ := (mem_filter.mp hj).2
    exact ⟨y,hy,(hF j (mem_univ j)).2 _ hy'⟩

end PachSelection
