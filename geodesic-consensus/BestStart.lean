module

public import GrowingTail

@[expose] public section
namespace GeodesicConsensus.Growing
open Finset Real
open scoped Classical
noncomputable section

variable {K : Type} [Fintype K] [DecidableEq K] {T H : ℕ}

/-- Finite best-start guarantee on the forced radius itself. -/
theorem best_start (F : Word K → Bool) (hf : Consensus F T)
    (dim : Fintype.card K = 2*T+H) (pos : 1 ≤ H) :
    ∃ x ∈ layer K T, 2*(T:ℝ)+1 - 531 * rate (T+1) H 1 ≤ W F x := by
  have cost := all_layers (w := T) F hf dim pos (by omega) (le_refl (1:ℝ))
  dsimp only at cost
  simp only [min_eq_left (show T ≤ Fintype.card K-T by omega),rpow_one,div_one] at cost
  have ne := layer_nonempty (J := K) (w := T) (by omega)
  have mass : (0:ℝ) < (layer K T).card := Nat.cast_pos.mpr (card_pos.mpr ne)
  by_contra! bad
  rw [layerMean,div_le_iff₀ mass,mul_comm,← nsmul_eq_mul,← sum_const] at cost
  apply cost.not_gt
  refine sum_lt_sum_of_nonempty ne fun x hx => ?_
  have b : 2*(T:ℝ)+1 ≤ loss F T x + W F x := by
    unfold loss; exact_mod_cast (show 2*T+1 ≤ 2*T+1-W F x + W F x by omega)
  linarith only [b,bad x hx]

private lemma supported (F : Word K → Bool) (S : Finset K)
    (locality : ∀ x i, i ∉ S → F (flip x i) = F x) (x : Word K) : W F x ≤ S.card := by
  have aux (q : List K) (nd : q.Nodup) (y : Word K) : changes F y q ≤ (S ∩ q.toFinset).card := by
    induction q generalizing y with
    | nil => simp [changes]
    | cons i q ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      have rest := ih tail (flip y i)
      rw [changes,List.toFinset_cons]
      by_cases used : i ∈ S
      · have eq : S ∩ insert i q.toFinset = insert i (S ∩ q.toFinset) := by
          ext j; by_cases h : j = i <;> simp [h,used]
        rw [eq,card_insert_of_notMem (by simp [fresh])]
        unfold jump; split <;> omega
      · have eq : S ∩ insert i q.toFinset = S ∩ q.toFinset := by
          ext j; by_cases h : j = i <;> simp [h,used]
        rw [eq,locality y i used]
        simpa [jump] using rest
  exact Finset.sup_le fun q hq => (aux q (mem_orders.mp hq).1 x).trans (card_le_card inter_subset_left)

/-- Majority on any 2T+1 coordinates is admissible and changes only there. -/
theorem majority_upper (room : 2*T+1 ≤ Fintype.card K) :
    ∃ F : Word K → Bool, Consensus F T ∧ ∀ x, W F x ≤ 2*T+1 := by
  obtain ⟨S,_,size⟩ := exists_subset_card_eq (s := (univ : Finset K)) (n := 2*T+1) (by simpa using room)
  let F := fun x : Word K => decide (T < (S.filter fun i => x i = true).card)
  refine ⟨F,?_,fun x => (supported F S ?_ x).trans_eq size⟩
  · intro x b hx
    have count : (S.filter fun i => x i ≠ b).card ≤ T :=
      (card_le_card (filter_subset_filter _ (subset_univ S))).trans hx
    cases b with
    | false =>
      simp only [Bool.not_eq_false] at count
      simp [F,not_lt.mpr count]
    | true =>
      have split := card_filter_add_card_filter_not (s := S) (fun i => x i = true)
      change (S.filter fun i => ¬ x i = true).card ≤ T at count
      exact decide_eq_true (by omega)
  · intro x i hi
    have eq : (S.filter fun j => flip x i j = true) = S.filter fun j => x j = true := by
      exact filter_congr fun j hj => by simp [flip,show j ≠ i from fun h => hi (h ▸ hj)]
    simp [F,eq]

/-- Uniform epsilon form of the minimax asymptotic: the two comparisons
hold for all dimensions in the indicated window, with the same δ and T₀. -/
theorem leading_term (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ T₀ : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I] (t h : ℕ),
      T₀ ≤ t → Fintype.card I = 2*t+h → 1 ≤ h → (h:ℝ) ≤ δ*(t:ℝ)^((1:ℝ)/5) →
      (∀ F : Word I → Bool, Consensus F t → ∃ x ∈ layer I t, (2-ε)*t < (W F x : ℝ)) ∧
      (∃ F : Word I → Bool, Consensus F t ∧ ∀ x, (W F x : ℝ) ≤ (2+ε)*t) := by
  have cp := tail_pos
  refine ⟨tailConstant ^ ((1:ℝ)/5) * ε ^ ((6:ℝ)/5),by positivity,⌈1/ε⌉₊+1,?_⟩
  intro I fi di t h big dim pos small
  have tp : (0:ℝ) < t := Nat.cast_pos.mpr (by omega)
  constructor
  · intro F hf
    have bound := exceptional F hf dim pos (by omega) he small
    by_contra! bad
    have all : ((layer I t).filter fun x => (W F x : ℝ) ≤ (2-ε)*t) = layer I t :=
      filter_eq_self.mpr bad
    have mass : (0:ℝ) < (layer I t).card := Nat.cast_pos.mpr (card_pos.mpr (layer_nonempty (by omega)))
    rw [all,div_self mass.ne'] at bound
    have hp : (0:ℝ) < h := Nat.cast_pos.mpr pos
    exact bound.not_gt (exp_lt_one_iff.mpr (by exact neg_neg_of_pos (by positivity)))
  · obtain ⟨F,hf,cap⟩ := majority_upper (K := I) (T := t) (by omega)
    refine ⟨F,hf,fun x => ?_⟩
    have lower := (div_le_iff₀ he).mp ((Nat.le_ceil (1/ε)).trans
      (Nat.cast_le.mpr (show ⌈1/ε⌉₊ ≤ t by omega)))
    linarith only [lower,show (W F x : ℝ) ≤ 2*t+1 by exact_mod_cast cap x]

end
end GeodesicConsensus.Growing
