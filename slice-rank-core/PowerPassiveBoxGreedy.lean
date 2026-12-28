module

public import PowerIteration

/-! A finite greedy independent-set law, with simultaneous lower bounds
for every independent set. The ambient vertex type need not be finite. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Passive
open Classical Finset

universe u
variable {V : Type u} (N : V → Finset V)

def Independent (S : Finset V) : Prop := ∀ x ∈ S, ∀ y ∈ S, y ∉ N x

private def gain (S : Finset V) (v : V) : ℝ :=
  (if v ∈ S then (#(N v) : ℝ) else 0) + (if v ∉ S.biUnion N then 1 else 0)

/-- The bonus for picking a required vertex pays for every first pick
that obstructs a requirement, even when neighbourhoods overlap. -/
private theorem sum_gain {S A : Finset V} (sub : S ⊆ A) :
    (#A : ℝ) ≤ ∑ v ∈ A, gain N S v := by
  unfold gain
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, filter_mem_eq_of_subset sub,
    filter_notMem_eq_sdiff, sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum, ← Nat.cast_add]
  apply Nat.cast_le.mpr
  have h : #(A ∩ S.biUnion N) ≤ ∑ v ∈ S, #(N v) :=
    (card_le_card inter_subset_right).trans card_biUnion_le
  rw [add_comm]
  exact (card_sdiff_add_card_inter A (S.biUnion N)).symm.trans_le (Nat.add_le_add_left h _)

private theorem branch_bound (symm : ∀ x y, y ∈ N x → x ∈ N y)
    {A S : Finset V} (sub : S ⊆ A) (ind : Independent N S) (v : V)
    {Ω : Type u} {U : Finset Ω} {w : Ω → ℝ} {B : Ω → Finset V}
    (pos : ∀ z ∈ U, 0 ≤ w z)
    (cover : ∀ T ⊆ A \ insert v (N v), Independent N T →
      1 ≤ (∏ x ∈ T, ((#(N x) : ℝ) + 1)) * ∑ z ∈ U, if T ⊆ B z then w z else 0) :
    gain N S v ≤ (∏ x ∈ S, ((#(N x) : ℝ) + 1)) *
      ∑ z ∈ U, if S ⊆ insert v (B z) then w z else 0 := by
  have nn : 0 ≤ ∑ z ∈ U, if S ⊆ insert v (B z) then w z else 0 :=
    sum_nonneg fun z hz => ite_nonneg (pos z hz) le_rfl
  by_cases bad : v ∈ S.biUnion N
  · have miss : v ∉ S := by
      obtain ⟨x,hx,hv⟩ := mem_biUnion.mp bad
      exact fun hs => ind x hx v hs hv
    simp only [gain, miss, bad, not_true_eq_false, ↓reduceIte, add_zero]
    exact mul_nonneg (prod_nonneg fun _ _ => by positivity) nn
  have small : S.erase v ⊆ A \ insert v (N v) := by
    intro x hx
    obtain ⟨ne,hs⟩ := mem_erase.mp hx
    exact mem_sdiff.mpr ⟨sub hs, fun h => (mem_insert.mp h).elim ne
      (fun h' => bad (mem_biUnion.mpr ⟨x,hs,symm v x h'⟩))⟩
  have hs : Independent N (S.erase v) := fun x hx y hy =>
    ind x (mem_erase.mp hx).2 y (mem_erase.mp hy).2
  have bound := (cover _ small hs).trans (mul_le_mul_of_nonneg_left
    (show (∑ z ∈ U, if S.erase v ⊆ B z then w z else 0) ≤
        ∑ z ∈ U, if S ⊆ insert v (B z) then w z else 0 from by
      refine sum_le_sum fun z hz => ?_
      by_cases h : S.erase v ⊆ B z
      · have ht : S ⊆ insert v (B z) := by
          intro x hx
          exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne => h (mem_erase.mpr ⟨ne,hx⟩))
        rw [ite_eq_left h,ite_eq_left ht]
      · rw [ite_eq_right h]
        exact ite_nonneg (pos z hz) le_rfl)
    (prod_nonneg fun _ _ => by positivity))
  by_cases hv : v ∈ S
  · rw [← mul_prod_erase S _ hv, mul_assoc]
    simpa only [gain, ite_eq_left hv, ite_eq_left bad, mul_one]
      using mul_le_mul_of_nonneg_left bound (show 0 ≤ (#(N v) : ℝ) + 1 by positivity)
  · rw [erase_eq_of_notMem hv] at bound
    simpa [gain,hv,bad] using bound

/-- Pick a uniform first vertex, delete its closed neighbourhood and
recurse. The product uses the original degrees, not the smaller degrees
of an induced subgraph. No ordering, nonemptiness or ambient finiteness
assumption is needed. -/
theorem greedy (symm : ∀ x y, y ∈ N x → x ∈ N y) (irr : ∀ x, x ∉ N x)
    (A : Finset V) :
    ∃ (Ω : Type u) (U : Finset Ω) (w : Ω → ℝ) (B : Ω → Finset V),
      (∀ z ∈ U, 0 ≤ w z) ∧ (∑ z ∈ U, w z) = 1 ∧
      (∀ z ∈ U, B z ⊆ A ∧ Independent N (B z)) ∧
      ∀ S ⊆ A, Independent N S →
        1 ≤ (∏ x ∈ S, ((#(N x) : ℝ) + 1)) * ∑ z ∈ U, if S ⊆ B z then w z else 0 := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases empty : A = ∅
    · subst A
      refine ⟨Finset V, {∅}, fun _ => 1, fun _ => ∅, fun _ _ => zero_le_one, by simp,
        fun _ _ => ⟨Subset.rfl, by simp [Independent]⟩, fun S sub _ => ?_⟩
      simp [subset_empty.mp sub]
    have hA : 0 < (#A : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr empty))
    have smaller (v : A) : A \ insert v.val (N v.val) ⊂ A :=
      (ssubset_iff_of_subset sdiff_subset).mpr ⟨v.val,v.property,by simp⟩
    choose Ω U w B pos norm good cover using fun v : A => ih _ (smaller v)
    refine ⟨Sigma Ω, A.attach.sigma U, fun z => w z.1 z.2 * (#A : ℝ)⁻¹,
      fun z => insert z.1.val (B z.1 z.2), ?_, ?_, ?_, ?_⟩
    · exact fun z hz => mul_nonneg (pos _ _ (mem_sigma.mp hz).2) (inv_nonneg.mpr hA.le)
    · rw [← sum_mul, sum_sigma]
      simp only [norm, sum_const, card_attach, nsmul_eq_mul, mul_one, mul_inv_cancel₀ hA.ne']
    · rintro ⟨v,z⟩ hz
      obtain ⟨sub,ind⟩ := good v z (mem_sigma.mp hz).2
      have avoid (x) (hx : x ∈ B v z) : x ∉ N v.val := fun h =>
        (mem_sdiff.mp (sub hx)).2 (mem_insert_of_mem h)
      refine ⟨insert_subset v.property (sub.trans sdiff_subset), ?_⟩
      intro x hx y hy
      rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
      · exact irr _
      · exact avoid y hy
      · exact fun h => avoid x hx (symm _ _ h)
      · exact ind x hx y hy
    · intro S sub ind
      simp only [← ite_zero_mul]
      rw [← sum_mul, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hA, one_mul, sum_sigma, mul_sum]
      have h := sum_gain N sub
      rw [← sum_attach A (gain N S)] at h
      exact h.trans (sum_le_sum fun v _ => branch_bound N symm sub ind v.val (pos v) (cover v))

#check greedy
#print axioms greedy
end SliceCore.TensorTransport.Power.Passive
