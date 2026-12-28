module

public import PowerContractFamily

/-! Member classes may have incompatible flags. Merge two at a time
with a maximum, never averaging away a required unit threshold. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset Module TwoFlags

variable {I F R K : Type*} [Fintype I] [Nonempty I] [Field F] {X : I → Type*}
  [∀ i, Fintype (X i)] {s : ℝ} {ρ : I → ℝ}

def part (T : R → (∀ i, X i) → F) (c : R → K) (k : K) := fun r : {r // c r = k} => T r.val

private theorem partial_union (hs : 1 < s) (hr : ∀ i, 0 < ρ i) (T : R → (∀ i, X i) → F)
    (c : R → K) (S : Finset K) :
    ∃ (b : ∀ i, Basis (X i) F (X i → F)) (u : ∀ i, X i → ℝ), 0 ≤ u ∧
      (∀ r, c r ∈ S → Covers b (T r) u 1) ∧ pathEnergy s ρ u ≤ ∑ k ∈ S, energy s ρ (part T c k) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun i => Pi.basisFun F (X i),0,le_rfl,by simp,?_⟩
    simp [pathEnergy,Real.zero_rpow (show s ≠ 0 by linarith)]
  | @insert k S ne ih =>
    obtain ⟨a,w,hw,old,price⟩ := ih
    obtain ⟨b,v,opt,_⟩ := exists_optimum hs (fun i => (hr i).le) (part T c k)
    choose d u z hu hz using fun i => exists_common_transport (a i) (a i) (w i) (b i) (v i)
    let y := fun i j => max (u i j) (z i j)
    have nn : 0 ≤ y := fun i j => ((hu i).nonneg j).trans (le_max_left ..)
    refine ⟨d,y,nn,fun r mem => ⟨nn,fun e he => ?_⟩,?_⟩
    · rcases mem_insert.mp mem with eq | kept
      · have cov : Covers d (T r) z 1 := (opt.cover.covers ⟨r,eq⟩).changeBasis hz
        exact (cov.2 e he).trans (sum_le_sum fun i _ => le_max_right ..)
      · exact (((old r kept).changeBasis hu).2 e he).trans (sum_le_sum fun i _ => le_max_left ..)
    · have sp : 0 < s := by linarith
      rw [sum_insert ne,opt.energy_eq,← change_energy sp ρ opt.cover.1 hz]
      refine le_trans ?_ (add_le_add_right ((change_energy sp ρ hw hu).trans_le price) _)
      unfold pathEnergy
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      unfold y
      rcases le_total (u i j) (z i j) with le | le
      · rw [max_eq_right le]
        exact le_add_of_nonneg_right (mul_nonneg (hr i).le (Real.rpow_nonneg ((hu i).nonneg j) _))
      · rw [max_eq_left le]
        exact le_add_of_nonneg_left (mul_nonneg (hr i).le (Real.rpow_nonneg ((hz i).nonneg j) _))

theorem energy_union [Fintype K] (hs : 1 < s) (hr : ∀ i, 0 < ρ i)
    (T : R → (∀ i, X i) → F) (c : R → K) :
    energy s ρ T ≤ ∑ k, energy s ρ (part T c k) := by
  obtain ⟨b,u,nn,hc,cost⟩ := partial_union hs hr T c univ
  have cov : Simultaneous b T u := ⟨nn,fun r => (hc r (mem_univ _)).2⟩
  exact (cov.energy_le hs hr).trans cost

#check energy_union
#print axioms energy_union
end SliceCore.TensorTransport.Power
