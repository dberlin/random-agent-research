module

public import PowerShared

/-! Summing fractional demands costs their weighted sum of singleton counts.
Align only two flags at a time. No simultaneous diagonalization is assumed. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset Module TwoFlags

variable {I F R B : Type} [Fintype I] [Field F] {X : I → Type} [∀ i, Fintype (X i)]
  {T : R → (∀ i, X i) → F} {s : ℝ}

private theorem partial_cover (P : B → R → Prop) (w : B → ℝ) (n : B → ℕ)
    (hw : 0 ≤ w) (decomp : ∀ b, Shared (fun r : {r // P b r} => T r.val) (n b))
    (S : Finset B) :
    ∃ (a : ∀ i, Basis (X i) F (X i → F)) (u : ∀ i, X i → ℝ), 0 ≤ u ∧
      (∀ r, Covers a (T r) u (∑ b ∈ S.filter (fun b => P b r), w b)) ∧
      (∑ i, ∑ x, u i x) ≤ ∑ b ∈ S, w b * (n b : ℝ) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun i => Pi.basisFun F (X i),0,le_rfl,fun r => ⟨le_rfl,fun e _ => ?_⟩,?_⟩ <;> simp
  | @insert b S ne ih =>
    obtain ⟨a,u,nu,old,price⟩ := ih
    obtain ⟨c,v,cv,pv⟩ := (decomp b).cover
    choose d y z hy hz using fun i => exists_common_transport (a i) (a i) (u i) (c i) (v i)
    let m := fun i x => w b * z i x + y i x
    have nn : 0 ≤ m := fun i x => add_nonneg (mul_nonneg (hw b) ((hz i).nonneg x)) ((hy i).nonneg x)
    refine ⟨d,m,nn,fun r => ⟨nn,fun e he => ?_⟩,?_⟩
    · have keep := ((old r).changeBasis hy).2 e he
      unfold m
      rw [sum_add_distrib,← Finset.mul_sum,filter_insert]
      by_cases yes : P b r
      · rw [ite_eq_left yes,sum_insert (fun h => ne (mem_filter.mp h).1)]
        have add : Covers d (T r) z 1 := (cv.covers ⟨r,yes⟩).changeBasis hz
        exact add_le_add (le_mul_of_one_le_right (hw b) (add.2 e he)) keep
      · rw [ite_eq_right yes]
        exact keep.trans (le_add_of_nonneg_left (mul_nonneg (hw b)
          (sum_nonneg fun i _ => (hz i).nonneg _)))
    · have massY : (∑ i, ∑ x, y i x) = ∑ i, ∑ x, u i x :=
        sum_congr rfl fun i _ => Transport.sum_eq (a := a i) (hy i) (nu i) (fun x => x) rfl (fun _ h => h.le)
      have massZ : (∑ i, ∑ x, z i x) = ∑ i, ∑ x, v i x :=
        sum_congr rfl fun i _ => Transport.sum_eq (a := c i) (hz i) (cv.1 i) (fun x => x) rfl (fun _ h => h.le)
      unfold m
      simp_rw [sum_add_distrib,← Finset.mul_sum]
      rw [massZ,massY,sum_insert ne]
      exact add_le_add (mul_le_mul_of_nonneg_left pv (hw b)) price

/-- The initial active-only energy estimate for any finite fractional
cover of the members. Empty lists and empty subfamilies are allowed. -/
theorem fractional_energy [Nonempty I] [Fintype B] (hs : 1 < s)
    (P : B → R → Prop) (w : B → ℝ) (n : B → ℕ) (hw : 0 ≤ w)
    (hc : ∀ r, 1 ≤ ∑ b ∈ univ.filter (fun b => P b r), w b)
    (decomp : ∀ b, Shared (fun r : {r // P b r} => T r.val) (n b)) :
    energy s (fun _ => 1) T ≤ ∑ b, w b * (n b : ℝ) := by
  obtain ⟨a,u,nn,cov,cost⟩ := partial_cover P w n hw decomp univ
  have cover : Simultaneous a T u := ⟨nn,fun r e ne => (hc r).trans ((cov r).2 e ne)⟩
  exact (cover.energy_le_mass hs).trans cost

#print axioms fractional_energy

end SliceCore.TensorTransport.Power
