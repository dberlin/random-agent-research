module

public import PowerAlign

/-! Align each deleted family with the full one independently. The same
basis in a pair works for every surviving member and its thresholds. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Module Finset TwoFlags Filter Topology

variable {I F R : Type*} [Fintype I] [Field F] {X : I → Type*} [∀ i, Fintype (X i)]
  {s h : ℝ} {ρ : I → ℝ} {a : ∀ i, Basis (X i) F (X i → F)}
  {T : R → (∀ i, X i) → F} {w v : ∀ i, X i → ℝ}

def omitMember (T : R → (∀ i, X i) → F) (r : R) := fun j : {j : R // j ≠ r} => T j.val

def target (r j : R) (t : ℝ) := 1 - if r = j then t else 0

theorem member_feasible (hs : 1 < s) (opt : Optimum s ρ T a w) (r : R)
    (hv : Simultaneous a (omitMember T r) v) (lo : ∀ j, Covers a (T j) v (1-h))
    (pos : pathEnergy s ρ v < pathEnergy s ρ w → 0 < h) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, Covers a (T j) (memberPath s ρ w v h t) (target r j t) := by
  have enough : ∀ᶠ t in 𝓝[>] (0 : ℝ), pathEnergy s ρ v < pathEnergy s ρ w → t < h := by
    by_cases p : pathEnergy s ρ v < pathEnergy s ρ w
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (pos p))] with t ht _
      exact ht
    · exact Eventually.of_forall fun _ l => (p l).elim
  filter_upwards [enough,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t small h0 h1
  have ht := (show (0 : ℝ) < t from h0).le
  have ht' := (show t < 1 from h1).le
  intro j
  have full := opt.cover.covers j
  have kept (ne : r ≠ j) : Covers a (T j) v 1 := hv.covers ⟨j,Ne.symm ne⟩
  unfold memberPath target
  split
  next loss =>
    split
    next =>
      obtain ⟨nn,good⟩ := mean_feasible hs full.1 hv.1 ht ht'
      refine ⟨nn,fun e he => ?_⟩
      split
      next => exact (good e (full.2 e he)).1
      next ne => rw [sub_zero]; exact (good e (full.2 e he)).2 ((kept ne).2 e he)
    next =>
      have hp := pos loss
      have nn := div_nonneg ht hp.le
      have le := (div_le_one hp).mpr (small loss).le
      obtain ⟨nonneg,eq⟩ := segment_feasible full.1 hv.1 nn le
      refine ⟨nonneg,fun e he => ?_⟩
      rw [eq]
      have p := mul_le_mul_of_nonneg_left (full.2 e he) (sub_nonneg.mpr le)
      split
      next =>
        have q := mul_le_mul_of_nonneg_left ((lo j).2 e he) nn
        linarith only [p,q,div_mul_cancel₀ t hp.ne']
      next ne => linarith only [p,mul_le_mul_of_nonneg_left ((kept ne).2 e he) nn]
  next =>
    refine ⟨full.1,fun e he => le_trans ?_ (full.2 e he)⟩
    split <;> linarith

/-- This is a statement about a given deleted cover, not necessarily a
minimum; no positive-energy or nonempty-support assumptions are needed. -/
theorem Optimum.align_member (opt : Optimum s ρ T a w) (hs : 1 < s) (r : R)
    (b : ∀ i, Basis (X i) F (X i → F)) (hv : Simultaneous b (omitMember T r) v) :
    ∃ (c : ∀ i, Basis (X i) F (X i → F)) (u z : ∀ i, X i → ℝ) (h : ℝ),
      0 ≤ u ∧ 0 ≤ z ∧ pathEnergy s ρ u = pathEnergy s ρ w ∧ pathEnergy s ρ z = pathEnergy s ρ v ∧
      (pathEnergy s ρ z < pathEnergy s ρ w → 0 < h ∧
        ∃ e : ∀ i, X i, 1 ≤ ∑ i, u i (e i) ∧ ∑ i, z i (e i) ≤ 1-h) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, Covers c (T j) (memberPath s ρ u z h t) (target r j t) := by
  have sp : 0 < s := by linarith
  choose c u z hu hz using fun i => exists_common_transport (a i) (a i) (w i) (b i) (v i)
  have old := opt.changeBasis sp hu
  have new := hv.changeBasis hz
  obtain ⟨h,_,lo,bad⟩ := old.deficit new.1
  have eq := change_energy sp ρ opt.cover.1 hu
  exact ⟨c,u,z,h,old.cover.1,new.1,eq,change_energy sp ρ hv.1 hz,
    fun loss => bad (loss.trans_eq eq.symm),member_feasible hs old r new lo (fun l => (bad l).1)⟩

#check member_feasible
#print axioms member_feasible
#check Optimum.align_member
#print axioms Optimum.align_member
end SliceCore.TensorTransport.Power
