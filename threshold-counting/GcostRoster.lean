module

public import GcostMainSolve

@[expose] public section

/-! Enumerate independent subsets without traversing the powerset. Each round
keeps the current roster and tries one more index on each member of it. A
failed extension is tested only on the OLD (nonsingular) solver state. -/
namespace ThresholdCounting.Gcost
open Finset Counted Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
  {L : ι → D → ℚ} {R : Finset ι} {i : ι}

/-- Test the new row against its residual after subtracting the old projection. -/
def trial (L : ι → D → ℚ) (R : Finset ι) (i : ι) : Counted Bool := do
  tick (32 * (Fintype.card ι + Fintype.card D + 1)^3)
  let st ← gsolve L R.toList
  let γ ← cgam L i
  let u ← cu L R st i γ
  let t ← cdot (L i) u
  tick (opCost t 0)
  pure (decide (t ≠ 0))

lemma trial_val (h : LinearIndependent ℝ (fun j : R => realRows L j)) (hi : i ∉ R) :
    (trial L R i).val = true ↔ LinearIndependent ℝ (fun j : ↥(insert i R) => realRows L j) := by
  have hs : LinearIndependent ℚ (fun j : ↥R.toList.toFinset => L j.val) := by
    rw [toList_toFinset]; exact indep_rat h
  have inv := gsolve_inv _ (nodup_toList R) hs
  rw [toList_toFinset] at inv
  let st := (gsolve L R.toList).val
  let u := fun k => L i k - ∑ p ∈ R, (L p ⬝ᵥ L i) * st.1 p k
  simp only [trial, bind_val, cgam_val, cu_val, cdot_val, pure_val, decide_eq_true_eq]
  change L i ⬝ᵥ u ≠ 0 ↔ _
  constructor
  · intro ht
    have orth (q : ι) (hq : q ∈ R) : L q ⬝ᵥ u = 0 := by
      have eq : L q ⬝ᵥ u = L q ⬝ᵥ L i - ∑ p ∈ R, (L p ⬝ᵥ L i) * (L q ⬝ᵥ st.1 p) := by
        simp only [u, dotProduct, mul_sub, mul_sum, sum_sub_distrib]
        congr 1
        rw [sum_comm]
        exact sum_congr rfl fun p _ => sum_congr rfl fun k _ => by ring
      rw [eq, sum_eq_single_of_mem q hq (fun p hp hpq => by
        rw [show L q ⬝ᵥ st.1 p = _ from inv.dual p hp q hq, ite_eq_right hpq, mul_zero])]
      rw [show L q ⬝ᵥ st.1 q = _ from inv.dual q hq q hq, ite_eq_left rfl, mul_one, sub_self]
    have cast (p : ι) : realRows L p ⬝ᵥ castVec u = ((L p ⬝ᵥ u : ℚ) : ℝ) := by
      simp [dotProduct, realRows, castVec_apply]
    change LinearIndepOn ℝ (realRows L) (↑(insert i R : Finset ι) : Set ι)
    rw [coe_insert]
    refine LinearIndepOn.insert (s := (R : Set ι)) h ?_
    intro hm
    have kill (y : D → ℝ) (hy : y ∈ Submodule.span ℝ (realRows L '' (R : Set ι))) :
        y ⬝ᵥ castVec u = 0 := by
      induction hy using Submodule.span_induction with
      | mem x hx => obtain ⟨q,hq,rfl⟩ := hx; rw [cast, orth q hq, Rat.cast_zero]
      | zero => rw [zero_dotProduct]
      | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, zero_add]
      | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
    have hz := kill _ hm
    rw [cast] at hz
    exact ht (by exact_mod_cast hz)
  · intro hnew hz
    have hd := (gstep_inv inv hi (indep_rat hnew)).dual i (mem_insert_self ..) i (mem_insert_self ..)
    rw [gstep_val, ite_eq_left rfl] at hd
    have hv : (pstep L R st i).1 i = fun k => u k / (u ⬝ᵥ u) := by
      funext k; simp [pstep, u]
    change L i ⬝ᵥ (pstep L R st i).1 i = 1 at hd
    rw [hv] at hd
    have he : (L i ⬝ᵥ fun k => u k / (u ⬝ᵥ u)) = (L i ⬝ᵥ u) / (u ⬝ᵥ u) := by
      simp only [dotProduct, ← mul_div_assoc, sum_div]
    rw [he, hz, zero_div] at hd
    exact zero_ne_one hd

abbrev trialB (b m v : ℕ) :=
  let g := allBits b m v
  let q := chg g m
  32 * (m + v + 1)^3 + (m * stepBits b m v + (m * (v * (chg g v + chg g v) + 1) +
    (v * (m * (q + q) + q + 1) + (sumB v ((4*g+5)^2) (2*g) + (4*((2*g+1)*v)+5)^2))))

lemma trial_cost {b : ℕ} (hL : ∀ p k, Fits (L p k) b)
    (h : LinearIndependent ℝ (fun j : R => realRows L j)) :
    (trial L R i).cost ≤ trialB b (Fintype.card ι) (Fintype.card D) := by
  let m := Fintype.card ι
  let v := Fintype.card D
  let g := allBits b m v
  have hs : LinearIndependent ℚ (fun j : ↥R.toList.toFinset => L j.val) := by
    rw [toList_toFinset]; exact indep_rat h
  have hv := (gsolve_fits _ (nodup_toList R) hs hL).2
  have hl : R.card ≤ m := card_le_univ _
  have hg : 2*b ≤ g := by unfold g allBits; omega
  have hu : uBits b m v ≤ g := by unfold g allBits; omega
  have hγ : ∀ p, Fits (L p ⬝ᵥ L i) (gamB b v) := fun p => dot_fits (hL p) (hL i)
  have hb : ∀ p k, Fits (L p k) g := fun p k => (hL p k).mono (by omega)
  unfold trial trialB
  refine bind_add_le _ _ le_rfl ?_
  refine bind_add_le _ _ ((gsolve_cost hL _ (nodup_toList R) hs).trans
    (Nat.mul_le_mul_right _ (by rw [length_toList]; exact hl))) ?_
  refine bind_add_le _ _ (cgam_cost hL hg le_rfl) ?_
  rw [cgam_val]
  have hgg : gamB b v + gvBits b m v ≤ g := by unfold g allBits; omega
  have hsum : (gamB b v + gvBits b m v + 1) * m ≤ g := by unfold uBits at hu; omega
  refine bind_add_le _ _ (cu_cost hγ hv hb hgg hsum hl le_rfl) ?_
  rw [cu_val]
  have huf : ∀ k, Fits (L i k - ∑ p ∈ R, (L p ⬝ᵥ L i) * (gsolve L R.toList).val.1 p k) g := by
    intro k
    exact ((hL i k).sub ((Fits.sum R _ fun p => (hγ p).mul (hv p k)).mono
      (Nat.mul_le_mul_left _ hl))).mono hu
  refine bind_add_le _ _ (cdot_cost (hb i) huf) ?_
  rw [bind_cost, tick_cost, pure_cost, Nat.add_zero, cdot_val]
  exact opCost_le' (dot_fits (hb i) huf) Fits.zero le_rfl le_rfl

/-- Extend only sets already accepted, materializing the accepted successors. -/
def independentRoster (L : ι → D → ℚ) : List ι → Counted (Finset (Finset ι))
  | [] => do tick 1; pure {∅}
  | i :: is => do
    let old ← independentRoster L is
    let yes ← ctotal false (fun R : ↥old => trial L R.val i)
    tick ((old.card + Fintype.card ι + 1)^3)
    pure (old ∪ ((old.attach.filter fun R => yes R).image fun R => insert i R.val))

lemma independentRoster_spec (l : List ι) (nd : l.Nodup) (R : Finset ι) :
    R ∈ (independentRoster L l).val ↔
      R ⊆ l.toFinset ∧ LinearIndependent ℝ (fun j : R => realRows L j) := by
  induction l generalizing R with
  | nil =>
    by_cases e : R = ∅
    · subst R; simp [independentRoster]
    · simp [independentRoster, e]
  | cons i is ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    have hi : i ∉ is.toFinset := by simpa using hn
    let old := (independentRoster L is).val
    have oldspec (Q : ↥old) := (ih ht Q.val).mp Q.property
    simp only [independentRoster, bind_val, ctotal_val, pure_val, List.toFinset_cons,
      mem_union, mem_image, mem_filter, mem_attach, true_and]
    constructor
    · rintro (h | ⟨Q, hQ, rfl⟩)
      · exact ⟨((ih ht R).mp h).1.trans (subset_insert ..), ((ih ht R).mp h).2⟩
      · obtain ⟨sub, lin⟩ := oldspec Q
        exact ⟨insert_subset_insert i sub, (trial_val lin (fun h => hi (sub h))).mp hQ⟩
    · rintro ⟨sub, lin⟩
      by_cases hr : i ∈ R
      · right
        have hs : R.erase i ⊆ is.toFinset := by
          intro j hj
          exact (mem_insert.mp (sub (mem_of_mem_erase hj))).resolve_left (ne_of_mem_erase hj)
        have hlin : LinearIndependent ℝ (fun j : ↥(R.erase i) => realRows L j) :=
          lin.comp (fun j : ↥(R.erase i) => (⟨j.val, mem_of_mem_erase j.property⟩ : R))
            (fun a b e => Subtype.ext (congrArg (fun t : ↥R => t.val) e))
        refine ⟨⟨R.erase i, (ih ht _).mpr ⟨hs,hlin⟩⟩, ?_, insert_erase hr⟩
        exact (trial_val hlin (notMem_erase i R)).mpr (by rw [insert_erase hr]; exact lin)
      · left
        exact (ih ht _).mpr ⟨fun j hj => (mem_insert.mp (sub hj)).resolve_left
          (fun e => hr (e ▸ hj)), lin⟩

lemma independentRoster_card (L : ι → D → ℚ) (l : List ι) (nd : l.Nodup) :
    (independentRoster L l).val.card ≤ Fintype.card (Term (realRows L)) := by
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective (fun R => (⟨⟨R.val,
    ((independentRoster_spec l nd R.val).mp R.property).2⟩, fun _ => false⟩ : Term (realRows L)))
    (fun a b e => Subtype.ext (congrArg (fun z : Term (realRows L) => z.1.val) e))

abbrev rosterStep (b m v a : ℕ) := a * (trialB b m v + 1) + (a + m + 1)^3

lemma independentRoster_cost {b : ℕ} (hL : ∀ p k, Fits (L p k) b)
    (l : List ι) (nd : l.Nodup) : (independentRoster L l).cost ≤
      1 + l.length * rosterStep b (Fintype.card ι) (Fintype.card D) (Fintype.card (Term (realRows L))) := by
  induction l with
  | nil => simp [independentRoster]
  | cons i is ih =>
    have ht := (List.nodup_cons.mp nd).2
    have hc := independentRoster_card L is ht
    rw [independentRoster, List.length_cons, Nat.succ_mul, ← add_assoc]
    refine bind_add_le _ _ (ih ht) ?_
    unfold rosterStep
    refine bind_add_le _ _ ?_ ?_
    · refine (ctotal_cost _ _ fun R => trial_cost hL
        ((independentRoster_spec is ht R.val).mp R.property).2).trans ?_
      rw [Fintype.card_coe]; exact Nat.mul_le_mul_right _ hc
    · rw [bind_cost, pure_cost, Nat.add_zero, tick_cost]; gcongr

end
end ThresholdCounting.Gcost
