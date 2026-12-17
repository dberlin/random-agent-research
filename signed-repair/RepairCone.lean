module
public import RepairNP
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Convex.Caratheodory
@[expose] public section
noncomputable section
namespace SignedRepair.Finite
open Finset
variable {X J : Type} [Fintype X] [DecidableEq X]

def dot (v f : X → ℝ) := ∑ i, v i * f i
def image (A : X → J → ℝ) (v : X → ℝ) (j : J) := dot v (fun i => A i j)
def negative (v : X → ℝ) := ∑ i, max (-v i) 0

def supp (v : X → ℝ) := univ.filter fun i => v i ≠ 0

omit [DecidableEq X] in
@[simp] theorem mem_supp {v : X → ℝ} {i : X} : i ∈ supp v ↔ v i ≠ 0 := by simp [supp]

omit [DecidableEq X] in
theorem dot_step (v d f : X → ℝ) (t : ℝ) :
    dot (fun i => v i - t * d i) f = dot v f - t * dot d f := by
  simp only [dot,sub_mul,mul_assoc,sum_sub_distrib,mul_sum]

omit [DecidableEq X] in
theorem sum_on {V : Type} [AddCommMonoid V] {S : Finset X} {f : X → V}
    (h : ∀ i, i ∉ S → f i = 0) : ∑ i, f i = ∑ i : S, f i := by
  rw [← sum_subtype S (fun i => Iff.rfl) f]
  exact (sum_subset (subset_univ _) (fun i _ hi => h i hi)).symm

omit [DecidableEq X] in
theorem relation (A : X → J → ℝ) (S : Finset X)
    (hd : ¬ LinearIndependent ℝ (fun i : S => A i)) :
    ∃ d : X → ℝ, (∀ i, i ∉ S → d i = 0) ∧ image A d = 0 ∧ ∃ i, d i ≠ 0 := by
  classical
  rw [Fintype.linearIndependent_iff] at hd
  push Not at hd
  obtain ⟨g,hg,i,hi⟩ := hd
  let d (i : X) := if h : i ∈ S then g ⟨i,h⟩ else 0
  have he (i) (h : i ∉ S) : d i = 0 := by simp [d,h]
  refine ⟨d,he,?_,i,by simpa [d,i.property] using hi⟩
  funext j
  unfold image dot
  rw [sum_on (S := S) (by intro i h; simp [he i h])]
  simpa [d,Finset.sum_apply] using congrFun hg j

omit [DecidableEq X] in
theorem oriented (A : X → J → ℝ) (c : X → ℝ) (hc : ∀ i, 0 ≤ c i) (S : Finset X)
    (hd : ¬ LinearIndependent ℝ (fun i : S => A i)) :
    ∃ d : X → ℝ, (∀ i, i ∉ S → d i = 0) ∧ image A d = 0 ∧ 0 ≤ dot d c ∧ ∃ i, 0 < d i := by
  obtain ⟨d,he,hg,i,hi⟩ := relation A S hd
  have flip (hn : dot d c ≤ 0) (hp : ∃ j, d j < 0) :
      ∃ d : X → ℝ, (∀ i, i ∉ S → d i = 0) ∧ image A d = 0 ∧ 0 ≤ dot d c ∧ ∃ i, 0 < d i := by
    obtain ⟨j,hj⟩ := hp
    refine ⟨fun i => -d i,fun i h => by simp [he i h],?_,?_,j,neg_pos.mpr hj⟩
    · funext j; simpa [image,dot,neg_mul,sum_neg_distrib] using congrArg Neg.neg (congrFun hg j)
    · simpa [dot,neg_mul,sum_neg_distrib] using neg_nonneg.mpr hn
  by_cases hn : dot d c < 0
  · apply flip hn.le; by_contra! h; exact hn.not_ge (sum_nonneg fun j _ => mul_nonneg (h j) (hc j))
  by_cases hp : ∃ j, 0 < d j
  · exact ⟨d,he,hg,le_of_not_gt hn,hp⟩
  push Not at hp
  exact flip (sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hp j) (hc j)) ⟨i,lt_of_le_of_ne (hp i) hi⟩

/-- Eliminate a dependent column at the first boundary hit by a
    cost-nonincreasing line. This is a finite-support argument, not an LP oracle. -/
theorem compress (A : X → J → ℝ) (c : X → ℝ) (hc : ∀ i, 0 ≤ c i) (v : X → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ∃ u : X → ℝ, (∀ i, 0 ≤ u i) ∧ supp u ⊆ supp v ∧ image A u = image A v ∧
      dot u c ≤ dot v c ∧ LinearIndependent ℝ (fun i : supp u => A i) := by
  classical
  generalize hs : supp v = S
  induction S using Finset.strongInductionOn generalizing v with
  | _ S ih =>
    by_cases hl : LinearIndependent ℝ (fun i : S => A i)
    · refine ⟨v,hv,hs.subset,rfl,le_rfl,?_⟩; subst S; exact hl
    obtain ⟨d,he,hg,hd,i,hi⟩ := oriented A c hc S hl
    let B := univ.filter fun j => 0 < d j
    obtain ⟨j,hj,hm⟩ := exists_min_image B (fun j => v j / d j) ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have hj' := (mem_filter.mp hj).2
    let t := v j / d j
    have ht : 0 ≤ t := div_nonneg (hv _) hj'.le
    let w (x) := v x - t*d x
    have hw (x) : 0 ≤ w x := by
      apply sub_nonneg.mpr
      rcases le_or_gt (d x) 0 with h|h
      · exact (mul_nonpos_of_nonneg_of_nonpos ht h).trans (hv x)
      exact (le_div_iff₀ h).mp (hm _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    have hjS : j ∈ S := by by_contra hn; exact hj'.ne' (he j hn)
    have hsub : supp w ⊆ S.erase j := by
      intro x hx; rw [mem_supp] at hx
      refine mem_erase.mpr ⟨?_,?_⟩
      · rintro rfl; exact hx (by unfold w t; rw [div_mul_cancel₀ _ hj'.ne',sub_self])
      · by_contra h
        have hz : v x = 0 := by by_contra hn; exact h (hs ▸ mem_supp.mpr hn)
        exact hx (by simp [w,hz,he x h])
    obtain ⟨u,hu,hsub',he',hc',hl'⟩ := ih (supp w) (hsub.trans_ssubset (erase_ssubset hjS)) w hw rfl
    refine ⟨u,hu,hsub'.trans (hsub.trans (erase_subset _ _)),he'.trans ?_,hc'.trans ?_,hl'⟩
    · funext k; unfold image w; rw [dot_step]
      have h0 : dot d (fun i => A i k) = 0 := congrFun hg k
      rw [h0,mul_zero,sub_zero]
    · unfold w; rw [dot_step]; exact sub_le_self _ (mul_nonneg ht hd)

omit [DecidableEq X] [Fintype X] in
theorem rank_bound [Fintype J] {A : X → J → ℝ} {S : Finset X}
    (h : LinearIndependent ℝ (fun i : S => A i)) : S.card ≤ Fintype.card J := by
  simpa [Module.finrank_pi] using h.fintype_card_le_finrank

/-- Sign-compatible sparsification of arbitrary real signed tables. -/
theorem sparse (A : X → J → ℝ) (v : X → ℝ) :
    ∃ u : X → ℝ, image A u = image A v ∧ negative u ≤ negative v ∧
      (∀ i, (0 ≤ v i → 0 ≤ u i) ∧ (v i ≤ 0 → u i ≤ 0)) ∧
      LinearIndependent ℝ (fun i : supp u => A i) := by
  classical
  let s (i) : ℝ := if v i < 0 then -1 else 1
  let B (i) := s i • A i
  let c (i) : ℝ := if v i < 0 then 1 else 0
  obtain ⟨w,hw,hsub,he,hc,hl⟩ := compress B c (by intro i; unfold c; split <;> simp)
    (fun i => |v i|) (fun i => abs_nonneg _)
  let u (i) := s i * w i
  have hv (i) : s i * |v i| = v i := by
    unfold s; split
    next h => rw [abs_of_neg h]; ring
    next h => rw [abs_of_nonneg (le_of_not_gt h),one_mul]
  have hz (i) (hi : v i = 0) : w i = 0 := by
    by_contra h; have := mem_supp.mp (hsub (mem_supp.mpr h)); simp [hi] at this
  have hs : supp u = supp w := by
    ext i; by_cases h : v i < 0 <;> simp [u,s,h]
  refine ⟨u,?_,?_,?_,?_⟩
  · funext j
    have h := congrFun he j
    simp only [image,dot,B,Pi.smul_apply,smul_eq_mul,← mul_assoc] at h
    simpa only [image,dot,u,mul_comm (w _) (s _),mul_comm |v _| (s _),hv] using h
  · have hu' (i) : max (-u i) 0 = w i * c i := by
      by_cases h : v i < 0
      · simp [u,s,c,h,max_eq_left (hw i)]
      · simp [u,s,c,h,max_eq_right (neg_nonpos.mpr (hw i))]
    have hv' (i) : max (-v i) 0 = |v i| * c i := by
      rcases lt_or_ge (v i) 0 with h|h
      · simp [c,h,abs_of_neg h,max_eq_left (neg_nonneg.mpr h.le)]
      · simp [c,not_lt.mpr h,max_eq_right (neg_nonpos.mpr h)]
    simp only [negative,hu',hv']; exact hc
  · intro i; rcases lt_trichotomy (v i) 0 with h|h|h
    · simp [u,s,h,not_le.mpr h,hw i]
    · simp [u,hz i h]
    · simp [u,s,not_lt.mpr h.le,not_le.mpr h,hw i]
  · rw [hs,Fintype.linearIndependent_iff]
    intro g hg i
    have e : ∑ j : supp w, (g j * s j) • B j = 0 := by
      rw [← hg]; apply sum_congr rfl; intro j _
      unfold B; rw [smul_smul,mul_assoc]
      have h : s j * s j = 1 := by unfold s; split <;> simp
      rw [h,mul_one]
    have h := Fintype.linearIndependent_iff.mp hl _ e i
    by_cases hn : v i < 0 <;> simpa [s,hn] using h

end SignedRepair.Finite
