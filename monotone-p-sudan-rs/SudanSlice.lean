module
public import SudanCore
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section
noncomputable section
open Finset Polynomial
namespace Sudan.RR

abbrev Bi (K : Type) [Field K] := Polynomial K[X]
variable {K : Type} [Field K]

def transform (R : Bi K) (f : ℕ → K[X] → K[X]) : Bi K :=
  ∑ i ∈ R.support, monomial i (f i (R.coeff i))

theorem entry (R : Bi K) (f : ℕ → K[X] → K[X]) (hf : ∀ i, f i 0 = 0) (i : ℕ) :
    (transform R f).coeff i = f i (R.coeff i) := by
  rw [transform,finsetSum_coeff,sum_eq_single i]
  · rw [coeff_monomial_same]
  · intro j _ hj; exact coeff_monomial_of_ne _ (Ne.symm hj)
  · intro h; rw [notMem_support_iff.mp h,hf,coeff_monomial_same]

/-- Least X-exponent over all nonzero Y-coefficients. -/
def shift (R : Bi K) : ℕ :=
  if h : R.support.Nonempty then
    (R.support.image (fun i => (R.coeff i).natTrailingDegree)).min' (h.image _)
  else 0

theorem shift_le {R : Bi K} {i j : ℕ} (h : (R.coeff i).coeff j ≠ 0) : shift R ≤ j := by
  have mem : i ∈ R.support := mem_support_iff.mpr (by intro e; simp [e] at h)
  rw [shift,dite_eq_left (show R.support.Nonempty from ⟨i,mem⟩)]
  exact (min'_le _ _ (mem_image_of_mem _ mem)).trans (natTrailingDegree_le_of_ne_zero h)

theorem shift_entry {R : Bi K} (nz : R ≠ 0) : ∃ i, (R.coeff i).coeff (shift R) ≠ 0 := by
  have h : R.support.Nonempty := nonempty_iff_ne_empty.mpr (by simpa using nz)
  rw [shift,dite_eq_left h]
  obtain ⟨i,hi,he⟩ := mem_image.mp (min'_mem (R.support.image
    (fun i => (R.coeff i).natTrailingDegree)) (h.image _))
  exact ⟨i,he ▸ coeff_natTrailingDegree_ne_zero.mpr (mem_support_iff.mp hi)⟩

def strip (R : Bi K) := transform R fun _ f => f /ₘ X^(shift R)

theorem strip_entry (R : Bi K) (i : ℕ) :
    (strip R).coeff i = R.coeff i /ₘ X^(shift R) :=
  entry _ _ (fun _ => by simp) i

theorem strip_factor (R : Bi K) : C (X^shift R) * strip R = R := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [coeff_C_mul,strip_entry]
  have hd : X ^ shift R ∣ R.coeff i := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    by_contra hn
    exact hj.not_ge (shift_le hn)
  obtain ⟨g,hg⟩ := hd
  rw [hg,mul_divByMonic_cancel_left _ (monic_X_pow _)]

theorem strip_height (R : Bi K) : (strip R).natDegree ≤ R.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [strip_entry,coeff_eq_zero_of_natDegree_lt hi]; simp

def specialize (R : Bi K) := R.map (evalRingHom (0:K))
def headPoly (R : Bi K) := specialize (strip R)

theorem head_entry (R : Bi K) (i : ℕ) : (headPoly R).coeff i = (R.coeff i).coeff (shift R) := by
  have h : X^(shift R) * (strip R).coeff i = R.coeff i := by
    rw [← coeff_C_mul,strip_factor]
  rw [headPoly,specialize,coeff_map,coe_evalRingHom,← coeff_zero_eq_eval_zero,← h,
    coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self]

theorem head_ne {R : Bi K} (nz : R ≠ 0) : headPoly R ≠ 0 := by
  obtain ⟨i,hi⟩ := shift_entry nz
  intro e
  rw [← head_entry,e,coeff_zero] at hi
  exact hi rfl

theorem head_height (R : Bi K) : (headPoly R).natDegree ≤ R.natDegree :=
  natDegree_map_le.trans (strip_height R)

/-- Translate Y by a, then scale by X. Neither step divides by a factorial. -/
def grow (T : Bi K) : Bi K := transform T (fun i f => X^i*f)
def child (R : Bi K) (a : K) : Bi K := grow (taylor (C a) (strip R))

theorem grow_entry (T : Bi K) (i : ℕ) : (grow T).coeff i = X^i*T.coeff i :=
  entry T _ (fun _ => mul_zero _) i

theorem child_height (R : Bi K) (a : K) : (child R a).natDegree ≤ R.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have h : (taylor (C a) (strip R)).natDegree < j := by
    rw [natDegree_taylor]; exact (strip_height R).trans_lt hj
  rw [child,grow_entry,coeff_eq_zero_of_natDegree_lt h,mul_zero]

theorem child_eval (R : Bi K) (a : K) (P : K[X]) :
    (child R a).eval P = (strip R).eval (X*P+C a) := by
  rw [← taylor_eval]
  let T := taylor (C a) (strip R)
  change (grow T).eval P = T.eval (X*P)
  rw [grow,transform,eval_finsetSum,eval_eq_sum (p := T)]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [eval_monomial,mul_pow]
  ring

theorem strip_root {R : Bi K} {P : K[X]} (h : R.eval P = 0) : (strip R).eval P = 0 := by
  have e := congrArg (eval P) (strip_factor R)
  rw [eval_mul,eval_C,h] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ X_ne_zero)

theorem head_root {R : Bi K} {P : K[X]} (h : R.eval P = 0) :
    (headPoly R).eval (P.coeff 0) = 0 := by
  have e := congrArg (evalRingHom (0:K)) (strip_root h)
  rw [map_zero] at e
  rw [headPoly,specialize,coeff_zero_eq_eval_zero,eval_map]
  exact (eval₂_at_apply (p := strip R) (evalRingHom (0:K)) P).trans e

/-- Child slices consume at most the chosen root's multiplicity. The
coefficient on the diagonal (μ,μ) is nonzero and higher Y indices have
strictly larger X order. -/
theorem child_budget {R : Bi K} (nz : R ≠ 0) (a : K) :
    child R a ≠ 0 ∧ (headPoly (child R a)).natDegree ≤ (headPoly R).rootMultiplicity a := by
  let μ := (headPoly R).rootMultiplicity a
  let T := taylor (C a) (strip R)
  have he : μ = (taylor a (headPoly R)).natTrailingDegree := rootMultiplicity_eq_natTrailingDegree
  have hn : (T.coeff μ).coeff 0 ≠ 0 := by
    have hs : specialize T = taylor a (headPoly R) := by
      simp only [T,specialize,map_taylor,coe_evalRingHom,eval_C,headPoly]
    have hz : taylor a (headPoly R) ≠ 0 := mt (taylor_eq_zero _ _).mp (head_ne nz)
    have h1 : (specialize T).coeff μ ≠ 0 := by rw [hs,he]; exact coeff_natTrailingDegree_ne_zero.mpr hz
    simpa only [specialize,coeff_map,coe_evalRingHom,coeff_zero_eq_eval_zero] using h1
  have diag : ((child R a).coeff μ).coeff μ ≠ 0 := by
    rw [child,grow_entry,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self]; exact hn
  refine ⟨fun e => by simp [e] at diag,natDegree_le_iff_coeff_eq_zero.mpr ?_⟩
  intro j hj
  rw [head_entry]
  have lt : shift (child R a) < j := (shift_le diag).trans_lt hj
  unfold child at lt ⊢
  rw [grow_entry,coeff_X_pow_mul',ite_eq_right (not_le.mpr lt)]

end Sudan.RR
