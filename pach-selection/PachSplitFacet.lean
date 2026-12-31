module

public import PachFacetSimplex

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex.Split
open Matrix Real
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)
local notation "κ" => Fin ((n+1)+2)

/-- Split the old facet `0` into new facets `0` and `succ 0`. Only these
normals acquire a component along the new axis. -/
def parent : κ → ι := Fin.cases 0 id

def sign : κ → ℝ := Fin.cases 1 (fun j => if j = 0 then -1 else 0)

def factor (c : ℝ) (i : κ) := if parent i = 0 then c else 1

lemma sign_parent (i : κ) (h : parent i ≠ 0) : sign i = 0 := by
  cases i using Fin.cases with
  | zero => exact (h rfl).elim
  | succ j => exact ite_eq_right (show j ≠ 0 from h)

private lemma sign_second : sign (Fin.succ (0 : ι)) = -1 := by
  change (if (0 : ι) = 0 then (-1 : ℝ) else 0) = -1
  rw [ite_eq_left rfl]

lemma sign_sq (i : κ) (h : parent i = 0) : sign i*sign i = 1 := by
  cases i using Fin.cases with
  | zero => exact one_mul _
  | succ j =>
    change j = 0 at h
    subst j
    rw [sign_second]
    norm_num

lemma coincident {i j : κ} (h : i ≠ j) (hp : parent i = parent j) :
    parent i = 0 ∧ sign i*sign j = -1 := by
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (h rfl).elim
    | succ j =>
      change (0:ι) = j at hp
      subst j
      exact ⟨rfl, by rw [sign_second]; exact one_mul _⟩
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      change i = 0 at hp
      subst i
      exact ⟨rfl, by rw [sign_second]; exact mul_one _⟩
    | succ j => exact (h (congrArg Fin.succ hp)).elim

lemma separated {i j : κ} (h : parent i ≠ parent j) : sign i*sign j = 0 := by
  by_cases hi : parent i = 0
  · rw [sign_parent j (fun hj => h (hi.trans hj.symm)),mul_zero]
  · rw [sign_parent i hi,zero_mul]

lemma factor_range {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (i : κ) :
    0 < factor c i ∧ factor c i ≤ 1 := by
  unfold factor
  split
  · exact ⟨hc,hc'⟩
  · exact ⟨zero_lt_one,le_rfl⟩

def normal (c t : ℝ) (i : κ) : Fin ((n+1)+1) → ℝ :=
  vecCons (sign i*t) (factor c i • T.u (parent i))

def vertex (c t : ℝ) (i : κ) : Fin ((n+1)+1) → ℝ :=
  vecCons (-(sign i)*(c*T.height 0/t)) (T.v (parent i))

lemma normal_dot (c t : ℝ) (i j : κ) :
    normal T c t i ⬝ᵥ normal T c t j = sign i*sign j*t^2 +
      factor c i * factor c j * (T.u (parent i) ⬝ᵥ T.u (parent j)) := by
  rw [normal,normal,cons_dotProduct_cons,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

lemma unit_normal {c t : ℝ} (hu : c^2+t^2 = 1) (i : κ) : normal T c t i ⬝ᵥ normal T c t i = 1 := by
  rw [normal_dot,T.unit]
  by_cases h : parent i = 0
  · rw [sign_sq i h,factor,ite_eq_left h]; linarith
  · rw [sign_parent i h,factor,ite_eq_right h]; ring

lemma pairing {t : ℝ} (ht : 0 < t) (c : ℝ) (i j : κ) :
    normal T c t i ⬝ᵥ vertex T c t j =
      factor c i * (T.u (parent i) ⬝ᵥ T.v (parent j)) - sign i*sign j*c*T.height 0 := by
  rw [normal,vertex,cons_dotProduct_cons,smul_dotProduct,smul_eq_mul]
  field_simp
  ring

/-- Explicit primal vertices certify the common supporting inequalities
and strict opposite heights for every nonzero tilt, not just in a limit. -/
def simplex {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hu : c^2+t^2 = 1) : FacetSimplex (n+1) where
  u := normal T c t
  v := vertex T c t
  b i := factor c i * T.b (parent i)
  unit := unit_normal T hu
  on_facet i j hij := by
    rw [pairing T ht]
    by_cases h : parent i = parent j
    · obtain ⟨hi,hs⟩ := coincident hij h
      rw [hs,factor,ite_eq_left hi,← h,hi]
      unfold FacetSimplex.height
      ring
    · rw [separated h,T.on_facet _ _ h]; ring
  strict i := by
    rw [pairing T ht]
    by_cases h : parent i = 0
    · rw [sign_sq i h,factor,ite_eq_left h,h]
      have he := mul_pos hc (T.height_pos 0)
      unfold FacetSimplex.height at he ⊢
      linarith only [he]
    · rw [sign_parent i h,factor,ite_eq_right h,zero_mul,zero_mul,zero_mul,sub_zero,one_mul,one_mul]
      exact T.strict _

end PachSelection.FacetSimplex.Split
