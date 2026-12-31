module

public import PachRegularFrame
public import PachGramExtension
public import PachSphericalSupport

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.RegularPath
open Real Finset
variable {n : ℕ} {r : ℝ}

def left (n : ℕ) : ℝ := -(1:ℝ) / (n-1)

def rows (n : ℕ) (r : ℝ) : Fin n → Fin n → ℝ :=
  regularFrame ((√(1-r+n*r)-√(1-r))/n) (√(1-r))

def mass (n : ℕ) (r : ℝ) := chance univ (rows n r)

private lemma positive (hn : 2 ≤ n) : 0 < (n:ℝ)-1 := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma left_neg (hn : 2 ≤ n) : left n < 0 := div_neg_of_neg_of_pos (by norm_num) (positive hn)

private lemma axis (hn : 2 ≤ n) (r : ℝ) :
    n * ((√(1-r+n*r)-√(1-r))/n) + √(1-r) = √(1-r+n*r) := by
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [mul_div_cancel₀ _ p.ne',sub_add_cancel]

lemma covariance (hn : 2 ≤ n) (hr : r ∈ Set.Icc (left n) 1) (i j : Fin n) :
    gram (rows n r) i j = if i = j then 1 else r := by
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := (div_le_iff₀ (positive hn)).mp hr.1
  let a := (√(1-r+n*r)-√(1-r))/n
  let b := √(1-r)
  have hb : b^2 = 1-r := sq_sqrt (sub_nonneg.mpr hr.2)
  have hc : (n*a+b)^2 = 1-r+n*r := by
    rw [show n*a+b = _ from axis hn r]
    exact sq_sqrt (by linarith only [h])
  have eq : n*a^2+2*a*b = r := by
    apply mul_left_cancel₀ p.ne'
    linarith only [hc,hb]
  change gram (regularFrame a b) i j = _
  rw [gram,regularFrame_eval]
  simp only [regularFrame,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq,mem_univ,ite_true]
  by_cases ij : i = j
  · subst j
    simp only [ite_true]
    linarith only [eq,hb]
  · rw [ite_eq_right ij,ite_eq_right (Ne.symm ij)]
    linarith only [eq]

lemma independent (hn : 2 ≤ n) (hr : r ∈ Set.Ioo (left n) 1) :
    LinearIndependent ℝ (rows n r) := by
  apply regularFrame_independent (sqrt_pos.mpr (sub_pos.mpr hr.2))
  rw [axis hn]
  exact sqrt_pos.mpr (by linarith only [(div_lt_iff₀ (positive hn)).mp hr.1])

lemma continuous_mass (hn : 2 ≤ n) : ContinuousOn (mass n) (Set.Icc (left n) 1) := by
  have c : Continuous (rows n) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    unfold rows regularFrame
    split <;> fun_prop
  intro r hr
  have nz (i : Fin n) : rows n r i ≠ 0 := by
    intro e
    have h := covariance hn hr i i
    simp [gram,e] at h
  exact ((chance_continuous univ nz).comp c.continuousAt).continuousWithinAt

lemma left_mass (hn : 2 ≤ n) : mass n (left n) = 0 := by
  have hz : 1-left n+n*left n = 0 := by
    have h : left n * ((n:ℝ)-1) = -1 := div_mul_cancel₀ _ (positive hn).ne'
    linarith only [h]
  refine le_antisymm (not_lt.mp ?_) (chance_nonneg _ _)
  intro h
  obtain ⟨x,hx⟩ := (chance_positive (rows n (left n))).mp h
  have he := sum_pos (s := univ) (f := fun i => rows n (left n) i ⬝ᵥ x)
    (fun i _ => hx i) ⟨⟨0,by omega⟩,mem_univ _⟩
  simp only [rows,regularFrame_eval,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sum] at he
  rw [← mul_assoc,← add_mul,axis hn,hz,sqrt_zero,zero_mul] at he
  exact (lt_irrefl _ he)

lemma right_mass (hn : 2 ≤ n) : mass n 1 = 1/2 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  have eval (i : Fin (m+2)) (x : Fin (m+2) → ℝ) :
      Cluster.rows m 0 0 i ⬝ᵥ x = x (Fin.succ 0) := by
    cases i using Fin.cases with
    | zero => simp [Cluster.first_eval]
    | succ i =>
      cases i using Fin.cases with
      | zero => rw [Cluster.second_eval]; simp
      | succ j => simp [Cluster.middle_eval]
  have same : gram (rows (m+2) 1) = gram (Cluster.rows m 0 0) := by
    funext i j
    rw [covariance hn (show (1:ℝ) ∈ Set.Icc (left (m+2)) 1 from
      ⟨(left_neg hn).le.trans zero_le_one,le_rfl⟩),ite_self,gram,eval]
    cases j using Fin.cases with
    | zero => simp [Cluster.rows]
    | succ j => cases j using Fin.cases <;> simp [Cluster.rows]
  exact (chance_congr univ same).trans (Cluster.initial m)

end PachSelection.Spherical.RegularPath
