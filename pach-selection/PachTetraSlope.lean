module

public import PachComplementAngle

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Tetra
open Filter Topology Real Finset Orthant
variable {i j k l : Index} {u : Frame}

private lemma entry_cont (A : Table) (i j : Index) : ContinuousAt (fun B : Table => B i j) A :=
  ((continuous_apply j).comp (continuous_apply i)).continuousAt

private lemma pair_cont (A : Table) (i j : Index) : ContinuousAt (fun B => pairDet B i j) A :=
  ((entry_cont A i i).mul (entry_cont A j j)).sub ((entry_cont A i j).pow 2)

lemma conditional_continuous (h : Essential u) (hij : i ≠ j) (k l : Index) :
    ContinuousAt (fun A : Table => conditional A i j k l) (gram u) := by
  have hd := (pair_positive h hij).ne'
  have e := entry_cont (gram u)
  have a := (((e j j).mul (e k i)).sub ((e i j).mul (e k j))).mul (e l i)
  have b := (((e i i).mul (e k j)).sub ((e i j).mul (e k i))).mul (e l j)
  exact (e k l).sub ((a.add b).div (pair_cont _ i j) hd)

lemma supplement_continuous (h : Essential u) (p : Paired i j k l) :
    ContinuousAt (fun A : Table => supplement A i j k l) (gram u) := by
  have hk := conditional_diag h p.ij p.ki p.kj
  have hl := conditional_diag h p.ij p.li p.lj
  have hc := conditional_continuous h p.ij
  exact continuous_arccos.continuousAt.comp
    (((hc k l).div (((hc k k).mul (hc l l)).sqrt) (sqrt_pos.mpr (mul_pos hk hl)).ne').neg)

lemma theta_continuous (h : Essential u) (i j : Index) :
    ContinuousAt (fun A : Table => theta A i j) (gram u) := by
  by_cases hij : i = j
  · subst j; simp only [theta_diag]; exact continuousAt_const
  obtain ⟨k,l,p⟩ := complete_pair hij
  simp only [theta,ite_eq_right hij,p.rest,sum_insert (by simp [p.kl] : k ∉ ({l} : Finset Index)),
    sum_singleton,ite_true,ite_eq_right p.kl,ite_eq_right p.kl.symm,zero_add,add_zero]
  exact ((supplement_continuous h p).add (supplement_continuous h p.swap.flip.swap)).div_const 2

/-- Extended slope: unlike the density ratio, the angle expression is
continuous at a rank-three minimizing frame. -/
def term (B A : Table) (i j : Index) := if i=j then 0 else
  B i j * (2/π * theta A i j / √(pairDet A i j))

def slope (B A : Table) := ∑ i, ∑ j, term B A i j

lemma slope_continuous (h : Essential u) (B : Table) : ContinuousAt (slope B) (gram u) := by
  have each (i j : Index) : ContinuousAt (fun A => term B A i j) (gram u) := by
    by_cases hij : i = j
    · simp only [term,ite_eq_left hij]; exact continuousAt_const
    simp only [term,ite_eq_right hij]
    exact ContinuousAt.mul continuousAt_const (ContinuousAt.div
      (ContinuousAt.mul continuousAt_const (theta_continuous h i j)) (pair_cont _ i j).sqrt
      (sqrt_pos.mpr (pair_positive h hij)).ne')
  unfold slope ContinuousAt
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => each i j

lemma slope_secant (hP : Plackett Index) (A B : Table) (hd : ∀ i, B i i = 0)
    (a b s : ℝ) (hp : Positive univ (line A B s)) :
    edgeSum univ (line A B a) (line A B b) (line A B s) = (b-a)*slope B (line A B s) := by
  unfold edgeSum slope
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j; simp [term,line,hd]
  rw [theta_factor hP hp hij,term,ite_eq_right hij]
  rw [show line A B b i j - line A B a i j = (b-a)*B i j by unfold line; ring]
  ring

lemma segment_line (A B : Table) (a b t : ℝ) :
    segment (line A B a) (line A B b) t = line A B (a+t*(b-a)) := by
  funext i j
  unfold Orthant.segment line
  ring

/-- Use only the positive-definite Plackett premise on a secant strictly
inside the admissible covariance segment. -/
theorem strict_secant (hP : Plackett Index) (A B : Table) (hd : ∀ i, B i i = 0)
    {a b : ℝ} (hab : a < b)
    (hs : ∀ s ∈ Set.Icc a b, Positive univ (line A B s) ∧ slope B (line A B s) < 0) :
    probability univ (line A B b) < probability univ (line A B a) := by
  obtain ⟨t,ht,he⟩ := plackett_mvt hP (hs a (Set.left_mem_Icc.mpr hab.le)).1
    (hs b (Set.right_mem_Icc.mpr hab.le)).1 (fun i _ => by simp [line,hd])
  have hx : a+t*(b-a) ∈ Set.Icc a b := by
    constructor <;> nlinarith [ht.1,ht.2]
  obtain ⟨hp,hn⟩ := hs _ hx
  rw [segment_line,slope_secant hP A B hd a b _ hp] at he
  have h := he.trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr hab) hn)
  exact lt_of_mul_lt_mul_left (sub_neg.mp (neg_of_mul_neg_right h pi_pos.le)) (by positivity)

end PachSelection.Spherical.Tetra
