module

public import PachTetraDuality

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Tetra
open Real Finset
variable {u : Frame} {a b : Index → ℝ}

def outer (a : Index → ℝ) : Table := fun i j => a i * a j

lemma kernel_reciprocal (h : Essential u) (ha : ∑ i, a i • u i = 0) (hn : a ≠ 0) :
    Reciprocal (gram u) (outer a) := by
  have hn' := (h.two_two ha hn).2.2
  refine ⟨fun i j => mul_comm _ _,fun i => mul_self_pos.mpr (hn' i),?_⟩
  intro i j _
  have he := relation_dot ha (u i)
  rw [← zero_mul (a j),← he,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [gram,outer,dotProduct_comm]
  ring

lemma outer_corr (h : ∀ i, a i ≠ 0) (i j : Index) :
    arccos (corr (outer a) i j) = if 0 < a i * a j then 0 else π := by
  have hn := mul_ne_zero (h i) (h j)
  rw [corr,outer,outer,outer,show a i*a i*(a j*a j) = (a i*a j)^2 by ring,sqrt_sq_eq_abs]
  rcases hn.lt_or_gt with h'|h'
  · rw [abs_of_neg h',div_neg_eq_neg_div,div_self hn,arccos_neg_one,ite_eq_right h'.le.not_gt]
  · rw [abs_of_pos h',div_self hn,arccos_one,ite_eq_left h']

lemma same_sign (h : ∀ i, a i ≠ 0) (i j : Index) :
    0 < a i * a j ↔ (0 < a i ↔ 0 < a j) := by
  rw [mul_pos_iff]
  rcases (h i).lt_or_gt with hi|hi <;> rcases (h j).lt_or_gt with hj|hj <;>
    simp [hi,hj,hi.le.not_gt,hj.le.not_gt]

lemma complementary_signs {i j k l : Index} (p : Paired i j k l)
    (hn : ∀ i, a i ≠ 0) (hc : (univ.filter fun i => 0 < a i).card = 2) :
    0 < a k*a l ↔ 0 < a i*a j := by
  rw [same_sign hn,same_sign hn]
  have he : (∑ i, if 0 < a i then (1:ℕ) else 0) = 2 := by simpa using hc
  rw [p.all,sum_insert (by simp [p.ij,p.ki.symm,p.li.symm] : i ∉ ({j,k,l} : Finset Index)),
    sum_insert (by simp [p.kj.symm,p.lj.symm] : j ∉ ({k,l} : Finset Index)),
    sum_insert (by simp [p.kl] : k ∉ ({l} : Finset Index)),sum_singleton] at he
  split_ifs at he <;> first | omega | tauto

lemma kernel_theta (h : Essential u) (ha : ∑ i, a i • u i = 0) (hn : a ≠ 0)
    (i j : Index) : theta (gram u) i j = if 0 < a i*a j then 0 else π := by
  obtain ⟨hc,_,hz⟩ := h.two_two ha hn
  by_cases hij : i = j
  · subst j; rw [theta_diag,ite_eq_left (mul_self_pos.mpr (hz i))]
  obtain ⟨k,l,p⟩ := complete_pair hij
  rw [theta_reciprocal h (kernel_reciprocal h ha hn) p,outer_corr hz]
  simp only [complementary_signs p hz hc]

def splitSpeed (a : Index → ℝ) : Table := fun i j => if 0 < a i*a j then -3 else 1

lemma splitSpeed_strict (hn : ∀ i, a i ≠ 0) (i : Index) : perimeterSum (splitSpeed a) i < 0 := by
  let x := i.succAbove 0
  let y := i.succAbove 1
  let z := i.succAbove 2
  unfold perimeterSum splitSpeed
  simp only [same_sign hn]
  by_cases hx : 0 < a x <;> by_cases hy : 0 < a y <;> by_cases hz : 0 < a z <;>
    norm_num [show i.succAbove 0 = x from rfl,show i.succAbove 1 = y from rfl,
      show i.succAbove 2 = z from rfl,hx,hy,hz]

end PachSelection.Spherical.Tetra
