module

public import PachDualTriangle

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Tetra
open Finset Orthant
variable {u : Frame} {i j k l : Index} {t : ℝ}

lemma Paired.sum (p : Paired i j k l) (f : Index → ℝ) :
    ∑ a, f a = f i + (f j + (f k + f l)) := by
  rw [p.all,sum_insert (by simp [p.ij,p.ki.symm,p.li.symm]),sum_insert (by simp [p.kj.symm,p.lj.symm]),
    sum_insert (by simp [p.kl]),sum_singleton]

lemma score_expand (hu : LinearIndependent ℝ u) (p : Paired i j k l) {d : Table}
    (hd : ∀ i j, d i j = d j i) :
    score (gram u) d = 2*(d i j*theta (gram u) i j + d i k*theta (gram u) i k +
      d i l*theta (gram u) i l + d j k*theta (gram u) j k +
      d j l*theta (gram u) j l + d k l*theta (gram u) k l) := by
  simp only [score,p.sum,theta_diag,mul_zero,theta_symm hu j i,theta_symm hu k i,
    theta_symm hu l i,theta_symm hu k j,theta_symm hu l j,theta_symm hu l k,
    hd j i,hd k i,hd l i,hd k j,hd l j,hd l k]
  ring

/-- Increase the perimeter opposite `i`, leaving the other three fixed. -/
def slackSpeed (i : Index) : Table := fun a b => if i=a ∨ i=b then -1 else 2

lemma slack_symmetric (i a b : Index) : slackSpeed i a b = slackSpeed i b a := by
  simp only [slackSpeed,or_comm]

lemma slack_zero (h : i ≠ j) : perimeterSum (slackSpeed i) j = 0 := by
  have hi : i ∈ univ.erase j := mem_erase.mpr ⟨h,mem_univ _⟩
  rw [erase_triple] at hi
  have hj : Function.Injective j.succAbove := Fin.succAbove_right_injective
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl <;> norm_num [perimeterSum,slackSpeed,hj.eq_iff]

lemma slack_pos (hu : LinearIndependent ℝ u) (i : Index) : 0 < score (gram u) (slackSpeed i) := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨k,l,p⟩ := complete_pair hj.symm
  have p₂ : Paired i k j l := ⟨p.ki.symm,p.ij.symm,p.kj.symm,p.li,p.kl.symm,p.lj.symm⟩
  have p₃ : Paired i l j k := ⟨p.li.symm,p.ij.symm,p.lj.symm,p.ki,p.kl,p.kj.symm⟩
  have h₁ := dual_triangle hu p
  have h₂ := dual_triangle hu p₂
  have h₃ := dual_triangle hu p₃
  rw [theta_symm hu k j,theta_symm hu l j] at h₁
  rw [theta_symm hu l k] at h₂
  rw [score_expand hu p (slack_symmetric i)]
  simp [slackSpeed,p.ij,p.ki.symm,p.li.symm]
  linarith only [h₁,h₂,h₃]

/-- No multiplier rule is needed: each slack constraint admits a
variation of strictly positive score by three strict dual triangles. -/
theorem all_active (hP : Plackett Index) (hm : Minimizes t u) (hu : LinearIndependent ℝ u)
    (i : Index) : perimeter u i = 3*t := by
  by_contra hn
  apply (slack_pos hu i).not_ge
  refine stationary hP hm hu (slack_symmetric i) fun j hj => (slack_zero ?_).le
  intro he
  exact hn (he.symm ▸ hj)

end PachSelection.Spherical.Tetra
