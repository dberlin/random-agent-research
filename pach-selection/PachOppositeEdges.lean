module

public import PachTetraActive

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Tetra
open Finset Orthant Real
variable {t : ℝ} {u : Frame} {i j k l : Index}

lemma perimeter_reindex (u : Frame) (p : Paired i j k l) :
    perimeter u i = edge u j k + edge u j l + edge u k l := by
  let f (a b : Index) := edge u a b
  have e (a b : Index) : f a b = f b a := congrArg arccos (gram_symmetric u a b)
  have q (a b c : Index) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      (∑ x ∈ ({a,b,c} : Finset Index), ∑ y ∈ ({a,b,c} : Finset Index),
        if x=y then 0 else f x y) = 2*(f a b+f a c+f b c) := by
    simp only [sum_insert (show a ∉ ({b,c} : Finset Index) by simp [hab,hac]),
      sum_insert (show b ∉ ({c} : Finset Index) by simp [hbc]),sum_singleton,ite_true,
      ite_eq_right hab,ite_eq_right hab.symm,ite_eq_right hac,ite_eq_right hac.symm,
      ite_eq_right hbc,ite_eq_right hbc.symm,e b a,e c a,e c b]
    ring
  have he : univ.erase i = ({j,k,l} : Finset Index) := by
    rw [p.all]; simp [p.ij,p.ki.symm,p.li.symm]
  have hh : Function.Injective i.succAbove := Fin.succAbove_right_injective
  have h := q _ _ _ (hh.ne (by decide : (0:Fin 3) ≠ 1)) (hh.ne (by decide : (0:Fin 3) ≠ 2))
    (hh.ne (by decide : (1:Fin 3) ≠ 2))
  rw [← erase_triple,he,q j k l p.kj.symm p.lj.symm p.kl] at h
  exact (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h).symm

lemma opposite_length (hP : Plackett Index) (hm : Minimizes t u) (hu : LinearIndependent ℝ u)
    (p : Paired i j k l) : edge u i j = edge u k l := by
  have h (a b c d : Index) (he : Paired a b c d) :=
    (perimeter_reindex u he).symm.trans (all_active hP hm hu a)
  have e (a b : Index) : edge u a b = edge u b a := congrArg arccos (gram_symmetric u a b)
  have h₁ := h _ _ _ _ p
  have h₂ := h _ _ _ _ p.flip
  have h₃ := h _ _ _ _ p.swap
  have h₄ := h _ _ _ _ p.swap.flip
  rw [e l i,e l j] at h₃
  rw [e k i,e k j] at h₄
  linarith only [h₁,h₂,h₃,h₄]

lemma opposite_gram (hP : Plackett Index) (hm : Minimizes t u) (hu : LinearIndependent ℝ u)
    (p : Paired i j k l) : gram u i j = gram u k l := by
  have h := congrArg cos (opposite_length hP hm hu p)
  rwa [edge,edge,cos_arccos (gram_bounds hm.1.1 i j).1 (gram_bounds hm.1.1 i j).2,
    cos_arccos (gram_bounds hm.1.1 k l).1 (gram_bounds hm.1.1 k l).2] at h

/-- Equal opposite edge lengths make the reciprocal angles equal in
opposite pairs as well, directly by the two-variable Schur formula. -/
lemma opposite_theta (hP : Plackett Index) (hm : Minimizes t u) (hu : LinearIndependent ℝ u)
    (p : Paired i j k l) : theta (gram u) i j = theta (gram u) k l := by
  have p₂ : Paired i k j l := ⟨p.ki.symm,p.ij.symm,p.kj.symm,p.li,p.kl.symm,p.lj.symm⟩
  have p₃ : Paired i l j k := ⟨p.li.symm,p.ij.symm,p.lj.symm,p.ki,p.kl,p.kj.symm⟩
  have hs := gram_symmetric u
  have h₁ := opposite_gram hP hm hu p
  have h₂ := opposite_gram hP hm hu p₂
  have h₃ := opposite_gram hP hm hu p₃
  have hunit (a : Index) : gram u a a = 1 := hm.1.1 a
  rw [theta_pair hs p,theta_pair hs p.swap]
  simp only [supplement,corr,conditional,correction,pairDet,hunit,hs k i,hs l i,hs k j,
    hs l j,h₁,h₂,h₃]

end PachSelection.Spherical.Tetra
