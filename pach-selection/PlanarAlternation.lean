module

public import Mathlib

@[expose] public section
noncomputable section
namespace PachSelection.OppositeThirds
open Real Set Finset

abbrev Plane := Fin 2 → ℝ

def direction (u : ℝ) : Plane := ![-cos u, sin u]

def sector (p : Plane) (a b : ℝ) : Set Plane :=
  {x | ∃ u ∈ Icc a b, ∃ r : ℝ, 0 ≤ r ∧ x = p + r • direction u}

lemma balance {p x y z : Plane} (w : Fin 3 → ℝ) (hn : ∀ i, 0 ≤ w i)
    (hp : 0 < w 0 + w 1 + w 2)
    (e : w 0 • (x-p) + w 1 • (y-p) + w 2 • (z-p) = 0) :
    p ∈ convexHull ℝ ({x,y,z} : Set Plane) := by
  have sum : 0 < ∑ i, w i := by simpa [Fin.sum_univ_succ,add_assoc] using hp
  let f : Fin 3 → Plane := ![x,y,z]
  have sub (i : Fin 3) (_ : i ∈ Finset.univ) : f i ∈ ({x,y,z} : Set Plane) := by
    fin_cases i <;> simp [f]
  have h := Finset.univ.centerMass_mem_convexHull (w:=w) (fun i _ => hn i) sum sub
  have eq : ∑ i, w i • f i = (∑ i, w i) • p := by
    rw [← sub_eq_zero,Finset.sum_smul,← Finset.sum_sub_distrib]
    rw [Fin.sum_univ_three]
    simp only [smul_sub] at e
    exact e
  rwa [Finset.centerMass,eq,inv_smul_smul₀ sum.ne'] at h

private lemma radial {a b c : ℝ} (ab : a ≤ b) (bc : b ≤ c) (ca : c ≤ a+π) :
    ∃ v : Fin 3 → ℝ, (∀ i, 0 ≤ v i) ∧ 0 < v 0+v 1+v 2 ∧
      v 0 • direction a + v 1 • direction (b+π) + v 2 • direction c = 0 := by
  rcases ab.eq_or_lt with rfl|ab
  · refine ⟨![1,1,0],?_,by norm_num,?_⟩
    · intro i; fin_cases i <;> norm_num
    ext i; fin_cases i <;> simp [direction]
  rcases bc.eq_or_lt with rfl|bc
  · refine ⟨![0,1,1],?_,by norm_num,?_⟩
    · intro i; fin_cases i <;> norm_num
    ext i; fin_cases i <;> simp [direction]
  have u := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr bc.le) (by linarith : c-b ≤ π)
  have v := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ c-a) (by linarith : c-a ≤ π)
  have w := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr ab) (by linarith : b-a < π)
  refine ⟨![sin (c-b),sin (c-a),sin (b-a)],?_,?_,?_⟩
  · intro i; fin_cases i
    · exact u
    · exact v
    · exact w.le
  · exact add_pos_of_nonneg_of_pos (add_nonneg u v) w
  ext i; fin_cases i <;> simp [direction,Real.sin_sub] <;> ring

/-- Closed sectors; includes opposite outer directions and the vertex. -/
theorem alternating {p x y z : Plane} {a d b : ℝ}
    (hx : x ∈ sector p a d) (hy : y ∈ sector p (d+π) (b+π)) (hz : z ∈ sector p b (a+π)) :
    p ∈ convexHull ℝ ({x,y,z} : Set Plane) := by
  obtain ⟨u,hu,r,hr,rfl⟩ := hx
  obtain ⟨v,hv,s,hs,rfl⟩ := hy
  obtain ⟨w,hw,t,ht,rfl⟩ := hz
  rcases hr.eq_or_lt with h|hr
  · apply subset_convexHull ℝ; simp [← h]
  rcases hs.eq_or_lt with h|hs
  · apply subset_convexHull ℝ; simp [← h]
  rcases ht.eq_or_lt with h|ht
  · apply subset_convexHull ℝ; simp [← h]
  obtain ⟨c,hc,hp,e⟩ := radial (a:=u) (b:=v-π) (c:=w)
    (by linarith [hu.2,hv.1]) (by linarith [hv.2,hw.1]) (by linarith [hw.2,hu.1])
  rw [sub_add_cancel] at e
  apply balance ![c 0/r,c 1/s,c 2/t]
  · intro i; fin_cases i
    · exact div_nonneg (hc _) hr.le
    · exact div_nonneg (hc _) hs.le
    · exact div_nonneg (hc _) ht.le
  · change 0 < c 0/r+c 1/s+c 2/t
    rcases (hc 0).eq_or_lt with h|h
    · rcases (hc 1).eq_or_lt with h'|h'
      · have h₂ : 0 < c 2 := by linarith
        rw [← h,← h',zero_div,zero_div,zero_add,zero_add]; positivity
      · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (div_nonneg (hc _) hr.le)
          (div_pos h' hs)) (div_nonneg (hc _) ht.le)
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (div_pos h hr)
      (div_nonneg (hc _) hs.le)) (div_nonneg (hc _) ht.le)
  · simpa [smul_smul,hr.ne',hs.ne',ht.ne'] using e

end PachSelection.OppositeThirds
