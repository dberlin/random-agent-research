module

public import ArcTriple
public import PachThreeGlobal

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Real Finset Orthant FacetWeights
variable {n : ℕ} (T : FacetSimplex n)

lemma direction_triple (hn : 2 ≤ n) {i j k : Fin (n+2)} (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) :
    π*(1 - 8*T.directionAngle {i,j,k}) =
      2*(arcsin (T.weights.x i j)+arcsin (T.weights.x i k)+arcsin (T.weights.x j k)) := by
  have hc : ({i,j,k} : Finset (Fin (n+2))).card = 3 := by simp [hij,hki.symm,hkj.symm]
  have h : Spherical.gram T.u = T.weights.covariance := funext fun a => funext fun b => (T.gram a b).symm
  have hu (a) : T.u a ⬝ᵥ T.u a = 1 := by rw [← T.gram]; simp [covariance]
  have arc := Spherical.Arc.triple T.u hu hij hki hkj
  rw [Spherical.chance_eq _ (T.gram_positive _ (by omega)) h,
    ← T.gram,← T.gram,← T.gram] at arc
  rw [T.directionAngle_eq _ (by omega),T.internalAngle_eq,angle]
  simp only [covariance,ite_eq_right hij,ite_eq_right hki.symm,ite_eq_right hkj.symm,arcsin_neg] at arc
  linarith only [arc]

def SharpTriple := ∃ i j k, i ≠ j ∧ k ≠ i ∧ k ≠ j ∧
  3*arcsin (s n) < arcsin (T.weights.x i j)+arcsin (T.weights.x i k)+arcsin (T.weights.x j k)

lemma tetra_sharp (U : FacetSimplex 2) (h : ¬U.Regular) : U.SharpTriple := by
  let F := U.weights
  obtain ⟨i,j,hij,hr,hs⟩ := F.tetra_pair (U.nonflat h)
  obtain ⟨hr',k,hki,hkj,hbc⟩ := F.third_weighted (by decide) hij
  let r := F.w i+F.w j
  let y := r*(1-F.x i j)/(1-r)/2
  have hy : (1-r)*(2*y) = r*(1-F.x i j) := by
    have hd : 0 < 1-r := sub_pos.mpr hr'
    unfold y
    field_simp
  have bound : 2*y ≤ F.x i k+F.x j k := by unfold y r; linarith only [hbc]
  refine ⟨i,j,k,hij,hki,hkj,?_⟩
  rw [show s 2 = 1/3 by norm_num [s]]
  exact tetra_arc (U.normal_range (by decide) hij).1 (U.normal_range (by decide) hij).2
    (U.normal_range (by decide) hki.symm).2 (U.normal_range (by decide) hkj.symm).2 hr hr' hs hy bound

lemma sharp_triple (hn : 2 ≤ n) (h : ¬T.Regular) : T.SharpTriple := by
  rcases hn.eq_or_lt with hn|hn
  · subst n; exact tetra_sharp T h
  let F := T.weights
  have hm : F.M ≤ 1 := (T.max_lt_one (by omega)).le
  obtain ⟨i,j,hij,hp,hp'⟩ := F.triple_pair hn hm (T.nonflat h)
  obtain ⟨hr',k,hki,hkj,hbc⟩ := F.third_weighted (by omega) hij
  let r := F.w i+F.w j
  let y := r*(1-F.x i j)/(1-r)/2
  have he : (1-r)*(2*y) = r*(1-F.x i j) := by
    have hd : 0 < 1-r := sub_pos.mpr hr'
    unfold y
    field_simp
  have bound : 2*y ≤ F.x i k+F.x j k := by unfold y r; linarith only [hbc]
  have ht := FacetWeights.triple_identity (n:=n)
  have hl : (1+s n)*(1-tripleSlack n) = 4*s n := by
    unfold tripleSlack
    rw [sub_sub_cancel,show 4 / ((n:ℝ)+2) = 2 * (2 / ((n:ℝ)+2)) by ring,
      mul_left_comm,ht]
    ring
  have hu : (1+s n)*r-2*s n ≤ 2*F.U := by
    have hi := F.y_le i
    have hj := F.y_le j
    unfold FacetWeights.y at hi hj
    unfold r
    have oneUnit := ht
    rw [show 2 / ((n:ℝ)+2) = 2 * (1 / ((n:ℝ)+2)) by ring] at oneUnit
    linarith only [oneUnit,hi,hj]
  have hs : 0 < s n := by unfold s; positivity
  obtain ⟨hx,hx'⟩ := T.normal_range (by omega) hij
  obtain ⟨hy,hxy,hg,_⟩ := triple_scalar (x := F.x i j) (r := r) hs (tripleSlack_pos hn) hl F.U_nonneg
    (F.triple_weight_range hm) (add_nonneg (F.pos i).le (F.pos j).le) hr' hx.le hx'.le he hu
    (by unfold r; linarith only [hp,ht]) (by unfold r; linarith only [hp',ht])
  have gap := arc_triple_gap hx' (T.normal_range (by omega) hki.symm).2
    (T.normal_range (by omega) hkj.symm).2 hy hxy bound hs.le hg.le
  exact ⟨i,j,k,hij,hki,hkj,by linarith only [gap,hg]⟩

end PachSelection.FacetSimplex
