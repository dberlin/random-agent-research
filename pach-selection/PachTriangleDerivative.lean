module

public import PachTriangleSchur
public import PachFourEdges

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Real Finset

lemma triangle_weights {m a r w x y v : ℝ} (hm : 0 < m) (hm' : m ≤ 0.275)
    (hr : r ≤ m) (hw : 0 ≤ w) (hwr : w ≤ r)
    (h : arcsin x + (a/m * √(1-r^2) / √(1-w^2))*(arcsin y-arcsin v) ≤
      adverseSum m - 5*(m/D₀ m)*(r/(1+r))) :
    m*(1-2/π*(adverseSum m-5*(m/D₀ m)*(r/(1+r)))) ≤
      m*((1-2/π*arcsin x)/√(1-r^2)) + a*((1-2/π*arcsin y)/√(1-w^2)) -
      a*((1-2/π*arcsin v)/√(1-w^2)) := by
  have hr₀ := hw.trans hwr
  have hr' : 0 < 1-r^2 := by nlinarith
  have hw' : 0 < 1-w^2 := by nlinarith
  have hD : 0 ≤ m/D₀ m := by unfold D₀; positivity
  have hp : 0 < 1-2/π*(adverseSum m-5*(m/D₀ m)*(r/(1+r))) := by
    linarith only [adverse_sum_pos hm.le hm',
      show 0 ≤ 2/π * (5*(m/D₀ m)*(r/(1+r))) by positivity]
  have hu : m ≤ m/√(1-r^2) := by
    rw [le_div_iff₀ (sqrt_pos.mpr hr')]
    exact mul_le_of_le_one_right hm.le (sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _)))
  refine (mul_le_mul_of_nonneg_right hu hp.le).trans ?_
  have h₁ := sub_le_sub_left (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2/π by positivity)) 1
  refine (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ m/√(1-r^2) by positivity)).trans_eq ?_
  field_simp
  ring

variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A : ArrayOn ι} {i j k l : ι}

theorem triangle_derivative (hP : Plackett ι) (hp : Positive I A) (hcard : I.card = 4)
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hl : l ∈ I)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    {m a b c d t : ℝ} (hm : 0 < m) (hm' : m ≤ 0.275) (ha : 0 ≤ a) (ha' : a ≤ m)
    (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m) (hs : b+c+d = 0) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hsym : ∀ p q, A p q = A q p) (hdg : ∀ p, A p p = 1)
    (h₁ : A i j = -(t*m)) (h₂ : A i k = -(t*a)) (h₃ : A j k = t*a)
    (h₄ : A i l = -b) (h₅ : A j l = -c) (h₆ : A k l = -d) :
    m * (1 - 2/π*(adverseSum m - 5*(m/D₀ m)*(t*m/(1+t*m)))) ≤
      m * factor I A i j + a * factor I A i k - a * factor I A j k := by
  let r := t*m
  let w := t*a
  have hw : 0 ≤ w := mul_nonneg ht.1 ha
  have hwr : w ≤ r := mul_le_mul_of_nonneg_left ha' ht.1
  have hr : r ≤ m := mul_le_of_le_one_left hm.le ht.2
  have hr₀ := hw.trans hwr
  have hL : a/m ≤ 1 := (div_le_one hm).mpr ha'
  have hμ : a/m * √(1-r^2) / √(1-w^2) ≤ a/m := by
    rw [div_le_iff₀ (sqrt_pos.mpr (by nlinarith : 0 < 1-w^2))]
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hw hwr 2) _))
      (by positivity)
  have hg : w/(1+r) = a/m * (r/(1+r)) := by unfold w r; field_simp
  obtain ⟨hα,hβ,hγ,hmass⟩ := mass_constraints hm hb hc hd hs
  obtain ⟨ht',he,he',hf,hf'⟩ := edge_coefficients hw hwr (hr.trans hm')
  obtain ⟨hx,hy,hv⟩ := triangle_opposites hm hm' hr hw hwr hb hc hd hs hsym hdg h₁ h₂ h₃ h₄ h₅ h₆
  have hD := denominator_min hm.le hm'
  have hz : 0 ≤ m/D₀ m := div_nonneg hm.le (by linarith)
  have hp' : 1.72*(m/D₀ m) ≤ 2*m/0.83 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith only [hm,mul_le_mul_of_nonneg_left hD hm.le]
  obtain ⟨hz',hp₁⟩ := moderate_size hm.le hm'
  have harc := triangle_arc hz (by linarith) hp' (by linarith) (show 0 ≤ r/(1+r) by positivity)
    ht' hL (by positivity) hμ hα hβ hγ hmass hg he he' hf hf' hx hy hv
  rw [four_pair_factor hP hp hi hj hk hl hcard hij hik hil hjk hjl hkl,
    four_pair_factor hP hp hi hk hj hl hcard hik hij hil hjk.symm hkl hjl,
    four_pair_factor hP hp hj hk hi hl hcard hjk hij.symm hjl hik.symm hkl hil]
  simp only [pairDet,hdg,h₁,h₂,h₃,neg_sq,one_mul]
  exact triangle_weights hm hm' hr hw hwr harc

end PachSelection.Orthant
