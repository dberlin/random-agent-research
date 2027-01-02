module

public import ChartEarlySignedBands

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.DirectRows
open ChartGaussian ChartGaussian.Direct.Rect ChartMiddle.Cost
noncomputable section

variable {b : Band} {D P ρ y : ℝ}

private lemma c_le : c 41 ≤ 97/100 := by
  unfold c
  rw [div_le_iff₀ (by positivity)]
  have h : (403:ℝ)/10 ≤ √((41:ℕ)*((41:ℕ)-1:ℝ)) := Real.le_sqrt_of_sq_le (by norm_num)
  norm_num at h ⊢
  linarith

private lemma k_le (hp : D ≤ 1+P/2) (hl : (b.l:ℝ) ≤ D) (hk : 0 ≤ b.k)
    (hk' : 39/20 ≤ b.k^2 ∨ 3-b.l ≤ b.k^2) : k₀ 41 D P ρ ≤ b.k := by
  have hn := Rat.cast_nonneg (K := ℝ) |>.mpr hk
  rcases hk' with h|h <;> replace h := Rat.cast_le (K := ℝ) |>.mpr h <;> push_cast at h
  · apply min_le_of_left_le
    rw [Direct.kappa,Real.sqrt_le_iff]
    refine ⟨hn,?_⟩
    push_cast
    linarith only [h,sq_nonneg ρ]
  · exact min_le_of_right_le (min_le_of_right_le (Real.sqrt_le_iff.mpr ⟨hn,by linarith only [h,hp,hl]⟩))

private lemma around_le {x y a b : ℝ} (hx : 0 ≤ x) (ha : x ≤ a) (hb : y ≤ b) :
    -(a+b) ≤ x-y ∧ x+y ≤ a+b := ⟨by linarith,add_le_add ha hb⟩

private lemma pm_le {x y : ℝ} (h : x ≤ y) : -y ≤ -x ∧ x ≤ y := ⟨neg_le_neg h,h⟩

private lemma point_le {x y : ℝ} (h : x ≤ y) (hx : 0 ≤ x) : -y ≤ x ∧ x ≤ y :=
  ⟨(neg_nonpos.mpr (hx.trans h)).trans hx,h⟩

set_option maxHeartbeats 1500000 in
lemma fits {y : ℚ} (hb : b.valid = true) (hl : (b.l:ℝ) ≤ D) (hd : D ≤ b.d)
    (hf : Feasible 41 D P ρ) (hy : ρ ≤ y) (gNeg gPos : ℝ) :
    (∀ i, Encloses (symm (b.c y i)).real (signedCubic 41 D P ρ gNeg gPos i)) ∧
    (∀ i, Encloses (symm (b.q y i)).real (quartic 41 D P ρ i)) := by
  obtain ⟨_,_,_,hg,hg',hf₀,hf',ht,ht',hk,hk',hs,hs',_⟩ := of_decide_eq_true hb
  obtain ⟨hp,hp',_,hp₀,_,hr,_⟩ := hf
  have hP : 0 ≤ P := le_trans (by norm_num) hp₀
  have hD := hP.trans hp
  have hY := hr.trans hy
  have h₂ := pow_le_pow_left₀ hr hy 2
  have h₄ := pow_le_pow_left₀ hr hy 4
  have hG : √(2*P) ≤ b.g := by
    replace hg' := Rat.cast_le (K := ℝ) |>.mpr hg'
    push_cast at hg'
    exact Real.sqrt_le_iff.mpr ⟨Rat.cast_nonneg.mpr hg,by linarith only [hg',hp,hd]⟩
  have hF : √(D-4/41) ≤ b.f := by
    replace hf' := Rat.cast_le (K := ℝ) |>.mpr hf'
    push_cast at hf'
    exact Real.sqrt_le_iff.mpr ⟨Rat.cast_nonneg.mpr hf₀,by linarith only [hf',hd]⟩
  have hT : √(2*(4-3*D+P)) ≤ b.t := by
    replace ht' := Rat.cast_le (K := ℝ) |>.mpr ht'
    push_cast at ht'
    exact Real.sqrt_le_iff.mpr ⟨Rat.cast_nonneg.mpr ht,by linarith only [ht',hl,hp]⟩
  have hK : k₀ 41 D P ρ ≤ b.k := k_le hp' hl hk hk'
  have hK₀ : 0 ≤ k₀ 41 D P ρ := by unfold k₀ Direct.kappa; positivity
  have hC : 0 ≤ c 41 := by unfold c; positivity
  have hS := Rat.cast_nonneg (K := ℝ) |>.mpr hs
  have hS' := Rat.cast_le (K := ℝ) |>.mpr hs'
  push_cast at hS'
  have hKy := mul_le_mul hK hy hr (hK₀.trans hK)
  have hρ : min 1 (√D) * ρ^2 ≤ (y:ℝ)^2 :=
    (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)).trans h₂
  constructor
  · intro i
    cases i <;> simp only [Band.c,signedCubic,cubic,Encloses,pm,symm,Box.real] <;> push_cast
    · exact ⟨le_max_of_le_left (neg_le_neg hG),min_le_of_left_le hG⟩
    · exact pm_le (mul_le_mul hF hy hr ((Real.sqrt_nonneg _).trans hF))
    · exact pm_le (mul_le_mul c_le (pow_le_pow_left₀ hr hy 3) (by positivity) (by norm_num))
    · exact pm_le (min_le_of_left_le hT)
    · exact pm_le (mul_le_mul hK h₂ (sq_nonneg _) (hK₀.trans hK))
  · intro i
    cases i <;> simp only [Band.q,quartic,Encloses,pm,around,point,symm,Box.real] <;> push_cast
    · exact point_le (hp.trans hd) hP
    · apply pm_le
      rw [Real.sqrt_le_iff,mul_pow]
      exact ⟨by positivity,mul_le_mul ((hp.trans hd).trans hS') hρ (by positivity) (sq_nonneg _)⟩
    · exact point_le hd hD
    · apply pm_le
      exact le_min (min_le_of_right_le (min_le_of_left_le (by linarith only [hP])))
        (min_le_of_left_le (by linarith only [hl,hp']))
    · exact around_le (by positivity) (by gcongr)
        (mul_le_mul hF hKy (by positivity) ((Real.sqrt_nonneg _).trans hF))
    · exact ⟨neg_le_neg h₂,(mul_le_of_le_one_left (sq_nonneg _) (by norm_num)).trans h₂⟩
    · exact ⟨by apply le_trans (neg_nonpos.mpr (sq_nonneg _)); positivity,hρ⟩
    · have ha : 0 ≤ 4-(b.l:ℝ) := by linarith only [hp,hp',hl]
      unfold hi8 lo8
      exact ⟨(neg_nonpos.mpr ha).trans (by norm_num; positivity),
        min_le_of_left_le (by linarith only [hl,hp])⟩
    · apply pm_le
      refine (mul_le_of_le_one_left hr ?_).trans hy
      rw [Real.sqrt_le_iff]
      exact ⟨zero_le_one,by linarith only [sq_nonneg (D-1)]⟩
    · exact ⟨(neg_nonpos.mpr (by positivity)).trans (by positivity),
        add_le_add (pow_le_pow_left₀ (by positivity) hKy 2) (by gcongr)⟩
    · refine ⟨(neg_nonpos.mpr (by positivity)).trans (by positivity),?_⟩
      exact (mul_le_of_le_one_left (by positivity) (by
        linarith only [pow_le_pow_left₀ hC c_le 2])).trans h₄
    · exact around_le (by positivity) (by gcongr)
        (mul_le_mul (mul_le_mul c_le h₂ (by positivity) (by norm_num)) hKy (by positivity) (by positivity))
    · exact point_le le_rfl (by norm_num)
    · exact point_le (by gcongr) (by positivity)
    · exact point_le h₄ (by positivity)

end
end SphericalCovering.ChartEarly.Signed.DirectRows
