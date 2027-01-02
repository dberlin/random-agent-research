module

public import ChartEarlySharpPrice
public import ChartEarlyConcentrationRadius

@[expose] public section
namespace SphericalCovering.ChartEarly.Sharp
open Real Set ChartConcentration ChartFixed Concentration
open FixedBox (nat nat_at point point_at)

/-- The price belongs to the *left* edge of the sloping majorant. The
comparison with the derivative certifies that this endpoint is worst. -/
def edge : Cell := ⟨617,6002500000000,1754289000000000,116000000000,9560000000,1250000000⟩

def slopeTest := le (((nat 1080).mul (edge.tail 41)).mul (point 6003750000000).sq)
  (((nat 41).mul (edge.C 41)).mul (edge.h 41).sq)

def qTest := le (nat 3) (((edge.C 41).mul (edge.h 41).sq).mul (edge.slope 41))

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

lemma pass : (edge.pass 41 && slopeTest && qTest) = true := by decide +kernel

noncomputable section
variable {r K : ℝ}

private lemma mass (s : Reference 41) (hq : 3 ≤ s.Q) :
    s.eta 0.116 < 1 ∧ s.fSq 0.116/s.Q+s.eta 0.116 ≤ 1 ∧ s.fSq 0.116 ≤ 0.11715 := by
  have hη : s.eta 0.116 ≤ 1/5 := by
    rw [Reference.eta,div_le_iff₀ s.hpos,sqrt_le_iff,div_le_iff₀ s.curvature_pos]
    unfold Reference.Q at hq
    exact ⟨by have := s.hpos; positivity,by linarith only [hq,mul_nonneg (sq_nonneg s.h) s.knonneg]⟩
  have h₁ : s.step 0.116 (s.eta 0.116) ≤ 0.01209 := by
    refine (min_le_right _ _).trans ((div_le_iff₀ (mul_pos (mul_pos (by norm_num) s.Q_pos)
      (by linarith))).mpr ?_)
    linarith only [mul_le_mul (by linarith only [hq] : 12 ≤ 4*s.Q)
      (sub_le_sub_left hη 1) (by norm_num) (by linarith only [hq])]
  have h₂ : s.step 0.116 (s.step 0.116 (s.eta 0.116)) ≤ 0.009786 := by
    refine (min_le_right _ _).trans ((div_le_iff₀ (mul_pos (mul_pos (by norm_num) s.Q_pos)
      (by linarith))).mpr ?_)
    linarith only [mul_le_mul (by linarith only [hq] : 12 ≤ 4*s.Q)
      (sub_le_sub_left h₁ 1) (by norm_num) (by linarith only [hq])]
  have hf : s.fSq 0.116 ≤ 0.11715 := by
    rw [Reference.fSq,div_le_iff₀ (by linarith only [h₂])]; linarith only [h₂]
  have hw : s.fSq 0.116/s.Q ≤ 0.04 := (div_le_iff₀ s.Q_pos).mpr (by linarith only [hf,hq])
  exact ⟨by linarith,by linarith,hf⟩

private lemma budget (s : Reference 41) (hK : K ∈ Icc (2401/400:ℝ) (4803/800))
    (hd : 1080*s.ψ⁻¹*(4803/800)^2 ≤ 41*s.C*s.h^2)
    (hb : 1754.289*s.ψ⁻¹-41+41*s.C*s.h*(s.h/(2401/400)-s.l) ≤ 0.116) :
    s.budget K ≤ 0.116 := by
  have hk : 0 < K := by linarith only [hK.1]
  have hs : 0 < s.ψ := s.ψpos
  have hu : 1080*s.ψ⁻¹*(K*(2401/400)) ≤ 41*s.C*s.h^2 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hd
    rw [sq]
    exact mul_le_mul hK.2 (by norm_num) (by norm_num) (by norm_num)
  have hm : 1080*s.ψ⁻¹*(K-2401/400) ≤ 41*s.C*s.h*(s.h/(2401/400)-s.h/K) := by
    have hh := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hK.1)
    apply le_of_mul_le_mul_right _ (by positivity : 0 < K*(2401/400))
    rw [mul_assoc (41*s.C*s.h),sub_mul,show s.h/K*(K*(2401/400)) = s.h*(2401/400) by field_simp]
    linarith only [hh]
  have hp := mul_le_mul_of_nonneg_right (price_bound hK) (inv_nonneg.mpr hs.le)
  rw [Reference.budget,div_eq_mul_inv,Nat.cast_ofNat]
  linarith only [hb,hp,hm]

/-- Sharpen the existing witness at the same reference. No second
regular-price or cap hypothesis is introduced. -/
theorem tighten (hK : capParameter 41 r ∈ Icc (2401/400:ℝ) (4803/800))
    (h : Initial 41 r) (ht : h.t = edge.t) :
    ∃ z : Initial 41 r, z.t = edge.t ∧ z.Δ = 0.116 ∧ z.e = 0.00956 ∧
      z.ref.fSq z.Δ ≤ 0.11715 ∧ z.gap ≤ 0.00125 := by
  have a := pass
  simp only [Cell.pass,slopeTest,qTest,Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,hv⟩,hz⟩,_⟩,hb⟩,_⟩,hm⟩,hg⟩,hd⟩,hq⟩ := a
  have hi := ChartExitGrid.ref_mem h
  have hh : (edge.h 41).Contains h.ref.h := by
    change (edge.h 41).Contains (exitH (41-1) h.t)
    rw [ht] at hi ⊢
    have h' := (ChartFixed.pair hv).1
    norm_num only [Int.cast_natCast,Nat.cast_ofNat] at h'
    exact fun _ => h'.mean hi
  have hH : (edge.H 41).Contains (exitH 41 h.t) := by
    rw [ht] at hi ⊢
    have h' := (ChartFixed.pair hv).2
    norm_num only [Int.cast_natCast,Nat.cast_ofNat] at h'
    exact fun _ => h'.mean hi
  have hc : edge.c.Contains h.t := by
    rw [ht]; simpa only [Cell.c,Cell.t,Int.cast_natCast,Nat.cast_ofNat] using grid_at 2000 edge.site
  have h₀ : (mean (41-1) 2000 0).Contains (exitH (41-1) 0) := by
    have h' := (ChartFixed.pair hz).1
    norm_num at h'
    exact fun _ => h'.mean (by norm_num)
  have he : (edge.ell 41).Contains h.ref.l :=
    hh.mul (one.sub (((((nat_at 41).sub one).div (nat_at 41)).mul hc).div hH))
  have hs : (edge.slope 41).Contains h.ref.b :=
    ((one.div (nat_at 41)).sub (hH.mul he)).div (hH.mul (hh.sub hc))
  have hm' : (edge.C 41).Contains h.ref.C := one.div ((hh.sub hc).mul (he.add (hh.mul hs)))
  have hp : (edge.tail 41).Contains (h.ref.ψ⁻¹) := by
    change (edge.tail 41).Contains ((exitPsi 41 h.t)⁻¹)
    rw [psi_inv h.dim h.ht]
    exact ((pow_at (one.sub hc.sq).sqrt _).mul h₀).div (two.mul hh)
  have hq' : 3 ≤ h.ref.Q := by
    have hd := le_sound hq (nat_at 3) ((hm'.mul hh.sq).mul hs)
    rw [Nat.cast_ofNat] at hd; exact hd
  have hd' := le_sound hd (((nat_at 1080).mul hp).mul (point_at 6003750000000).sq)
    (((nat_at 41).mul hm').mul hh.sq)
  have hb' := le_sound hb ((((point_at edge.price).mul hp).sub (nat_at 41)).add
    ((((nat_at 41).mul hm').mul hh).mul ((hh.div (point_at edge.K)).sub he))) (point_at edge.delta)
  have hb₀ : h.ref.budget (capParameter 41 r) ≤ 0.116 := by
    apply budget h.ref hK
    · norm_num [FixedBox.S] at hd' ⊢; exact hd'
    · norm_num [FixedBox.S,edge] at hb' ⊢; exact hb'
  have herror : h.ref.b*0.116/h.ref.C ≤ 0.00956^2 := by
    have h₁ := le_sound hm ((hs.mul (point_at edge.delta)).div hm') (point_at edge.error).sq
    norm_num [FixedBox.S,edge] at h₁ ⊢; exact h₁
  obtain ⟨hη,hcost,hf⟩ := mass h.ref hq'
  let z : Initial 41 r := { h with
    Δ := 0.116
    e := 0.00956
    positive := by norm_num
    checks := ⟨hb₀,hη,Or.inl ⟨hcost,herror⟩⟩ }
  refine ⟨z,ht,rfl,rfl,hf,?_⟩
  have hgap := le_sound hg ((((point_at edge.delta).div hm').sqrt.add
    ((nat_at 41).sqrt.mul (point_at edge.error))).div ((nat_at 41).mul he)).sq (point_at edge.drift)
  rw [Initial.gap,displacement,add_zero,one_pow,sub_self,mul_zero,add_zero]
  change ((√(0.116/h.ref.C)+√(↑(41:ℕ):ℝ)*0.00956)/((↑(41:ℕ):ℝ)*h.ref.l))^2 ≤ 0.00125
  norm_num [FixedBox.S,edge] at hgap ⊢; exact hgap

end
end SphericalCovering.ChartEarly.Sharp
