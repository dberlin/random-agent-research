module

public import PacketBound

@[expose] public section
namespace GeodesicConsensus.Reference
open Finset Real
open scoped Classical
noncomputable section

namespace PacketScale

private lemma rounded {x : ℝ} (hx : 1 ≤ x) : x ≤ (⌈x⌉₊ : ℝ) ∧ (⌈x⌉₊ : ℝ) ≤ 2*x :=
  ⟨Nat.le_ceil _,by linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]⟩

/-- Work with the reciprocal scale t. Multiplying by t before rounding
keeps the two ceiling errors separate from the moment estimate. -/
theorem slots {r s : ℕ} {p t : ℝ} (hp : 1 ≤ p) (ht : 8 ≤ t)
    (scale : (r:ℝ) = ((s:ℝ)+2)^4*(p+(s+2))*t^6) :
    ∃ a b P : ℕ, 2*(s+2) ≤ a ∧ 1 ≤ b ∧ r ≤ P*b ∧ a*P < r ∧
      t*(a:ℝ)*P ≤ 4*r ∧ ((s:ℝ)+2)^2*t ≤ a ∧ (b:ℝ) ≤ 2*((s:ℝ)+2)^2*t^2 := by
  let H : ℝ := s+2
  change (r:ℝ) = H^4*(p+H)*t^6 at scale
  have h : 2 ≤ H := by unfold H; simp
  have h1 : 1 ≤ H := by linarith
  have t1 : 1 ≤ t := by linarith
  have tp : 0 < t := by linarith
  have pp : 0 < p := by linarith
  have hx : 0 < H := by linarith
  have rp : 0 < (r:ℝ) := by rw [scale]; positivity
  let a := ⌈H^2*t⌉₊
  let b := ⌈H^2*t^2⌉₊
  let P := ⌈(r:ℝ)/b⌉₊
  have lo : 2*H ≤ H^2*t := by
    calc
      _ ≤ H*H := by gcongr
      _ ≤ H^2*t := by rw [← sq]; exact le_mul_of_one_le_right (by positivity) t1
  have a0 : 1 ≤ H^2*t := by linarith
  have b0 : 1 ≤ H^2*t^2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ t1)
  obtain ⟨al,au⟩ := rounded a0
  obtain ⟨bl,bu⟩ := rounded b0
  have bp : 0 < (b:ℝ) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (b0.trans bl)
  have br : (b:ℝ) ≤ r := by
    refine bu.trans ?_
    rw [scale,show 2*(H^2*t^2) = H^2*2*t^2 by ring]
    gcongr ?_ * ?_ * ?_
    · exact pow_le_pow_right₀ h1 (by decide : 2 ≤ 4)
    · linarith
    · exact pow_le_pow_right₀ t1 (by decide : 2 ≤ 6)
  obtain ⟨pl,pu⟩ := rounded ((one_le_div bp).mpr br)
  have capacity : (r:ℝ) ≤ P*(b:ℝ) := (div_le_iff₀ bp).mp pl
  have used : t*(a:ℝ)*P ≤ 4*r := by
    calc
      _ ≤ 2*(b:ℝ)*P := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc
          _ ≤ t*(2*(H^2*t)) := mul_le_mul_of_nonneg_left au tp.le
          _ = 2*(H^2*t^2) := by ring
          _ ≤ _ := by gcongr
      _ ≤ 2*(b:ℝ)*(2*(r/b)) := mul_le_mul_of_nonneg_left pu (by positivity)
      _ = _ := by field_simp; ring
  have fit : (a:ℝ)*P < r := by
    have low := mul_le_mul_of_nonneg_right ht (show 0 ≤ (a:ℝ)*P by positivity)
    linarith only [low,used,rp]
  have room : 2*((s:ℝ)+2) ≤ a := lo.trans al
  refine ⟨a,b,P,by exact_mod_cast room,by exact_mod_cast b0.trans bl,by exact_mod_cast capacity,
    by exact_mod_cast fit,used,al,?_⟩
  rw [mul_assoc]; exact bu

private lemma noise {R H p t N : ℝ} (hr : 1 ≤ R) (hh : 2 ≤ H) (hp : 1 ≤ p) (ht : 8 ≤ t)
    (hn : 0 ≤ N) (bound : N ≤ 3*R) (scale : R = H^4*(p+H)*t^6) :
    H^2*t^3*√(2*(N+1))*(√H+√p) ≤ 4*R := by
  have hp' : 0 < p := by linarith
  have hh' : 0 < H := by linarith
  have hr' : 0 < R := by linarith
  have ht' : 0 < t := by linarith
  have root : √(2*(N+1))*(√H+√p) ≤ 4*√(R*(p+H)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
    calc
      _ ≤ (8*R)*(2*(p+H)) := by
        gcongr ?_ * ?_
        · linarith
        · nlinarith only [sq_nonneg (√H-√p),sq_sqrt hp'.le,sq_sqrt hh'.le]
      _ = _ := by ring
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left root (by positivity)).trans_eq ?_
  have exactScale : H^2*t^3*√(R*(p+H)) = R := by
    apply (sq_eq_sq₀ (by positivity) hr'.le).mp
    rw [mul_pow,sq_sqrt (by positivity)]
    calc
      _ = H^4*(p+H)*t^6*R := by ring
      _ = _ := by rw [← scale,sq]
  linarith only [exactScale]

/-- Numerical bill after all three integer choices. -/
theorem optimize {r s a b P N : ℕ} {p t : ℝ} (hr : 1 ≤ r) (hs : s ≤ r) (size : N = 2*r+s)
    (hp : 1 ≤ p) (ht : 8 ≤ t) (scale : (r:ℝ) = ((s:ℝ)+2)^4*(p+(s+2))*t^6)
    (used : t*(a:ℝ)*P ≤ 4*r) (al : ((s:ℝ)+2)^2*t ≤ a)
    (bu : (b:ℝ) ≤ 2*((s:ℝ)+2)^2*t^2) :
    t*(s + 2*(a:ℝ)*P + 128*r*((s:ℝ)+2)^2/(a+1) +
      16*b*√(2*((N:ℝ)+1))*(√((s:ℝ)+2)+√p)) ≤ 265*r := by
  have tp : 0 < t := by linarith
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h : 2 ≤ (s:ℝ)+2 := by simp
  have n : (N:ℝ) ≤ 3*(r:ℝ) := by exact_mod_cast (show N ≤ 3*r by omega)
  have small : (s:ℝ)*t ≤ r := by
    rw [scale]
    have step : (s:ℝ) ≤ ((s:ℝ)+2)^4*(p+(s+2)) :=
      le_trans (by linarith : (s:ℝ) ≤ p+(s+2)) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith)))
    exact mul_le_mul step (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ t) (by decide : 1 ≤ 6)) tp.le (by positivity)
  have launch : t*(128*r*((s:ℝ)+2)^2/(a+1)) ≤ 128*r := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (show ((s:ℝ)+2)^2*t ≤ (a:ℝ)+1 by linarith) (show 0 ≤ 128*(r:ℝ) by positivity)]
  have cost := noise hr' h hp ht (Nat.cast_nonneg N) n scale
  have mismatch : t*(16*b*√(2*((N:ℝ)+1))*(√((s:ℝ)+2)+√p)) ≤ 128*r := by
    have pp : 0 < p := by linarith
    calc
      _ ≤ t*(16*(2*((s:ℝ)+2)^2*t^2)*√(2*((N:ℝ)+1))*(√((s:ℝ)+2)+√p)) := by gcongr
      _ ≤ _ := by linarith only [cost]
  linarith only [small,used,launch,mismatch]

end PacketScale
end
end GeodesicConsensus.Reference
