module

public import LiftPattern
public import MarginThirteen

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open scoped Classical
variable {I : Type} [Fintype I] {f : Promise (Cube I)}
  {R : Matrix (Alice I (Fin 2)) (Bob I (Fin 2)) ℝ}

lemma thirteen_bound (f : Promise (Cube I)) : bdeg f ≤ 13 * degreeAt f (1/8) := by
  obtain ⟨p,h⟩ := SmallError.optimal (ordinary I) f (by norm_num : (0:ℝ) ≤ (1-1/8)/2)
  rw [show (1:ℝ)-2*((1-1/8)/2) = 1/8 by norm_num] at h
  exact MarginWalk.amplify h

lemma scale {d r : ℕ} (h : d ≤ 13*r) : (2:ℝ)^((d:ℝ)/13) ≤ 2^r := by
  rw [← Real.rpow_natCast (2:ℝ) r]
  have e : (d:ℝ) ≤ 13*r := by exact_mod_cast h
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Sharp finite constants used in the two lifting corollaries. -/
theorem binary_lower (hf : ∃ z b, f z = some b) (v : Valid f (1/3) R) :
    5/27 * (2:ℝ)^((bdeg f:ℝ)/26) ≤ gamma₂ R ∧
    (5/27:ℝ)^2 * (2:ℝ)^((bdeg f:ℝ)/13) ≤ (R.rank:ℝ) := by
  obtain ⟨a,b⟩ := pattern_lower (η:=1/8) (by norm_num) (by norm_num) hf
    (by norm_num : 0 < Fintype.card (Fin 2)) v
  have eq : loss (1/3) (1/8) = 5/27 := by norm_num [loss]
  rw [eq,Fintype.card_fin,Nat.cast_ofNat] at a b
  have p := scale (thirteen_bound f)
  refine ⟨(mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 5/27)).trans a,
    (mul_le_mul_of_nonneg_left p (sq_nonneg _)).trans b⟩
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast (by norm_num),
    show (bdeg f:ℝ)/26*((2:ℕ):ℝ) = (bdeg f:ℝ)/13 by push_cast; ring]
  exact p

/-- The communication input (Linial–Shraibman) is *supplied*, not a
    theorem about quantum protocols in this development. Its application
    to an acceptance-bias matrix needs no off-promise margin assumption. -/
theorem supplied_communication (hf : ∃ z b, f z = some b) (v : Valid f (1/3) R)
    {a : ℝ} {c : ℕ} (protocol : gamma₂ R ≤ (2:ℝ)^(a*((c:ℝ)+1))) :
    (bdeg f:ℝ)/26 - 3 ≤ a*((c:ℝ)+1) := by
  apply (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp
  refine le_trans ?_ ((binary_lower hf v).1.trans protocol)
  rw [Real.rpow_sub (by norm_num),show (2:ℝ)^(3:ℝ) = 8 by norm_num]
  linarith only [show 0 < (2:ℝ)^((bdeg f:ℝ)/26) by positivity]

end PartialComposition.Pattern
