module
public import SignedRepair
public import DyadicBoost
public import PromiseBoost
public import BlockPadding
public import ProductCharge
@[expose] public section
namespace PartialComposition.Unbounded
open Finset
open scoped Classical
noncomputable section

variable {I B : Type} [Fintype I] [Fintype B]

private theorem threshold_price (g : Promise (Cube B)) {t η : ℝ}
    (pos : 0 < η) (small : 34 * η ≤ 1)
    (cost : 2080 * t = η * udeg (ordinary B) g (1/3)) :
    ∃ δ : ℝ, 0 < δ ∧ 2 ≤ δ * (1+η+1) ∧ ⌈t⌉₊ ≤ udeg (ordinary B) g δ := by
  let δ := 2 / (1+η+1)
  have lo : 0 < δ := by unfold δ; positivity
  have hi : δ < 1 := (div_lt_one (by positivity : 0 < 1+η+1)).mpr (by linarith)
  have price : δ * (1+η+1) = 2 := div_mul_cancel₀ _ (by positivity : 1+η+1 ≠ 0)
  refine ⟨δ,lo,price.ge,Nat.ceil_le.mpr ?_⟩
  have m : 1024*η ≤ 2080*(1-δ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr hi.le)]
  have h := mul_le_mul_of_nonneg_right m (Nat.cast_nonneg (α:=ℝ) (udeg (ordinary B) g (1/3)))
  linarith [dyadic_boost lo.le hi g]

private theorem common_curve (f : Promise (Cube I)) (g : I → Promise (Cube B))
    (pos : ∀ i, 0 < udeg (ordinary B) (g i) (1/3)) {t : ℝ} (tp : 0 < t) :
    (udeg (ordinary I) f (1/3) : ℝ) ≤
      3 * (udeg (blocks fun _ : I => B) (composition f g) (1/3) : ℝ) / t +
        ∑ i, min 1 (70720 * t / (udeg (ordinary B) (g i) (1/3) : ℝ)) := by
  let d (i : I) := (udeg (ordinary B) (g i) (1/3) : ℝ)
  have dp (i) : 0 < d i := Nat.cast_pos.mpr (pos i)
  let η (i : I) := 2080 * t / d i
  have ep (i) : 0 < η i := div_pos (by positivity) (dp i)
  obtain ⟨E,ρ,r,nn,low,charge,total⟩ := trim_charge η (fun i => (ep i).le)
  have paid (i) (h : i ∉ E) : ∃ δ : ℝ, 0 < δ ∧ 2 ≤ δ * (1+ρ i+1) ∧
      ⌈t⌉₊ ≤ udeg (ordinary B) (g i) δ := by
    rw [(low i h).1]
    exact threshold_price (g i) (ep i) (low i h).2 (div_mul_cancel₀ _ (dp i).ne').symm
  have bound := unequal_truncation f g (Nat.ceil_pos.mpr tp) E
    (fun i _ => nonconstant_of_pos (pos i)) ρ nn paid charge
    (by norm_num : (0:ℝ) ≤ 1/9) (by norm_num) (by norm_num : (1:ℝ)/6 + 1/9 ≤ 1/3)
  let A := blocks fun _ : I => B
  let F := composition f g
  let k := udeg A F (1/9) / ⌈t⌉₊
  have amp := promise_boost A F (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)
    (by norm_num : ((1:ℝ)/3)^2 ≤ 1/9)
  have cap : k * ⌈t⌉₊ ≤ 3 * udeg A F (1/3) := (Nat.div_mul_le_self _ _).trans amp
  have bill : (k:ℝ) ≤ 3 * (udeg A F (1/3) : ℝ) / t := by
    apply (le_div_iff₀ tp).mpr
    apply (mul_le_mul_of_nonneg_left (Nat.le_ceil t) (Nat.cast_nonneg k)).trans
    exact_mod_cast cap
  have eq (i) : 34 * η i = 70720 * t / d i := by unfold η; ring
  simp_rw [eq] at total
  have base : (udeg (ordinary I) f (1/3) : ℝ) ≤ (k:ℝ) + E.card + r := by
    exact_mod_cast (show udeg (ordinary I) f (1/3) ≤ k + E.card + r from bound)
  rw [add_assoc] at base
  exact base.trans (add_le_add bill total)

/-- A separate choice for each coordinate: pay one outer degree, or pay
in inverse proportion to its promise-only inner degree. -/
theorem harmonic_curve {J : I → Type} [∀ i, Fintype (J i)] (f : Promise (Cube I))
    (g : ∀ i, Promise (Cube (J i))) (pos : ∀ i, 0 < udeg (ordinary (J i)) (g i) (1/3)) :
    udeg (ordinary I) f (1/3) ≤ udeg (blocks J) (composition f g) (1/3) ∧
    ∀ t : ℝ, 0 < t → (udeg (ordinary I) f (1/3) : ℝ) ≤
      3 * (udeg (blocks J) (composition f g) (1/3) : ℝ) / t +
        ∑ i, min 1 (70720 * t / (udeg (ordinary (J i)) (g i) (1/3) : ℝ)) := by
  obtain ⟨h,same,upper⟩ := common_blocks f g
  have hp (i) : 0 < udeg (ordinary (Sigma J)) (h i) (1/3) := by rw [same]; exact pos i
  refine ⟨(outer_common f h hp).trans upper,fun t tp => ?_⟩
  have base := common_curve f h hp tp
  simp_rw [same] at base
  exact base.trans (add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr upper) (by norm_num)) tp.le) _)

/-- The loss for ignoring a coordinate is one, even for arbitrary partial
outer promises. The subtraction is truncated at zero. -/
theorem trimmed_harmonic {J : I → Type} [∀ i, Fintype (J i)] (f : Promise (Cube I))
    (g : ∀ i, Promise (Cube (J i))) (pos : ∀ i, 0 < udeg (ordinary (J i)) (g i) (1/3))
    (E : Finset I) :
    (↑(udeg (ordinary I) f (1/3) - E.card) : ℝ)^2 ≤
      848640 * (udeg (blocks J) (composition f g) (1/3) : ℝ) *
        ∑ i ∈ univ \ E, (udeg (ordinary (J i)) (g i) (1/3) : ℝ)⁻¹ := by
  obtain ⟨lower,curve⟩ := harmonic_curve f g pos
  set a := udeg (ordinary I) f (1/3)
  set D := udeg (blocks J) (composition f g) (1/3)
  rcases le_or_gt a E.card with trivial|large
  · rw [Nat.sub_eq_zero_of_le trivial]; push_cast; rw [zero_pow (by decide : 2 ≠ 0)]; positivity
  let m := (a:ℝ) - E.card
  have mp : 0 < m := sub_pos.mpr (Nat.cast_lt.mpr large)
  have dp : (0:ℝ) < D := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (large.trans_le lower))
  let t := 6 * (D:ℝ) / m
  have tp : 0 < t := by unfold t; positivity
  have eq : t*m = 6 * D := div_mul_cancel₀ _ mp.ne'
  have spend : 3 * (D:ℝ) / t = m/2 := (div_eq_iff tp.ne').mpr (by linarith)
  let d (i) := (udeg (ordinary (J i)) (g i) (1/3) : ℝ)
  let H := ∑ i ∈ univ \ E, (d i)⁻¹
  let w (i) := min 1 (70720 * t / d i)
  have bill : ∑ i, w i ≤ (E.card:ℝ) + 70720*t*H := by
    rw [← sum_sdiff (subset_univ E),add_comm (E.card:ℝ)]
    apply add_le_add
    · unfold H; rw [mul_sum]; exact sum_le_sum fun i _ => by rw [← div_eq_mul_inv]; exact min_le_right _ _
    · simpa using (sum_le_sum (s:=E) fun i _ => (show w i ≤ 1 from min_le_left _ _))
  have h := curve t tp
  rw [spend] at h
  have rem : m ≤ 2*70720*t*H := by
    have hh : (a:ℝ) ≤ m/2 + ∑ i, w i := h
    dsimp only [m] at hh ⊢; linarith only [hh,bill]
  rw [Nat.cast_sub large.le]
  change m^2 ≤ 848640 * (D:ℝ) * H
  linarith only [mul_le_mul_of_nonneg_right rem mp.le,congrArg (fun x => x * H) eq]

theorem quadratic_outer (f : Promise (Cube I)) (g : Promise (Cube B)) :
    udeg (ordinary I) f (1/3) ^ 2 * udeg (ordinary B) g (1/3) ≤
      848640 * udeg (blocks fun _ : I => B) (composition f fun _ => g) (1/3) * Fintype.card I := by
  rcases Nat.eq_zero_or_pos (udeg (ordinary B) g (1/3)) with z|pos
  · rw [z,mul_zero]; exact Nat.zero_le _
  have h := trimmed_harmonic f (fun _ => g) (fun _ => pos) ∅
  simp only [card_empty,Nat.sub_zero,sdiff_empty,sum_const,card_univ,nsmul_eq_mul] at h
  rw [← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast pos : (0:ℝ) < udeg (ordinary B) g (1/3))] at h
  exact_mod_cast h

#check harmonic_curve
#check trimmed_harmonic
#check quadratic_outer
#print axioms harmonic_curve
#print axioms trimmed_harmonic
#print axioms quadratic_outer
end
end PartialComposition.Unbounded
