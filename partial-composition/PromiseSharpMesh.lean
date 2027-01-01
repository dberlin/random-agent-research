module

public import PromiseSharpTangent

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset PromiseGuard.Annulus
open scoped Classical
variable {G N : ℕ} {a : ℝ}

lemma pos_count (i : Fin G) : 0 < counts i := by
  have := (scales (Nat.zero_lt_of_lt i.isLt)).lower i; omega

lemma variation (wide : ∀ i : Fin G, 6*counts i ≤ N) :
    ∑ s : Mesh G N, ‖sigma s‖ ≤ (4:ℝ)^G := by
  simp only [sigma,norm_prod]
  rw [← Fintype.prod_sum (κ:=fun _ => Option (Fin N)) (fun i z => ‖weights N (counts i) z‖)]
  have a := prod_le_prod₀ (s:=univ) (fun (i : Fin G) _ => sum_nonneg fun z _ =>
    norm_nonneg (weights N (counts i) z)) (fun i _ => weights_total (pos_count i) (wide i))
  simpa using a

def far (N : ℕ) (a : ℝ) (s : Option (Fin N)) : ℝ := if a < |pointAngle N s| then 1 else 0

lemma mesh_tail (ha : 0 < a) (n : ℕ) (i : Fin G) :
    ∑ z, ‖weights (n+n+1) (counts i) z‖ * far (n+n+1) a z ≤ 8/(counts i*a) := by
  let N := n+n+1
  have none_zero : far N a none = 0 := by
    simp [far,pointAngle,not_lt.mpr ha.le]
  have point (j : Fin N) :
      ‖weights N (counts i) (some j)‖ * far N a (some j) = farMass N (counts i) a j := by
    change ‖-window N (counts i) j.val‖ *
      (if a < |angle N j.val| then (1:ℝ) else 0) = farMass N (counts i) a j
    rw [norm_neg,farMass]
    split <;> simp
  rw [Fintype.sum_option,none_zero,mul_zero,zero_add]
  calc
    _ = ∑ j : Fin N, farMass N (counts i) a j := sum_congr rfl fun j _ => point j
    _ = ∑ j ∈ range N, farMass N (counts i) a j := by
      rw [Fin.sum_univ_eq_sum_range (fun j => farMass N (counts i) a j)]
    _ ≤ _ := grid_tail (pos_count i) ha n

lemma marginal (ha : 0 < a) (n : ℕ) (wide : ∀ i : Fin G, 6*counts i ≤ n+n+1) (i : Fin G) :
    ∑ s : Mesh G (n+n+1), ‖sigma s‖ * far (n+n+1) a (s i) ≤ 8/(counts i*a) * 4^G := by
  let M := n+n+1
  let w := fun j : Fin G => fun z : Option (Fin M) =>
    ‖weights M (counts j) z‖ * (if j = i then far M a z else 1)
  have factor (s : Mesh G M) : ‖sigma s‖*far M a (s i) = ∏ j, w j (s j) := by
    simp only [w,prod_mul_distrib,sigma,norm_prod]
    rw [prod_ite_eq' univ i,ite_eq_left (mem_univ _)]
  have eq : ∑ s : Mesh G M, ‖sigma s‖ * far M a (s i) = ∏ j, ∑ z, w j z := by
    simp_rw [factor]; exact (Fintype.prod_sum (κ:=fun _ => Option (Fin M)) w).symm
  rw [eq,← mul_prod_erase _ _ (mem_univ i)]
  have first : ∑ z, w i z ≤ 8/(counts i*a) := by simpa [w,M] using mesh_tail ha n i
  have nn (j z) : 0 ≤ w j z := by
    dsimp [w,far]; split_ifs <;> positivity
  apply mul_le_mul first _ (prod_nonneg fun j _ => sum_nonneg fun z _ => nn j z) (by positivity)
  have cap (j) (hj : j ∈ univ.erase i) : ∑ z, w j z ≤ 4 := by
    simpa [w,(mem_erase.mp hj).1,M] using weights_total (pos_count j) (wide j)
  apply (prod_le_prod₀ (fun j _ => sum_nonneg fun z _ => nn j z) cap).trans
  rw [prod_const]
  exact pow_le_pow_right₀ (by norm_num) ((card_le_univ _).trans_eq (Fintype.card_fin _))

lemma integration_error (ha : 0 < a) (small : a ≤ 1) (n : ℕ)
    (wide : ∀ i : Fin G, 6*counts i ≤ n+n+1) (t : Fin G → ℝ) (unit : ∀ i, |t i| ≤ 1)
    {b : ℝ} (near : tolerance G a ≤ b) (tail : ∀ i : Fin G, 8/(counts i*a) ≤ b) :
    ‖(∑ s : Mesh G (n+n+1), sigma s * phase (route (theta s)) t) -
      ∑ s : Mesh G (n+n+1), sigma s * linearPhase t (theta s)‖ ≤
        (4:ℝ)^G*b + 2*(G*(b*4^G)) := by
  let M := n+n+1
  have nn (s : Mesh G M) (i) : 0 ≤ far M a (s i) := by unfold far; split <;> norm_num
  have bn : 0 ≤ b := le_trans (by unfold tolerance; have := scale_pos G; positivity) near
  have pointwise (s : Mesh G M) : ‖phase (route (theta s)) t - linearPhase t (theta s)‖ ≤
      b + 2*(∑ i, far M a (s i)) := by
    by_cases good : ∀ i, |theta s i| ≤ a
    · exact ((linearize t _ unit ha.le small good).trans near).trans
        (le_add_of_nonneg_right (by exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => nn s i)))
    obtain ⟨i,hi⟩ := not_forall.mp good
    have one : (1:ℝ) ≤ ∑ i, far M a (s i) := by
      apply le_trans _ (single_le_sum (f:=fun i => far M a (s i)) (fun j _ => nn s j) (mem_univ i))
      exact le_of_eq (ite_eq_left (lt_of_not_ge hi)).symm
    apply (norm_sub_le ..).trans
    rw [phase,linearPhase,norm_phase,norm_phase]; linarith
  rw [← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  simp only [← mul_sub,norm_mul]
  apply (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (pointwise s) (norm_nonneg _)).trans
  have split (s : Mesh G M) : ‖sigma s‖*(b+2*(∑ i, far M a (s i))) =
      ‖sigma s‖*b + 2*(∑ i, ‖sigma s‖*far M a (s i)) := by
    rw [← mul_sum,mul_add,mul_left_comm ‖sigma s‖ (2:ℝ)]
  simp_rw [split]
  rw [sum_add_distrib,← sum_mul]
  apply add_le_add (mul_le_mul_of_nonneg_right (variation wide) bn)
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have e (i) := (marginal ha n wide i).trans (mul_le_mul_of_nonneg_right (tail i) (by positivity))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,M] using
    sum_le_sum (s:=univ) (fun i _ => e i)

end PartialComposition.Sharp
