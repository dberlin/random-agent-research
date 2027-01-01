module

public import PromiseSharpSmall
public import PromiseAnnulusPeak

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset
open scoped Classical
variable {G : ℕ}

def amp (G : ℕ) := scale G / Real.sqrt G

def before (i : Fin G) := univ.filter (fun j => j < i)

def route (θ : Fin G → ℝ) (i : Fin G) := amp G *
  (Real.sin (θ i) * ∏ j ∈ before i, Real.cos (θ j))

lemma amp_pos (h : 0 < G) : 0 < amp G := div_pos (scale_pos _) (by positivity)

lemma amp_cap (h : 0 < G) : amp G ≤ scale G := by
  have ge : (1:ℝ) ≤ G := by exact_mod_cast h
  exact div_le_self (scale_pos _).le (by simpa using Real.sqrt_le_sqrt ge)

lemma energy_route (θ : Fin G → ℝ) (S : Finset (Fin G)) :
    (∑ i ∈ S, (Real.sin (θ i)*(∏ j ∈ S.filter (· < i), Real.cos (θ j)))^2) +
      (∏ i ∈ S, Real.cos (θ i))^2 = 1 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert i S hi ih =>
    have no : i ∉ S := fun h => lt_irrefl _ (hi _ h)
    have drop (j) (hj : j ∈ S) : (insert i S).filter (· < j) = S.filter (· < j) := by
      rw [filter_insert,ite_eq_right (hi j hj).not_gt]
    have all : (insert i S).filter (· < i) = S := by
      rw [filter_insert,ite_eq_right (lt_irrefl _),filter_true_of_mem hi]
    rw [sum_insert no,prod_insert no,all]
    have eq := sum_congr (s₁:=S) (s₂:=S) rfl (fun j hj => congrArg
      (fun s => (Real.sin (θ j)*∏ l ∈ s, Real.cos (θ l))^2) (drop j hj))
    rw [eq]
    linear_combination ih + (∏ j ∈ S, Real.cos (θ j))^2 * Real.sin_sq_add_cos_sq (θ i)

lemma route_budget (h : 0 < G) (θ : Fin G → ℝ) : ∑ i, |route θ i| ≤ scale G := by
  let a := fun i => Real.sin (θ i)*(∏ j ∈ before i, Real.cos (θ j))
  have en : ∑ i, a i ^ 2 ≤ 1 := by
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (energy_route θ univ)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin G => (1:ℝ)) (fun i => |a i|)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sq_abs] at cs
  have cap : ∑ i, |a i| ≤ Real.sqrt G := Real.le_sqrt_of_sq_le
    (cs.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) en))
  simp only [route,abs_mul,abs_of_pos (amp_pos h),← mul_sum]
  have e : amp G * Real.sqrt G = scale G := div_mul_cancel₀ _ (by positivity)
  apply le_trans _ e.le
  simpa only [a,abs_mul] using mul_le_mul_of_nonneg_left cap (amp_pos h).le

lemma cos_product (θ : Fin G → ℝ) {a : ℝ} (tiny : ∀ i, |θ i| ≤ a) (S : Finset (Fin G)) :
    |(∏ j ∈ S, Real.cos (θ j))-1| ≤ S.card*a^2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have d : |Real.cos (θ i)-1| ≤ a^2 := by
      have half := Real.cos_two_mul_eq_one_sub (θ i/2)
      rw [show 2*(θ i/2) = θ i by ring] at half
      rw [half,sub_right_comm,sub_self,zero_sub,abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ 2*Real.sin (θ i/2)^2)]
      have b := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x:=θ i/2)) 2
      rw [sq_abs,sq_abs] at b
      have c := pow_le_pow_left₀ (abs_nonneg _) (tiny i) 2
      rw [sq_abs] at c
      nlinarith [sq_nonneg a]
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    apply (abs_sub_le _ (Real.cos (θ i)) _).trans
    rw [← mul_sub_one,abs_mul]
    linarith only [(mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one (θ i))).trans ih,d]

end PartialComposition.Sharp
