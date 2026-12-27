module

public import RankTagged

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical GraphWitness Coins Finset Real

universe w
variable {I X E σ F : Type*} [Field F] [Fintype I] [Nontrivial I] [Fintype X] [Fintype σ] [Fintype E]

def gain (b d m : ℕ) : ℝ := 1 / (8 * ((threshold b m d:ℝ)+1))

theorem gain_pos (b d m : ℕ) : 0 < gain b d m := by unfold gain; positivity

theorem many_edges (l r : E → I) (ne : ∀ e, l e ≠ r e)
    (T : (I → X) → MvPolynomial σ F) (b : ℕ) (hd : ∀ x, (T x).totalDegree ≤ b) (H : ℝ)
    (hH : (2*(Fintype.card E:ℝ)+1)*((Fintype.card σ:ℝ)+1) ≤ gain b (Fintype.card I) (Fintype.card E)*H) :
    Rare (SamplingFailure.{w} l r T H (gain b (Fintype.card I) (Fintype.card E)))
      (exp (-(gain b (Fintype.card I) (Fintype.card E)*H))) := by
  let d := Fintype.card I
  let m := Fintype.card E
  let c := gain b d m
  let y := c*H
  have hy : 2*(m:ℝ)+1 ≤ y := (le_mul_of_one_le_right (by positivity)
    (show 1 ≤ (Fintype.card σ:ℝ)+1 by simp)).trans hH
  have ht : (Fintype.card σ:ℝ)+1 ≤ y := (le_mul_of_one_le_left (by positivity)
    (show 1 ≤ 2*(m:ℝ)+1 by simp)).trans hH
  obtain ⟨a,ha,ub,tail⟩ := choose_start y m ((Fintype.card σ:ℝ)+1) (Nat.cast_nonneg _) hy ht
  let P (n : ℕ) := Miss.{w} l r T n (threshold b m d * n)
  have bound (n : ℕ) (hn : a ≤ n) : Rare (P n) ((m:ℝ)*exp (-(n:ℝ))) :=
    one_threshold l r ne T b n m hd ((show Fintype.card σ + 1 ≤ a by exact_mod_cast ha).trans hn) rfl
  apply (Coins.tail P _ (Nat.cast_nonneg m) a bound).mono _ tail
  rintro draw ⟨K,_,_,ψ,n,hs,⟨V,hv,eq⟩,hn⟩
  refine ⟨max a n,le_max_left _ _,K,inferInstance,inferInstance,ψ,
    ⟨_,hv.mono (le_max_right _ _),eq⟩,?_⟩
  intro h
  let s := essential l r (ψ ∘ T)
  have hc : 0 < c := gain_pos _ _ _
  have h1 : y ≤ c*s := mul_le_mul_of_nonneg_left hs hc.le
  have h2 : 1 ≤ y := by linarith [Nat.cast_nonneg (α := ℝ) m]
  change (n:ℝ) < c*s at hn
  have lt : ((max a n:ℕ):ℝ) < 8*(c*s) := by rw [Nat.cast_max,max_lt_iff]; constructor <;> linarith
  have eqc : ((threshold b m d:ℝ)+1) * (8*(c*s)) = s := by
    unfold c gain; field_simp
  have bad := (mul_lt_mul_of_pos_left lt (by positivity : 0 < (threshold b m d:ℝ)+1)).trans_eq eqc
  have le : s ≤ (threshold b m d+1) * max a n := h.bound.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  exact (not_lt_of_ge (show (s:ℝ) ≤ ((threshold b m d:ℝ)+1) * (max a n:ℕ) by exact_mod_cast le)) bad

def outgoing (a : ℕ) (p : I × X) (f : I × Fin a → Bool) := decide (∀ j, f (p.1,j) = false)

omit [Nontrivial I] [Fintype X] in
theorem outgoing_law (a : ℕ) (p : I × X) :
    ((univ.filter fun f => outgoing a p f = true).card:ℝ) =
      1/(2:ℝ)^a * Fintype.card (I × Fin a → Bool) := by
  let S := (univ : Finset (Fin a)).image (fun j => (p.1,j))
  have card : S.card = a := by
    rw [show S = univ.image (fun j : Fin a => (p.1,j)) from rfl,
      card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2),card_univ,Fintype.card_fin]
  let g (i : I × Fin a) (b : Bool) := if i ∈ S then bit (b = false) else 1
  have each (i) : ∑ b, g i b = (if i ∈ S then (1/2:ℝ) else 1) * 2 := by
    by_cases h : i ∈ S <;> norm_num [g,h,bit,Fintype.sum_bool]
  have eq (f : I × Fin a → Bool) : bit (outgoing a p f = true) = ∏ i, g i (f i) := by
    by_cases h : ∀ j, f (p.1,j) = false
    · rw [prod_eq_one]; simp [bit,outgoing,h]
      intro i _; by_cases hi : i ∈ S
      · obtain ⟨j,_,rfl⟩ := mem_image.mp hi; simp [g,h,bit]
      · simp [g,hi]
    · obtain ⟨j,hj⟩ := not_forall.mp h
      rw [prod_eq_zero (mem_univ (p.1,j)) (by simp [g,bit,hj,S])]; simp [outgoing,h,bit]
  have total := sum_congr (s₁ := univ) rfl (fun f _ => eq f)
  rw [← Fintype.prod_sum] at total
  simp only [each,prod_mul_distrib,← prod_filter,prod_const,card_univ,filter_mem_eq_inter,
    univ_inter,card,one_div,inv_pow] at total
  have left (f : I × Fin a → Bool) :
      bit (outgoing a p f = true) = if outgoing a p f = true then 1 else 0 := by
    cases h : outgoing a p f <;> simp [bit]
  simp only [left] at total
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at total
  simpa only [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,one_div] using total

end PartitionRank
end
