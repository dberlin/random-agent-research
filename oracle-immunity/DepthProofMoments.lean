module
public import DepthProofKernel

@[expose] public section
noncomputable section
namespace Oracle.PH.Depth
open Finset Real
open scoped Classical
variable {κ Ω : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω] {τ : ℝ} {t : κ → ℝ}

theorem residual_moment (τ : ℝ) (t : κ → ℝ) (d : ℕ) (hd : d ≠ 0) :
    (∑ c, kernel τ t c * residual τ c ^ d) =
      rate τ t * (1-rare t) * τ^d + (rare t - rate τ t * τ * (1 - rare t)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,sum_add_distrib]
  congr 1
  · simp only [residual,ite_true,← sum_mul,live_sum]
  · have h (z : κ → Bool) : residual τ (z,false)^d = ind (z = blank κ) := by
      by_cases e : z = blank κ <;> simp [residual,e,hd]
    simp only [h,ind,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq']
    simp [kernel]

theorem residual_mean (τ : ℝ) (t : κ → ℝ) :
    ∑ c, kernel τ t c * residual τ c = rare t := by
  have h := residual_moment τ t 1 (by decide)
  simp only [pow_one] at h; rw [h]; ring

theorem residual_square (h : Small τ) (ht : Sparse τ t) :
    ∑ c, kernel τ t c * residual τ c ^ 2 ≤ 2*τ*rare t + rare t ^ 2 / τ^4 := by
  rw [residual_moment τ t 2 (by decide)]
  have hτ := h.lo
  have hP : 0 ≤ rare t := ht.pos h.le _
  have hP' := ht.rare_le h.le
  by_cases e : rare t ≤ τ^4
  · have eq : rate τ t * τ = rare t * (1-τ) := by rw [rate,ite_eq_left e,div_mul_cancel₀ _ hτ.ne']
    have hh : rate τ t * (1-rare t) * τ^2 ≤ τ*rare t := by
      calc
        _ = τ * (rate τ t * τ) * (1-rare t) := by ring
        _ ≤ τ * (rate τ t * τ) := mul_le_of_le_one_right
          (mul_nonneg hτ.le (mul_nonneg (rate_bounds h ht).1 hτ.le)) (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [eq]; nlinarith) hτ.le
    have hu : rare t ^ 2 ≤ rare t ^ 2 / τ^4 := le_div_self (sq_nonneg _) (by positivity)
      (pow_le_one₀ hτ.le h.le)
    rw [eq]
    nlinarith only [hh,hu,mul_nonneg hτ.le (sq_nonneg (rare t))]
  · rw [rate,ite_eq_right e]
    have hh : rare t ≤ rare t ^ 2 / τ^4 := (le_div_iff₀ (by positivity : 0 < τ^4)).mpr
      (by nlinarith)
    nlinarith

/-- One latent state per coordinate. All draws in an ensemble are independent.
The state itself is fully revealed to the competing formula. -/
structure Law (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ w, 0 ≤ p w
  total : ∑ w, p w = 1
  bias : Ω → ℝ

def Law.mean (L : Law Ω) := ∑ w, L.p w * L.bias w

def Law.second (L : Law Ω) := ∑ w, L.p w * L.bias w ^ 2

def Law.rareAt (L : Law Ω) (u : κ → Ω) := rare (fun j => L.bias (u j))

theorem Law.prod_moment (L : Law Ω) (d : ℕ) :
    ∑ u : κ → Ω, wt (fun _ => L.p) u * (L.rareAt u)^d =
      (∑ w, L.p w * (1-L.bias w)^d)^Fintype.card κ := by
  simp only [Law.rareAt,rare_eq,← prod_pow]
  rw [factor _ (fun _ w => (1-L.bias w)^d)]
  simp only [prod_const,card_univ]

theorem Law.prod_mean (L : Law Ω) :
    ∑ u : κ → Ω, wt (fun _ => L.p) u * L.rareAt u = (1-L.mean)^Fintype.card κ := by
  simpa only [pow_one,mul_sub,mul_one,sum_sub_distrib,L.total,Law.mean] using L.prod_moment (κ := κ) 1

theorem Law.prod_square (L : Law Ω) :
    ∑ u : κ → Ω, wt (fun _ => L.p) u * (L.rareAt u)^2 = (1-2*L.mean+L.second)^Fintype.card κ := by
  have e (w : Ω) : L.p w * (1-L.bias w)^2 = L.p w - 2*(L.p w * L.bias w) + L.p w * L.bias w^2 := by ring
  rw [L.prod_moment]
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,L.total,Law.mean,Law.second]

theorem Law.prod_pos (L : Law Ω) : 0 ≤ 1-2*L.mean+L.second := by
  have h := sum_nonneg (s := univ) (fun w _ => mul_nonneg (L.nonneg w) (sq_nonneg (1-L.bias w)))
  have e (w : Ω) : L.p w * (1-L.bias w)^2 = L.p w - 2*(L.p w * L.bias w) + L.p w * L.bias w^2 := by ring
  simpa only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,L.total,Law.mean,Law.second] using h

structure Good (L : Law Ω) (τ : ℝ) (m j : ℕ) : Prop where
  sparse : Sparse τ L.bias
  mean : L.mean = spike m j
  square : L.second ≤ 8*τ*δ m

variable {L : Law Ω} {m j : ℕ}

omit [DecidableEq κ] [Fintype κ] in
theorem Good.block (h : Good L τ m j) (u : κ → Ω) : Sparse τ (fun i => L.bias (u i)) :=
  ⟨fun i => h.sparse.low (u i),fun i => h.sparse.high (u i)⟩

def liftLaw (h : Small τ) (g : Good L τ m j) : Law ((Fin (midWidth m) → Ω) × Cell (Fin (midWidth m))) where
  p u := wt (fun _ => L.p) u.1 * kernel τ (fun i => L.bias (u.1 i)) u.2
  nonneg u := mul_nonneg (pos _ (fun _ => L.nonneg) _) (kernel_pos h (g.block u.1) _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,kernel_norm,mul_one,norm _ (fun _ => L.total)]
  bias u := residual τ u.2

theorem lift_mean (h : Small τ) (g : Good L τ m j) : (liftLaw h g).mean = spike m (j+1) := by
  unfold Law.mean
  rw [Fintype.sum_prod_type]
  simp only [liftLaw,mul_assoc,← mul_sum,residual_mean]
  simpa only [Law.rareAt,g.mean,Fintype.card_fin,spike] using L.prod_mean (κ := Fin (midWidth m))

theorem lift_second (h : Small τ) (g : Good L τ m j) :
    (liftLaw h g).second ≤ 2*τ*spike m (j+1) + (1-2*L.mean+L.second)^midWidth m/τ^4 := by
  unfold Law.second
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ u : Fin (midWidth m) → Ω, wt (fun _ => L.p) u * (2*τ*L.rareAt u + L.rareAt u^2/τ^4) := by
      apply sum_le_sum
      intro u _
      simp only [liftLaw,mul_assoc,← mul_sum]
      simpa only [Law.rareAt,mul_assoc] using mul_le_mul_of_nonneg_left (residual_square h (g.block u))
        (pos (fun _ => L.p) (fun _ => L.nonneg) u)
    _ = _ := by
      simp only [mul_add,sum_add_distrib,← mul_div_assoc,← sum_div,
        show ∀ a b : ℝ, a * (2*τ*b) = 2*τ*(a*b) by intros; ring,← mul_sum,
        Law.prod_mean,Law.prod_square,Fintype.card_fin,spike]
      rw [g.mean]; rfl

theorem inflated_power {x y : ℝ} {n : ℕ} (hx : x ≤ 1/2) (hy : 0 ≤ y)
    (h : 0 ≤ 1-2*x+y) (hn : n*(4*y) ≤ 1/2) :
    (1-2*x+y)^n ≤ 2 * ((1-x)^n)^2 := by
  have ht : 0 ≤ (n:ℝ)*(4*y) := by positivity
  have he : (1+4*y)^n ≤ 2 := calc
    _ ≤ (exp (4*y))^n := pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (4*y)]) _
    _ = exp (n*(4*y)) := (exp_nat_mul ..).symm
    _ ≤ _ := (exp_bound_div_one_sub_of_interval ht (by linarith)).trans
      ((div_le_iff₀ (by linarith : 0 < 1-n*(4*y))).mpr (by linarith))
  have ha : 1-2*x+y ≤ (1+4*y)*(1-x)^2 := by
    have h' : 1/4 ≤ (1-x)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h' hy,sq_nonneg x]
  refine (pow_le_pow_left₀ h ha n).trans ?_
  rw [mul_pow,← pow_mul,mul_comm 2 n,pow_mul]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

theorem lift_good (h : Small τ) (g : Good L τ m j) (hs : spike m j ≤ 1/2)
    (hs' : spike m (j+1) ≤ 2*δ m) (hm : 32*m*τ ≤ 1/2) (hd : 2*δ m ≤ τ^5) :
    Good (liftLaw h g) τ m (j+1) := by
  refine ⟨?_,lift_mean h g,?_⟩
  · constructor
    · intro u; simp only [liftLaw,residual]; split; exact h.lo.le; exact ind_pos _
    · intro u; simp only [liftLaw,residual]; split
      · exact Or.inl le_rfl
      · unfold ind; split; exact Or.inr rfl; exact Or.inl h.lo.le
  have hn : (midWidth m:ℝ)*(4*L.second) ≤ 1/2 := calc
    _ ≤ midWidth m * (4*(8*τ*δ m)) := by gcongr; exact g.square
    _ = 32*((midWidth m:ℝ)*δ m)*τ := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (width_inner m).1
      (by norm_num : (0:ℝ) ≤ 32)) h.lo.le).trans hm
  have hp := inflated_power (g.mean.trans_le hs) (show 0 ≤ L.second from
    sum_nonneg (fun w _ => mul_nonneg (L.nonneg w) (sq_nonneg _))) L.prod_pos hn
  have he : (1-2*L.mean+L.second)^midWidth m ≤ 2 * (spike m (j+1))^2 := by
    rw [spike,← g.mean]; exact hp
  have hτ := h.lo
  have hδ := δpos m
  have hh : (1-2*L.mean+L.second)^midWidth m / τ^4 ≤ 4*τ*δ m := by
    rw [div_le_iff₀ (by positivity : 0 < τ^4)]
    have hsp := (spike_unit m (j+1)).1
    nlinarith only [he,pow_le_pow_left₀ hsp hs' 2,mul_le_mul_of_nonneg_right hd hδ.le]
  exact (lift_second h g).trans (by nlinarith only [hh,mul_le_mul_of_nonneg_left hs' hτ.le])

#print axioms lift_good
end Oracle.PH.Depth
end
