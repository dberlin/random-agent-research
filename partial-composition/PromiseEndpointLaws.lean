module

public import PromiseEndpointGame

@[expose] public section
noncomputable section
namespace PartialComposition.Endpoint
open Finset Unbounded
open scoped Classical
variable {I Ω : Type} [Fintype Ω] {B : Bits I Ω} {g : Promise Ω} {d r : ℕ}

def mean (μ p : Ω → ℝ) := ∑ x, μ x * p x

structure Oriented (B : Bits I Ω) (g : Promise Ω) (r : ℕ) (α β : Ω → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ α x ∧ 0 ≤ β x
  off : ∀ x, g x = none → α x = 0 ∧ β x = 0
  mass : ∑ x, α x = 1
  other : ∑ x, β x = 1
  agreement : ∀ p, Deg B.coord (2*r) p → mean α p = mean β p
  corr : 2*(1-1/10000) ≤ mean α (label g) - mean β (label g)
  orient : ∀ p, Deg B.coord r p → mean β (fun x => label g x * p x^2) ≤
    mean α (fun x => label g x * p x^2) + 1/5 * mean α (fun x => p x^2)

lemma slope_nonneg {a b c : ℝ} (h : ∀ t : ℝ, 0 ≤ t → a ≤ b + t*c) : 0 ≤ c := by
  by_contra! neg
  have le := h 0 le_rfl
  have e := h ((a-b-1)/c) (div_nonneg_of_nonpos (by linarith only [le]) neg.le)
  rw [div_mul_cancel₀ _ neg.ne] at e
  linarith

def branch (μ : Ω × Bool → ℝ) (s : Bool) (x : Ω) := 2*μ (x,s)

lemma payoff_mean (μ : Ω × Bool → ℝ) (g : Promise Ω) (q H : Ω → ℝ) :
    2 * (∑ z, μ z * payoff g q H z) =
      mean (branch μ true) (label g) - mean (branch μ false) (label g) -
      (mean (branch μ true) q - mean (branch μ false) q) +
      (mean (branch μ true) (fun x => label g x * H x) -
       mean (branch μ false) (fun x => label g x * H x) +
        (mean (branch μ true) H + mean (branch μ false) H)/10) := by
  rw [Fintype.sum_prod_type,mul_sum]
  simp only [mean,Fintype.sum_bool,sum_div,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  norm_num [payoff,branch,sgn]
  ring

lemma mean_scale (μ p : Ω → ℝ) (t : ℝ) : mean μ (fun x => t*p x) = t*mean μ p := by
  rw [mean,mean,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- A full line in the test cone forces moment matching. A nonnegative
ray gives the one-sided sign inequality, without a per-coordinate error. -/
theorem oriented_laws (large : 3^36*(2*r) < udeg B g (1/3)) : ∃ α β, Oriented B g r α β := by
  obtain ⟨μ,nn,off,mass,law⟩ := game_law large
  let α := branch μ true
  let β := branch μ false
  let C := mean α (label g) - mean β (label g)
  have hit (q H : Ω → ℝ) (dq : Deg B.coord (2*r) q) (dH : Deg B.coord (2*r) H) (h : ∀ x, 0 ≤ H x) :
      2*(1-1/10000) ≤ C - (mean α q - mean β q) +
        (mean α (fun x => label g x*H x) - mean β (fun x => label g x*H x) + (mean α H+mean β H)/10) := by
    have e := mul_le_mul_of_nonneg_left (law q H dq dH h) (by norm_num : (0:ℝ) ≤ 2)
    rw [payoff_mean] at e
    exact e
  have lines (q) (dq : Deg B.coord (2*r) q) : 2*(1-1/10000) ≤ C - (mean α q - mean β q) := by
    have e := hit q (fun _ => 0) dq (Deg.constant _) (fun _ => le_rfl)
    simpa [mean] using e
  have corr : 2*(1-1/10000) ≤ C := by simpa [mean] using lines _ (Deg.constant 0)
  have agree (p) (dp : Deg B.coord (2*r) p) : mean α p = mean β p := by
    by_contra diff
    have nz := sub_ne_zero.mpr diff
    let t := (C+1)/(mean α p-mean β p)
    have e := lines _ (dp.smul t)
    rw [mean_scale,mean_scale,← mul_sub] at e
    have l : t * (mean α p-mean β p) = C+1 := div_mul_cancel₀ _ nz
    rw [l] at e
    linarith only [e]
  have total : (∑ x, α x) + (∑ x, β x) = 2 := by
    rw [Fintype.sum_prod_type] at mass
    simp only [Fintype.sum_bool,sum_add_distrib] at mass
    simp only [α,β,branch,← mul_sum]
    linarith only [mass]
  have equal : (∑ x, α x) = ∑ x, β x := by simpa [mean] using agree _ (Deg.constant 1)
  refine ⟨α,β,fun x => ⟨mul_nonneg (by norm_num) (nn _),mul_nonneg (by norm_num) (nn _)⟩,
    ?_,by linarith only [total,equal],by linarith only [total,equal],agree,corr,?_⟩
  · intro x hx
    simp only [α,β,branch,off (x,true) (by simp [hx]),off (x,false) (by simp [hx]),mul_zero,and_self]
  intro p dp
  let H (x : Ω) := p x^2
  have dh : Deg B.coord (2*r) H := dp.pow 2
  let G (x : Ω) := label g x*H x
  have slope : 0 ≤ mean α G - mean β G + (mean α H+mean β H)/10 := by
    apply slope_nonneg (a:=2*(1-1/10000)) (b:=C)
    intro t ht
    have e := hit _ _ (Deg.constant 0) (dh.smul t) (fun x => mul_nonneg ht (sq_nonneg _))
    have lin : (fun x => label g x*(t*H x)) = (fun x => t*G x) := funext fun _ => mul_left_comm ..
    rw [lin,mean_scale,mean_scale,mean_scale,mean_scale] at e
    have z (u : Ω → ℝ) : mean u (fun _ => 0) = 0 := by simp [mean]
    rw [z,z] at e
    nlinarith only [e]
  change mean β G ≤ mean α G + 1/5 * mean α H
  linarith only [slope,agree H dh]

end PartialComposition.Endpoint
