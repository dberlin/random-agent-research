module
public import DepthProofSwitch

@[expose] public section
noncomputable section
namespace Oracle.PH.Depth
open Finset
open scoped Classical
variable {κ : Type} [Fintype κ] [DecidableEq κ]

def blank (κ : Type) : κ → Bool := fun _ => false

def prior (t : κ → ℝ) := wt (fun j => coin (t j))

def rare (t : κ → ℝ) := prior t (blank κ)

theorem prior_norm (t : κ → ℝ) : ∑ x, prior t x = 1 := norm _ (fun _ => coin_sum _)

omit [DecidableEq κ] in
theorem rare_eq (t : κ → ℝ) : rare t = ∏ j, (1 - t j) := rfl

structure Sparse (τ : ℝ) (t : κ → ℝ) : Prop where
  low : ∀ j, 0 ≤ t j
  high : ∀ j, t j ≤ τ ∨ t j = 1

variable {τ : ℝ} {t : κ → ℝ}

omit [Fintype κ] [DecidableEq κ] in
theorem Sparse.le (ht : Sparse τ t) (hτ : τ ≤ 1) (j : κ) : t j ≤ 1 :=
  (ht.high j).elim (fun h => h.trans hτ) Eq.le

omit [DecidableEq κ] in
theorem Sparse.pos (ht : Sparse τ t) (hτ : τ ≤ 1) (z) : 0 ≤ prior t z :=
  Depth.pos _ (fun j => coin_pos (ht.low j) (ht.le hτ j)) z

omit [DecidableEq κ] in
theorem Sparse.rare_le (ht : Sparse τ t) (hτ : τ ≤ 1) : rare t ≤ 1 := by
  rw [rare_eq]
  exact prod_le_one₀ (fun j _ => sub_nonneg.mpr (ht.le hτ j)) (fun j _ => by linarith [ht.low j])

/-- Disable live masks on an atypically likely all-zero block. -/
def rate (τ : ℝ) (t : κ → ℝ) : ℝ := if rare t ≤ τ^4 then rare t * (1-τ) / τ else 0

/-- Conditional rare-output probability given the projection. -/
def residual (τ : ℝ) (s : Cell κ) : ℝ := if s.2 then τ else ind (s.1 = blank κ)

def kernel (τ : ℝ) (t : κ → ℝ) (s : Cell κ) : ℝ :=
  let q := rate τ t
  if s.2 then if s.1 = blank κ then 0 else q * prior t s.1
  else if s.1 = blank κ then rare t - q*τ*(1-rare t) else (1-q*(1-τ)) * prior t s.1

structure Small (τ : ℝ) : Prop where
  lo : 0 < τ
  hi : τ ≤ 1/4

theorem Small.le (h : Small τ) : τ ≤ 1 := h.hi.trans (by norm_num)

omit [DecidableEq κ] in
theorem rate_bounds (h : Small τ) (ht : Sparse τ t) :
    0 ≤ rate τ t ∧ rate τ t ≤ τ^3 ∧ rate τ t * τ ≤ rare t * (1-τ) := by
  have H := ht.pos h.le (blank κ)
  change 0 ≤ rare t at H
  have hn := mul_nonneg H (sub_nonneg.mpr h.le)
  unfold rate; split
  · next he =>
    refine ⟨div_nonneg hn h.lo.le,(div_le_iff₀ h.lo).mpr ?_,by rw [div_mul_cancel₀ _ h.lo.ne']⟩
    rw [← pow_succ]
    exact (mul_le_of_le_one_right H (by linarith [h.lo])).trans he
  · exact ⟨le_rfl,pow_nonneg h.lo.le _,by simpa using hn⟩

omit [DecidableEq κ] in
theorem fixed_floor (h : Small τ) (ht : Sparse τ t) (z : κ → Bool) :
    τ * prior t z ≤ kernel τ t (z,false) := by
  obtain ⟨hq,hq',he⟩ := rate_bounds h ht
  simp only [kernel,Bool.false_eq_true,ite_false]
  split
  · next hz =>
    subst z
    change τ * rare t ≤ _
    have hh : 0 ≤ rare t := ht.pos h.le _
    nlinarith only [he,mul_nonneg (mul_nonneg hq h.lo.le) hh]
  · apply mul_le_mul_of_nonneg_right _ (ht.pos h.le _)
    have h' := pow_le_of_le_one h.lo.le h.le (show 3 ≠ 0 by decide)
    nlinarith [h.hi,h.lo]

omit [DecidableEq κ] in
theorem kernel_pos (h : Small τ) (ht : Sparse τ t) (s : Cell κ) : 0 ≤ kernel τ t s := by
  rcases s with ⟨z,_|_⟩
  · exact (mul_nonneg h.lo.le (ht.pos h.le _)).trans (fixed_floor h ht _)
  · simp only [kernel,ite_true]; split
    · exact le_rfl
    · exact mul_nonneg (rate_bounds h ht).1 (ht.pos h.le _)

theorem live_sum (τ : ℝ) (t : κ → ℝ) :
    ∑ z, kernel τ t (z,true) = rate τ t * (1-rare t) := by
  have he (z) : kernel τ t (z,true) = rate τ t * (prior t z - if z = blank κ then rare t else 0) := by
    by_cases hz : z = blank κ <;> simp [kernel,hz,rare]
  simp only [he,← mul_sum,sum_sub_distrib,prior_norm,Fintype.sum_ite_eq']

theorem kernel_split (τ : ℝ) (t : κ → ℝ) (x : κ → Bool) :
    prior t x = ∑ s, kernel τ t s * ∑ b, coin (residual τ s) b * ind (value s b = x) := by
  have he (s : Cell κ) : (∑ b, coin (residual τ s) b * ind (value s b = x)) =
      ind (s.1 = x) + (if s.2 then τ else 0)*(ind (blank κ = x) - ind (s.1 = x)) := by
    rcases s with ⟨z,_|_⟩ <;> rw [Fintype.sum_bool]
    · change ind (z = blank κ) * ind (z = x) + (1-ind (z = blank κ)) * ind (z = x) =
        ind (z = x) + 0*(ind (blank κ = x) - ind (z = x))
      ring
    · change τ * ind (blank κ = x) + (1-τ) * ind (z = x) =
        ind (z = x) + τ*(ind (blank κ = x) - ind (z = x))
      ring
  simp only [he,Fintype.sum_prod_type,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
    zero_mul,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  have h1 (b : Bool) : (∑ z, kernel τ t (z,b) * ind (z = x)) = kernel τ t (x,b) := by
    simp [ind,mul_ite]
  have h2 (b : Bool) : (∑ z, kernel τ t (z,b) * (τ * ind (z = x))) = kernel τ t (x,b)*τ := by
    simp [ind,mul_ite]
  rw [h1,h1,h2,← sum_mul,live_sum]
  by_cases hx : x = blank κ
  · subst x; simp [kernel,rare,ind]; ring
  · simp only [kernel,ite_true,Bool.false_eq_true,ite_false,ite_eq_right hx,ind_no (Ne.symm hx)]; ring

theorem kernel_norm (τ : ℝ) (t : κ → ℝ) : ∑ s, kernel τ t s = 1 := by
  have e := prior_norm t
  simp_rw [kernel_split τ t] at e
  rw [sum_comm] at e
  simp only [← mul_sum] at e
  have h (s : Cell κ) : (∑ x, ∑ b, coin (residual τ s) b * ind (value s b = x)) = 1 := by
    rw [sum_comm]; simp [ind,mul_ite,coin]
  simpa only [h,mul_one] using e

omit [DecidableEq κ] in
theorem exposed_blank (s : Cell κ) (z : Bool) (h : kernel τ t s * coin (residual τ s) z ≠ 0) :
    (∀ j, value s z j = false) ↔ z = true := by
  rcases s with ⟨u,_|_⟩ <;> cases z
  · have hu : u ≠ blank κ := by intro e; simp [e,residual,coin] at h
    exact ⟨fun e => False.elim (hu (funext e)),by simp⟩
  · have hu : u = blank κ := by by_contra e; simp [residual,coin,ind_no e] at h
    simp [value,hu,blank]
  · have hu : u ≠ blank κ := by intro e; simp [kernel,e] at h
    exact ⟨fun e => False.elim (hu (funext e)),by simp⟩
  · simp [value]

#print axioms kernel_split
end Oracle.PH.Depth
end
