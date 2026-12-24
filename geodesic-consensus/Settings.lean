module

public import Split
public import TagTransport

@[expose] public section

namespace GeodesicConsensus.Settings
open Finset
open scoped Classical
noncomputable section

variable {I A : Type}

/-- A uniform mixture of the setting law and a separate cemetery symbol. -/
def reference (π : A → ℝ) : Option A → ℝ
  | none => 1/2
  | some a => π a / 2

def chance (π : A → ℝ) (s : Finset A) := ∑ a ∈ s, π a

/-- The support s consists of settings at which the physical edge changes
colour. A rare event is not conditioned on: it gets the null tag instead. -/
def density (π : A → ℝ) (s : Finset A) (H : ℝ) : Option A → ℝ
  | none => if 2 * H * chance π s < 1 then 2 else 0
  | some a => if 2 * H * chance π s < 1 then 0 else if a ∈ s then 2 / chance π s else 0

def law (π : A → ℝ) (s : Finset A) (H : ℝ) (t : Option A) := reference π t * density π s H t

variable {π : A → ℝ} {H : ℝ}

lemma reference_total [Fintype A] (unit : ∑ a, π a = 1) : ∑ t, reference π t = 1 := by
  rw [Fintype.sum_option]
  simp only [reference,div_eq_mul_inv,← sum_mul,unit]
  norm_num

lemma law_nonneg (hp : ∀ a, 0 ≤ π a) (s : Finset A) (H : ℝ) (t : Option A) :
    0 ≤ law π s H t := by
  have c : 0 ≤ chance π s := sum_nonneg fun a _ => hp a
  unfold law
  cases t with
  | none => simp only [reference,density]; split <;> norm_num
  | some a =>
    have := hp a
    simp only [reference,density]
    split_ifs <;> positivity

lemma null_mass (π : A → ℝ) (s : Finset A) (H : ℝ) :
    law π s H none = if 2 * H * chance π s < 1 then 1 else 0 := by
  simp only [law,reference,density]; split <;> norm_num

lemma supported {s : Finset A} {a : A} (h : 0 < law π s H (some a)) : a ∈ s := by
  by_contra outside
  simp [law,reference,density,outside] at h

lemma law_total [Fintype A] (s : Finset A) (H : ℝ) (π : A → ℝ) : ∑ t, law π s H t = 1 := by
  rw [Fintype.sum_option,null_mass]
  by_cases low : 2 * H * chance π s < 1
  · simp [law,reference,density,low]
  · have ne : chance π s ≠ 0 := by intro e; simp [e] at low
    have at_site (a : A) : law π s H (some a) = if a ∈ s then π a * (chance π s)⁻¹ else 0 := by
      simp only [law,reference,density,low,↓reduceIte]
      split <;> ring
    simp only [at_site,low,↓reduceIte,← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul]
    change 0 + chance π s * (chance π s)⁻¹ = 1
    rw [zero_add,mul_inv_cancel₀ ne]

lemma density_bound (hH : 1 ≤ H) (s : Finset A) (π : A → ℝ) (t : Option A) :
    density π s H t ≤ 4 * H := by
  cases t with
  | none => simp only [density]; split <;> linarith
  | some a =>
    simp only [density]
    split_ifs with low mem
    · linarith
    · have pos : 0 < chance π s := by
        by_contra! h
        have le := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2 * H) h
        linarith
      apply (div_le_iff₀ pos).2; linarith
    · linarith

/-- A bound uniform in the alphabet size, including laws entirely at null. -/
theorem square [Fintype A] (hH : 1 ≤ H) (hp : ∀ a, 0 ≤ π a) (s : Finset A) :
    ∑ t, reference π t * density π s H t ^ 2 ≤ 4 * H := by
  calc
    _ ≤ ∑ t, law π s H t * (4 * H) := by
      apply sum_le_sum; intro t _
      rw [sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (density_bound hH s π t) (law_nonneg hp s H t)
    _ = _ := by rw [← sum_mul,law_total,one_mul]

/-- Sum the signed increment bounds over the H legal levels. Each endpoint
law can lose two square roots of the group size at each level. -/
lemma telescope (m : ℝ) (n : ℕ) (u gain : ℕ → ℝ) (start : u 0 = 0) (stop : u n = 1)
    (step : ∀ k < n, m * (u (k+1) - u k) ≤ gain k + 4 * Real.sqrt m) :
    m ≤ (∑ k ∈ range n, gain k) + n * (4 * Real.sqrt m) := by
  have h := sum_le_sum (s := range n) (fun k hk => step k (mem_range.mp hk))
  rw [← mul_sum,sum_range_sub,stop,start,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h
  simpa using h

/-- No common witness is needed. Apply the group inequality exactly once,
to the group of sites that would receive the null tag. -/
theorem exceptional (S : Finset I) (p : I → ℝ) (hH : 1 ≤ H)
    (group : ∀ M ⊆ S, M.Nonempty → (M.card : ℝ) ≤
      H * (∑ z ∈ M, p z) + H * (4 * Real.sqrt M.card)) :
    ((S.filter fun z => 2 * H * p z < 1).card : ℝ) < 64 * H ^ 2 := by
  let M := S.filter fun z => 2 * H * p z < 1
  change (M.card : ℝ) < 64 * H ^ 2
  by_cases empty : M = ∅
  · rw [empty,card_empty,Nat.cast_zero]; have : 0 < H := by linarith
    positivity
  have ne := nonempty_iff_ne_empty.mpr empty
  have low : (∑ z ∈ M, 2 * H * p z) < ∑ _z ∈ M, (1 : ℝ) :=
    sum_lt_sum_of_nonempty ne fun z hz => (mem_filter.mp hz).2
  rw [← mul_sum,sum_const,nsmul_eq_mul,mul_one] at low
  have g := group M (filter_subset _ _) ne
  have sq := Real.sq_sqrt (show 0 ≤ (M.card : ℝ) by positivity)
  have lt : Real.sqrt M.card < 8 * H := by
    by_contra! e
    have mul := mul_le_mul_of_nonneg_right e (Real.sqrt_nonneg M.card)
    nlinarith
  nlinarith [mul_self_lt_mul_self (Real.sqrt_nonneg _) lt]

end
end GeodesicConsensus.Settings
