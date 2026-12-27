module

public import NOFCore

@[expose] public section
noncomputable section
namespace NOF.LP
open Finset Classical
variable {I K : Type} [Fintype I]

/-- The one-variable elimination step. Negative coefficients give upper
bounds; compare each one to zero and to every positive-coefficient row. -/
theorem line (a b : I → ℝ) (hu : ∀ i, a i ≤ 0 → b i ≤ 0)
    (hp : ∀ i j, 0 < a i → a j < 0 → -a j * b i + a i * b j ≤ 0) :
    ∃ x : ℝ, 0 ≤ x ∧ ∀ i, b i ≤ x * a i := by
  let S := insert (0:ℝ) ((univ.filter fun i => 0 < a i).image (fun i => b i / a i))
  obtain ⟨x,hx,hmax⟩ := exists_max_image S id ⟨0,mem_insert_self _ _⟩
  refine ⟨x,hmax 0 (mem_insert_self _ _),fun i => ?_⟩
  rcases lt_trichotomy (a i) 0 with hi|hi|hi
  · rcases mem_insert.mp hx with h|h
    · rw [h,zero_mul]; exact hu i hi.le
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have hj' := (mem_filter.mp hj).2
      rw [div_mul_eq_mul_div, le_div_iff₀ hj']
      linarith [hp j i hj' hi]
  · rw [hi,mul_zero]; exact hu i hi.le
  · apply (div_le_iff₀ hi).mp
    exact hmax _ (mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩))

abbrev Row (I : Type) := I ⊕ (I × I)

def mix (a : I → ℝ) : Row I → I → ℝ
  | .inl i, t => if a i ≤ 0 then (if i = t then 1 else 0) else 0
  | .inr (i,j), t => if 0 < a i ∧ a j < 0 then
      (if i = t then -a j else 0) + (if j = t then a i else 0) else 0

omit [Fintype I] in
theorem mix_pos (a : I → ℝ) (r : Row I) (i : I) : 0 ≤ mix a r i := by
  rcases r with j|⟨j,k⟩ <;> simp only [mix] <;> split_ifs <;> linarith

theorem mix_drop (a : I → ℝ) (r : Row I) : ∑ i, mix a r i * a i ≤ 0 := by
  rcases r with j|⟨j,k⟩
  · by_cases h : a j ≤ 0 <;> simp [mix,h,ite_mul]
  · by_cases h : 0 < a j ∧ a k < 0 <;> simp [mix,h,add_mul,ite_mul,sum_add_distrib]
    linarith

theorem recover (a b : I → ℝ) (h : ∀ r, ∑ i, mix a r i * b i ≤ 0) :
    ∃ x : ℝ, 0 ≤ x ∧ ∀ i, b i ≤ x * a i := by
  apply line
  · intro i hi; simpa [mix,hi,ite_mul] using h (.inl i)
  · intro i j hi hj
    simpa [mix,hi,hj,add_mul,ite_mul,sum_add_distrib] using h (.inr (i,j))

theorem flatten (a : I → ℝ) (weights : Row I → ℝ) (v : I → ℝ) :
    ∑ i, (∑ r, weights r * mix a r i) * v i = ∑ r, weights r * ∑ i, mix a r i * v i := by
  simp only [sum_mul,mul_sum,mul_assoc]; rw [sum_comm]

theorem farkas_fin (s : Finset K) : ∀ (I : Type) [Fintype I] (A : I → K → ℝ) (b : I → ℝ),
    (∀ weights : I → ℝ, (∀ i, 0 ≤ weights i) → (∀ k ∈ s, ∑ i, weights i * A i k ≤ 0) → ∑ i, weights i * b i ≤ 0) →
    ∃ w : K → ℝ, (∀ k, 0 ≤ w k) ∧ ∀ i, b i ≤ ∑ k ∈ s, w k * A i k := by
  induction s using Finset.induction_on with
  | empty =>
    intro I _ A b h
    refine ⟨fun _ => 0,fun _ => le_rfl,fun i => ?_⟩
    simpa [ite_mul] using h (fun j => if i = j then 1 else 0) (by intro; split <;> norm_num) (by simp)
  | @insert k s hk ih =>
    intro I _ A b h
    let a := fun i => A i k
    let B := fun r t => ∑ i, mix a r i * A i t
    let c := fun r => ∑ i, mix a r i * b i
    obtain ⟨w,hw,hb⟩ := ih (Row I) B c (by
      intro weights hp ht
      unfold c
      rw [← flatten]
      apply h _ (fun i => sum_nonneg fun r _ => mul_nonneg (hp r) (mix_pos _ _ _))
      intro t hts
      rw [flatten a weights (fun i => A i t)]
      rcases mem_insert.mp hts with rfl|hts
      · exact sum_nonpos fun r _ => mul_nonpos_of_nonneg_of_nonpos (hp r) (mix_drop a r)
      · exact ht t hts)
    let rem := fun i => b i - ∑ t ∈ s, w t * A i t
    obtain ⟨x,hx,hx'⟩ := recover a rem (by
      intro r
      simp only [rem,mul_sub,sum_sub_distrib,sub_nonpos,mul_sum]
      rw [sum_comm (f := fun i t => mix a r i * (w t * A i t))]
      simpa only [B,c,mul_sum,mul_left_comm] using hb r)
    refine ⟨Function.update w k x,?_,fun i => ?_⟩
    · intro t; by_cases he : t = k
      · simpa [he] using hx
      · simpa [he] using hw t
    rw [sum_insert hk,Function.update_self]
    have he : ∑ t ∈ s, Function.update w k x t * A i t = ∑ t ∈ s, w t * A i t := by
      exact sum_congr rfl fun t ht => by rw [Function.update_of_ne (ne_of_mem_of_not_mem ht hk)]
    rw [he]
    exact sub_le_iff_le_add.mp (hx' i)

theorem farkas [Fintype K] (A : I → K → ℝ) (b : I → ℝ)
    (h : ∀ weights : I → ℝ, (∀ i, 0 ≤ weights i) → (∀ k, ∑ i, weights i * A i k ≤ 0) → ∑ i, weights i * b i ≤ 0) :
    ∃ w : K → ℝ, (∀ k, 0 ≤ w k) ∧ ∀ i, b i ≤ ∑ k, w k * A i k :=
  farkas_fin univ I A b fun weights hp hs => h weights hp (fun k => hs k (mem_univ _))

end NOF.LP
