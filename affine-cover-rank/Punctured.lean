import UniformIncidence
import WidthOne
import Peeling

/-! Punctured-cube counterexamples with all intermediate flat dimensions. -/
namespace AffineCoverRank.Flats
open Finset Classical
noncomputable section
variable {n j : ℕ}

/-- Read the coordinate bits, accepting the origin and the complement of U. -/
def punctureTest (U : Space n) (x : Cube n) : ℝ :=
  if x = 0 ∨ x ∉ U then 1 else 0

theorem puncture_width (U : Space n) : Peeling.HasWidth n (punctureTest U) := by
  refine ⟨fun i => Pi.single i 1,0,fun x => decide (x = 0 ∨ x ∉ U),fun x => ?_⟩
  have h : (fun i => dot (Pi.single i 1) x + (0:Cube n) i) = x := by
    funext i; simp [dot,Pi.single_apply]
  rw [h]; simp [punctureTest]

private lemma space_fourier (U : Space n) (s : Cube n) :
    ∑ x ∈ univ.filter (fun x => x ∈ U), chi s x =
      if s ∈ perp U then (2:ℝ)^dim U else 0 := by
  have lift : ∑ x : Cube (dim U), chi s (inc U x) =
      ∑ x ∈ univ.filter (fun x => x ∈ U), chi s x := by
    refine sum_bij (fun x _ => inc U x) (fun x _ => mem_filter.mpr ⟨mem_univ _,inc_mem _ _⟩)
      (fun _ _ _ _ e => inc_inj U e) ?_ (fun _ _ => rfl)
    intro y hy
    have hy' := (mem_filter.mp hy).2
    rw [← inc_range U] at hy'
    obtain ⟨x,rfl⟩ := hy'
    exact ⟨x,mem_univ _,rfl⟩
  rw [← lift]
  have eq (x : Cube (dim U)) : chi s (inc U x) = chi (tr (inc U) s) x := by
    unfold chi; rw [dot_tr]
  simp_rw [eq,sum_chi]
  simp only [perp,LinearMap.mem_ker]

/-- Exact support, not just a cardinality bound. -/
theorem puncture_support (U : Space n) (proper : dim U < n) :
    wsupp (punctured * punctureTest U) = univ.filter (fun s => s ∈ perp U) := by
  ext s
  have e (x : Cube n) : ((punctured * punctureTest U : Cube n → ℝ) x) * chi s x =
      chi s x - (if x ∈ U then chi s x else 0) := by
    by_cases hx : x = 0
    · subst x; simp [punctured,punctureTest]
    by_cases hu : x ∈ U <;> simp [punctured,punctureTest,hx,hu]
  have coeff : walsh (punctured * punctureTest U) s =
      (if s = 0 then (2:ℝ)^n else 0) - (if s ∈ perp U then (2:ℝ)^dim U else 0) := by
    unfold walsh
    simp_rw [e]
    rw [sum_sub_distrib,sum_chi,← sum_filter,space_fourier]
  simp only [wsupp,mem_filter,mem_univ,true_and,coeff]
  by_cases h : s = 0
  · subst s
    have lt := pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) proper
    simp [sub_ne_zero.mpr lt.ne']
  · by_cases hs : s ∈ perp U <;> simp [h,hs]

theorem puncture_product (U : Grass n j) (hj : j < n) :
    sp (punctured * punctureTest U.val) = 2^(n-j) := by
  have eq : dim (perp U.val) = n-j := by
    have := dim_perp U.val; have := U.property; omega
  unfold sp
  rw [puncture_support U.val (U.property.trans_lt hj),← Fintype.card_subtype,dim_card,eq]

/-- Uniform distribution on the j-dimensional flats through zero. Every
product has exactly 2^(n−j) frequencies, below gap times original sparsity. -/
theorem puncture_all (jpos : 1 ≤ j) (hj : j < n) :
    let N := (2:ℝ)^n
    let γ := (N - 2^j)/(N - 1)
    let μ := 1/(Fintype.card (Grass n j) : ℝ)
    0 < μ ∧ (∑ _U : Grass n j, μ) = 1 ∧ 1/2 < γ ∧
      (∀ x, (∑ U : Grass n j, μ * punctureTest U.val x) = if x = 0 then 1 else γ) ∧
      sp (@punctured n) = 2^n ∧
      (∀ U : Grass n j, Peeling.HasWidth n (punctureTest U.val) ∧
        sp (punctured * punctureTest U.val) = 2^(n-j)) ∧
      (2:ℝ)^(n-j) < γ * sp (@punctured n) := by
  intro N γ μ
  let _ := grass_nonempty hj.le
  have card : 0 < (Fintype.card (Grass n j):ℝ) := by positivity
  have dim2 : 2 ≤ n := by omega
  have n2 : 2 ≤ N := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ n by omega))
  have half (i : ℕ) (hi : i < n) : (2:ℝ)^i * 2 ≤ N := by
    rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hi
  have gap : 1/2 < γ := by
    unfold γ; rw [lt_div_iff₀ (by linarith : 0 < N-1)]; linarith [half j hj]
  have mass : (∑ _U : Grass n j, μ) = 1 := by
    simp only [sum_const,card_univ,nsmul_eq_mul,μ]; field_simp
  refine ⟨by unfold μ; positivity,mass,gap,?_,punctured_sp dim2,
    fun U => ⟨puncture_width _,puncture_product U hj⟩,?_⟩
  · intro x
    by_cases hx : x = 0
    · simpa [hx,punctureTest] using mass
    simp only [← mul_sum,hx,↓reduceIte]
    have e (U : Grass n j) : punctureTest U.val x = if x ∈ U.val then 0 else 1 := by
      by_cases h : x ∈ U.val <;> simp [punctureTest,hx,h]
    simp_rw [e]
    rw [uniform_outside hj x hx]
    change μ * ((Fintype.card (Grass n j):ℝ) * γ) = γ
    unfold μ; field_simp
  · rw [punctured_sp dim2,Nat.cast_pow,Nat.cast_ofNat]
    change (2:ℝ)^(n-j) < γ * N
    linarith only [half (n-j) (by omega),mul_lt_mul_of_pos_right gap (by linarith : 0 < N)]

end
end AffineCoverRank.Flats
