module

public import PromisePopulationRank
public import PromiseQuotientLayer

@[expose] public section
noncomputable section
namespace PartialComposition.Population
open Finset Module PriceDensity Spectral BinExtraction
open scoped Classical
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {r n m h i : ℕ}

/-- Postcompose a physical kernel by a linear map on the sign cube. -/
def after (B : (Cube I → ℝ) →ₗ[ℝ] (Cube I → ℝ)) (K : Kernel J) : Kernel J :=
  fun z x => B (fun y => K y x) z

lemma act_after (B : (Cube I → ℝ) →ₗ[ℝ] (Cube I → ℝ)) (K : Kernel J) (p : Blocks J → ℝ) :
    act (after B K) p = B (act K p) := by
  have decomp (A : Kernel J) : act A p = ∑ x, p x • (fun z => A z x) := by
    funext z
    let eval : (Cube I → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj z
    change (∑ x, A z x * p x) = eval (∑ x, p x • (fun y => A y x))
    rw [map_sum]
    exact sum_congr rfl (fun x _ => mul_comm (A z x) (p x))
  rw [decomp (after B K),decomp K,map_sum]
  apply sum_congr rfl
  intro x _
  exact (map_smul B (p x) (fun y => K y x)).symm

variable (c : I → Fin h)

def step (i : ℕ) := (projection (panel c (i+1))).op - (projection (panel c i)).op

lemma step_mem (i : ℕ) (p : Cube I → ℝ) : step c i p ∈ panel c (i+1) :=
  (panel c (i+1)).sub_mem ((projection _).output p)
    (panel_mono c (Nat.le_succ i) ((projection _).output p))

lemma step_bound (im : i+1 ≤ m) (sz : (m+1)^h ≤ 2^(i+1)) (p : Cube I → ℝ) :
    ‖step c i p‖ ≤ (4:ℝ)^(i+1) * ‖p‖ := by
  have cap (j : ℕ) (le : j ≤ m) : (finrank ℝ (panel c j) : ℝ) ≤ 2^(i+1) := by
    exact_mod_cast (panel_rank c j).trans ((Nat.pow_le_pow_left (Nat.succ_le_succ le) h).trans sz)
  refine (difference_bound (projection (panel c i)) (projection (panel c (i+1))) p).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (add_le_add (cap _ im) (cap i (by omega))).trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ 2^(i+1) from
    by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_pos i)) (by positivity)).trans
  rw [← mul_pow,show (2:ℝ)*2=4 by norm_num]

/-- An individual correction always lands in degree i+1. For physical
degree below n(i+1), it removes precisely the difference of projections.
It need not be supported in a homogeneous Fourier layer. -/
theorem correction (P : System g r) (hn : 0 < n) (im : i+1 ≤ m) (sz : (m+1)^h ≤ 2^(i+1))
    (fit : 16384*(4*(2*4))*n ≤ r) :
    ∃ K : Kernel J, (∀ p, act K p ∈ panel c (i+1)) ∧
      (∀ p, (∀ x, |p x| ≤ 2) → ∀ z, |act K p z| ≤ 2*(1/64:ℝ)^(i+1)) ∧
      ∀ p, Deg (blocks J).coord (n*(i+1)-1) p → act K p = step c i (rotate c (slice P m p)) := by
  choose a bound hit using PriceQuotient.truncated_row P hn (show 0 < 4 by decide)
    (Nat.succ_pos i) im fit
  refine ⟨after (step c i) (after (rotate c) a),?_,?_,?_⟩
  · intro p; rw [act_after]; exact step_mem ..
  · intro p hp z
    rw [act_after,act_after,← Real.norm_eq_abs]
    have point (y : Cube I) : |act a p y| ≤ decay 4 (i+1)*2 := by
      apply (abs_sum_le_sum_abs ..).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right (bound y) (by norm_num : (0:ℝ) ≤ 2))
      rw [sum_mul]
      apply sum_le_sum
      intro x _
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hp x) (abs_nonneg _)
    have cap : ‖rotate c (act a p)‖ ≤ decay 4 (i+1)*2 := by
      apply (pi_norm_le_iff_of_nonneg (by unfold decay; positivity)).mpr
      intro y
      rw [Real.norm_eq_abs]
      exact rotate_bound c y (fun _ => point _)
    apply (norm_le_pi_norm _ z).trans
    apply (step_bound c im sz _).trans
    apply (mul_le_mul_of_nonneg_left cap (by positivity)).trans
    rw [decay,← mul_assoc,← mul_pow,mul_comm _ (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  intro p hp
  rw [act_after,act_after]
  have e : act a p = slice P m p - slice P i p := funext fun z => hit z p hp
  symm
  apply difference (panel_mono c (Nat.le_succ i))
  rw [e,map_sub,sub_sub_cancel]
  exact ⟨_,slice_degree P i p,rfl⟩

end PartialComposition.Population
