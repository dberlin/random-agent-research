module

public import PromiseAnnulusSample
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard.Annulus
open Finset
open scoped Classical

open Filter Topology

def threshold (H d : ℕ) := H*d/100000

def radius (G : ℕ) := (G:ℝ)/(4:ℝ)^G

def defect (G : ℕ) := (G:ℝ)^4 / (2:ℝ)^G

def rate (G : ℕ) := 100*defect G + 10000000/(G:ℝ)

lemma defect_limit : Tendsto defect atTop (𝓝 0) :=
  tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num)

theorem rate_limit : Tendsto rate atTop (𝓝 0) := by
  have a : Tendsto (fun G : ℕ => (10000000:ℝ)/G) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  unfold rate
  simpa only [mul_zero,zero_add] using (defect_limit.const_mul 100).add a

structure Good (G : ℕ) : Prop where
  large : 200000 ≤ G
  tiny : defect G ≤ 1/100

lemma eventually_good : ∀ᶠ G in atTop, Good G := by
  filter_upwards [eventually_ge_atTop 200000,defect_limit.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100))] with G g h
  exact ⟨g,h⟩

variable {H G L : ℕ}

lemma Good.pos (h : Good G) : 0 < G := lt_of_lt_of_le (by decide) h.large

lemma Good.rpos (h : Good G) : 0 < radius G := by
  have := h.pos
  unfold radius
  positivity

lemma good_d (h : Good G) : 200000 ≤ (4:ℕ)^G :=
  h.large.trans (Nat.lt_pow_self (by decide)).le

lemma lower_cut (h : Good G) (hp : 0 < H) : 4^G ≤ 200000 * threshold H (4^G) := by
  have lo : 4^G ≤ H*4^G := Nat.le_mul_of_pos_left _ hp
  have := good_d h
  unfold threshold
  omega

lemma positive_cut (h : Good G) (hp : 0 < H) : 0 < threshold H (4^G) := by
  have := lower_cut h hp
  have := good_d h
  omega

lemma plain_defect (h : Good G) : (G:ℝ)/2^G ≤ defect G := by
  have g : (1:ℝ) ≤ G := by exact_mod_cast h.pos
  exact div_le_div_of_nonneg_right (le_self_pow₀ g (by decide : (4:ℕ) ≠ 0)) (by positivity)

lemma dyadic_sum (G : ℕ) : ∑ i : Fin G, dyadic i ≤ 2^G := by
  unfold dyadic
  rw [Fin.sum_univ_eq_sum_range (fun i => (2:ℕ)^i)]
  induction G with
  | zero => simp
  | succ G ih => rw [sum_range_succ,pow_succ]; omega

lemma weighted_room (h : Good G) :
    (10*G+1)*(∑ i : Fin G, dyadic i)+threshold 1 (4^G) ≤ 2*4^G := by
  have sm := (div_le_iff₀ (by positivity : (0:ℝ)<2^G)).mp ((plain_defect h).trans h.tiny)
  have a : 100*G ≤ (2:ℕ)^G := by
    exact_mod_cast (show 100*(G:ℝ) ≤ 2^G by linarith only [sm])
  have g := h.pos
  have z := Nat.mul_le_mul (show 10*G+1 ≤ 2^G by omega) (dyadic_sum G)
  rw [← mul_pow,show (2:ℕ)*2=4 by decide] at z
  unfold threshold
  omega

lemma radius_cost (h : Good G) : localError G (4^G) (radius G) ≤ 2*defect G := by
  have l : radius G ≤ defect G := (div_le_div_of_nonneg_left (Nat.cast_nonneg G)
    (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 4) G)).trans (plain_defect h)
  have e : ((4^G:ℕ):ℝ)*G*((2:ℝ)^G*radius G)^3 = defect G := by
    unfold radius defect
    push_cast
    rw [show (4:ℝ)=2*2 by norm_num,mul_pow]
    field_simp
  rw [localError,e]
  linarith only [l]

lemma tail_cost (h : Good G) (hp : 0 < H) :
    16/((threshold H (4^G):ℝ)*radius G) ≤ 3200000/(G:ℝ) := by
  have g := h.pos
  have a := positive_cut h hp
  have e : (4:ℝ)^G ≤ 200000*(threshold H (4^G):ℝ) := by exact_mod_cast lower_cut h hp
  unfold radius
  field_simp
  linarith only [e]

end PartialComposition.PromiseGuard.Annulus
