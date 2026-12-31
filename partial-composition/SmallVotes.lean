module

public import MarginTail
public import WholeCube

@[expose] public section
noncomputable section
namespace PartialComposition.SmallError
open Smooth

/-- The polynomially small and the exponentially small errors use
    disjoint portions of the same sequence of independent votes. -/
def votes (B K j : ℕ) := (32*4^B+K)*4^j

def Ready (K : ℕ) : Prop := ((1-1/288:ℝ)^K)*2^4 ≤ 1

lemma exists_ready : ∃ K, Ready K := by
  obtain ⟨K,h⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ)<1/16) (by norm_num : (1-1/288:ℝ)<1)
  exact ⟨K,by unfold Ready; linarith⟩

lemma suppress (a : ℕ) {v : ℝ} (lo : 0 ≤ v) (hi : v ≤ 1) :
    v^2 * (1-v^2/2)^(4^a : ℕ) ≤ 2 * (1/4:ℝ)^a := by
  let N : ℕ := 4^a
  have ne : (0:ℝ) < N := by unfold N; positivity
  have room : 0 ≤ 1-v^2/2 := by nlinarith
  have h := one_add_mul_le_pow (show -2 ≤ v^2/2 by nlinarith) N
  have prod := mul_le_mul_of_nonneg_right h (pow_nonneg room N)
  rw [← mul_pow] at prod
  have upper : (1+v^2/2)*(1-v^2/2) ≤ 1 := by nlinarith [sq_nonneg (v^2)]
  have pay := prod.trans (pow_le_one₀ (mul_nonneg (by positivity) room) upper)
  have inv : (1/4:ℝ)^a = 1/N := by unfold N; push_cast; rw [one_div,inv_pow,one_div]
  rw [inv,mul_one_div,le_div_iff₀ ne]
  change v^2*(1-v^2/2)^N * N ≤ 2
  linarith only [pay,pow_nonneg room N]

lemma algebraic (a : ℕ) {v : ℝ} (lo : 0 ≤ v) (hi : v ≤ 1) :
    v^64 * (1-v^2/2)^(32*4^a : ℕ) ≤ 2^32 * (1/4:ℝ)^(a*32) := by
  have h := pow_le_pow_left₀ (mul_nonneg (sq_nonneg v)
    (pow_nonneg (by nlinarith : 0 ≤ 1-v^2/2) _)) (suppress a lo hi) 32
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul] at h
  rw [mul_comm 32]
  exact h

lemma exterior {K : ℕ} (ready : Ready K) (j : ℕ) {v g : ℝ} (lo : 0 ≤ v) (hi : v ≤ 1)
    (hg : g = 1 ∨ g = 2 ∧ 1/12 ≤ v) : (1-v^2/2)^(K*4^j : ℕ) * g^(4^(j+1) : ℕ) ≤ 1 := by
  have room : 0 ≤ 1-v^2/2 := by nlinarith
  rcases hg with rfl | ⟨rfl,h⟩
  · rw [one_pow,mul_one]
    exact pow_le_one₀ room (by nlinarith)
  rw [pow_mul,pow_succ' (4:ℕ),pow_mul,← mul_pow]
  apply pow_le_one₀ (by positivity)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ room (by nlinarith : 1-v^2/2 ≤ 1-1/288) K)
    (by norm_num : (0:ℝ) ≤ 2^4)).trans ready

lemma votes_bound (B : ℕ) {K : ℕ} (ready : Ready K) (j : ℕ) {v g : ℝ}
    (lo : 0 ≤ v) (hi : v ≤ 1) (hg : g = 1 ∨ g = 2 ∧ 1/12 ≤ v) :
    v^64 * |1-MarginWalk.majority (votes B K j) v| * g^(4^(j+1) : ℕ) ≤
      2*(2^32 * (1/4:ℝ)^((B+j)*32)) := by
  have hn : 0 ≤ g := by rcases hg with rfl | ⟨rfl,_⟩ <;> norm_num
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (MarginWalk.tail lo hi _)
    (pow_nonneg lo _)) (pow_nonneg hn _)).trans ?_
  rw [votes,add_mul,mul_assoc (32:ℕ),← pow_add,pow_add (1-v^2/2)]
  have h := mul_le_mul (algebraic (B+j) lo hi) (exterior ready j lo hi hg)
    (mul_nonneg (pow_nonneg (by nlinarith : 0 ≤ 1-v^2/2) _) (pow_nonneg hn _)) (by positivity)
  linarith only [h]

end PartialComposition.SmallError
