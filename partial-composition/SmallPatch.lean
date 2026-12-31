module

public import SmallVotes

@[expose] public section
noncomputable section
namespace PartialComposition.SmallError
open Smooth Round

/-- A flat splice. At t=1 the multiplier vanishes to order 64, so the
    majority needs exponential accuracy only away from the transition. -/
def splice (n : ℕ) (t : ℝ) :=
  (1-iter 6 t) * ((1+MarginWalk.majority n ((t-1)/4))/2)

def smooth (n : ℕ) (t : ℝ) := iter 6 (3*t) + splice n (3*t) - splice n (-(3*t))

lemma splice_identity (n : ℕ) (t : ℝ) :
    |splice n t - tail t| = |1-iter 6 t| * |1-MarginWalk.majority n (|(t-1)/4|)| / 2 := by
  rw [splice,tail]
  split
  · rw [abs_of_nonneg (by linarith : 0 ≤ (t-1)/4)]
    rw [show (1-iter 6 t)*((1+MarginWalk.majority n ((t-1)/4))/2)-(1-iter 6 t) =
        -(1-iter 6 t)*(1-MarginWalk.majority n ((t-1)/4))/2 by ring,
      abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  · have e := MarginWalk.odd n 0 ((t-1)/4)
    rw [neg_zero] at e
    change MarginWalk.majority n (-((t-1)/4)) = -MarginWalk.majority n ((t-1)/4) at e
    rw [abs_of_nonpos (by linarith : (t-1)/4 ≤ 0),e,sub_neg_eq_add,
      sub_zero,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_div_assoc]

lemma budget {C : ℝ} (hc : 1 ≤ C) : ∃ B : ℕ, ∀ j : ℕ,
    C*4^64*(2^32 * (1/4:ℝ)^((B+j)*32)) ≤ err j / 2 := by
  have pos : 0 < C := by linarith
  obtain ⟨B,h⟩ := exists_pow_lt_of_lt_one (by positivity :
    0 < (1/4:ℝ)^24/(2*(C*4^64*2^32))) (by norm_num : ((1/4:ℝ)^32) < 1)
  refine ⟨B,fun j => ?_⟩
  rw [← pow_mul,mul_comm 32,lt_div_iff₀ (by positivity)] at h
  have p := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    (show 8*j ≤ j*32 by omega)
  have e := mul_le_mul h.le p (by positivity) (by positivity)
  rw [add_mul,pow_add,err,pow_add]
  linarith only [e]

lemma splice_bound {C : ℝ} (hc : 1 ≤ C) (flat : ∀ t, |t| ≤ 3 → |1-iter 6 t| ≤ C*|1-t|^64)
    {B K : ℕ} (room : ∀ j, C*4^64*(2^32*(1/4:ℝ)^((B+j)*32)) ≤ err j/2)
    (ready : Ready K) (j : ℕ) {t g : ℝ} (ht : |t| ≤ 3)
    (hg : g = 1 ∨ g = 2 ∧ 1/12 ≤ |(t-1)/4|) :
    |splice (votes B K j) t - tail t| * g^(4^(j+1) : ℕ) ≤ err j/2 := by
  let v := |(t-1)/4|
  have vlo : 0 ≤ v := abs_nonneg _
  have vhi : v ≤ 1 := by unfold v; rw [abs_le] at ht ⊢; constructor <;> linarith
  have gn : 0 ≤ g := by rcases hg with rfl | ⟨rfl,_⟩ <;> norm_num
  have p := flat t ht
  rw [show |1-t| = 4*v by unfold v; rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),abs_sub_comm]; ring,
    mul_pow,← mul_assoc] at p
  rw [splice_identity]
  refine le_trans ?_ (room j)
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right p (abs_nonneg _)) (by norm_num : (0:ℝ) ≤ 2)) (pow_nonneg gn _)).trans ?_
  have h := mul_le_mul_of_nonneg_left (votes_bound B ready j vlo vhi hg)
    (mul_nonneg (zero_le_one.trans hc) (by positivity : (0:ℝ) ≤ 4^64))
  change C*4^64*v^64 * |1-MarginWalk.majority (votes B K j) v| / 2 * g^(4^(j+1) : ℕ) ≤ _
  linarith only [h]

lemma splice_degree {I Ω : Type} {x : I → Ω → ℝ} {d : ℕ} {p : Ω → ℝ} (h : Deg x d p) (n : ℕ) :
    Deg x (3^6*d+n*d) (fun z => splice n (p z)) :=
  ((Deg.constant 1).sub (iter_deg h 6)).mul
    (((Deg.constant 1).add (MarginWalk.degree ((h.sub (Deg.constant 1)).div 4) n 0)).div 2)

lemma smooth_degree {I Ω : Type} {x : I → Ω → ℝ} {d : ℕ} {p : Ω → ℝ} (h : Deg x d p) (B K j : ℕ) :
    Deg x ((3^6+32*4^B+K)*d*4^j) (fun z => smooth (votes B K j) (p z)) := by
  apply Deg.mono ((((iter_deg (h.smul 3) 6).mono (Nat.le_add_right ..)).add
    (splice_degree (h.smul 3) _)).sub (splice_degree (h.smul 3).neg _))
  have h := Nat.mul_le_mul_left (3^6*d) (show 1 ≤ 4^j from Nat.one_le_pow _ _ (by decide))
  rw [votes]
  linarith only [h]

end PartialComposition.SmallError
