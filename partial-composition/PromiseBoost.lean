module
public import UnboundedComposition
@[expose] public section
namespace PartialComposition.Unbounded
open Finset Secret Round
open scoped Classical
noncomputable section

private theorem reach_quarter {m : ℝ} (hm : 0 < m) :
    ∃ n : ℕ, ∀ t : ℝ, m ≤ t → t ≤ 1 → 1/4 ≤ iter n t := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((1/4)/m) (by norm_num : (1:ℝ) < 4/3)
  refine ⟨n, fun t ht hu => ?_⟩
  have growth (k : ℕ) : iter k t < 1/4 → (4/3)^k * m ≤ iter k t := by
    induction k with
    | zero => intro _; simpa [iter] using ht
    | succ k ih =>
      rw [iter, pow_succ]
      intro h
      have b := Round.bounded (hm.le.trans ht) hu k
      have a := hm.le.trans (ht.trans b.1)
      have l := (step a b.2).1.trans_lt h
      have sq : 0 ≤ 1/3 - (iter k t)^2 := by nlinarith
      have gain : 4/3 * iter k t ≤ cubic (iter k t) := by
        unfold cubic; nlinarith [mul_nonneg a sq]
      nlinarith [ih l]
  by_contra! h
  exact (div_lt_iff₀ hm |>.mp hn).not_ge ((growth n h).trans h.le)

/-- Fixed-error amplification requires bounds only at promised inputs. -/
theorem promise_boost {δ : ℝ} (lo : 0 ≤ δ) (hi : δ < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ (B : Type) [Fintype B] (g : Promise (Cube B)),
      udeg (ordinary B) g (1/3) ≤ C * udeg (ordinary B) g δ := by
  obtain ⟨n, hn⟩ := reach_quarter (show 0 < (1-δ)/2 by linarith)
  have boost (t : ℝ) (l : (1-δ)/2 ≤ t) (u : t ≤ 1) :
      1/2 ≤ iter (n+2) t ∧ iter (n+2) t ≤ 1 := by
    have b := abs_le.mp (preserves (show |t| ≤ 1 by rw [abs_le]; constructor <;> linarith) n)
    rw [Round.combine]
    have a := hn t l u
    exact ⟨boost_two a b.2, (Round.bounded (by linarith) b.2 2).2⟩
  refine ⟨3^(n+2), by positivity, fun B _ g => ?_⟩
  obtain ⟨p, hp, ep⟩ := udeg_spec (ordinary B) g lo
  apply udeg_le
  refine ⟨(iter_deg (hp.div 2) (n+2)).smul (4/3), fun z w h => ?_⟩
  have a := abs_le.mp (ep z w h)
  cases w <;> simp only [sgn, Bool.false_eq_true, ite_true, ite_false] at a ⊢
  · have j := boost (-(p z/2)) (by linarith) (by linarith)
    rw [odd] at j
    rw [abs_le]; constructor <;> linarith
  · have j := boost (p z/2) (by linarith) (by linarith)
    rw [abs_le]; constructor <;> linarith

#check promise_boost
#print axioms promise_boost
end
end PartialComposition.Unbounded
