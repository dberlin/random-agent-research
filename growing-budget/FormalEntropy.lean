import EntropyProfile
import RestrictedLaw
import RegularPairs

/-! Simultaneous restricted-law estimates for arbitrary finite lists.
The tower hypothesis suffices pointwise, so the eventual conclusion needs
no additional lower cutoff in `m`. -/
noncomputable section
namespace GrowingBudget
open Real Finset Filter Entropy
variable {m : ℕ} {K : ℝ}

theorem Lists.simultaneous (hk : 1 ≤ K) (hm : tower K < m)
    (L : Lists m (segments K) (GrowingBudget.width K m)) (hne : L.domain.Nonempty)
    (hd : log ((2:ℝ)^m / L.domain.card) ≤ log (K*m+1) +
      ((segments K:ℝ)+1) * ((m:ℝ) / tower K * log 2))
    (p : Partition (segments K)) (hf : p.Full (depth K)) :
    ∃ s : Scale, InRange K s ∧ ∀ E : Finset (Input m),
      (E.card:ℝ) ≤ (2:ℝ)^m * exp (-(s.rate*m*log 2)) →
      Nonempty (CutLaw (K := K) L s E p.nodes) := by
  have hm' : 0 < m := Nat.cast_pos.mp ((show 0 < tower K from exp_pos _).trans hm)
  obtain ⟨s,hr,h⟩ := L.choose_cut_law hk hm' hne p.nodes p.nodes_nonempty (p.nodes_card hf)
    (fun _ hs => scale_size hk hs hm) (fun _ hs => hd.trans (scale_deficit hk hs hm))
  refine ⟨s,hr,fun E he => h E (he.trans ?_)⟩
  exact scale_exception hk hr hm (card_pos.mpr hne) (hd.trans (scale_deficit hk hr hm))

/-- The lower endpoint in Lemma 2 is at least `m^(9/10)`. This stronger
form of the size estimate is uniform over the whole permitted interval. -/
theorem Scale.large_endpoint (hk : 1 ≤ K) (hm : tower K < m) {s : Scale} (hr : InRange K s) :
    exp (9/10*log m) ≤ exp (-(3 * (s.H:ℝ) * log 2)) * s.p * m := by
  have hmp := (show 0 < tower K from exp_pos _).trans hm
  have hp := s.pos
  have hq := q_pos K
  have hH : (cap K:ℝ) ≤ q K^12 := by
    apply le_trans _ (show q K ≤ q K^12 from le_self_pow₀ (q_one hk) (by decide))
    linarith only [q_large hk,hq]
  have hmul : 40 * q K^12 ≤ q K^15 := by
    rw [show q K^15 = q K^3*q K^12 by ring]
    exact mul_le_mul_of_nonneg_right ((show 40 ≤ q K by linarith [q_min hk]).trans
      (le_self_pow₀ (q_one hk) (by decide))) (by positivity)
  have ht := log_le_log (show 0 < tower K from exp_pos _) hm.le
  rw [tower_log] at ht
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,
    log_mul (by positivity) hmp.ne',log_mul (exp_pos _).ne' hp.ne',log_exp,hr.1]
  linarith only [ht,prob_log hr,mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ log 2),
    mul_le_mul_of_nonneg_right hH (by positivity : 0 ≤ log 2)]

/-- All simultaneous estimates with no probabilistic or analytic input
remaining. The choice of the scale precedes the exceptional set. -/
theorem entropy_estimate (hk : 1 ≤ K) (hm : tower K < m) : EntropyEstimate m K := by
  intro L hne hd
  obtain ⟨p,hf,hroot,_,hv,_⟩ := Partition.balanced K
  obtain ⟨s,hr,h⟩ := L.simultaneous hk hm hne hd p hf
  refine ⟨s,hr,?_⟩
  intro E he
  obtain ⟨W⟩ := h E he
  have hm' : 0 < m := Nat.cast_pos.mp ((show 0 < tower K from exp_pos _).trans hm)
  obtain ⟨G,hg,hsub,hdense,hreg⟩ := W.regular_pairs hk hm' hf hroot
  obtain ⟨_,U,_⟩ := W.profile hk hr.1 (scale_size hk hr hm) p hf hroot hv G hg hsub hdense hreg
  exact ⟨U⟩

theorem eventual_entropy :
    ∀ᶠ m : ℕ in atTop, ∀ K : ℝ, 1 ≤ K → tower K < m → EntropyEstimate m K :=
  Eventually.of_forall fun _ _ => entropy_estimate

/-- Lemma 2 for the original graph model. There is no arithmetic promise,
and neither the scale nor the program depends on the prescribed exception. -/
theorem Program.quantitative_rectangle {N T : ℕ} (P : Program m N)
    (hk : 1 ≤ K) (ht : (T:ℝ) ≤ K*m) (hne : (P.accepted T).Nonempty)
    (hone : 1 ≤ P.cost T) (hcost : P.cost T < (m:ℝ) / tower K) :
    ∃ s : Scale, InRange K s ∧ exp (9/10*log m) ≤ exp (-(3 * (s.H:ℝ) * log 2)) * s.p * m ∧
      ∀ E : Finset (Input m), (E.card:ℝ) ≤ (2:ℝ)^m * exp (-(s.rate*m*log 2)) →
      ∃ z A B, z ∉ E ∧ s.Admissible A B ∧ ProductAt P T A B z := by
  have hm := (one_lt_div (show 0 < tower K from exp_pos _)).mp (hone.trans_lt hcost)
  obtain ⟨s,hs,h⟩ := P.rectangle_from_lists ht hne hcost
    (list_of_restriction hk (restriction_of_entropy (entropy_estimate hk hm)))
  exact ⟨s,hs,Scale.large_endpoint hk hm hs,h⟩

#print axioms entropy_estimate
#print axioms eventual_entropy
#print axioms Program.quantitative_rectangle
#print axioms Lists.simultaneous
end GrowingBudget
