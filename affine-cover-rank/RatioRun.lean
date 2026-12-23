import RatioEnds
import BitLedger

/-! The numerical invariants of the ratio argument are carried through
actual reductions. The witness at exit is either a priced stop or a live
family on the last slice, never a list estimate supplied as a hypothesis. -/
namespace AffineCoverRank.Flats.ColumnData
open Real
noncomputable section
variable {n s k w M e b : ℕ} {L J H : ℝ} (D : ColumnData n s)

private lemma lower_price {u j : ℕ} (hk : 0 < k) (low : k ≤ 4^u * j) :
    0 < j ∧ logb 2 k ≤ logb 2 j + 2*(u:ℝ) := by
  have hj : 0 < j := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at low; omega)
  have h := logb_le_logb_of_le (b := 2) (by norm_num) (Nat.cast_pos.mpr hk)
    (show (k:ℝ) ≤ 4^u*j by exact_mod_cast low)
  rw [logb_mul (by positivity) (by positivity),logb_pow,show (4:ℝ)=2*2 by norm_num,
    logb_mul (by norm_num) (by norm_num),logb_self_eq_one (by norm_num)] at h
  exact ⟨hj,by linarith⟩

private def bill (M w : ℕ) (L : ℝ) :=
  logb 2 M + 2*(w:ℝ) + 6*logb 2 (2*L)*logb 2 w

private lemma below_bill (M : ℕ) (hL : 8 ≤ L) (hw : 1 ≤ w) : logb 2 M ≤ bill M w L := by
  have hl := logb_nonneg (by norm_num : (1:ℝ)<2) (show 1 ≤ 2*L by linarith)
  have hn := logb_nonneg (by norm_num : (1:ℝ)<2) (show 1 ≤ (w:ℝ) by exact_mod_cast hw)
  unfold bill
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

/-- Iterate, keeping simultaneous track of the logarithmic support,
product price, paid rank, and the hash bits already spent. -/
theorem run (hL : 8 ≤ L) (hj : 1 ≤ J) (hb : 2^18 * J ≤ (b:ℝ))
    (hb' : (b:ℝ) ≤ 2^18 * J + 1) (rate : 0 < 5 * D.penalty / (2 * D.τ))
    (rateJ : logb 2 (5 * D.penalty / (2 * D.τ)) ≤ J)
    (charge : ∀ j : ℕ, D.penalty * j ≤ -potential D.Y ⊥ → (j:ℝ) ≤ L/32)
    (live : D.Live k w M e) (hk : 0 < k) (hm : 1 ≤ M) (hw : 1 ≤ w)
    (wk : (w:ℝ) ≤ L) (kl : logb 2 (2*(k:ℝ)) ≤ L)
    (he : (e:ℝ) ≤ L/32) (hh : 0 ≤ H) (cap : H ≤ L/32)
    (funded : b < w → H ≤ credit L J w) :
    ∃ j m : ℕ, 0 < j ∧ 1 ≤ m ∧
      logb 2 k + 2*((e:ℝ) + H) ≤ logb 2 j + L/8 ∧
      logb 2 m ≤ logb 2 M + 2*(w:ℝ) + 6*logb 2 (2*L)*logb 2 w ∧
      (j ≤ m ∨ ∃ u ≤ b, 1 ≤ u ∧ ∃ e', D.Live j u m e') := by
  have big : 4 ≤ b := by exact_mod_cast (show (4:ℝ) ≤ b by linarith)
  induction w using Nat.strong_induction_on generalizing k M e H with
  | ind w ih =>
    by_cases stop : w ≤ b
    · exact ⟨k,M,hk,hm,by linarith only [he,cap],below_bill _ hL hw,
        Or.inr ⟨w,stop,hw,e,live⟩⟩
    have cont := lt_of_not_ge stop
    have w2 : 2 ≤ w := by omega
    have hw' : 1 ≤ w/2 := by omega
    have half : ((w/2:ℕ):ℝ) ≤ L := (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans wk
    obtain ⟨a,hash,ha⟩ := bit_choice hw hj rate rateJ
    rw [div_mul_eq_mul_div] at hash
    let r := ⌈2*L⌉₊
    have cost (t : ℕ) (ht : t*w ≤ 2*(r+w)) :
        H + ((t*a:ℕ):ℝ) ≤ credit L J (w/2) :=
      (add_le_add (funded cont) le_rfl).trans
        (credit_step hL hj w2 (count_choice hL wk ht) ha)
    have next := credit_cap (w := w/2) hL hj hb hb' (by omega)
    have wide (t : ℕ) (ht : t*w ≤ 2*(r+w)) : 2^(t*a) * (2*k) ≤ 2^r :=
      rank_choice hL hk kl ((le_add_of_nonneg_left hh).trans ((cost _ ht).trans next))
    obtain ⟨t,e',k',count,grows,high,low,paid,exit⟩ := D.step live a r hash wide
    let M' := (1 + 2^w * (2*(t*w))) * M
    let H' := H + ((t*a:ℕ):ℝ)
    have more : (e':ℝ) ≤ L/32 := charge _ paid
    have hc : H' ≤ L/32 := (cost _ count).trans next
    have mh : 1 ≤ M' := by unfold M'; exact Nat.succ_le_of_lt (by positivity)
    have upper : bill M' (w/2) L ≤ bill M w L :=
      mask_budget hL w2 wk (count_choice hL wk count) hm
    obtain ⟨hk',drop⟩ := lower_price hk low
    rw [Nat.cast_add,Nat.cast_sub grows] at drop
    have balance : logb 2 k + 2*((e:ℝ)+H) ≤ logb 2 k' + 2*((e':ℝ)+H') := by
      unfold H'; linarith only [drop]
    rcases exit with cheap | live'
    · exact ⟨k',M',hk',mh,balance.trans (by linarith only [more,hc]),
        (below_bill _ hL hw').trans upper,Or.inl cheap⟩
    have kl' : logb 2 (2*(k':ℝ)) ≤ L :=
      (logb_le_logb_of_le (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr high) (by norm_num : (0:ℝ) ≤ 2))).trans kl
    obtain ⟨j,m,jp,mp,lower,price,done⟩ := ih (w/2) (by omega) live' hk' mh hw' half kl'
      more (show 0 ≤ H' by unfold H'; positivity) hc (fun _ => cost _ count)
    exact ⟨j,m,jp,mp,balance.trans lower,price.trans upper,done⟩

end
end AffineCoverRank.Flats.ColumnData
