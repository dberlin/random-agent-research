import LinearPieces
import ProtocolRank

/-! Corollary 2(b,c). Sign and Boolean outputs differ only by renaming the
leaf labels. The cost is the minimum number of bits for both players to
know the sign, with the next speaker determined by the transcript. -/
namespace AffineCoverRank.Flats
open Real Finset
noncomputable section
variable {n s : ℕ} {δ α C : ℝ}

lemma sign_ne_zero {f : Cube n → ℝ} (bit : ∀ z, f z = 1 ∨ f z = -1) : f ≠ 0 := by
  intro he
  simpa [he] using bit 0

/-- All sums occur in the table. A constant transcript would imply support
at most one, contradicting the positive logarithmic support. -/
private lemma not_constant (f : Cube n → ℝ) (hf : f ≠ 0) (X Y : Finset (Cube n))
    (hδ : 0 < δ) (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    (large : 0 < logb 2 (sp f)) : ¬ ∃ c, ∀ x y, tbl f X Y x y = c := by
  rintro ⟨c,hc⟩
  have constant (z : Cube n) : f z = c := by
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (floor z)))
    obtain ⟨xx,xy⟩ := mem_filter.mp hx
    have h := hc ⟨x,xx⟩ ⟨x+z,xy⟩
    change f (x+(x+z)) = c at h
    rwa [← add_assoc,show x+x = 0 by ext i; simp [← two_mul,show (2:ZMod 2) = 0 by decide],
      zero_add] at h
  have bound : sp f ≤ 1 := by
    have sub : wsupp f ⊆ {0} := by
      intro u hu
      rw [mem_singleton]
      by_contra hn
      exact (mem_filter.mp hu).2 (by simp [walsh,constant,← Finset.mul_sum,sum_chi,hn])
    simpa [sp] using card_le_card sub
  have nz : sp f ≠ 0 := fun e => hf (zero_of_sp e)
  have eq : sp f = 1 := by omega
  simp [eq] at large

/-- Bounds common to the communication statements, with no affine hypothesis. -/
theorem sign_protocol (f : Cube n → ℝ) (bit : ∀ z, f z = 1 ∨ f z = -1)
    (X Y : Finset (Cube n)) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    (large : 0 < logb 2 (sp f)) :
    let r : ℝ := (tbl f X Y).rank
    let d : ℝ := commCost (tbl f X Y)
    logb 2 (2+r) / (1+logb 2 3) ≤ max 1 (logb 2 r) ∧
      max 1 (logb 2 r) ≤ d ∧ d ≤ (n:ℝ)+1 := by
  intro r d
  have hf := sign_ne_zero bit
  have hr : 1 ≤ r := by unfold r; exact_mod_cast (spectral_entropy_rank f hf X Y hδ h1 floor).1
  have rp : 0 < r := by linarith
  have hc : 1 ≤ d := by
    unfold d; exact_mod_cast positive_comm _ (not_constant f hf X Y hδ floor large)
  have hlog := logb_le_logb_of_le (b := 2) (by norm_num) rp
    (show r ≤ (2:ℝ)^commCost (tbl f X Y) by unfold r; exact_mod_cast rank_comm _)
  rw [logb_pow,logb_self_eq_one (by norm_num),mul_one] at hlog
  refine ⟨?_,max_le hc hlog,?_⟩
  · have h3 := logb_nonneg (by norm_num : (1:ℝ)<2) (by norm_num : (1:ℝ) ≤ 3)
    apply (div_le_iff₀ (by positivity)).mpr
    have l := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity : 0 < 2+r)
      (show 2+r ≤ 3*r by linarith)
    rw [logb_mul (by norm_num) rp.ne'] at l
    linarith only [l,le_max_right 1 (logb 2 r),mul_le_mul_of_nonneg_right (le_max_left 1 (logb 2 r)) h3]
  · have cap : Fintype.card X ≤ 2^n := by
      simpa [Fintype.card_fun,ZMod.card,Cube] using card_le_univ X
    unfold d; exact_mod_cast send_row (tbl f X Y) cap (fun x y => bit (x.val+y.val))

variable (f : Cube n → ℝ) (X Y : Finset (Cube n))
    (D : Fin s → Space n) (a : Fin s → Cube n) (hs : 1 ≤ s)
    (pieces : ∀ x, x ∈ X ↔ ∃ i, x+a i ∈ D i)
    (hδ : 0 < δ) (h1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
include hs pieces hδ h1 floor

/-- **Corollary 2(b)**, including the two-sided communication estimate. -/
theorem linear_communication (bit : ∀ z, f z = 1 ∨ f z = -1)
    (hn : 1 ≤ n) (ha : 0 < α) (hc : 0 < C) (large : α*n ≤ logb 2 (sp f))
    (cap : (s:ℝ) ≤ C*n) :
    let r : ℝ := (tbl f X Y).rank
    let d : ℝ := commCost (tbl f X Y)
    let E := pieceExponent δ (C/α) / α
    (n:ℝ) ≤ E * logb 2 (2+r) ∧ logb 2 (2+r) / (1+logb 2 3) ≤ d ∧
      d ≤ (E+1)*logb 2 (2+r) := by
  intro r d E
  have hf := sign_ne_zero bit
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have pos : 0 < logb 2 (sp f) := lt_of_lt_of_le (by positivity) large
  have hcap : (s:ℝ) ≤ C/α * logb 2 (2*(sp f:ℝ)) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha,(length_eq hf).1]
    nlinarith [mul_le_mul_of_nonneg_left large hc.le]
  have lp := (linear_pieces f hf X Y D a hs pieces hδ h1 floor (div_pos hc ha) hcap).1
  rw [(length_eq hf).1] at lp
  have dim : (n:ℝ) ≤ E * logb 2 (2+r) := by
    unfold E; rw [div_mul_eq_mul_div,le_div_iff₀ ha]; linarith only [large,lp]
  obtain ⟨l,m,u⟩ := sign_protocol f bit X Y hδ h1 floor pos
  exact ⟨dim,l.trans m,u.trans (by rw [add_mul,one_mul]; exact add_le_add dim (log_two_plus (by unfold r; positivity)))⟩

/-- **Corollary 2(c)** for every full-support real label. -/
theorem full_support_rank (hf : f ≠ 0) (full : sp f = 2^n) (hc : 0 < C)
    (cap : (s:ℝ) ≤ C*n) :
    (n:ℝ) / pieceExponent δ C ≤ logb 2 (2+(tbl f X Y).rank) := by
  have e : logb 2 (2*(sp f:ℝ)) = 1+n := by
    rw [(length_eq hf).1,full,Nat.cast_pow,Nat.cast_ofNat,logb_pow,logb_self_eq_one (by norm_num),mul_one]
  have hp := (linear_pieces f hf X Y D a hs pieces hδ h1 floor hc (by rw [e]; linarith)).1
  rw [e] at hp
  have ep : 0 < pieceExponent δ C := by
    have fp := countFactor_pos δ
    have l := log_two_plus hc.le
    have h := logb_nonneg (by norm_num : (1:ℝ)<2) (le_max_left 1 C)
    have lp : 0 < logb 2 (2+C) := by linarith
    unfold pieceExponent; positivity
  rw [div_le_iff₀ ep]; linarith only [hp]

end
end AffineCoverRank.Flats
