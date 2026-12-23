import RatioRun
import Ratio
import StartConstants
import ExitNumeric

/-! The one-logarithm count-ratio bound with no supplied exit data. -/
namespace AffineCoverRank.Flats
open Real Finset
noncomputable section
variable {n s : ℕ} {δ : ℝ}

private lemma terminal {D : ColumnData n s} {j m b : ℕ} (hp : 0 < j) (hm : 1 ≤ m)
    (last : j ≤ m ∨ ∃ u ≤ b, 1 ≤ u ∧ ∃ e, D.Live j u m e)
    (X : Finset (Cube n)) (pieces : ∀ x, x ∈ X → ∃ i, x+D.a i ∈ perp (D.K i))
    (threshold : D.τ ≤ D.budget)
    (floor : ∀ y, D.α * 2^n + s * D.budget < ((X.filter fun x => x+y ∈ D.Y).card : ℝ)) :
    logb 2 j ≤ 1 + logb 2 m + 2*(b:ℝ)*(24*logb 2 (3*(m:ℝ)) + 48*b + 1) := by
  have mh : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have ll := logb_nonneg (by norm_num : (1:ℝ)<2) (show 1 ≤ 3*(m:ℝ) by linarith)
  rcases last with stop|⟨u,ub,hu,e,live⟩
  · have h := logb_le_logb_of_le (b := 2) (by norm_num) (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr stop)
    exact h.trans ((le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans
      (le_add_of_nonneg_right (by positivity)))
  · refine (D.finish live hp hu mh X pieces threshold floor).trans ?_
    gcongr

/-- **Theorem 4′.** Every sum has at least `δ 2ⁿ` representations in
`X × Y`. The rows are a union of `s` affine pieces. Neither a mask law,
a bound on their codimensions, nor termination data is an input. -/
theorem ratio_rank (f : Cube n → ℝ) (hf : f ≠ 0) (X Y : Finset (Cube n))
    (D : Fin s → Space n) (a : Fin s → Cube n) (hs : 1 ≤ s)
    (pieces : ∀ x, x ∈ X ↔ ∃ i, x+a i ∈ D i)
    (hδ : 0 < δ) (h1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)) :
    let L := logb 2 (2 * (sp f : ℝ))
    let r : ℝ := (tbl f X Y).rank
    let ℓ := logb 2 (1 / δ)
    let d := 4 + ℓ
    let c := 3*d + 7 + 2*ℓ
    let G := 10240 * (1 + ℓ) / δ ^ 2
    L ≤ ratioF d (ratioC (δ/2) c (ratioB G)) * (logb 2 (2 + s/L) * logb 2 (2*s*r)) := by
  intro L r ℓ d c G
  have kp : 0 < sp f := Nat.pos_of_ne_zero fun he => hf (zero_of_sp he)
  have ks : 1 ≤ (sp f:ℝ) := by exact_mod_cast kp
  have hL : 1 ≤ L := by
    have h := logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0:ℝ)<2)
      (show (2:ℝ) ≤ 2*(sp f:ℝ) by linarith)
    rwa [logb_self_eq_one (by norm_num)] at h
  have hr : 1 ≤ r := by unfold r; exact_mod_cast (spectral_entropy_rank f hf X Y hδ h1 floor).1
  have ss : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have sp0 : 0 < (s:ℝ) := by linarith
  apply ratio_bound hL ss hr hδ h1
  intro large width
  have floorY : δ * 2 ^ n ≤ (Y.card:ℝ) := by
    apply (floor 0).trans
    exact Nat.cast_le.mpr (card_le_card fun x hx => by simpa using (mem_filter.mp hx).2)
  have yp : 0 < (Y.card:ℝ) := lt_of_lt_of_le (by positivity) floorY
  let A := logb 2 (2^n / (Y.card:ℝ))
  let D₀ := 10240 * (A+1)/δ^2
  let J := logb 2 (2 + D₀ * s / L)
  let b := ⌈2^18 * J⌉₊
  let w := ⌈logb 2 (8*(s:ℝ)/δ)⌉₊
  let τ := δ^2 * 2^n / (128*(s:ℝ))
  let M := ⌊2^w * (2^n * r / τ)⌋₊
  have lp : 0 < L := by linarith
  obtain ⟨lo,hi,rate,rateEq,nn⟩ := ratio_parameters Y ss hδ h1 large floorY
  obtain ⟨wp,size,mp,init⟩ := start_constants (n := n) ss hr hδ h1
  have nnA : 0 ≤ A := nn
  let C : ColumnData n s := {
    Y := Y, K := fun i => perp (D i), a := a, α := δ/8,
    budget := δ * 2^n / (8*s), τ := τ, penalty := 32*(A+1)/L * 2^n,
    positive := by positivity, threshold := by unfold τ; positivity,
    cutoff := by unfold τ; ring, rate := by positivity }
  have covers : ∀ x, x ∈ X ↔ ∃ i, x+C.a i ∈ perp (C.K i) := by
    simpa only [C,perp_perp] using pieces
  have start : C.Live (sp f) w M 0 := C.start f X covers size le_rfl
  have j1 : 1 ≤ J := by
    have h : 0 < D₀*s/L := by rw [← rateEq]; exact rate
    have l := logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ 2+D₀*s/L by linarith)
    rwa [logb_self_eq_one (by norm_num)] at l
  have cap : logb 2 (5*C.penalty/(2*C.τ)) ≤ J := by
    apply logb_le_logb_of_le (by norm_num) rate
    rw [← rateEq]; linarith
  have charge (j : ℕ) (paid : C.penalty * j ≤ -potential C.Y ⊥) : (j:ℝ) ≤ L/32 := by
    have top : 0 ≤ potential Y ⊤ := by
      have e : perp (⊤ : Space n) = ⊥ := by rw [← perp_bot,perp_perp]
      unfold potential
      rw [e,show dim (⊥ : Space n) = 0 by simp [dim],Nat.cast_zero,mul_zero,sub_zero]
      exact bits_nonneg _ _
    exact dimension_budget Y ⊤ j lp yp (paid.trans (by change -potential Y ⊥ ≤ _; linarith))
  have bl : 2^18 * J ≤ (b:ℝ) := Nat.le_ceil _
  have jp : 0 < J := by linarith
  have bu : (b:ℝ) ≤ 2^18 * J + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (2:ℝ)^18*J)).le
  obtain ⟨j,m,hj,hm,lower,upper,last⟩ := C.run (H := 0) large j1 bl bu rate cap charge start kp
    mp wp width le_rfl (by simp; positivity) le_rfl (by positivity) (fun _ => credit_pos large j1 wp)
  have lm : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  refine ⟨D₀,j,m,lo,hi,lm,?_,?_,?_⟩
  · have law : L = 1 + logb 2 (sp f) := by
      unfold L; rw [logb_mul (by norm_num) (by positivity),logb_self_eq_one (by norm_num)]
    simp only [Nat.cast_zero,add_zero,mul_zero] at lower
    linarith only [law,lower,large]
  · have p := logb_nonneg (by norm_num : (1:ℝ)<2) (show 1 ≤ 2*L by linarith)
    have ww := logb_le_logb_of_le (b := 2) (by norm_num)
      (Nat.cast_pos.mpr (show 0 < w from wp)) (show (w:ℝ) ≤ 2*L by change (w:ℝ) ≤ L at width; linarith)
    change logb 2 M + 2*(w:ℝ) ≤ c * logb 2 (2*s*r) at init
    change logb 2 m ≤ c * logb 2 (2*s*r) + 6 * logb 2 (2*L)^2
    linarith only [upper,init,mul_le_mul_of_nonneg_left ww p]
  · have bw : 1 ≤ (b:ℝ) := by linarith only [bl,j1]
    apply cover_strict bw lm (by positivity) (by linarith : δ/2 ≤ 1)
    refine terminal hj hm last X (fun x hx => (covers x).mp hx) ?_ ?_
    · change δ^2 * 2^n / (128*(s:ℝ)) ≤ δ * 2^n / (8*s)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right (show δ^2 ≤ 16*δ by nlinarith)
        (by positivity : 0 ≤ (2:ℝ)^n * s)]
    · intro y
      apply lt_of_lt_of_le _ (floor y)
      change δ/8 * 2^n + (s:ℝ) * (δ * 2^n / (8*s)) < δ * 2^n
      rw [show (s:ℝ) * (δ * 2^n / (8*s)) = δ * 2^n / 8 by field_simp]
      linarith only [show 0 < δ * 2^n by positivity]

end
end AffineCoverRank.Flats
