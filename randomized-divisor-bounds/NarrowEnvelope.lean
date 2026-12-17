module
public import NarrowEnvelopeScale
public import NarrowScales
public import RandomLeastTime

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Real Filter Finset GrowingBudget
open RandomizedDivisorBounds (RandomBP flag repetitions order repetition_bounds order_bounds)
open AdaptiveDivisorBounds (BP)
open scoped Classical Topology

variable {m k A C w T : ℕ} {S L c : ℝ}

def yesSet (m d : ℕ) := Y m d (classSet d false)
def noSet (m d b : ℕ) := D m d b (classSet d true)

def SeparatesNarrow (P : BP m w) (T d b : ℕ) :=
  (∀ x ∈ yesSet m d, By P T x) ∧ (∀ x ∈ noSet m d b, ¬ By P T x)

/-- Both guarantees concern the same fixed promise, with acceptance by T
even on programs whose output states are not absorbing. -/
structure Envelope (A C m : ℕ) (S L : ℝ) : Prop where
  hl : 4 ≤ L
  hlog : 1 ≤ logb 2 L
  large : Large A m (envelopeIndex L)
  bitsLo : (m:ℝ) ≤ 10^8*(A:ℝ)^2*bits A m (envelopeIndex L)*L
  bitsHi : (bits A m (envelopeIndex L):ℝ)*L ≤ 10^14*m
  few : (cap C (envelopeIndex L):ℝ) ≤ (2*C+1)*logb 2 L
  det : ∀ {w T : ℕ} (P : BP m w), (w:ℝ) ≤ 2^S →
    SeparatesNarrow P T (bits A m (envelopeIndex L)) (cap C (envelopeIndex L)) →
    envelopeIndex L*m < T+2*m ∧ (m:ℝ)*√(L/logb 2 L)/10^7 ≤ T
  rand : ∀ {w T : ℕ} {Seed : Type} [Fintype Seed] (P : RandomBP m w Seed), (w:ℝ) ≤ 2^S →
    let d := bits A m (envelopeIndex L)
    (∀ x ∈ yesSet m d, 2/3 ≤ probBy P T x) →
    (∀ x ∈ noSet m d (cap C (envelopeIndex L)), probBy P T x ≤ 1/3) →
    (m:ℝ)*√L/(logb 2 L * √(logb 2 L))/10^10 ≤ T

private theorem bit_range (hA : 100 ≤ A) (h : Choice k L) (large : Large A m k) :
    (m:ℝ) ≤ 10^8*(A:ℝ)^2*bits A m k*L ∧
    (bits A m k:ℝ)*L ≤ 10^14*m ∧
    (m:ℝ) ≤ 10^8*(A:ℝ)^2*bits A m k*(k:ℝ)^3 := by
  have ha : 64 ≤ A := by omega
  have ha' : (100:ℝ) ≤ A := by exact_mod_cast hA
  have hd : 256*(A:ℝ)*moments A k*bits A m k ≤ m := by exact_mod_cast (bits_bounds ha h.hk large).1
  have md : (m:ℝ) ≤ 512*(A:ℝ)*moments A k*bits A m k := by exact_mod_cast (bits_bounds ha h.hk large).2
  have hl := (repetition_bounds h.hk).1
  have hl' : (k:ℝ)^2*log k ≤ L := by
    have hu := h.upper
    unfold order at hu
    push_cast at hu
    linarith only [hu,mul_le_mul_of_nonneg_left (repetition_bounds h.hk).2.1 (sq_nonneg (k:ℝ)),
      mul_nonneg (sq_nonneg (k:ℝ)) (log_natCast_nonneg k)]
  have bound : (m:ℝ) ≤ 10^8*(A:ℝ)^2*bits A m k*((k:ℝ)^2*log k) := by
    linarith only [md, mul_le_mul_of_nonneg_right (moments_bounds ha h.hk).2
      (show 0 ≤ (A:ℝ)*bits A m k by positivity),
      show 0 ≤ (A:ℝ)^2*bits A m k*(k:ℝ)^2*log k from
        mul_nonneg (by positivity) (log_natCast_nonneg k)]
  refine ⟨bound.trans (mul_le_mul_of_nonneg_left hl' (by positivity)),?_,
    bound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  · linarith only [hd, mul_le_mul_of_nonneg_right ha' (show 0 ≤ (moments A k:ℝ)*bits A m k by positivity),
      mul_le_mul_of_nonneg_right (moments_bounds ha h.hk).1 (Nat.cast_nonneg (α:=ℝ) (bits A m k)),
      mul_le_mul_of_nonneg_right h.lower (Nat.cast_nonneg (α:=ℝ) (bits A m k)),
      show 0 ≤ (moments A k:ℝ)*bits A m k by positivity]
  · rw [pow_succ]
    exact mul_le_mul_of_nonneg_left
      (by linarith [log_le_sub_one_of_pos (show (0:ℝ) < k by have := h.hk; positivity)])
      (sq_nonneg _)

private theorem tiny_error {d : ℕ} (hm : 0 < m) (hk : 8 ≤ k) (hc : 0 < c)
    (hck : 10^10*(A:ℝ)^2 < c*k)
    (hd : (m:ℝ) ≤ 10^8*(A:ℝ)^2*d*(k:ℝ)^3) :
    let e := (8/9:ℝ)^repetitions k
    e < (1-2*e)*(c*d/(m+3:ℝ)) := by
  intro e
  have ep : 0 < e := by unfold e; positivity
  have kp : (8:ℝ) ≤ k := by exact_mod_cast hk
  have dp : 0 < d := by
    by_contra! h
    have : d = 0 := by omega
    simp [this,hm.ne'] at hd
  have eh : e*(k:ℝ)^4 ≤ 1 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ k) (by decide : 4 ≤ 8)) ep.le).trans
    (RandomizedDivisorBounds.amplification_decay hk)
  have eq : 1/2 ≤ 1-2*e := by
    linarith only [eh,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) kp 4) ep.le,ep]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right eq (by positivity))
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (k:ℝ))
  have mp : (1:ℝ) ≤ m := by exact_mod_cast hm
  linarith only [mul_lt_mul_of_pos_right hck (show 0 < (d:ℝ) by positivity),
    mul_le_mul_of_nonneg_right mp (show 0 ≤ e*k by positivity),
    mul_le_mul_of_nonneg_right hd (show 0 ≤ e*k by positivity),
    mul_le_mul_of_nonneg_right eh (show 0 ≤ (A:ℝ)^2*d by positivity),
    show 0 ≤ (A:ℝ)^2*d by positivity]

private theorem at_scale (hm : 0 < m) (hA : 100 ≤ A) (hc : 0 < c) (hs : 1 ≤ S)
    (eq : L = logb 2 (m/S)) (h : Choice (envelopeIndex L) L)
    (hA' : (A:ℝ) ≤ log (envelopeIndex L)) (hck : 10^10*(A:ℝ)^2 < c*envelopeIndex L)
    (transfer : ∀ {w T : ℕ} (P : BP m w), Large A m (envelopeIndex L) →
      T+2*m ≤ envelopeIndex L*m →
      (w:ℝ)^rounds A (envelopeIndex L) ≤ (2:ℝ)^(size A m (envelopeIndex L)/4096) →
      let d := bits A m (envelopeIndex L)
      let y := yesSet m d
      let z := noSet m d (cap C (envelopeIndex L))
      y.Nonempty ∧ z.Nonempty ∧ (y.card ≤ 2*(y ∩ P.accepted T).card →
        c*d/(m+3:ℝ)*z.card ≤ ((z ∩ P.accepted T).card:ℝ))) : Envelope A C m S L := by
  let k := envelopeIndex L
  let d := bits A m k
  let y := yesSet m d
  let z := noSet m d (cap C k)
  have hl : 1000*(order k:ℝ) ≤ log ((m:ℝ)/S) := by
    have he : L*log 2 = log (m/S) := by rw [eq,logb,div_mul_cancel₀ _ (by positivity)]
    rw [← he]
    have hp : 0 ≤ L := by linarith [h.hl]
    exact h.upper.trans (by linarith only [hp,mul_le_mul_of_nonneg_left half_le_log_two hp])
  obtain ⟨large,room⟩ := amplified_room h.hk hA' hs hm hl
  obtain ⟨lo,hi,bd⟩ := bit_range hA h large
  have hk : (8:ℝ) ≤ k := by exact_mod_cast h.hk
  have kp : 0 < (k:ℝ) := by linarith
  have dp : 0 < d := by
    change (m:ℝ) ≤ 10^8*(A:ℝ)^2*d*(k:ℝ)^3 at bd
    by_contra! hd
    have : d = 0 := by omega
    simp [this,hm.ne'] at bd
  refine ⟨h.hl,h.hlog,large,lo,hi,?_,?_,?_⟩
  · have hb : logb 2 k ≤ 2*logb 2 L := by
      rw [logb,div_le_iff₀ (by positivity)]
      linarith only [h.logs,mul_le_mul_of_nonneg_left half_le_log_two
        (show 0 ≤ logb 2 L by linarith [h.hlog])]
    have hx : 0 ≤ logb 2 k := div_nonneg (log_natCast_nonneg _) (by positivity)
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ C*logb 2 k)).le.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) C),h.hlog]
  · intro w T P hw sep
    have ht : k*m < T+2*m := by
      by_contra! ht
      have hw' : (w:ℝ)^rounds A k ≤ (2:ℝ)^(size A m k/4096) := by
        apply le_trans _ (room hw)
        have hw₀ := Nat.le_mul_of_pos_left w (show 0 < 2^(2*repetitions k) by positivity)
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hw₀) _
      obtain ⟨_,hz,hits⟩ := transfer (freeze P) large ht hw'
      have ye : y ∩ (freeze P).accepted T = y := inter_eq_left.mpr fun x hx =>
        (BP.mem_accepted ..).mpr ((freeze_by P x T).mpr (sep.1 x hx))
      have ze : z ∩ (freeze P).accepted T = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact sep.2 x (mem_inter.mp hx).1 ((freeze_by P x T).mp
          ((BP.mem_accepted ..).mp (mem_inter.mp hx).2))
      have he := hits (by rw [ye]; exact Nat.le_mul_of_pos_left _ (by decide))
      rw [ze,card_empty,Nat.cast_zero] at he
      exact (show 0 < c*d/(m+3:ℝ)*z.card by have : 0 < z.card := hz.card_pos; positivity).not_ge he
    have ht' : (k:ℝ)*m < T+2*(m:ℝ) := by exact_mod_cast ht
    refine ⟨ht,?_⟩
    linarith only [ht',mul_le_mul_of_nonneg_left h.cost (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) m),Nat.cast_nonneg (α:=ℝ) T]
  intro w T Seed _ P hw _ yes no
  let Q : RandomBP m w Seed := {P with code := fun s => freeze (P.code s)}
  have eQ (x) : Q.prob T x = probBy P T x := by
    simp only [RandomBP.prob,probBy,Q,flag,freeze_by,mul_ite,mul_one,mul_zero]
  have sep : Q.Separates T y z (1/3) := by
    constructor
    · intro x hx; rw [eQ]; linarith [yes x hx]
    · intro x hx; rw [eQ]; exact no x hx
  obtain ⟨s,_,_⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ s, P.law s ≠ 0 by rw [P.total]; norm_num)
  have wp := Nat.zero_lt_of_lt (P.code s).start.isLt
  obtain ⟨R,sep'⟩ := Q.amplify hm wp sep (repetitions k)
  have ht : k*m < 2*repetitions k*(T+1)+2*m := by
    by_contra! ht
    have hit (u) := transfer (R.code u) large ht (room hw)
    obtain ⟨hy,hz,_⟩ := hit (fun _ => s)
    have he := transfer_error R (a:=c*d/(m+3:ℝ)) (by positivity) hy hz sep'
      (fun u => (hit u).2.2)
    exact (tiny_error hm h.hk hc hck bd).not_ge he
  have ht' : (k:ℝ)*m < 2*repetitions k*((T:ℝ)+1)+2*m := by exact_mod_cast ht
  have hr : (repetitions k:ℝ) ≤ order k := by exact_mod_cast (order_bounds h.hk).2.2.1
  have v := (RandomizedDivisorBounds.room h.hk hs hm hl).1
  have t : (m:ℝ)*k ≤ 1000 * log k * T := by
    linarith only [ht',mul_le_mul_of_nonneg_right (repetition_bounds h.hk).2.2
      (Nat.cast_nonneg (α:=ℝ) T), mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) m),
      hr,v.hm_small.1,Nat.cast_nonneg (α:=ℝ) m]
  have hp : 0 < logb 2 L := by linarith [h.hlog]
  have es : (m:ℝ)*√L/(logb 2 L * √(logb 2 L)) = m*√(L/logb 2 L)/logb 2 L := by
    rw [Real.sqrt_div (by linarith [h.hl])]; field_simp
  rw [es,div_le_iff₀ (by norm_num),div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left h.cost (Nat.cast_nonneg (α:=ℝ) m),t,
    mul_le_mul_of_nonneg_right h.logs (Nat.cast_nonneg (α:=ℝ) T),
    mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) T)]

theorem uniform_envelope (tr : ClassTransfer) :
    ∃ (A C : ℕ) (L₀ : ℝ), 100 ≤ A ∧ 0 < C ∧
      ∀ᶠ m : ℕ in atTop, ∀ S : ℝ, 1 ≤ S → L₀ ≤ logb 2 (m/S) →
        Envelope A C m S (logb 2 (m/S)) := by
  obtain ⟨A,C,c,hA,hC,hc,trans⟩ := tr
  obtain ⟨L₀,h₀⟩ := eventually_atTop.mp
    (envelope_choice (max (exp A) ((10^10*(A:ℝ)^2+1)/c)))
  refine ⟨A,C,L₀,hA,hC,?_⟩
  filter_upwards [trans,eventually_gt_atTop 0] with m ht hm S hs hl
  obtain ⟨hb,h⟩ := h₀ _ hl
  have ha := (le_max_left _ _).trans hb
  have he := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hb)
  apply at_scale hm hA hc hs rfl h _ _ (fun P => ht P h.hk)
  · simpa using log_le_log (exp_pos _) ha
  · linarith

def FixedEnvelope := ∃ (A C : ℕ), 100 ≤ A ∧ 0 < C ∧ ∀ S : ℕ → ℝ,
    (∀ᶠ m in atTop, 1 ≤ S m) → Tendsto (fun m => S m / (m:ℝ)) atTop (𝓝 0) →
    ∀ᶠ m in atTop, Envelope A C m (S m) (logb 2 (m/S m))

/-- An arbitrary sublinear space envelope. The constants A,C precede
the envelope, and the promise depends only on m and the envelope. -/
theorem fixed_envelope (tr : ClassTransfer) : FixedEnvelope := by
  obtain ⟨A,C,L₀,hA,hC,h⟩ := uniform_envelope tr
  refine ⟨A,C,hA,hC,?_⟩
  intro S hs ho
  have hx : Tendsto (fun m : ℕ => (m:ℝ)/S m) atTop atTop := by
    have hp : ∀ᶠ m : ℕ in atTop, 0 < S m / (m:ℝ) := by
      filter_upwards [hs,eventually_gt_atTop 0] with m hS hm
      exact div_pos (by linarith) (by positivity)
    simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ho,hp⟩)
  have he := (tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp hx
  filter_upwards [h,hs,he.eventually (eventually_ge_atTop L₀)] with m hm hS hL
  exact hm _ hS hL

/-- For n = m+3 and S = n^(1-ε), give both sides of the Θ bound on d,
the O(log log n) bound on b and the time lower bound, all for one k. -/
def PowerEnvelope := ∃ (A C : ℕ), 100 ≤ A ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ᶠ m : ℕ in atTop,
    let n := (m:ℝ)+3
    let S := n^(1-ε)
    let k := envelopeIndex (logb 2 (m/S))
    let d := bits A m k
    let b := cap C k
    n ≤ 2*10^8*(A:ℝ)^2*d*logb 2 n ∧
    ε*d*logb 2 n ≤ 2*10^14*n ∧
    (b:ℝ) ≤ (2*C+1)*logb 2 (logb 2 n) ∧
    ∀ {w T : ℕ} (P : BP m w), (w:ℝ) ≤ 2^S → SeparatesNarrow P T d b →
      √(ε/2)*n*√(logb 2 n/logb 2 (logb 2 n))/(2*10^7) ≤ T

theorem power_envelope (tr : ClassTransfer) : PowerEnvelope := by
  obtain ⟨A,C,L₀,hA,hC,h⟩ := uniform_envelope tr
  refine ⟨A,C,hA,hC,?_⟩
  intro ε hp he
  have ht := (tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h,eventually_ge_atTop 3,ht.eventually (eventually_ge_atTop
    (2*(max 1 L₀)/ε))] with m hm h3 hlarge
  intro n S k d b
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast h3
  have mp : 0 < (m:ℝ) := by linarith
  have np : 1 ≤ n := by unfold n; linarith
  have mn : (m:ℝ) ≤ n := by unfold n; linarith
  have nm : n ≤ 2*m := by unfold n; linarith
  have hs : 1 ≤ S := Real.one_le_rpow np (by linarith)
  have logmn := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) mp mn
  have lognm := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by linarith : 0 < n) nm
  rw [logb_mul (by norm_num) mp.ne',logb_self_eq_one (by norm_num)] at lognm
  let L := logb 2 (m/S)
  have eq : L = logb 2 m - (1-ε)*logb 2 n := by
    unfold L
    rw [logb_div mp.ne' (by linarith : S ≠ 0)]
    unfold S; rw [logb_rpow_eq_mul_logb_of_pos (by linarith)]
  have he' : max 1 L₀ ≤ ε/2 * logb 2 n := by
    change 2*(max 1 L₀)/ε ≤ logb 2 m at hlarge
    linarith only [(div_le_iff₀ hp).mp (hlarge.trans logmn)]
  have low : ε/2 * logb 2 n ≤ L := by linarith [le_max_left (1:ℝ) L₀]
  have high : L ≤ logb 2 n := by
    rw [eq]; exact (sub_le_self _ (mul_nonneg (by linarith)
      (div_nonneg (log_nonneg np) (by positivity)))).trans logmn
  have E := hm S hs ((le_max_right _ _).trans (he'.trans low))
  have ll : 0 < L := by linarith [show 4 ≤ L from E.hl]
  have lg : logb 2 L ≤ logb 2 (logb 2 n) := logb_le_logb_of_le (by norm_num) ll high
  have lp : 0 < logb 2 L := by linarith [show 1 ≤ logb 2 L from E.hlog]
  refine ⟨?_,?_,E.few.trans (mul_le_mul_of_nonneg_left lg (by positivity)),?_⟩
  · have bound := E.bitsLo.trans (mul_le_mul_of_nonneg_left high
      (show 0 ≤ 10^8*(A:ℝ)^2*d by positivity))
    linarith only [bound,nm]
  · linarith only [E.bitsHi, mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) d),mn]
  intro w T P hw sep
  have rate' : √(ε/2)*√(logb 2 n/logb 2 (logb 2 n)) ≤ √(L/logb 2 L) := by
    rw [← Real.sqrt_mul (by positivity),← mul_div_assoc]
    apply Real.sqrt_le_sqrt
    exact (div_le_div_of_nonneg_right low (lp.le.trans lg)).trans
      (div_le_div_of_nonneg_left ll.le lp lg)
  have step := mul_le_mul nm rate' (by positivity) (by positivity)
  linarith only [step,(E.det P hw sep).2]

/-- For fixed linear time, k and hence b are independent of input length.
In this case d is linear in n and every separator has exponential width. -/
def LinearEnvelope := ∃ (A C : ℕ), 100 ≤ A ∧ 0 < C ∧ ∀ B : ℕ, ∃ (k : ℕ) (a : ℝ),
    8 ≤ k ∧ 0 < a ∧ ∀ᶠ m : ℕ in atTop,
      let d := bits A m k
      a*(m+3:ℝ) ≤ d ∧ (d:ℝ) ≤ m+3 ∧
      ∀ {w T : ℕ} (P : BP m w), T ≤ B*(m+3) → SeparatesNarrow P T d (cap C k) →
        (2:ℝ)^(a*(m+3:ℝ)) < w

theorem linear_envelope (tr : ClassTransfer) : LinearEnvelope := by
  obtain ⟨A,C,L₀,hA,hC,h⟩ := uniform_envelope tr
  refine ⟨A,C,hA,hC,?_⟩
  intro B
  obtain ⟨L,hL,hk,choice⟩ := ((eventually_ge_atTop (max L₀ (10^14:ℝ))).and
    (envelope_choice (2*B+2))).exists
  let k := envelopeIndex L
  let R := (2:ℝ)^L
  let D := 10^8*(A:ℝ)^2*L
  have lp : 0 < L := by linarith [choice.hl]
  have ap : 0 < A := by omega
  have rp : 0 < R := by unfold R; positivity
  have dp : 0 < D := by unfold D; positivity
  let a := min (1/(2*R)) (1/(2*D))
  refine ⟨k,a,choice.hk,by unfold a; positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 3,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with m hm h3 hr
  intro d
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast h3
  have mp : 0 < (m:ℝ) := by linarith
  have hs : 1 ≤ (m:ℝ)/R := (le_div_iff₀ rp).mpr (by rw [one_mul]; exact hr)
  have eq : logb 2 ((m:ℝ)/(m/R)) = L := by
    rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ mp.ne']
    exact logb_rpow (by norm_num) (by norm_num)
  have E := hm _ hs (eq.symm ▸ ((le_max_left _ _).trans hL))
  rw [eq] at E
  have aux (u : ℝ) (hu : 0 < u) (ha : a ≤ 1/(2*u)) : a*(m+3:ℝ) ≤ m/u := by
    rw [le_div_iff₀ (by positivity)] at ha
    rw [le_div_iff₀ hu]
    linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ (m:ℝ)+3 by positivity),hm']
  refine ⟨(aux D dp (min_le_right ..)).trans ?_,?_,?_⟩
  · rw [div_le_iff₀ dp]; unfold D; linarith only [E.bitsLo]
  · linarith only [E.bitsHi, mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hL)
      (Nat.cast_nonneg (α:=ℝ) d)]
  intro w T P ht sep
  by_contra! hw
  have hw' := hw.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (aux R rp (min_le_left ..)))
  have hT := (E.det P hw' sep).1
  have hk' : 2*B+2 ≤ k := by exact_mod_cast hk
  have hnm : m+3 ≤ 2*m := by omega
  change k*m < T+2*m at hT
  nlinarith only [hT,ht,Nat.mul_le_mul_left B hnm,Nat.mul_le_mul_right m hk']

#print axioms fixed_envelope
#print axioms power_envelope
#print axioms linear_envelope
end LeastPrimeBitBounds.Narrow
