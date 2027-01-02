module

public import SignedGateTable
public import FrameTest
public import SignedCalibration
public import SignedGaussianTransfer

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedFiniteAssembly
open Real Set SignedTangent SignedGaussianTransfer SignedGate SignedGaussianFinite
  SignedRegularMoments SignedRegularShape

/-! Product and deviation bounds shared by the frame rows. Here `M` is
an arbitrary real lower bound for the dimension, `k` a lower bound for K. -/

structure Bounds (n : ℕ) (K T M k : ℝ) : Prop extends Root n K T where
  size : 200 ≤ M
  dim_le : M ≤ n
  start_le : 6 ≤ k
  level_le : k ≤ K

def scale (M : ℝ) := 1-1/M
def prod (M k : ℝ) := (scale M)^2*k/(k+1+1/M)
def beta (M k : ℝ) := 1/(2-1/(scale M*prod M k))
def coeffA (M k : ℝ) := 1/((1-2*(1/M))*(k/2))
def coeffB (M k : ℝ) := k/(k/2*(M-2))

variable {n : ℕ} {K T M k : ℝ}
local notation "N" => (n:ℝ)
local notation "H₀" => H N T
local notation "L₀" => L N T
local notation "C₀" => C N T
local notation "d₀" => d n K
local notation "α₀" => α n
local notation "v₀" => V n K T
local notation "θ₀" => θ n K T

namespace Bounds
variable (g : Bounds n K T M k)
include g

lemma mpos : 0 < M := by linarith [g.size]
lemma kp : 0 < k := by linarith [g.start_le]
lemma Kp : 0 < K := by linarith [g.lower]
lemma hn : 3 < N := by linarith [g.dim]
lemma rho : 1/N ≤ 1/M := one_div_le_one_div_of_le g.mpos g.dim_le
lemma rho_le : 1/M ≤ 1/200 := one_div_le_one_div_of_le (by norm_num) g.size
lemma rho_pos : 0 < 1/M := one_div_pos.mpr g.mpos
lemma scale_lo : 0.99 ≤ scale M := by unfold scale; linarith [g.rho_le]
lemma scale_pos : 0 < scale M := by linarith [g.scale_lo]
lemma scale_hi : scale M ≤ α₀ := by
  rw [α,sub_div,div_self g.npos.ne']
  exact sub_le_sub_left g.rho _
lemma Hpos : 0 < H₀ := H_pos g.hn g.level
lemma Lpos : 0 < L₀ := L_pos g.hn g.level
lemma Cpos : 0 < C₀ := C_pos g.hn g.level
lemma d_le : d₀ ≤ 1 := (div_le_one g.ppos).mpr (by linarith [g.lower])
lemma prob : 0 < SignedPerpLaw.tail n (T/√N) := by
  have hi : T/√N ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [show 0 < T/√N from g.tpos],g.tlt⟩
  have hm : 2 < N-1 := by linarith [g.hn]
  rw [SignedPerpLaw.tail,max_eq_right hi.1.le,min_eq_right hi.2.le]
  exact div_pos (q_pos zero_lt_one hm (by simpa [band] using hi)) (SignedPerpLaw.normalizer hm)

lemma mean_lower : α₀*K*T/(K-1) ≤ H₀ := by
  have hn := g.npos
  have hm := g.ppos
  have hk := g.kpos
  have hp : 0 < R N N T := div_pos (q_pos hn (by linarith [g.hn]) g.level)
    (J_pos hn (by linarith [g.hn]) g.level)
  apply le_of_mul_le_mul_right _ hp
  refine le_trans ?_ (tilted_order g.hn g.level)
  rw [div_mul_eq_mul_div,mul_assoc α₀ K,mul_assoc α₀,root_eq g.hn g.level g.root,α]
  field_simp
  exact le_rfl

lemma root_floor : (K-1)^2 ≤ T^2*(K+1+1/M) := by
  have := g.Kp
  have := g.rho_pos
  exact (div_le_iff₀ (by positivity)).mp (SignedCalibration.threshold_floor
    g.hn (by linarith [g.lower]) le_rfl g.upper g.level g.root g.rho)

lemma prod_le : prod M k ≤ H₀*L₀ := by
  have ha := g.apos
  have hk := g.kpos
  have hK := g.Kp
  have hu := g.kp
  have hr := g.rho_pos
  have hs := g.scale_pos
  have ht := g.start
  have hf : k/(k+1+1/M) ≤ K/(K+1+1/M) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [g.level_le,mul_le_mul_of_nonneg_right g.level_le hr.le]
  rw [prod,mul_div_assoc]
  refine le_trans (mul_le_mul (pow_le_pow_left₀ hs.le g.scale_hi 2) hf
    (by positivity) (sq_nonneg _)) ?_
  have hsq := pow_le_pow_left₀ (by positivity) g.mean_lower 2
  have hid : H₀*L₀ = H₀^2/K := by rw [g.root]; field_simp
  rw [hid]
  refine le_trans ?_ (div_le_div_of_nonneg_right hsq hK.le)
  field_simp
  rw [mul_comm _ (T^2)]
  exact g.root_floor

lemma prod_pos : 0 < prod M k := by
  have := g.scale_pos
  have := g.kp
  have := g.rho_pos
  unfold prod
  positivity

lemma prod_range : 1/2 < scale M*prod M k ∧ scale M*prod M k ≤ 1 := by
  have hk := g.kp
  have hr := g.rho_pos
  have hs := g.scale_pos
  have h₁ : 0.7 ≤ k/(k+1+1/M) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [g.rho_le,g.start_le]
  have h₂ : k/(k+1+1/M) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h₃ := g.scale_hi.trans g.ale
  rw [prod,mul_div_assoc,← mul_assoc,← pow_succ']
  constructor
  · exact lt_of_lt_of_le (by norm_num : (1:ℝ)/2 < 0.99^3*0.7)
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) g.scale_lo 3) h₁ (by norm_num) (by positivity))
  exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hs.le h₃)).trans h₂

lemma denom : 0 < 2-1/(scale M*prod M k) := by
  rw [sub_pos,div_lt_iff₀ (mul_pos g.scale_pos g.prod_pos)]
  linarith only [g.prod_range.1]

lemma beta_ge : 1 ≤ beta M k := by
  rw [beta,le_div_iff₀ g.denom,one_mul]
  linarith only [(one_le_div (mul_pos g.scale_pos g.prod_pos)).mpr g.prod_range.2]

lemma product : N/(N-1) ≤ (2-1/beta M k)*H₀*L₀ := by
  have hn := g.npos
  have hm := g.ppos
  have hs := g.scale_pos
  have hp := g.prod_pos
  rw [beta,one_div_one_div,sub_sub_cancel,mul_assoc,one_div,← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  refine le_trans ?_ g.prod_le
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g.scale_hi hp.le)
    (div_pos hn hm).le
  refine he.trans (le_of_eq ?_)
  unfold α
  field_simp

lemma mass_price : α₀*K ≤ d₀*C₀*H₀*L₀*v₀ := by
  have hn := g.npos
  have hm := g.ppos
  have hk := g.kpos
  have ht := g.start
  have hv := g.vpos
  have he : (K-1)*(θ₀*c n T) = d₀*v₀*T^2 := by
    have hh : (K-1)*θ₀*ell n T = d₀*v₀ := by
      rw [g.e_formula,θ,W,α,d]
      field_simp
    rw [ell,← mul_div_assoc,div_eq_iff (sq_pos_of_pos ht).ne'] at hh
    simpa only [mul_assoc] using hh
  have hc : N*(K-1)/(N-1)-T^2 = θ₀*c n T := by
    have hb := g.c_balance
    unfold d at hb
    field_simp at hb ⊢
    linarith only [hb]
  have hr := root_C g.hn g.level g.root
  rw [hc] at hr
  have h₁ : C₀*L₀*d₀*v₀*T = K-1 := by
    apply mul_right_cancel₀ ht.ne'
    linear_combination (K-1)*hr - C₀*L₀*he
  apply le_of_mul_le_mul_right _ ht
  have h₂ := (div_le_iff₀ hk).mp g.mean_lower
  linarith only [h₂,congrArg (fun y => H₀*y) h₁]

lemma price : α₀*K/2 ≤ d₀*C₀*H₀*L₀ := by
  have hd := g.dpos
  have hc := g.Cpos
  have hh := g.Hpos
  have hl := g.Lpos
  linarith only [g.mass_price,mul_le_mul_of_nonneg_left g.V_bounds.2
    (show 0 ≤ d₀*C₀*H₀*L₀ by positivity)]

lemma price_unscaled : k/2 ≤ C₀*H₀*L₀ := by
  have hh : d₀ ≤ α₀ := by
    have hn := g.npos
    have hm := g.ppos
    rw [d,α,div_le_div_iff₀ hm hn]
    linarith only [mul_le_mul_of_nonneg_left g.lower hn.le,hn]
  apply le_of_mul_le_mul_left _ g.dpos
  have he := mul_le_mul hh g.level_le g.kp.le g.apos.le
  linarith only [he,g.price]

lemma coeffA_pos : 0 ≤ coeffA M k := by
  have := g.kp
  have : 0 < 1-2*(1/M) := by linarith [g.rho_le]
  unfold coeffA
  positivity

lemma coeffB_pos : 0 ≤ coeffB M k := by
  have := g.kp
  have : 0 < M-2 := by linarith [g.size]
  unfold coeffB
  positivity

lemma first : 1/(d₀*C₀*H₀*L₀) ≤ coeffA M k := by
  have hm : 0 < 1-2*(1/M) := by linarith [g.rho_le]
  have hh : 1-2*(1/M) ≤ α₀ := by have := g.scale_hi; unfold scale at this; linarith [g.rho_pos]
  have hk := g.kp
  apply one_div_le_one_div_of_le (by positivity)
  linarith only [g.price,mul_le_mul hh g.level_le hk.le g.apos.le]

lemma second : (K/N)/(d₀*C₀*H₀*L₀) ≤ coeffB M k := by
  have hn := g.npos
  have hk := g.kp
  have hK := g.Kp
  have ha := g.apos
  have hm : 0 < M-2 := by linarith [g.size]
  refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) g.price) ?_
  unfold coeffB α
  have := g.ppos
  field_simp
  linarith only [g.dim_le]

end Bounds

/-- Numeric assumptions for a certified finite row. The first two inputs
are polynomial moment certificates; the remaining tests only involve the
row constants and scalar regular-response functions. -/
def Regular (n : ℕ) (K : ℝ) (i : Input) : Prop :=
  let p := n-1
  ∃ S B U Q b : ℝ, Nonempty (Certificate p K (sq S) B) ∧
    Nonempty (Certificate p K (weightedSquare S (Astar p K S) Q) U) ∧
    S ∈ Icc (1:ℝ) 2 ∧ 0 < Q ∧ remainder p K S ≤ Jstar p K S*Q ∧ 0 ≤ U ∧
    0 < b ∧ b ≤ exp (-(1/2))*SignedRegularMoments.speed p K 2^2/2 ∧
    i.b.V ≤ S-√B-B/7 ∧ 1+lossB (Jstar p K S*U) b ≤
      (1+i.δ.val)*(1-sigma i.b.k*B)

/-- Only the row containing the true cap parameter is ever used. -/
def Prices (n : ℕ) (K : ℝ) : Prop :=
  ∀ (b : Box) (loss : ℕ), (b,loss) ∈ rows.zip budgets → b.N ≤ n →
    K ∈ Icc b.k b.u → Regular n K ⟨b,loss⟩

variable {i : Input} {h : i.Ready} {r : ℝ}

lemma delta_nonneg (i : Input) : 0 ≤ i.δ.val := by
  change 0 ≤ (i.loss:ℝ)/1000000/i.b.N
  positivity

lemma Regular.scores (u : Regular n K i) (hk : 1 < i.b.k) (hk' : i.b.k ≤ K) :
    SignedRegularShape.Scores (n-1) K i.δ.val := by
  obtain ⟨S,B,U,Q,b,h₂,h₃,hs,hq,hr,hu,hb,hb',_,hp⟩ := u
  exact ⟨i.b.k,S,B,U,by linarith,hk',by linarith [delta_nonneg i],h₂,
    Or.inr ⟨Q,b,h₃,hs,hq,hr,hu,hb,hb',hp⟩⟩

lemma Regular.shape (u : Regular n K i) (g : Root n K T) (hk : 7 ≤ K) : i.b.V ≤ v₀ := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (show n ≠ 0 by exact ne_of_gt (by exact_mod_cast g.npos))
  obtain ⟨S,B,_,_,_,⟨h₂⟩,_,_,_,_,_,_,_,hs,_⟩ := u
  exact hs.trans (SignedGaussianTransfer.Finite.certificate g hk h₂)

lemma cap_eq (hn : 3 < N) (e : K = capParameter n r) :
    (1-cos r^2)/(1-N⁻¹) = d₀ := by
  have hp : 0 < N := by linarith
  have hm : 0 < N-1 := by linarith
  have hx : 0 < 1-N⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  rw [e,d,capParameter]
  field_simp

lemma angle_eq (hn : 3 < N) (e : K = capParameter n r) : cos r^2 = K/N := by
  rw [e,capParameter,mul_div_cancel_left₀ _ (by linarith : N ≠ 0)]

/-- All gate inputs, including the exact threshold and missed mass, are
those of the verified table row. No covering data occur. -/
theorem of_row (hp : i.Pass h) (hb : i.b ∈ rows)
    (hn : 322 ≤ n) (htop : n ≤ 399) (hN : i.b.N ≤ n)
    (hk : 18 ≤ K) (hK : K ∈ Icc i.b.k i.b.u) (e : K = capParameter n r)
    (reg : Regular n K i) : Nonempty (FrameTest n r) := by
  have hr := Box.range (checked hb)
  have hdim : 322 ≤ N := by exact_mod_cast hn
  have hM : (i.b.N:ℝ) ≤ n := by exact_mod_cast hN
  have hmin := SignedGaussianTransfer.Finite.k_min hb
  have hkn : K < N := by
    have he : (i.b.stop:ℝ) ≤ 480 := by exact_mod_cast hr.stop
    have hu : K ≤ (i.b.stop:ℝ)/4 := hK.2
    linarith
  have hn₀ : 3 < N := by linarith
  obtain ⟨T,⟨ht,hT,he⟩,_⟩ := SignedTangent.threshold hn₀ (by linarith : 1 < K) hkn
  have g : Bounds n K T i.b.N i.b.k :=
    ⟨⟨by linarith,by linarith,hkn,hT,ht,he⟩,by exact_mod_cast hr.dim,hM,by linarith,hK.1⟩
  have hd := cap_eq hn₀ e
  have hv := reg.shape g.toRoot (by linarith)
  let test := SignedGaussianTransfer.Finite.frame g.toRoot hb hN htop hK.1 hK.2 hv
  let p := (i.band h).finite i.u.val h.hu.le
  have scores := SignedCalibration.test hp hr hdim hM hk hK ht he
    (budget := i.β.val*i.δ.val) le_rfl
  have hprice := reg.scores h.hk hK.1
  rw [e] at hprice scores he
  refine ⟨⟨p,T,SignedPerpLaw.tail n (T/√N),i.A.val,i.H.val,
    coeffA i.b.N i.b.k,coeffB i.b.N i.b.k,i.β.val,i.P.val,i.δ.val,i.R.val,
    SignedScore.missed (i.β.val*i.δ.val) i.δ.val,i.k.val,
    h.hk,?_,hT.le,ht,g.prob,hprice,rfl,g.beta_ge,g.product,he,
    g.prod_pos,?_,?_,g.price_unscaled,?_,?_,g.coeffA_pos,g.coeffB_pos,?_,hp.cost,
    ?_,g.rho,scores,hp.positive,hp.gate⟩⟩
  · rw [hd,← e]
    exact (mul_le_of_le_one_right g.kp.le g.d_le).trans hK.1
  · rw [← e]
    have hh := g.prod_le
    rw [g.root,mul_assoc,← pow_two] at hh
    exact hh
  · exact half_pos g.kp
  · rw [hd]; exact g.first
  · rw [hd,angle_eq hn₀ e]; exact g.second
  · left
    refine ⟨?_,le_rfl⟩
    rw [mul_comm i.δ.val,coeffB,← mul_div_assoc 21]
    exact le_rfl
  rw [hd]
  exact test

/-- Finite assembly: the certified row, threshold, clipping rule and
all scalar gate inputs are chosen internally. -/
theorem assemble (hn : 322 ≤ n) (htop : n ≤ 399) (hk : 18 ≤ capParameter n r)
    (ha : Available (capParameter n r) n) (u : Prices n (capParameter n r)) :
    Nonempty (FrameTest n r) := by
  obtain ⟨b,hb,hl,hu,hN⟩ := SignedGaussianFinite.select (by linarith) htop ha
  obtain ⟨loss,hm,h,hp⟩ := SignedGate.table hb
  exact of_row hp hb hn htop hN hk ⟨hl,hu⟩ rfl (u b loss hm hN ⟨hl,hu⟩)

theorem finite50 (hn : 322 ≤ n) (htop : n ≤ 399) (hk : 18 ≤ capParameter n r)
    (hu : capParameter n r ≤ 50) (u : Prices n (capParameter n r)) :
    Nonempty (FrameTest n r) :=
  assemble hn htop hk (.fixed (by decide : (50,322) ∈ joins) (by exact_mod_cast hu) hn) u

theorem finite120 (hn : 351 ≤ n) (htop : n ≤ 399) (hk : 18 ≤ capParameter n r)
    (hu : capParameter n r ≤ 120) (u : Prices n (capParameter n r)) :
    Nonempty (FrameTest n r) :=
  assemble (by omega) htop hk (.fixed (by decide : (120,351) ∈ joins) (by exact_mod_cast hu) hn) u

end SphericalCovering.SignedFiniteAssembly
