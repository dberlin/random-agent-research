module

public import ChartHighDirect

@[expose] public section
namespace SphericalCovering.ChartHighPrice
open ChartFixed ChartDerivBox ChartAdaptive ChartQuotient.Input ChartGaussian.TestData
open ChartHighWide ChartEndpoint ChartConcentration ChartHighDirect
open FixedBox (nat nat_at point point_at ratio ratio_at S)

local infixl:65 " ⊞ " => FixedBox.add
local infixl:65 " ⊟ " => FixedBox.sub
local infixl:70 " ⊠ " => FixedBox.mul
local infixl:70 " ⊘ " => FixedBox.div

variable {n N : ℕ} {i j : ℤ} {l u t₀ t₁ D M e : ℝ} {I : Hull} {μ : Enclosure}
  {ch : Channel} {A R : Four FixedBox} {m d f x y g C : FixedBox}

def Priced (n : ℕ) (I : Hull) (l u : ℝ) (f : FixedBox) :=
  ∃ p : ℝ, f.Contains p ∧ Floor n I l u p

theorem leaf (v : Certified n l u A) (r : Tracks R (reference I)) (hm : Spans m μ)
    (hd : d.Contains D) (floor : Priced n I l u f)
    (pass : ChartHighDirect.check ch A R m d f = true) : Tree n I μ t₀ t₁ ch D l u := by
  obtain ⟨_,hp,h⟩ := floor
  exact direct v r hm hd hp h pass

/-! ## Left price: tangent and quadratic alternatives -/

/-- The southern means can be below a trillionth. Divide the *reciprocal*
endpoints as integers, before any rounding of the means to the grid. -/
def relative (A B : FixedBox) := (ratio B.lo A.hi).join (ratio B.hi A.lo)

lemma relative_at {A B : FixedBox} {a b : ℝ} (ha : (tight A).Contains a)
    (hb : (tight B).Contains b) (hp : 0 < (tight A).lo) (hq : 0 < (tight B).lo) :
    (relative A B).Contains (a/b) := by
  have lo := div_le_div₀ (hp.le.trans ha.1) ha.1 (hq.trans_le hb.1) hb.2
  have hi := div_le_div₀ (hp.le.trans (ha.1.trans ha.2)) ha.2 hq hb.1
  have eq (i j : ℤ) : ((i:ℝ)/S)⁻¹ / ((j:ℝ)/S)⁻¹ = (j:ℝ)/i := by
    rw [inv_div_inv,div_div_div_cancel_right₀ S_pos.ne']
  change (A.hi/(S:ℝ))⁻¹ / (B.lo/(S:ℝ))⁻¹ ≤ a/b at lo
  change a/b ≤ (A.lo/(S:ℝ))⁻¹ / (B.hi/(S:ℝ))⁻¹ at hi
  rw [eq] at lo hi
  exact (ratio_at B.lo A.hi).join (ratio_at B.hi A.lo) (Set.mem_uIcc.mpr (.inl ⟨lo,hi⟩))

def ell (n N : ℕ) (i : ℤ) :=
  mean (n-1) N i ⊟ (nat n ⊟ nat 1) ⊘ nat n ⊠ ofGrid N i ⊠
    relative (reciprocal (n-1) N i) (reciprocal n N i)

lemma ell_at (v : valid n N i = true) : (ell n N i).Contains (exitEll n ((i:ℝ)/N)) := by
  obtain ⟨q,r,hp,hq⟩ := precise v
  have h := (site v).1.inside
  have t := relative_at (q.mean h) (r.mean h) hp hq
  have a := ((pair v).1.mean h)
  have hm : (mean (n-1) N i).Contains (exitH (n-1) ((i:ℝ)/N)) := fun _ => a
  have hc := (((nat_at n).sub one).div (nat_at n)).mul (ChartFixed.grid_at N i)
  rw [exitEll,mul_sub,mul_one,show exitH (n-1) ((i:ℝ)/N) *
      (((n:ℝ)-1)/n*((i:ℝ)/N)/exitH n ((i:ℝ)/N)) =
      ((n:ℝ)-1)/n*((i:ℝ)/N)*(exitH (n-1) ((i:ℝ)/N)/exitH n ((i:ℝ)/N)) by ring]
  exact hm.sub (hc.mul t)

noncomputable def edge (n N : ℕ) (i : ℤ) : Edge :=
  ⟨exactMean (n-1) N i,exactMean n N i,box (ell n N i)⟩

lemma at_edge (v : valid n N i = true) (w : (ell n N i).ok = true) :
    (edge n N i).At n ((i:ℝ)/N) :=
  ⟨(edge_at v).mean,(edge_at v).axial,ell_at v w⟩

def tangent (n N : ℕ) (i : ℤ) (x y C : FixedBox) :=
  C ⊠ (x ⊠ ell n N i ⊟ y ⊠ mean (n-1) N i) ⊟ nat 1

theorem left (v : valid n N i = true) (w : (ell n N i).ok = true)
    (hx : Spans x I.h) (hy : Spans y I.ell) (hC : Spans C I.mult) :
    Priced n I l ((i:ℝ)/N) (tangent n N i x y C) := by
  have s := (site v).1
  have he := at_edge v w
  have h : Spans (ell n N i) (edge n N i).ell :=
    spans_of_order (he.transverse.1.trans he.transverse.2)
  have g := mean_at s (by have := (site v).2.1;omega : 0 < n-1)
  exact ⟨Edge.tangent I (edge n N i),(hC.mul ((hx.mul h).sub (hy.mul g))).lo.sub one,
    .left s.inside he (.first le_rfl)⟩

def quadratic (n N : ℕ) (i : ℤ) (x g : FixedBox) :=
  let z := x ⊟ mean (n-1) N i
  z.sq ⊘ (g ⊠ (nat 2 ⊠ g ⊞ z))

theorem left_gap (v : valid n N i = true) (hx : x.Contains I.h.lo) (hg : g.Contains I.gap.hi)
    (hz : ChartHighWide.le (mean (n-1) N i) x = true)
    (hp : 0 < I.gap.hi) : Priced n I l ((i:ℝ)/N) (quadratic n N i x g) := by
  have s := (site v).1
  have h := (mean_at s (by have := (site v).2.1;omega : 0 < n-1)).hi
  have he := le_sound h hx hz
  have hw := sub_nonneg.mpr he
  have z := hx.sub h
  refine ⟨_,z.sq.div (hg.mul ((two.mul hg).add z)),.left s.inside (edge_at v) (.second he ?_)⟩
  exact (div_mul_cancel₀ _ (mul_pos hp (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hp) hw)).ne').le

/-! ## Positive side and far tail -/

/-- Quarter the exponent before invoking the bounded exponential. This
allows a lower witness as large as 52 in the tail comparison. -/
def excess (z : FixedBox) := (z ⊘ nat 4).exp.sq.sq ⊟ nat 1 ⊟ z

lemma excess_at {z : FixedBox} {a : ℝ} (h : z.Contains a) :
    (excess z).Contains (Real.exp a-1-a) := by
  have t := (h.div (nat_at 4)).exp.sq.sq
  rw [← pow_mul,show 2*2 = (4:ℕ) by decide,← Real.exp_nat_mul] at t
  norm_num at t
  rw [show 4*(a/4) = a by ring] at t
  exact (t.sub one).sub h

def rightTest (n N : ℕ) (i z : ℤ) (x g : FixedBox) :=
  decide (0 ≤ z ∧ ChartHighWide.le (point z ⊠ g) (mean (n-1) N i ⊟ x) = true)

theorem right {z : ℤ} (v : valid n N i = true) (hx : x.Contains I.h.hi) (hg : g.Contains I.gap.hi)
    (p : rightTest n N i z x g = true) :
    Priced n I ((i:ℝ)/N) u (excess (point z)) := by
  unfold rightTest at p
  obtain ⟨hz,he⟩ := of_decide_eq_true p
  have s := (site v).1
  have h := (mean_at s (by have := (site v).2.1;omega : 0 < n-1)).lo
  exact ⟨_,excess_at (point_at z),.right s.inside (edge_at v).mean (div_nonneg
    (by exact_mod_cast hz) S_pos.le) (le_sound ((point_at z).mul hg) (h.sub hx) he) le_rfl⟩

def costBox : Channel → FixedBox
  | .line | .kappa => nat 1
  | .transverse | .correction => nat 2

lemma cost_at (ch : Channel) : (costBox ch).Contains (cost ch) := by
  cases ch <;> first | exact one | exact two

def tailTest (ch : Channel) (z : ℤ) (x g d mass err : FixedBox) :=
  decide (0 ≤ z ∧ ChartHighWide.le (point z ⊠ g) (ratio 7 8 ⊟ x) = true ∧
    ChartHighWide.le (costBox ch).sq (d.sq ⊠ excess (point z)) = true ∧
    ChartHighWide.le (nat 0) d = true ∧ ChartHighWide.le (d ⊠ mass.sqrt) err = true)

/-- At the tail there is no mesh node evaluation. The mass comparison is
made before squaring, to retain resolution for small error budgets. -/
theorem channel {z : ℤ} {mass err : FixedBox} (hx : x.Contains I.h.hi) (hg : g.Contains I.gap.hi)
    (hd : d.Contains D) (hm : mass.Contains M) (he : err.Contains e)
    (p : tailTest ch z x g d mass err = true)
    (tree : Tree n I μ t₀ t₁ ch D l (7/8)) : ChannelTest n I μ t₀ t₁ l M ch e := by
  unfold tailTest at p
  obtain ⟨hz,hz',hs,hd',he'⟩ := of_decide_eq_true p
  have hD := le_sound ChartHighWide.zero hd hd'
  have h₁ := le_sound (hd.mul hm.sqrt) he he'
  have h₂ := mul_nonneg hD (Real.sqrt_nonneg M)
  have h₃ : (ratio 7 8).Contains (7/8) := by simpa using ratio_at 7 8
  refine ⟨h₂.trans h₁,D,7/8,(z:ℝ)/S,?_,by norm_num,
    div_nonneg (by exact_mod_cast hz) S_pos.le,
    le_sound ((point_at z).mul hg) (h₃.sub hx) hz',
    le_sound (cost_at ch).sq (hd.sq.mul (excess_at (point_at z))) hs,tree⟩
  have ht := pow_le_pow_left₀ h₂ h₁ 2
  rw [mul_pow,Real.sq_sqrt'] at ht
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg D)).trans ht

set_option maxRecDepth 20000 in
theorem sample_tiny : valid 101 4096 (-2560) = true ∧ (mean 101 4096 (-2560)).lo = 0 ∧
    ChartHighWide.le (ratio 7 10) (ell 101 4096 (-2560)) = true ∧
    ChartHighWide.le (ell 101 4096 (-2560)) (ratio 9 10) = true := by
  decide +kernel

end SphericalCovering.ChartHighPrice
