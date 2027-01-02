module

public import SignedRegularTaylor
public import SignedProductGrid
public import SignedGate

@[expose] public section
namespace SphericalCovering.SignedRegularBoxes
open SignedRegularShape SignedProductMoments SignedRegularMoments SignedProductGrid Real FixedBox
open SignedGate (Input)

/-- Both numerator and denominator in the rebate contain 1/p. Pull the
leading term out before interval division to retain this cancellation. -/
noncomputable def budget (p d M j a : ℝ) := (M+(a*M-j)/(p-a))/d/p

lemma budget_strict {p d M j a : ℝ} (ha : 0 < a) (hp : a < p) (hd : 0 < d)
    (hc : 0 < budget p d M j a) : M-j/p < p*d*exp (-a/p)*budget p d M j a := by
  have hp' := ha.trans hp
  have he := Real.add_one_lt_exp (show -a/p ≠ 0 by exact div_ne_zero (neg_ne_zero.mpr ha.ne') hp'.ne')
  have h₁ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left he (mul_pos hp' hd)) hc
  apply lt_of_eq_of_lt _ h₁
  unfold budget
  have := sub_pos.mpr hp
  field_simp
  ring

variable {p : ℕ} {K m : ℝ} {b : Window} {s : FixedBox}

def normBox (w : Window) (u : FixedBox) :=
  let t := tilt w u
  (1/(1+t*(u-1)).sqrt-(9/4)/w.p)/(1-t/2).sqrt

noncomputable def normal (p : ℕ) (K m : ℝ) :=
  (1/√(1+τ K m*(SignedProductMoments.S p K m-1))-2.25/p)/√(1-τ K m/2)

lemma norm_mem (h : Law p K m) (hb : Mem b p K) (hs : s.Contains (SignedProductMoments.S p K m)) :
    (normBox b s).Contains (normal p K m) := by
  have ht := tilt_mem h hb hs
  have he : ((9:FixedBox)/4).Contains 2.25 := by
    have hn : (9:FixedBox).Contains 9 := by simpa only [Nat.cast_ofNat] using! nat_at 9
    rw [show (2.25:ℝ) = 9/4 by norm_num]
    exact hn.div four_mem
  exact ((one_mem.div (one_mem.add (ht.mul (hs.sub one_mem))).sqrt).sub (he.div hb.dim)).div
    (one_mem.sub (ht.div two_mem)).sqrt

def budgetBox (w : Window) (d M j a : FixedBox) :=
  (M+(a*M-j)/(w.p-a))/d/w.p

lemma budget_mem {d M j a : ℝ} {d' M' j' a' : FixedBox} (hb : Mem b p K) (hd : d'.Contains d)
    (hM : M'.Contains M) (hj : j'.Contains j) (ha : a'.Contains a) :
    (budgetBox b d' M' j' a').Contains (budget p d M j a) :=
  ((hM.add (((ha.mul hM).sub hj).div (hb.dim.sub ha))).div hd).div hb.dim

def quadratic (w : Window) (u : FixedBox) :=
  let r := rates w u
  (remBox w u/r.second).max (4*r.third.sq/3)

noncomputable def coeff (p : ℕ) (K v : ℝ) :=
  max (remainder p K v / Jstar p K v) (4*Astar p K v^2/3)

lemma coeff_mem (h : Law p K m) (hb : Mem b p K) {v : ℝ} (hs : s.Contains v) :
    (quadratic b s).Contains (coeff p K v) := by
  have hr := rates_mem h hb hs
  exact ((rem_mem h hb hs).div hr.second).max ((four_mem.mul hr.third.sq).div three_mem)

def lossBox (l c : FixedBox) := l + ((13/20)*l).sq/(4*c)

lemma loss_mem {v t : ℝ} {l c : FixedBox} (hl : l.Contains v) (hc : c.Contains t) :
    (lossBox l c).Contains (lossB v t) := by
  have h₁ : (13:FixedBox).Contains 13 := by simpa only [Nat.cast_ofNat] using! nat_at 13
  have h₂ : (20:FixedBox).Contains 20 := by simpa only [Nat.cast_ofNat] using! nat_at 20
  unfold lossB
  rw [show (0.65:ℝ) = 13/20 by norm_num]
  exact hl.add ((((h₁.div h₂).mul hl).sq).div (four_mem.mul hc))

def refBox (w : Window) := ((0-1/2:FixedBox).exp * (rates w 2).g.sq)/2

noncomputable def refValue (p : ℕ) (K : ℝ) :=
  exp (-(1/2))*SignedRegularMoments.speed p K 2^2/2

lemma ref_mem (h : Law p K m) (hb : Mem b p K) : (refBox b).Contains (refValue p K) := by
  have h₀ : (0:FixedBox).Contains 0 := by simpa only [Nat.cast_zero] using! nat_at 0
  have hh := h₀.sub (one_mem.div two_mem)
  rw [zero_sub] at hh
  exact (hh.exp.mul (rates_mem h hb two_mem).speed.sq).div two_mem

def positive (a : FixedBox) := a.ok && decide (0 < a.lo)

def less (a b : FixedBox) := a.ok && b.ok && decide (a.hi < b.lo)

lemma pos_of_mem {v : ℝ} (hs : s.Contains v) (he : positive s) : 0 < v := by
  simp only [positive,Bool.and_eq_true,decide_eq_true_eq] at he
  exact lt_of_lt_of_le (div_pos (by exact_mod_cast he.2) (by norm_num [FixedBox.S])) (hs he.1).1

lemma lt_of_mem {u : FixedBox} {v t : ℝ} (hs : s.Contains v) (hu : u.Contains t)
    (he : less s u) : v < t :=
  SignedGate.Bound.strict (x := ⟨v,s,hs⟩) (y := ⟨t,u,hu⟩) he

variable (load : ∀ j, Block j)

def sample (w : Window) (u : FixedBox) :=
  let z := arg w u
  productVia load (first z 60000) (last z 60000)

def higher (w : Window) (u : FixedBox) :=
  let z := arg w u
  raisedVia load (first z 3333) (last z 3333)

def round (w : Window) (u : FixedBox) := clamp (sample load w u).s

lemma sample_mem (h : Law p K m) (hp : 321 ≤ p) (hu : p ≤ 398) (hb : Mem b p K)
    (hs : s.Contains (SignedProductMoments.S p K m)) (he : (arg b s).ok = true) :
    (sample load b s).Mem p K m :=
  productVia_mem load h hp hu (cells (by decide) (arg_mem hb hs) he h.z_pos.le)

lemma higher_mem (h : Law p K m) (hp : 321 ≤ p) (hu : p ≤ 398) (hb : Mem b p K)
    (hs : s.Contains (SignedProductMoments.S p K m)) (he : (arg b s).ok = true) :
    (higher load b s).Mem p K m :=
  raisedVia_mem load h hp hu (cells (by decide) (arg_mem hb hs) he h.z_pos.le)

end SphericalCovering.SignedRegularBoxes
