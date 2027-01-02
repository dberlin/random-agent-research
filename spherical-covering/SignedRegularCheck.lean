module

public import SignedRegularBudget
public import SignedRegularTransfer
public import SignedCertificate
public import SignedFiniteAssembly

@[expose] public section
namespace SphericalCovering.SignedRegularBoxes
open SignedRegularShape SignedRegularMoments SignedProductMoments SignedProductGrid FixedBox
open Real Set SignedGate SignedFiniteAssembly

variable (load : ∀ j, Block j)

def guards (i : Input) (b : Window) (x : Product) (y : Raised) :=
  let s := clamp x.s
  let t := rates b s
  let d := normBox b s
  let q := quadratic b s
  let j := x.reb + (t.third*y.cubic-q*y.quartic)
  let B := budgetBox b d x.m x.reb 12
  let U := budgetBox b d x.m j 15
  let f := refBox b
  let σ := 3/(8*(FixedBox.nat i.b.first / 4).sq)
  let δ := FixedBox.nat i.loss / 1000000 / FixedBox.nat i.b.N
  let a := FixedBox.nat i.b.v / 100000000
  positive d && positive B && positive U && positive f &&
    less a (s-B.sqrt-B/7) &&
    less (1+lossBox (t.second*U) f) ((1+δ)*(1-σ*B))

def pass (i : Input) :=
  let b := window i.b
  let s₁ := round load b initial
  let s₂ := round load b s₁
  let x := sample load b s₂
  let s₃ := clamp x.s
  (arg b initial).ok && (arg b s₁).ok && (arg b s₂).ok && (arg b s₃).ok &&
    guards i b x (higher load b s₃)

variable {p : ℕ} {K m : ℝ} {b : Window} {i : Input} {x : Product} {y : Raised}
local notation "M" => SignedProductMoments.S p K m
local notation "F" => field p K m
local notation "P" => (p:ℝ)
local notation "J" => -diff (1/P) M F
local notation "Q" => coeff p K M
local notation "A₀" => Astar p K M
local notation "L" => normal p K m
local notation "C" => J + (A₀*SignedProductMoments.raised (1/P) M F 3 - Q*SignedProductMoments.raised (1/P) M F 4)
local notation "B₀" => budget P L (F 2 0) J 12
local notation "U₀" => budget P L (F 2 0) C 15

private lemma guard_sound (h : Law p K m) (hp : 321 ≤ p) (hw : 5 ≤ w p K)
    (hb : Mem b p K) (hx : x.Mem p K m) (hy : y.Mem p K m) (he : guards i b x y) :
    Regular (p+1) K i := by
  simp only [guards,Bool.and_eq_true] at he
  obtain ⟨⟨⟨⟨⟨hd,hB⟩,hU⟩,hf⟩,hv⟩,hcost⟩ := he
  have hs := clamp_mem h hx.s
  have ht := rates_mem h hb hs
  have hn := norm_mem h hb hs
  have hq := coeff_mem h hb hs
  have hj := hx.reb.add ((ht.third.mul hy.cubic).sub (hq.mul hy.quartic))
  have h₁₅ : (15:FixedBox).Contains 15 := by simpa only [Nat.cast_ofNat] using! nat_at 15
  have hbb := budget_mem hb hn hx.m₂ hx.reb twelve_mem
  have huu := budget_mem hb hn hx.m₂ hj h₁₅
  have hff := ref_mem h hb
  have hD := pos_of_mem hn hd
  have hB₀ : 0 < B₀ := pos_of_mem hbb hB
  have hU₀ : 0 < U₀ := pos_of_mem huu hU
  have hf₀ := pos_of_mem hff hf
  have hm := zero_lt_one.trans_le h.S_bounds.1
  have hg := Jstar_pos h.toRange hm
  have ha := Astar_pos h.toRange hm
  have hQQ : 4*A₀^2/3 ≤ Q := le_max_right _ _
  have hQQ' : 0 < Q := lt_of_lt_of_le (by positivity) hQQ
  have hrem : remainder p K M ≤ Jstar p K M*Q := by
    rw [mul_comm]
    exact (div_le_iff₀ hg).mp (le_max_left _ _)
  have hpp : 199 ≤ P := by exact_mod_cast (show 199 ≤ p by omega)
  have ht₁ := budget_strict (by norm_num : (0:ℝ) < 12) (by linarith only [hpp]) hD hB₀
  have ht₂ := budget_strict (by norm_num : (0:ℝ) < 15) (by linarith only [hpp]) hD hU₀
  have sqb := h.square_lt hpp hw hB₀.le (by
    apply lt_of_eq_of_lt _ ht₁
    ring)
  have wtb := h.weighted_lt hpp hw (Or.inr ⟨ha,hQQ,rfl⟩) hU₀.le (by
    apply lt_of_eq_of_lt _ ht₂
    ring)
  unfold Regular
  simp only [Nat.add_sub_cancel]
  refine ⟨M,B₀,U₀,Q,refValue p K,Certificate.of_lt h.toRange (sq_cont M) sqb,
    Certificate.of_lt h.toRange (weightedSquare_cont _ _ _).continuousOn wtb,
    h.S_bounds,hQQ',hrem,hU₀.le,hf₀,le_rfl,?_,?_⟩
  · have ha' : (FixedBox.nat i.b.v / 100000000).Contains i.b.V := by
      have h₈ : (100000000:FixedBox).Contains 100000000 := by
        simpa only [Nat.cast_ofNat] using! nat_at 100000000
      exact (nat_at i.b.v).div h₈
    exact (lt_of_mem ha' ((hs.sub hbb.sqrt).sub (hbb.div seven_mem)) hv).le
  · have h₈ : (8:FixedBox).Contains 8 := by simpa only [Nat.cast_ofNat] using! nat_at 8
    have hσ := three_mem.div (h₈.mul i.k.mem.sq)
    exact (lt_of_mem (one_mem.add (loss_mem (ht.second.mul huu) hff))
      ((one_mem.add i.δ.mem).mul (one_mem.sub (hσ.mul hbb))) hcost).le

theorem sound (hp : 321 ≤ p) (hu : p ≤ 398) (hk : 18 ≤ K) (hkn : K < ↑(p+1:ℕ))
    (hl : i.b.N ≤ p+1) (hi : K ∈ Icc i.b.k i.b.u) (he : pass load i) : Regular (p+1) K i := by
  obtain ⟨m,h⟩ := exists_law (p := p) (K := K)
    ⟨by exact_mod_cast (show 3 < p+1 by omega),by linarith,hkn⟩
  have hw : 5 ≤ w p K := by
    have hd : AngularLoss.regularD (p+1:ℕ) K ≤ 1 := by
      rw [AngularLoss.regularD,div_le_iff₀ (by linarith)]
      linarith
    rw [w,le_div_iff₀ h.hd]
    linarith
  have hb := window_mem h hl hu hi
  simp only [pass,Bool.and_eq_true] at he
  obtain ⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,hg⟩ := he
  have x₀ := sample_mem load h hp hu hb (initial_mem h) h₀
  have x₁ := sample_mem load h hp hu hb (clamp_mem h x₀.s) h₁
  have x₂ := sample_mem load h hp hu hb (clamp_mem h x₁.s) h₂
  have x₃ := higher_mem load h hp hu hb (clamp_mem h x₂.s) h₃
  exact guard_sound h hp hw hb x₂ x₃ hg

end SphericalCovering.SignedRegularBoxes
