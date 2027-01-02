module

public import ChartHighPrice

@[expose] public section
namespace SphericalCovering.ChartHighTree
open ChartFixed ChartDerivBox ChartAdaptive ChartQuotient.Input ChartGaussian.TestData
open ChartHighWide ChartHighDirect ChartHighPrice
open FixedBox (nat ratio point)

/-! A shared frame supplies all four channels on the high-dimensional
4096 grid. The indices of a plan are signed: an interval crossing zero
must be split, and the two children have the very same endpoint. -/

structure Frame where
  h : FixedBox
  ell : FixedBox
  mult : FixedBox
  gap : FixedBox
  ref : Four FixedBox
  mu : FixedBox
  lo : ℕ
  hi : ℕ

structure Fits (F : Frame) (I : Hull) (μ : Enclosure) (t₀ t₁ : ℝ) : Prop where
  h : Spans F.h I.h
  ell : Spans F.ell I.ell
  mult : Spans F.mult I.mult
  gap : F.gap.Contains I.gap.hi
  positive : 0 < I.gap.hi
  ref : Tracks F.ref (reference I)
  mu : Spans F.mu μ
  lo : grid 4096 F.lo ≤ t₀
  hi : t₁ ≤ grid 4096 F.hi

inductive Method where
  | tangent
  | quadratic
  | right (z : ℤ)

inductive Plan : ℤ → ℤ → Type where
  | direct {a b : ℤ} (method : Method) : Plan a b
  | deriv {a b : ℤ} (i k : ℕ) : Plan a b
  | split {a b : ℤ} (c : ℤ) (l : Plan a c) (r : Plan c b) : Plan a b

variable {n i k : ℕ} {a b z : ℤ} {F : Frame} {I : Hull} {μ : Enclosure}
  {t₀ t₁ D M e : ℝ} {ch : Channel} {d mass err : FixedBox}

noncomputable def atGrid (a : ℤ) := (a:ℝ)/4096

lemma at_nat (ha : 0 ≤ a) : atGrid a = grid 4096 a.toNat := by
  have e : (a.toNat:ℝ) = a := by exact_mod_cast Int.toNat_of_nonneg ha
  norm_num [atGrid,grid,e]

lemma at_signed (a : ℤ) : atGrid a = (a:ℝ)/(↑(4096:ℕ):ℝ) := by norm_num [atGrid]

/-- Compute the parameter band from the same regular endpoints as the
moment rows, without using a separate floating-point estimate of μ. -/
def muBox (n : ℕ) (L U : FixedBox) :=
  (nat 1).sub (((L.join U).sub (nat 1)).div ((nat n).sub (nat 1)))

lemma muBox_at {L U : FixedBox} {l u : ℝ} (hl : L.Contains l) (hu : U.Contains u) :
    Spans (muBox n L U) (band n l u) :=
  ⟨one.sub (((hl.join hu Set.right_mem_uIcc).sub one).div ((FixedBox.nat_at n).sub one)),
    one.sub (((hl.join hu Set.left_mem_uIcc).sub one).div ((FixedBox.nat_at n).sub one))⟩

def block (n : ℕ) (a b : ℤ) : Four FixedBox :=
  if b ≤ 0 then southern n 4096 a b else values n 4096 a.toNat b.toNat

def blockTest (n : ℕ) (a b : ℤ) : Bool :=
  if b ≤ 0 then southTest n 4096 a b else decide (0 ≤ a) && test n 4096 a.toNat b.toNat

lemma block_sound (h : blockTest n a b = true) :
    Certified n (atGrid a) (atGrid b) (block n a b) := by
  unfold blockTest at h
  unfold block
  split_ifs at h ⊢ with hb
  · rw [at_signed,at_signed]; exact south h
  obtain ⟨ha,h⟩ := (Bool.and_eq_true _ _).mp h
  rw [at_nat (of_decide_eq_true ha),at_nat (by omega : 0 ≤ b)]
  exact positive h

def price (n : ℕ) (F : Frame) (b : ℤ) : Method → FixedBox
  | .tangent => tangent n 4096 b F.h F.ell F.mult
  | .quadratic => quadratic n 4096 b F.h F.gap
  | .right z => excess (point z)

def priceTest (n : ℕ) (F : Frame) (a b : ℤ) : Method → Bool
  | .tangent => valid n 4096 b && (ChartHighPrice.ell n 4096 b).ok
  | .quadratic => valid n 4096 b && ChartHighWide.le (mean (n-1) 4096 b) F.h
  | .right z => valid n 4096 a && rightTest n 4096 a z F.h F.gap

lemma price_sound (s : Fits F I μ t₀ t₁) {p : Method} (h : priceTest n F a b p = true) :
    Priced n I (atGrid a) (atGrid b) (price n F b p) := by
  rw [at_signed,at_signed]
  cases p with
  | tangent =>
    obtain ⟨v,w⟩ := (Bool.and_eq_true _ _).mp h
    exact ChartHighPrice.left v w s.h s.ell s.mult
  | quadratic =>
    obtain ⟨v,w⟩ := (Bool.and_eq_true _ _).mp h
    exact left_gap v s.h.lo s.gap w s.positive
  | right z =>
    obtain ⟨v,w⟩ := (Bool.and_eq_true _ _).mp h
    exact ChartHighPrice.right v s.h.hi s.gap w

def near (n : ℕ) (F : Frame) (ch : Channel) (d : FixedBox) (a b : ℤ) (i k : ℕ) : Bool :=
  decide (0 ≤ a ∧ a ≤ b ∧ i ≤ a.toNat ∧ b.toNat ≤ i+k+1 ∧ i ≤ F.lo ∧ F.hi ≤ i+k+1 ∧
    valid n 4096 a.toNat = true ∧ accept n 4096 i k = true ∧
    charge n 4096 a.toNat (run n 4096 i k) ch F.mu F.gap F.h d = true)

lemma near_sound (s : Fits F I μ t₀ t₁) (hd : d.Contains D) (h : near n F ch d a b i k = true) :
    Tree n I μ t₀ t₁ ch D (atGrid a) (atGrid b) := by
  unfold near at h
  obtain ⟨ha,hb,hi,hj,hl,hu,v,r,w⟩ := of_decide_eq_true h
  rw [at_nat ha,at_nat (ha.trans hb)]
  exact deriv (run_sound r) (by omega) v hi hj ((grid_mono _ hl).trans s.lo)
    (s.hi.trans (grid_mono _ hu)) s.mu s.gap s.h.hi hd w

def evaluate (n : ℕ) (F : Frame) (ch : Channel) (d : FixedBox) :
    {a b : ℤ} → Plan a b → Bool
  | a,b,.direct p => blockTest n a b && priceTest n F a b p &&
      ChartHighDirect.check ch (block n a b) F.ref F.mu d (price n F b p)
  | a,b,.deriv i k => near n F ch d a b i k
  | _,_,.split _ l r => evaluate n F ch d l && evaluate n F ch d r

theorem tree (s : Fits F I μ t₀ t₁) (hd : d.Contains D) {p : Plan a b}
    (h : evaluate n F ch d p = true) : Tree n I μ t₀ t₁ ch D (atGrid a) (atGrid b) := by
  induction p with
  | direct p =>
    rw [evaluate,Bool.and_eq_true,Bool.and_eq_true] at h
    exact leaf (block_sound h.1.1) s.ref s.mu hd (price_sound s h.1.2) h.2
  | deriv i k => exact near_sound s hd h
  | split c l r hl hr =>
    rw [evaluate,Bool.and_eq_true] at h
    exact .split (hl h.1) (hr h.2)

def verify (n : ℕ) (F : Frame) (ch : Channel) (d mass err : FixedBox) (z : ℤ)
    {a : ℤ} (p : Plan a 3584) :=
  tailTest ch z F.h F.gap d mass err && evaluate n F ch d p

theorem verify_sound (s : Fits F I μ t₀ t₁) (hd : d.Contains D) (hm : mass.Contains M)
    (he : err.Contains e) {p : Plan a 3584} (h : verify n F ch d mass err z p = true) :
    ChannelTest n I μ t₀ t₁ (atGrid a) M ch e := by
  obtain ⟨t,w⟩ := (Bool.and_eq_true _ _).mp h
  apply channel s.h.hi s.gap hd hm he t
  rw [← show atGrid 3584 = 7/8 by norm_num [atGrid]]
  exact tree s hd w

/-- Each channel chooses a mesh independently; its coefficient, tail
witness and charged error are integers in trillionths. -/
structure Witness (a : ℤ) where
  coeff : ℤ
  tail : ℤ
  err : ℤ
  plan : Plan a 3584

def Witness.pass (w : Witness a) (n : ℕ) (F : Frame) (ch : Channel) (mass : FixedBox) :=
  verify n F ch (point w.coeff) mass (point w.err) w.tail w.plan

noncomputable def Witness.error (w : Witness a) := (w.err:ℝ)/FixedBox.S

theorem Witness.sound {w : Witness a} (s : Fits F I μ t₀ t₁) (hm : mass.Contains M)
    (h : w.pass n F ch mass = true) : ChannelTest n I μ t₀ t₁ (atGrid a) M ch w.error :=
  verify_sound s (FixedBox.point_at w.coeff) hm (FixedBox.point_at w.err) h

structure Mesh (a : ℤ) where
  kappa : Witness a
  line : Witness a
  transverse : Witness a
  correction : Witness a

def Mesh.pass (w : Mesh a) (n : ℕ) (F : Frame) (mass : FixedBox) :=
  w.kappa.pass n F .kappa mass && w.line.pass n F .line mass &&
    w.transverse.pass n F .transverse mass && w.correction.pass n F .correction mass

theorem Mesh.tests {w : Mesh a} {l U : ℝ} (s : Fits F I (band n l U) t₀ t₁)
    (hm : mass.Contains M) (hl : 1 ≤ l) (hu : U ≤ n) (hn : 1 < n)
    (h : w.pass n F mass = true) :
    Tests n I t₀ t₁ l U (atGrid a) M w.kappa.error w.line.error w.transverse.error w.correction.error := by
  simp only [Mesh.pass,Bool.and_eq_true] at h
  have hp : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  exact ⟨sub_nonneg.mpr ((div_le_one hp).mpr (sub_le_sub hu le_rfl)),
    sub_le_self _ (div_nonneg (sub_nonneg.mpr hl) hp.le),w.kappa.sound s hm h.1.1.1,
    w.line.sound s hm h.1.1.2,w.transverse.sound s hm h.1.2,w.correction.sound s hm h.2⟩

def sampleFrame : Frame :=
  ⟨(ratio 5139 10000).join (ratio 5146 10000),(ratio 18 1000).join (ratio 19 1000),
    (nat 1900).join (nat 2100),ratio 141 10000,
    ⟨(ratio 5138 10000).join (ratio 5145 10000),(ratio 18 1000).join (ratio 19 1000),
      (nat 0).join (ratio 1 1000),(nat 0).join (ratio 1 1000)⟩,
    (ratio 7 10).join (ratio 78 100),2048,2050⟩

set_option maxRecDepth 20000 in
theorem sample_leaves :
    evaluate 101 sampleFrame .line (ratio 1 10) (a := -2816) (b := -2560) (.direct .tangent) = true ∧
    evaluate 101 sampleFrame .line (ratio 1 10) (a := -128) (b := 0) (.direct .tangent) = true ∧
    evaluate 101 sampleFrame .line (ratio 1 10) (a := 1024) (b := 1032) (.direct .quadratic) = true ∧
    evaluate 101 sampleFrame .transverse (ratio 4 100) (a := 2048) (b := 2049) (.deriv 2048 1) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem sample_tail : verify 101 sampleFrame .line (ratio 1 10) (ratio 1 100) (ratio 11 1000)
    17000000000000 (a := 3328)
    (.split 3456 (.direct (.right 12000000000000)) (.direct (.right 13000000000000))) = true := by
  decide +kernel

/-- A continuous signed mesh: southern, equator, positive, derivative,
and right-hand blocks, with a separate exponential tail test. -/
def samplePlan : Plan (-2048) 3584 :=
  .split (-1792) (.direct .tangent) <| .split (-1536) (.direct .tangent) <|
  .split (-1280) (.direct .tangent) <| .split (-1024) (.direct .tangent) <|
  .split (-768) (.direct .tangent) <| .split (-512) (.direct .tangent) <|
  .split (-256) (.direct .tangent) <| .split 0 (.direct .tangent) <|
  .split 256 (.direct .quadratic) <| .split 512 (.direct .quadratic) <|
  .split 768 (.direct .quadratic) <| .split 1024 (.direct .quadratic) <|
  .split 1280 (.direct .quadratic) <| .split 1536 (.direct .quadratic) <|
  .split 1792 (.direct .quadratic) <| .split 1984 (.direct .quadratic) <|
  .split 2047 (.direct .quadratic) <| .split 2056 (.deriv 2047 8) <|
  .split 2112 (.direct (.right 70000000000)) <|
  .split 2304 (.direct (.right 900000000000)) <|
  .split 2560 (.direct (.right 3000000000000)) <|
  .split 2816 (.direct (.right 6000000000000)) <|
  .split 3072 (.direct (.right 10000000000000)) <|
  .split 3328 (.direct (.right 14000000000000)) (.direct (.right 18000000000000))

set_option maxRecDepth 20000 in
theorem sample_complete : verify 101 sampleFrame .line (ratio 1 2) (ratio 1 100) (ratio 51 1000)
    22000000000000 samplePlan = true := by
  decide +kernel

end SphericalCovering.ChartHighTree
