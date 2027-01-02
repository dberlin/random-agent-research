module

public import ChartMesh

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartDerivBox
open Real Set ChartConcentration ChartIdent ChartExitTail ChartExitGrid ChartMesh
open ChartGaussian.TestData ChartGaussian.Envelope ChartQuotient.Input

/-! # Positive exit nodes and adaptive derivative cells

The two gaps are enclosed at the endpoints, not formed by subtracting
independent enclosures of the cosine and the conditional means. -/
variable {n N a b i j : ℕ} {r c m K D : ℝ}

lemma kc (hn : 3 < n) (hc : c ∈ Ico (0:ℝ) 1) :
    let d := 1-c*c
    let g := exitH (n-1) c-c
    dOne n c = -(dH n c*g+exitH n c*(rate n c-1)+2*c*exitH n c*g/d)/d := by
  have hd : 0 < 1-c^2 := by nlinarith [hc.1,hc.2]
  dsimp only
  rw [dOne,rate,speed_cos hn hc,riccati,excess,← sq]
  field_simp
  ring

/-- The logarithmic rate of `H/h` combines *before* multiplying by the gap. -/
lemma Lc (hn : 3 < n) (hc : c ∈ Ico (0:ℝ) 1) :
    let d := 1-c*c
    let h := exitH (n-1) c
    let H := exitH n c
    let g := h-c
    dLine n c = (H/h)/d*((n*H-((n:ℝ)-1)*h-c)*g/d+rate n c-1+2*c*g/d) := by
  have hd : 0 < 1-c^2 := by nlinarith [hc.1,hc.2]
  have hh := hc.1.trans_lt (exitH_bounds (by omega : 0 < n-1) hc).1
  dsimp only
  rw [dLine,kc hn hc,rate,speed_cos hn hc,dH]
  simp only [excess,← sq]
  field_simp
  ring

/-- Differentiate the cancelled product instead of bounding `exitSlope`. -/
lemma jc (hn : 3 < n) (hc : c ∈ Ico (0:ℝ) 1) :
    let α := 1-1/(n:ℝ)
    dTwo n c = -rate n c*(exitH n c-α*c)-exitH (n-1) c*(dH n c-α) := by
  let α := 1-1/(n:ℝ)
  have hi : c ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hc.1],hc.2⟩
  have hH := (derivatives hn hc).axial
  have hp : 0 < exitH n c := hc.1.trans_lt (exitH_bounds (by omega : 0 < n) hc).1
  have he : HasDerivAt (kappaTwo n)
      (-(rate n c*(exitH n c-α*c)+exitH (n-1) c*(dH n c-α*1))) c := by
    have hf := ((mean_deriv hn hi).fun_mul (hH.fun_sub ((hasDerivAt_id' c).const_mul α))).const_sub (1/(n:ℝ))
    apply hf.congr_of_eventuallyEq
    filter_upwards [hH.continuousAt.eventually (lt_mem_nhds hp)] with z hz
    have hz' : 0 < exitH n z := hz
    dsimp [kappaTwo,exitEll,α]
    field_simp
  exact ((derivatives hn hc).two.unique he).trans (by dsimp [α];ring)

/-! ## Signed endpoint arithmetic -/
namespace Bound

def pt (x : ℝ) : Enclosure := ⟨x,x⟩
def join (A B : Enclosure) : Enclosure := ⟨min A.lo B.lo,max A.hi B.hi⟩
def plus (A B : Enclosure) : Enclosure := ⟨A.lo+B.lo,A.hi+B.hi⟩
def minus (A B : Enclosure) : Enclosure := ⟨A.lo-B.hi,A.hi-B.lo⟩
def neg (A : Enclosure) : Enclosure := ⟨-A.hi,-A.lo⟩
def times (A B : Enclosure) : Enclosure := join (endpoint A B.lo) (endpoint A B.hi)
def quot (A B : Enclosure) : Enclosure := times A ⟨B.hi⁻¹,B.lo⁻¹⟩
def mag (A : Enclosure) := max (-A.lo) A.hi
def Covers (A B : Enclosure) := A.lo ≤ B.lo ∧ B.hi ≤ A.hi

variable {A B : Enclosure} {x y z : ℝ}
lemma point (x : ℝ) : (pt x).Contains x := ⟨le_rfl,le_rfl⟩
lemma cover (h : Covers A B) (hx : B.Contains x) : A.Contains x := ⟨h.1.trans hx.1,hx.2.trans h.2⟩
lemma left (A B : Enclosure) : Covers (join A B) A := ⟨min_le_left _ _,le_max_left _ _⟩
lemma right (A B : Enclosure) : Covers (join A B) B := ⟨min_le_right _ _,le_max_right _ _⟩
lemma between (hx : A.Contains x) (hy : B.Contains y) (hz : z ∈ Icc x y) : (join A B).Contains z :=
  ⟨(min_le_left _ _).trans (hx.1.trans hz.1),(hz.2.trans hy.2).trans (le_max_right _ _)⟩
lemma between' (hx : A.Contains x) (hy : B.Contains y) (hz : z ∈ Icc y x) : (join A B).Contains z :=
  ⟨(min_le_right _ _).trans (hy.1.trans hz.1),(hz.2.trans hx.2).trans (le_max_left _ _)⟩
lemma add (hx : A.Contains x) (hy : B.Contains y) : (plus A B).Contains (x+y) :=
  ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩
lemma sub (hx : A.Contains x) (hy : B.Contains y) : (minus A B).Contains (x-y) :=
  ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩
lemma opp (hx : A.Contains x) : (neg A).Contains (-x) := ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩
lemma mul (hx : A.Contains x) (hy : B.Contains y) : (times A B).Contains (x*y) := by
  rcases le_total 0 x with h|h
  · exact between (endpoint_mem hx _) (endpoint_mem hx _)
      ⟨mul_le_mul_of_nonneg_left hy.1 h,mul_le_mul_of_nonneg_left hy.2 h⟩
  exact between' (endpoint_mem hx _) (endpoint_mem hx _)
    ⟨mul_le_mul_of_nonpos_left hy.2 h,mul_le_mul_of_nonpos_left hy.1 h⟩
lemma divide (hx : A.Contains x) (hy : B.Contains y) (hp : 0 < B.lo) : (quot A B).Contains (x/y) := by
  rw [div_eq_mul_inv]
  exact mul hx (B := ⟨B.hi⁻¹,B.lo⁻¹⟩)
    ⟨by simpa only [one_div] using one_div_le_one_div_of_le (hp.trans_le hy.1) hy.2,
     by simpa only [one_div] using one_div_le_one_div_of_le hp hy.1⟩
lemma abs_le (hx : A.Contains x) : |x| ≤ mag A := by
  exact _root_.abs_le.mpr ⟨neg_le.mp (le_max_of_le_left (neg_le_neg hx.1)),le_max_of_le_right hx.2⟩
end Bound

open SphericalCovering.ChartDerivBox.Bound
local infixl:65 " ⊞ " => Bound.plus
local infixl:65 " ⊟ " => Bound.minus
local infixl:70 " ⊠ " => Bound.times
local infixl:70 " ⊘ " => Bound.quot

structure Four (α : Type) where
  H : α
  line : α
  k₁ : α
  k₂ : α

structure Four.At (B : Four Enclosure) (H L k j : ℝ) : Prop where
  axial : B.H.Contains H
  line : B.line.Contains L
  one : B.k₁.Contains k
  two : B.k₂.Contains j

structure Node extends Four Enclosure where
  h : Enclosure
  gap : Enclosure
  Gap : Enclosure

structure Node.At (A : Node) (n : ℕ) (c : ℝ) : Prop extends
    A.toFour.At (exitH n c) (exitL n c) (kappaOne n c) (kappaTwo n c) where
  mean : A.h.Contains (exitH (n-1) c)
  low : A.gap.Contains (exitH (n-1) c-c)
  high : A.Gap.Contains (exitH n c-c)

def grid (N a : ℕ) := (a:ℝ)/N

def mid (a b : ℕ) := (a+b)/2

def radius (N a b : ℕ) := grid N ((b-a+1)/2)

def cell (N a b : ℕ) := Icc (grid N a) (grid N b)

lemma grid_mono (N : ℕ) : Monotone (grid N) := fun _ _ h =>
  div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg N)

lemma mid_mem (hab : a ≤ b) : grid N (mid a b) ∈ cell N a b :=
  ⟨grid_mono N (by unfold mid;omega),grid_mono N (by unfold mid;omega)⟩

lemma centered (hab : a ≤ b) (hc : c ∈ cell N a b) :
    |c-grid N (mid a b)| ≤ radius N a b := by
  have hs : grid N b ≤ grid N (mid a b)+radius N a b := by
    unfold radius grid
    rw [← add_div,← Nat.cast_add]
    exact grid_mono N (by unfold mid;omega)
  have ht : grid N (mid a b) ≤ grid N a+radius N a b := by
    unfold radius grid
    rw [← add_div,← Nat.cast_add]
    exact grid_mono N (by unfold mid;omega)
  exact _root_.abs_le.mpr ⟨by linarith only [hc.1,ht],by linarith only [hc.2,hs]⟩

/-! ## Signed combinations for direct and derivative tests -/

inductive Channel
  | line | kappa | transverse | correction

namespace Channel

def value (ch : Channel) (n : ℕ) (m c : ℝ) : ℝ :=
  match ch with
  | .line => exitL n c
  | .kappa => kappaOne n c
  | .transverse => ChartMesh.transverse n m c
  | .correction => ChartMesh.correction n m c

def error (ch : Channel) (n : ℕ) (m t c : ℝ) : ℝ :=
  match ch with
  | .kappa => max (kappaOne n t-kappaOne n c) 0
  | .line => exitL n c-exitL n t
  | .transverse => ChartMesh.transverse n m c-ChartMesh.transverse n m t
  | .correction => ChartMesh.correction n m c-ChartMesh.correction n m t

def range (ch : Channel) (B : Four Enclosure) (μ : Enclosure) : Enclosure :=
  match ch with
  | .line => B.line
  | .kappa => B.k₁
  | .transverse => B.H ⊟ μ ⊠ B.line
  | .correction => B.k₂ ⊟ μ ⊠ B.k₁

def directBound (ch : Channel) (B : Four Enclosure) (I : Hull) (μ : Enclosure) : ℝ :=
  let A : Four Enclosure := ⟨B.H ⊟ I.H,B.line ⊟ I.line,B.k₁ ⊟ I.k₁,B.k₂ ⊟ I.k₂⟩
  match ch with
  | .kappa => max (-A.k₁.lo) 0
  | _ => mag (ch.range A μ)

variable {B : Four Enclosure} {I : Hull} {μ : Enclosure} {t : ℝ}

lemma direct_le (ch : Channel) (hx : I.Contains n t K) (hm : μ.Contains m)
    (hb : B.At (exitH n c) (exitL n c) (kappaOne n c) (kappaTwo n c)) :
    |ch.error n m t c| ≤ ch.directBound B I μ := by
  have hl := sub hb.line hx.line
  have hk := sub hb.one hx.k₁
  cases ch with
  | line => exact Bound.abs_le hl
  | kappa =>
    change |max (kappaOne n t-kappaOne n c) 0| ≤ max (-((B.k₁ ⊟ I.k₁).lo)) 0
    rw [abs_of_nonneg (le_max_right _ _),← neg_sub]
    exact max_le_max (neg_le_neg hk.1) le_rfl
  | transverse =>
    simp only [error,ChartMesh.transverse]
    rw [show exitH n c-m*exitL n c-(exitH n t-m*exitL n t) =
      exitH n c-exitH n t-m*(exitL n c-exitL n t) by ring]
    exact Bound.abs_le (sub (sub hb.axial hx.H) (mul hm hl))
  | correction =>
    simp only [error,ChartMesh.correction]
    rw [show kappaTwo n c-m*kappaOne n c-(kappaTwo n t-m*kappaOne n t) =
      kappaTwo n c-kappaTwo n t-m*(kappaOne n c-kappaOne n t) by ring]
    exact Bound.abs_le (sub (sub hb.two hx.k₂) (mul hm hk))

lemma error_sq (ch : Channel) : ch.error n m t c^2 ≤ (ch.value n m c-ch.value n m t)^2 := by
  cases ch with
  | kappa =>
    simp only [error,value]
    rcases le_total (kappaOne n t-kappaOne n c) 0 with h|h
    · rw [max_eq_right h,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    rw [max_eq_left h,sub_sq_comm]
  | _ => exact le_rfl

end Channel

variable {B : Four Enclosure} {I : Hull} {μ : Enclosure} {J : Set ℝ} {p : ℝ}

/-- Independent of the sign of the cell, including direct southern tests. -/
theorem direct (h : Initial n r) (ch : Channel) (hx : I.Contains n h.t K) (hm : μ.Contains m)
    (hb : ∀ c ∈ J, B.At (exitH n c) (exitL n c) (kappaOne n c) (kappaTwo n c))
    (hp : ∀ c ∈ J, p ≤ exitP h.ref c) (ht : (ch.directBound B I μ)^2 ≤ D^2*p) :
    Block h.ref (ch.error n m h.t) D J := by
  intro c hc
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (ch.direct_le hx hm (hb c hc)) 2).trans
    (ht.trans (mul_le_mul_of_nonneg_left (hp c hc) (sq_nonneg D)))

/-! ## `grp`: propagation of the endpoint hulls -/

structure Group where
  left : Node
  right : Node
  mid : Node

namespace Group
variable (G : Group)

def loc (N a b : ℕ) : Enclosure := ⟨grid N a,grid N b⟩
def denom (N a b : ℕ) := pt 1 ⊟ loc N a b ⊠ loc N a b
def h := join G.left.h G.right.h
def H := join G.left.H G.right.H
def gap := join G.left.gap G.right.gap
def Gap := join G.left.Gap G.right.Gap

def hc (n N a b : ℕ) := pt ((n:ℝ)-1) ⊠ G.h ⊠ G.gap ⊘ denom N a b
def Hc (n N a b : ℕ) := pt n ⊠ G.H ⊠ G.Gap ⊘ denom N a b

def raw (n N a b : ℕ) : Four Enclosure :=
  let d := denom N a b
  let c := loc N a b
  let α := pt (1-1/(n:ℝ))
  let hc := G.hc n N a b
  let Hc := G.Hc n N a b
  let L := G.H ⊘ G.h ⊘ d ⊠ ((pt n ⊠ G.H ⊟ pt ((n:ℝ)-1) ⊠ G.h ⊟ c) ⊠ G.gap ⊘ d ⊞
    hc ⊟ pt 1 ⊞ pt 2 ⊠ c ⊠ G.gap ⊘ d)
  let k := neg (Hc ⊠ G.gap ⊞ G.H ⊠ (hc ⊟ pt 1) ⊞ pt 2 ⊠ c ⊠ G.H ⊠ G.gap ⊘ d) ⊘ d
  let j := neg hc ⊠ (G.H ⊟ α ⊠ c) ⊟ G.h ⊠ (Hc ⊟ α)
  ⟨Hc,L,k,j⟩

def rates (n N a b : ℕ) : Four Enclosure :=
  let R := G.raw n N a b
  let v := G.hc n N a b
  ⟨R.H ⊘ v,R.line ⊘ v,R.k₁ ⊘ v,R.k₂ ⊘ v⟩

def values (n N a b : ℕ) : Four Enclosure :=
  let R := G.raw n N a b
  let u : Enclosure := ⟨-radius N a b,radius N a b⟩
  ⟨G.H,G.mid.line ⊞ u ⊠ R.line,G.mid.k₁ ⊞ u ⊠ R.k₁,G.mid.k₂ ⊞ u ⊠ R.k₂⟩

structure Check (n N a b : ℕ) : Prop where
  dim : 3 < n
  order : a ≤ b
  last : b < N
  first : G.left.At n (grid N a)
  final : G.right.At n (grid N b)
  center : G.mid.At n (grid N (ChartDerivBox.mid a b))
  mean : 0 < G.h.lo
  speed : 0 < (G.hc n N a b).lo

variable {G} (q : G.Check n N a b)
include q

lemma Check.inside (h : c ∈ cell N a b) : c ∈ Ico (0:ℝ) 1 := by
  have hn : 0 < N := (Nat.zero_le _).trans_lt q.last
  have he : grid N b < 1 := (div_lt_one (by positivity : 0 < (N:ℝ))).mpr (by exact_mod_cast q.last)
  exact ⟨le_trans (by unfold grid;positivity) h.1,h.2.trans_lt he⟩

lemma Check.den : 0 < (denom N a b).lo := by
  have h := q.inside (right_mem_Icc.mpr (grid_mono N q.order))
  have ha : 0 ≤ grid N a := by unfold grid;positivity
  have he : grid N a ≤ grid N b := grid_mono N q.order
  change 0 < 1-max (max (grid N a*grid N a) (grid N b*grid N a))
    (max (grid N a*grid N b) (grid N b*grid N b))
  rw [max_eq_right (mul_le_mul_of_nonneg_right he ha),max_eq_right (mul_le_mul_of_nonneg_right he h.1),
    max_eq_right (mul_le_mul_of_nonneg_left he h.1)]
  nlinarith [h.1,h.2]

lemma Check.bounds (hz : c ∈ cell N a b) :
    G.h.Contains (exitH (n-1) c) ∧ G.H.Contains (exitH n c) ∧
    G.gap.Contains (exitH (n-1) c-c) ∧ G.Gap.Contains (exitH n c-c) := by
  have ha := q.inside (left_mem_Icc.mpr (grid_mono N q.order))
  have hb := q.inside (right_mem_Icc.mpr (grid_mono N q.order))
  have ha' : grid N a ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [ha.1],ha.2⟩
  have hb' : grid N b ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hb.1],hb.2⟩
  have hz' : c ∈ Ioo (-1:ℝ) 1 := ⟨ha'.1.trans_le hz.1,hz.2.trans_lt hb'.2⟩
  obtain ⟨hh,hH,_,_,hg⟩ := endpoints q.dim ha' hb' hz
  have hG := gap_anti (by have := q.dim;omega : 2 < n)
  exact ⟨between q.first.mean q.final.mean hh,between q.first.axial q.final.axial hH,
    between' q.first.low q.final.low hg,between' q.first.high q.final.high
      ⟨hG hz' hb' hz.2,hG ha' hz' hz.1⟩⟩

lemma Check.rate (hz : c ∈ cell N a b) : (G.hc n N a b).Contains (ChartExitGrid.rate n c) := by
  have z : (loc N a b).Contains c := hz
  obtain ⟨hh,_,hg,_⟩ := q.bounds hz
  rw [ChartExitGrid.rate,speed_cos q.dim (q.inside hz),excess,← mul_div_assoc,sq]
  exact divide (mul (mul (point _) hh) hg) (sub (point 1) (mul z z)) q.den

lemma Check.raw (hz : c ∈ cell N a b) :
    (G.raw n N a b).At (dH n c) (dLine n c) (dOne n c) (dTwo n c) := by
  have hi := q.inside hz
  have z : (loc N a b).Contains c := hz
  have hd := sub (point 1) (mul z z)
  obtain ⟨hh,hH,hg,hG⟩ := q.bounds hz
  have hv := q.rate hz
  have hu : (G.Hc n N a b).Contains (dH n c) := by
    rw [dH,excess,← mul_div_assoc,sq]
    exact divide (mul (mul (point _) hH) hG) hd q.den
  refine ⟨hu,?_,?_,?_⟩
  · rw [Lc q.dim hi]
    exact mul (divide (divide hH hh q.mean) hd q.den)
      (add (sub (add (divide (mul (sub (sub (mul (point _) hH) (mul (point _) hh)) z) hg) hd q.den)
        hv) (point 1)) (divide (mul (mul (point 2) z) hg) hd q.den))
  · rw [kc q.dim hi]
    exact divide (opp (add (add (mul hu hg) (mul hH (sub hv (point 1))))
      (divide (mul (mul (mul (point 2) z) hH) hg) hd q.den))) hd q.den
  · rw [jc q.dim hi]
    exact sub (mul (opp hv) (sub hH (mul (point _) z))) (mul hh (sub hu (point _)))

lemma Check.rates (hz : c ∈ cell N a b) :
    (G.rates n N a b).At (dH n c/ChartExitGrid.rate n c) (dLine n c/ChartExitGrid.rate n c)
      (dOne n c/ChartExitGrid.rate n c) (dTwo n c/ChartExitGrid.rate n c) := by
  have hv := q.rate hz
  obtain ⟨ha,hl,hk,hj⟩ := q.raw hz
  exact ⟨divide ha hv q.speed,divide hl hv q.speed,divide hk hv q.speed,divide hj hv q.speed⟩

omit q in
private lemma interpolate {F d : ℝ → ℝ} {A R : Enclosure}
    (hab : a ≤ b) (hc : c ∈ cell N a b)
    (hm : A.Contains (F (grid N (ChartDerivBox.mid a b))))
    (hf : ∀ z ∈ cell N a b, HasDerivAt F (d z) z)
    (hr : ∀ z ∈ cell N a b, R.Contains (d z)) :
    (A ⊞ (⟨-radius N a b,radius N a b⟩ : Enclosure) ⊠ R).Contains (F c) := by
  let t := grid N (ChartDerivBox.mid a b)
  have ht : t ∈ cell N a b := mid_mem hab
  have aux {x y : ℝ} (hx : x ∈ cell N a b) (hy : y ∈ cell N a b) (he : x < y) :
      ∃ z ∈ cell N a b, F y-F x = (y-x)*d z := by
    have hi : Icc x y ⊆ cell N a b := Icc_subset_Icc hx.1 hy.2
    obtain ⟨z,hz,hd⟩ := exists_hasDerivAt_eq_slope F d he
      (fun u hu => (hf u (hi hu)).continuousAt.continuousWithinAt)
      (fun u hu => hf u (hi (Ioo_subset_Icc_self hu)))
    exact ⟨z,hi (Ioo_subset_Icc_self hz),by rw [hd,mul_div_cancel₀ _ (sub_pos.mpr he).ne']⟩
  obtain ⟨z,hz,he⟩ : ∃ z ∈ cell N a b, F c = F t+(c-t)*d z := by
    rcases lt_trichotomy t c with h|h|h
    · obtain ⟨z,hz,he⟩ := aux ht hc h
      exact ⟨z,hz,by linarith only [he]⟩
    · exact ⟨t,ht,by rw [h,sub_self,zero_mul,add_zero]⟩
    obtain ⟨z,hz,he⟩ := aux hc ht h
    exact ⟨z,hz,by linarith only [he]⟩
  rw [he]
  exact add hm (mul (_root_.abs_le.mp (centered hab hc)) (hr z hz))

lemma Check.values (hz : c ∈ cell N a b) :
    (G.values n N a b).At (exitH n c) (exitL n c) (kappaOne n c) (kappaTwo n c) :=
  ⟨(q.bounds hz).2.1,
   interpolate q.order hz q.center.line (fun _ h => (derivatives q.dim (q.inside h)).line)
     (fun _ h => (q.raw h).line),
   interpolate q.order hz q.center.one (fun _ h => (derivatives q.dim (q.inside h)).one)
     (fun _ h => (q.raw h).one),
   interpolate q.order hz q.center.two (fun _ h => (derivatives q.dim (q.inside h)).two)
     (fun _ h => (q.raw h).two)⟩

theorem Check.direct (h : Initial n r) (ch : Channel) (hx : I.Contains n h.t K) (hm : μ.Contains m)
    (hp : grid N b ≤ h.t ∧ p ≤ exitP h.ref (grid N b) ∨
          h.t ≤ grid N a ∧ p ≤ exitP h.ref (grid N a))
    (ht : (ch.directBound (G.values n N a b) I μ)^2 ≤ D^2*p) :
    Block h.ref (ch.error n m h.t) D (cell N a b) := by
  refine ChartDerivBox.direct h ch hx hm (fun _ hc => q.values hc) ?_ ht
  intro c hc
  have hi := q.inside hc
  have he : c ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hi.1],hi.2⟩
  rcases hp with ⟨hl,hp⟩|⟨hr,hp⟩
  · exact hp.trans (nearer h he (mem_uIcc.mpr (Or.inr ⟨hc.2,hl⟩)))
  · exact hp.trans (nearer h he (mem_uIcc.mpr (Or.inl ⟨hr,hc.1⟩)))

end Group

/-! ## The adaptive derivative hull -/

def Four.join (A B : Four Enclosure) : Four Enclosure :=
  ⟨Bound.join A.H B.H,Bound.join A.line B.line,Bound.join A.k₁ B.k₁,Bound.join A.k₂ B.k₂⟩

structure Four.Covers (B A : Four Enclosure) : Prop where
  axial : Bound.Covers B.H A.H
  line : Bound.Covers B.line A.line
  one : Bound.Covers B.k₁ A.k₁
  two : Bound.Covers B.k₂ A.k₂

lemma Four.Covers.lift {A : Four Enclosure} {x y z w : ℝ}
    (h : B.Covers A) (t : A.At x y z w) : B.At x y z w :=
  ⟨cover h.axial t.axial,cover h.line t.line,cover h.one t.one,cover h.two t.two⟩

lemma Four.join_left (A B : Four Enclosure) : (A.join B).Covers A :=
  ⟨left _ _,left _ _,left _ _,left _ _⟩
lemma Four.join_right (A B : Four Enclosure) : (A.join B).Covers B :=
  ⟨right _ _,right _ _,right _ _,right _ _⟩

/-- The hull may be outward-rounded at any level. No analytic derivative
hypotheses are present, even at leaves. -/
inductive Wide (n N : ℕ) : ℕ → ℕ → Four Enclosure → Prop where
  | leaf {a b : ℕ} {G : Group} : G.Check n N a b → Wide n N a b (G.rates n N a b)
  | split {a b k : ℕ} {A B : Four Enclosure} :
      Wide n N a k A → Wide n N k b B → Wide n N a b (A.join B)
  | widen {a b : ℕ} {A B : Four Enclosure} :
      Wide n N a b A → B.Covers A → Wide n N a b B

namespace Wide
variable (w : Wide n N i j B)
include w

theorem sound (hc : c ∈ cell N i j) :
    c ∈ Ico (0:ℝ) 1 ∧ B.At (dH n c/rate n c) (dLine n c/rate n c)
      (dOne n c/rate n c) (dTwo n c/rate n c) := by
  induction w with
  | leaf q => exact ⟨q.inside hc,q.rates hc⟩
  | widen _ h ih => exact ⟨(ih hc).1,h.lift (ih hc).2⟩
  | @split a b k A B _ _ hl hr =>
    rcases le_total c (grid N k) with he|he
    · obtain ⟨hz,ht⟩ := hl ⟨hc.1,he⟩
      exact ⟨hz,(A.join_left B).lift ht⟩
    obtain ⟨hz,ht⟩ := hr ⟨he,hc.2⟩
    exact ⟨hz,(A.join_right B).lift ht⟩

lemma inside (hc : c ∈ cell N i j) : c ∈ Ioo (-1:ℝ) 1 :=
  ⟨lt_of_lt_of_le (by norm_num) (w.sound hc).1.1,(w.sound hc).1.2⟩

theorem derivs (hn : 3 < n) (ch : Channel) (hm : μ.Contains m) :
    Derivs n (ch.value n m) (cell N i j) (-mag (ch.range B μ)) (mag (ch.range B μ)) := by
  intro c hc
  obtain ⟨hi,ht⟩ := w.sound hc
  have hp := rate_pos hn (w.inside hc)
  have hd := derivatives hn hi
  suffices ∃ d, HasDerivAt (ch.value n m) d c ∧ (ch.range B μ).Contains (d/rate n c) by
    obtain ⟨d,he,hb⟩ := this
    have hs := _root_.abs_le.mp (Bound.abs_le hb)
    exact ⟨d,he,(le_div_iff₀ hp).mp hs.1,(div_le_iff₀ hp).mp hs.2⟩
  cases ch with
  | line => exact ⟨_,hd.line,ht.line⟩
  | kappa => exact ⟨_,hd.one,ht.one⟩
  | transverse =>
    refine ⟨_,hd.transverse m,?_⟩
    rw [sub_div,mul_div_assoc]
    exact sub ht.axial (mul hm ht.line)
  | correction =>
    refine ⟨_,hd.correction m,?_⟩
    rw [sub_div,mul_div_assoc]
    exact sub ht.two (mul hm ht.one)

omit w in
def scale (I : Hull) (A : Node) :=
  I.gap.hi*(2*I.gap.hi+max (I.h.hi-A.h.lo) 0)

/-- The leftmost mean of the *target* cell suffices even when the derivative
hull is wider. The maximizing reference is enclosed by the chart hull. -/
theorem block (h : Initial n r) (ch : Channel) {A : Node}
    (hx : I.Contains n h.t K) (hm : μ.Contains m) (ha : A.At n (grid N a))
    (hi : i ≤ a) (hj : b ≤ j) (ht : h.t ∈ cell N i j)
    (hs : mag (ch.range B μ)^2*scale I A ≤ D^2) :
    Block h.ref (ch.error n m h.t) D (cell N a b) := by
  have hsub : cell N a b ⊆ cell N i j := Icc_subset_Icc (grid_mono N hi) (grid_mono N hj)
  have hseg : ∀ c ∈ cell N a b, uIcc h.t c ⊆ cell N i j := by
    intro c hc
    exact uIcc_subset_Icc ht (hsub hc)
  have hv : ∀ c ∈ cell N a b, let g := h.ref.h-h.t
      mag (ch.range B μ)^2*(g*(2*g+max (h.ref.h-exitH (n-1) c) 0)) ≤ D^2 := by
    intro c hc
    have hx' : grid N a ∈ cell N i j := hsub (left_mem_Icc.mpr (hc.1.trans hc.2))
    have ha' := H_mono (by have := h.dim; omega : 2 < n-1) (w.inside hx') (w.inside (hsub hc)) hc.1
    have hg : 0 ≤ h.ref.h-h.t := sub_nonneg.mpr
      (exitH_bounds (by have := h.dim;omega : 0 < n-1) h.ht).1.le
    have hg' : h.ref.h-h.t ≤ I.gap.hi := hx.gap.2
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hs
    exact mul_le_mul hg' (add_le_add (mul_le_mul_of_nonneg_left hg' (by norm_num : (0:ℝ) ≤ 2))
      (max_le_max (sub_le_sub hx.h.2 (ha.mean.1.trans ha')) le_rfl))
      (add_nonneg (mul_nonneg (by norm_num) hg) (le_max_right _ _)) (hg.trans hg')
  intro c hc
  exact ch.error_sq.trans (ChartMoving.block h (w.derivs h.dim ch hm)
    (fun _ hz => w.inside hz) hseg hv c hc)

end Wide

/-! ## Evaluation at fixed nodes -/

namespace Node

/-- The two adjacent cosine means are the only special-function values
needed at a fixed node. All other node enclosures are arithmetic. -/
def fromMeans (n : ℕ) (c : ℝ) (h H : Enclosure) : Node :=
  let g := h ⊟ pt c
  let d := pt (1-c^2)
  let k := pt (1/(n:ℝ))
  let ℓ := h ⊠ (pt 1 ⊟ pt (((n:ℝ)-1)/n*c) ⊘ H)
  ⟨⟨H,H ⊠ (g ⊘ d) ⊘ h,k ⊟ H ⊠ (g ⊘ d),k ⊟ H ⊠ ℓ⟩,h,g,H ⊟ pt c⟩

theorem fromMeans_at {h H : Enclosure} (hc : c ∈ Ico (0:ℝ) 1)
    (hp : 0 < h.lo) (hP : 0 < H.lo) (ha : h.Contains (exitH (n-1) c))
    (hb : H.Contains (exitH n c)) : (fromMeans n c h H).At n c := by
  have hg := sub ha (point c)
  have hd : 0 < (pt (1-c^2)).lo := by change 0 < 1-c^2;nlinarith [hc.1,hc.2]
  have he := divide hg (point _) hd
  exact ⟨⟨hb,divide (mul hb he) ha hp,sub (point _) (mul hb he),
    sub (point _) (mul hb (mul ha (sub (point _) (divide (point _) hb hP))))⟩,
    ha,hg,sub hb (point c)⟩

/-- A second route uses the fixed primitive integrals `I,J` directly. -/
def mean (m : ℕ) (c : ℝ) (A : Enclosure) :=
  pt ((1-c^2)^((m:ℝ)/2)) ⊘ (pt m ⊠ A)

lemma mean_at {m : ℕ} {A : Enclosure} (hc : c ∈ Ico (0:ℝ) 1)
    (hp : 0 < (pt m ⊠ A).lo) (ha : A.Contains (exitI m c)) :
    (mean m c A).Contains (exitH m c) := by
  rw [ChartSeries.exitH_eq m hc]
  exact divide (point _) (mul (point _) ha) hp

end Node

/-! ## Direct price comparisons from endpoint enclosures -/

namespace Price
variable {h : Initial n r} {x z : ℝ} {A L : Enclosure}

def southern (I : Hull) (A L : Enclosure) :=
  (I.mult ⊠ (I.h ⊠ L ⊟ I.ell ⊠ A)).lo-1

lemma left (hx : I.Contains n h.t K) (ha : A.Contains (exitH (n-1) x))
    (hl : L.Contains (exitEll n x)) (hi : x ∈ Ioo (-1:ℝ) 1) :
    southern I A L ≤ exitP h.ref x :=
  (sub_le_sub (mul hx.mult (sub (mul hx.h hl) (mul hx.ell ha))).1 (le_refl (1:ℝ))).trans
    (ChartMoving.left h hi hi le_rfl)

/-- Optional rational improvement when the entire reference is to the right. -/
lemma quadratic (hx : I.Contains n h.t K) (ha : A.Contains (exitH (n-1) x))
    (hi : x ∈ Ioo (-1:ℝ) 1) (hz : 0 ≤ z) (hz' : z ≤ I.h.lo-A.hi) :
    z^2/(I.gap.hi*(2*I.gap.hi+z)) ≤ exitP h.ref x := by
  let g := h.ref.h-h.t
  let y := h.ref.h-exitH (n-1) x
  have hg : 0 < g := sub_pos.mpr (exitH_bounds (by have := h.dim;omega : 0 < n-1) h.ht).1
  have hg' : g ≤ I.gap.hi := hx.gap.2
  have hu := hg.trans_le hg'
  have hy : z ≤ y := hz'.trans (sub_le_sub hx.h.1 ha.2)
  have hy' := hz.trans hy
  have he : y^2 ≤ g*(2*g+y)*exitP h.ref x := by
    have ht := ChartMoving.distance h hi
    dsimp only at ht
    rw [max_eq_left hy',sub_sq_comm] at ht
    exact ht
  apply le_trans _ (show y^2/(g*(2*g+y)) ≤ exitP h.ref x from
    (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm _ (exitP h.ref x)] at he;exact he))
  apply le_trans (div_le_div_of_nonneg_left (sq_nonneg z) (by positivity : 0 < g*(2*g+z))
    (mul_le_mul hg' (by linarith only [hg']) (by positivity) hu.le))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sq_nonneg g) (sub_nonneg.mpr (pow_le_pow_left₀ hz hy 2)),
    mul_nonneg (mul_nonneg (mul_nonneg hg.le hy') hz) (sub_nonneg.mpr hy)]

lemma right (hx : I.Contains n h.t K) (ha : A.Contains (exitH (n-1) x))
    (hi : x ∈ Ioo (-1:ℝ) 1) (hz : 0 ≤ z) (hz' : z*I.gap.hi ≤ A.lo-I.h.hi) :
    exp z-1-z ≤ exitP h.ref x := by
  have hg : 0 < h.ref.h-h.t := sub_pos.mpr (exitH_bounds (by have := h.dim;omega : 0 < n-1) h.ht).1
  apply ChartMoving.right h hi hz
  exact (le_div_iff₀ hg).mpr ((mul_le_mul_of_nonneg_left hx.gap.2 hz).trans
    (hz'.trans (sub_le_sub ha.1 hx.h.2)))

end Price
end SphericalCovering.ChartDerivBox
end
