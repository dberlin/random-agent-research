module

public import ChartParity
public import ChartHighTemplateFast
public import ChartHighTemplateTrim
public import ChartHighWindowRows

@[expose] public section
namespace SphericalCovering.ChartParityFamily
open ChartGaussian.Moments.Mass.Taylor ChartGaussian.Moments.Mass.Taylor.JetBall
open ChartHighRegularWindow ChartHighQuotient ChartHighTemplate ChartHighTree ChartPartition

/-! A high parity checkpoint can serve many independently flattened banks.
Within a bank the wide mass rows also give the narrower price models: no
second evaluation of the Schläfli columns at the price width is needed. -/

/-- Discard higher rows through the entire shift history. This allows a
smaller bank to start at an already certified higher checkpoint, without
replaying any of the shifts that led there. -/
theorem lower_chain {M n : ℕ} {p : Panel} (h : Chain M p) (hn : Active M n) : Chain n p := by
  have lift (m) (hm : Active n m) : Active M m := ⟨hm.1.trans hn.1,hm.2.trans hn.2⟩
  have ready {q : Panel} (r : q.Ready M) : q.Ready n :=
    ⟨r.radius,fun m hm => r.valid m (lift m hm),fun j m hm => r.rows j m (lift m hm)⟩
  induction h with
  | start p r hc hi => exact .start p (ready r) hc (fun j m hm => hi j m (lift m hm))
  | step _ q r z hz hc he ih =>
    exact .step ih q (ready r) z hz hc (fun j m hm => he j m (lift m hm))

/-- Running rational power, one multiplication per tape coefficient. -/
def powers (r p : ℚ) : Tape → Tape
  | [] => []
  | u :: t => (rat p).mul u :: powers r (p*r) t

open Polynomial in
private lemma powers_tracks {t : Tape} {P : ℝ[X]} (h : Tracks t P) (r p : ℚ) :
    Tracks (powers r p t) (C (p:ℝ)*P.comp (C (r:ℝ)*X)) := by
  induction h generalizing p with
  | nil => rw [zero_comp,mul_zero]; exact .nil
  | @cons u x t P hu _ ih =>
    have e := Tracks.cons ((rat_at p).mul hu) (ih (p*r))
    rw [powers,add_comp,C_comp,mul_comp,X_comp]
    rw [Rat.cast_mul,map_mul,map_mul] at e
    convert e using 1
    ring

/-- Keep a symmetric enclosure of the original error. The new tail and
all coefficient spreads decrease when the width contracts. -/
def dilate (r : ℚ) (u : Model) : Model := ⟨powers r 1 u.poly,⟨0,u.err.mag⟩⟩

open Polynomial ChartQuotient in
theorem dilate_fits {u : Model} {D : Data} {J : ℕ} {τ : ℝ} {r : ℚ}
    (h : u.Fits (rowBall D J τ)) (hM : 0 ≤ D.M) (ht : |τ| < 1) (hr : |r| ≤ 1) :
    (dilate r u).Fits (rowBall D J (τ*(r:ℝ))) := by
  have he : |τ*(r:ℝ)| ≤ |τ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (by exact_mod_cast hr)
  constructor
  · simpa only [dilate,Rat.cast_one,map_one,one_mul,rowBall,Polynomial.sum_comp,mul_comp,
      C_comp,pow_comp,X_comp,mul_pow,map_mul,map_pow,← mul_assoc] using powers_tracks h.poly r 1
  · have ht' := he.trans_lt ht
    have hs : 0 ≤ (rowBall D J (τ*(r:ℝ))).err := by
      simp only [rowBall,tail,spread]
      have := sub_pos.mpr ht'
      positivity
    have hb : (rowBall D J (τ*(r:ℝ))).err ≤ (rowBall D J τ).err := by
      apply add_le_add
      · apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) he _)
          (by unfold spread; positivity)
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) he _) hM)
        (sub_pos.mpr ht) (sub_le_sub_left he _)
    have hx := (hb.trans (le_abs_self _)).trans (mag_le h.err)
    rw [le_div_iff₀ pos,mul_comm] at hx
    simp only [dilate,JetBall.Has,Int.cast_zero,sub_zero,abs_of_nonneg (mul_nonneg pos.le hs)]
    exact hx

variable {s : Window} {f : Flatten} {low d : ℕ} {a : Starts} {c : Card} {b : Bounds}

/-- Certified once for the union of the active moment cones, not once per
price dimension. The common width need not equal any individual half-width. -/
structure Bank (s : Window) (f : Flatten) (low d : ℕ) (a : Starts) : Prop where
  six : 6 ≤ low
  chain : Chain s.n (panel (parityRoot s.n) d s.center a)
  conditions : f.conditions s (parityRoot s.n) = true
  raw : ∀ j, ChartParity.raw s low f (parityRoot s.n) d a j = true
  pivots : ChartParity.PivotProof s low

/-- Dimension-specific normalization and bounded moment ratios. -/
structure Member (s : Window) (f : Flatten) (low : ℕ) (c : Card) (b : Bounds) : Prop where
  active : Active s.n c.n
  above : low ≤ c.n
  center : c.center = s.center
  covers : (ChartParity.view s c.n b).covers c.left c.U = true
  ratios : ∀ j, (ChartParity.view s c.n b).ratios j = true
  scale : ∀ j, ChartParity.scale s c.n f j = true

theorem Bank.inputs (h : Bank s f low d a) (v : Member s f low c b) :
    b.Inputs c.n c.left c.U :=
  Window.inputs (lo := c.left) (hi := c.U)
    (ChartParity.verified v.active v.above h.six h.pivots v.ratios)
    (ChartParity.ledger v.active v.above h.conditions h.raw v.scale h.chain) v.covers

private theorem Member.root (v : Member s f low c b) : parityRoot c.n = parityRoot s.n := by
  unfold parityRoot
  rw [v.active.2]

def Bank.path (h : Bank s f low d a) (v : Member s f low c b) : PricePath c.n d c.center :=
  ChartParity.path (a := a) v.active (by rw [v.root,v.center]; exact h.chain)

def priceModel (s : Window) (f : Flatten) (c : Card) (j : Bool) :=
  dilate (c.half/s.width) (f.raw c.n j)

/-- Extract the price row from the union's raw certificate. Only a linear
rescaling of its tape remains, even when the two physical widths differ. -/
theorem Bank.price_fits (h : Bank s f low d a) (v : Member s f low c b)
    (hw : |c.half| ≤ s.width) (j : Bool) :
    (priceModel s f c j).Fits ((JetBall.price (h.path v) c.half).row j) := by
  have ha := v.active
  have hl := v.above
  have hc := List.all_eq_true.mp (h.raw j) ((s.n-c.n)/2)
    (List.mem_range.mpr (by unfold Active at ha; omega))
  dsimp only at hc
  rw [show s.n-2*((s.n-c.n)/2) = c.n by unfold Active at ha; omega] at hc
  have hf := fitsRow_sound hc
  have hs : 0 < s.width := (of_decide_eq_true v.covers).2.1
  have hr : |c.half/s.width| ≤ 1 := by
    rw [abs_div,abs_of_pos hs,div_le_one hs]; exact hw
  have ht : |(s.width:ℝ)/(Grid.radius (parityRoot s.n) s.center:ℝ)| < 1 := by
    have e := (of_decide_eq_true h.conditions).2.1
    unfold Flatten.site at e
    exact_mod_cast e
  have hm : 0 ≤ ((panel (parityRoot s.n) d s.center a).d j c.n).M := by
    change 0 ≤ ((column (parityRoot s.n) d s.center (a j) c.n).max:ℝ)/JetBall.scale
    positivity
  have he := dilate_fits hf hm ht hr
  have hw' : (s.width:ℝ) ≠ 0 := (Rat.cast_pos.mpr hs).ne'
  rw [Rat.cast_div,div_mul_div_comm,mul_comm (s.width:ℝ),mul_div_mul_right _ _ hw'] at he
  change (priceModel s f c j).Fits (ChartQuotient.rowBall
    ((panel (parityRoot c.n) d c.center a).d j c.n) d
    ((c.half:ℝ)/(Grid.radius (parityRoot c.n) c.center:ℝ)))
  rw [v.root,v.center]
  exact he

/-- The geometry and radial subdivision may be shared by all the members. -/
structure Mesh (l : ℤ) where
  stride : ℕ
  signed : ChartHighTree.Mesh l
  outer : Frame
  cells : ChartHighWindowRows.Mesh

structure Payment (g : Mesh c.start) (b : Bounds) (q : Costs) (r : ChartHighWindowRows.Rule) : Prop where
  valid : c.valid q g.signed = true
  fits : window g.outer c.frame = true
  signed : Fast.pass g.stride g.signed c.n g.outer c.mass = true
  paid : ChartHighWindowRows.verify c q b r g.cells = true

def enclosure (c : Card) (P Q : Model) :=
  c.site && c.massOK && c.capOK && c.psiOK && Trim.deltaOK c P Q

variable {g : Mesh c.start} {q : Costs} {r : ChartHighWindowRows.Rule}

/-- Either independently verified price models or restrictions of the raw
rows can feed the same trimmed quotient and signed-mesh proof. -/
theorem Bank.checked (h : Bank s f low d a) (v : Member s f low c b)
    (pay : Payment (c := c) g b q r) {P Q : Model} (e : enclosure c P Q = true)
    (models : ∀ j : Bool, (if j then P else Q).Fits ((JetBall.price (h.path v) c.half).row j)) :
    Checked c.n c.left c.right := by
  refine Fast.grouped (s := c) (q := q) (m := g.signed) (F := g.outer) g.stride c.psi
    (h.path v) pay.valid pay.fits pay.signed ?_ (ChartHighWindowRows.rows pay.paid (h.inputs v))
  simp only [enclosure,Bool.and_eq_true] at e
  obtain ⟨⟨⟨⟨hc,ht⟩,hf⟩,hp⟩,hd⟩ := e
  exact Trim.quotients (s := c) (a := Card.affine_of_valid pay.valid) (path := h.path v)
    (P := P) (Q := Q) hc ht hf hp (models true) (models false) hd

theorem Bank.checked_of_raw (h : Bank s f low d a) (v : Member s f low c b)
    (pay : Payment (c := c) g b q r) (hw : |c.half| ≤ s.width)
    (e : enclosure c (priceModel s f c true) (priceModel s f c false) = true) :
    Checked c.n c.left c.right := by
  apply h.checked v pay e
  intro j
  cases j <;> exact h.price_fits v hw _

/-- A full regular cell has dimension-dependent physical edges. Clipped
cells instead use the card endpoints returned by `Bank.checked` directly. -/
theorem full_panel {i : ℕ} (hn : 1 ≤ c.n) (hc : c.center = Grid.target i)
    (hw : c.half = 1/500) (h : Checked c.n c.left c.right) :
    Checked c.n (edge c.n i) (edge c.n (i+1)) := by
  have hn' : 0 ≤ (c.n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hn)
  have he : (c.left:ℝ) = edge c.n i ∧ (c.right:ℝ) = edge c.n (i+1) := by
    simp only [Card.left,Card.right,Card.mid,Card.width,hc,hw,Grid.target,edge]
    push_cast
    rw [abs_of_nonneg (by positivity : 0 ≤ ((c.n:ℝ)-1)*(1/500))]
    constructor <;> ring
  rwa [he.1,he.2] at h

end SphericalCovering.ChartParityFamily
