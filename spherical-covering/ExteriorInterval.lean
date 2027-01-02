module

public import ExteriorExtended
public import FixedPower

@[expose] public section

/-! Directed interval evaluation of the exterior test. A trial is encoded
by its right endpoint in hundred-thousandths, the slope in tenths, and
the shift in quarters. The first interval begins at zero. -/
namespace SphericalCovering.ExteriorHigh.Weights.Arithmetic.Extended.Replay
open FixedBox (Contains nat nat_at ratio ratio_at)

local instance : Add FixedBox := ⟨FixedBox.add⟩
local instance : Sub FixedBox := ⟨FixedBox.sub⟩
local instance : Mul FixedBox := ⟨FixedBox.mul⟩
local instance : Div FixedBox := ⟨FixedBox.div⟩
local instance : Neg FixedBox := ⟨fun b => FixedBox.sub (nat 0) b⟩
local instance (i : ℕ) : OfNat FixedBox i := ⟨nat i⟩

variable {X Y S A B : FixedBox} {x y s a b : ℝ}

private lemma negC (p : A.Contains a) : (-A).Contains (-a) := by
  simpa only [Nat.cast_zero,zero_sub] using! (nat_at 0).sub p

private lemma cubeC (p : A.Contains a) : (A.sq*A).Contains (a^3) := by
  rw [show a^3 = a^2*a by ring];exact p.sq.mul p

private lemma n0 : (0:FixedBox).Contains 0 := by simpa using! nat_at 0
private lemma n1 : (1:FixedBox).Contains 1 := by simpa using! nat_at 1
private lemma n2 : (2:FixedBox).Contains 2 := by simpa using! nat_at 2
private lemma n3 : (3:FixedBox).Contains 3 := by simpa using! nat_at 3
private lemma n4 : (4:FixedBox).Contains 4 := by simpa using! nat_at 4
private lemma n5 : (5:FixedBox).Contains 5 := by simpa using! nat_at 5
private lemma n6 : (6:FixedBox).Contains 6 := by simpa using! nat_at 6
private lemma n7 : (7:FixedBox).Contains 7 := by simpa using! nat_at 7
private lemma n8 : (8:FixedBox).Contains 8 := by simpa using! nat_at 8
private lemma n10 : (10:FixedBox).Contains 10 := by simpa using! nat_at 10
private lemma n12 : (12:FixedBox).Contains 12 := by simpa using! nat_at 12
private lemma n15 : (15:FixedBox).Contains 15 := by simpa using! nat_at 15
private lemma n20 : (20:FixedBox).Contains 20 := by simpa using! nat_at 20
private lemma n27 : (27:FixedBox).Contains 27 := by simpa using! nat_at 27
private lemma n29 : (29:FixedBox).Contains 29 := by simpa using! nat_at 29
private lemma n38 : (38:FixedBox).Contains 38 := by simpa using! nat_at 38
private lemma n253 : (253:FixedBox).Contains 253 := by simpa using! nat_at 253
private lemma n475 : (475:FixedBox).Contains 475 := by simpa using! nat_at 475
private lemma n840 : (840:FixedBox).Contains 840 := by simpa using! nat_at 840
private lemma n1117 : (1117:FixedBox).Contains 1117 := by simpa using! nat_at 1117
private lemma n1378 : (1378:FixedBox).Contains 1378 := by simpa using! nat_at 1378
private lemma n1546 : (1546:FixedBox).Contains 1546 := by simpa using! nat_at 1546

def root (T C : FixedBox) := (T+(T.sq+4*C).sqrt).sq/4
private lemma root_at (ha : A.Contains a) (hb : B.Contains b) :
    (root A B).Contains (Localization.root a b) :=
  (ha.add (ha.sq.add (n4.mul hb)).sqrt).sq.div n4

def radius (X S : FixedBox) :=
  let Z := S/(1-X)
  let B := Z*(1+2*X)
  let L := 1-S
  let U := Z.sq*X/(L-Z*X)
  let P := (Z*L/(L-Z*X)+B)/(1:FixedBox).exp
  let V := (S*X).sqrt/L
  (root (V*(B+2*P)) (U+B)).max (root (2*V*(B+P)) U)/(1-X)

theorem radius_at (hx : X.Contains x) (hs : S.Contains s) :
    (radius X S).Contains (Extended.radius x s) := by
  have hz := hs.div (n1.sub hx)
  have hb := hz.mul (n1.add (n2.mul hx))
  have hl := n1.sub hs
  have hu := (hz.sq.mul hx).div (hl.sub (hz.mul hx))
  have hp := (((hz.mul hl).div (hl.sub (hz.mul hx))).add hb).div n1.exp
  have hv := (hs.mul hx).sqrt.div hl
  exact ((root_at (hv.mul (hb.add (n2.mul hp))) (hu.add hb)).max
    (root_at ((n2.mul hv).mul (hb.add hp)) hu)).div (n1.sub hx)

def norm (X S : FixedBox) := S/(1-X)
def scale (X S : FixedBox) := (1-X).sq*(1-X)/(2*S*(1-S))
def slope (X S : FixedBox) := (2*S-1)/(1-X)
def tilt (X S : FixedBox) :=
  let f := 1+X*(5-12*X)
  let W := ((1-4*X.sq)*(1+X))/f
  let R := f/((1-S)*(1+X)*(1+2*X))
  1/((1-W)*X.power R ((1+X)/2)+W*(1+X*R))

def w (X S : FixedBox) := 1/(1+X*(1-2*X)/(1-S))
def edge (X : FixedBox) := X*(8*(1+4*X)/((1+X)*(1+2*X))+2/((1-2*X)*(1-3*X)))
def cube (X : FixedBox) := 2*(1-X).sq*X*(3/(1+X)-1/(1-X))/((1-2*X)*(1-3*X))
def incident (X : FixedBox) := X*(1-X)/(1-2*X)

def kappa (X S : FixedBox) := (1-X)/(4*(1-S).sq*(1+X)*(1+3*X))*X.power (S/((1-S)*(1+X))) (1/2)

def vol (X S L : FixedBox) (j : Bool) :=
  let e := (1+4*X)*(1+5*X)*(if j then 1-X else 1)
  let f := (1+6*X)*(1+7*X)
  let p := if j then 1+X*(10-X*(27-20*X)) else 1+X*(15-20*X)
  let q := if j then 1+X*(29+X*(253-X*(1117-X*(1546-840*X))))
    else 1+X*(38+X*(475-X*(1378-840*X)))
  let a := q/(p*f)
  let r := f*p.sq/(q*e)
  let b := (norm X S-X*L)*a/(1-S+(1-X)*X*L)
  X.power ((1-X)*L/(1-S)) (-(1/2+2*X))*(1-r*(1-X.power b (-(1/2+2*X))))

def target (X S U : FixedBox) := (1-S)/(1-S+X)*(1-X.power ((1-X)*U/(1-S)) (-(1/2)))/U

variable (hx : X.Contains x) (hs : S.Contains s) (hp : 0 < x)
include hx hs

private lemma norm_at : (norm X S).Contains (Extended.norm x s) := hs.div (n1.sub hx)
private lemma scale_at : (scale X S).Contains (Extended.scale x s) :=
  (cubeC (n1.sub hx)).div ((n2.mul hs).mul (n1.sub hs))
private lemma slope_at : (slope X S).Contains (Extended.slope x s) :=
  ((n2.mul hs).sub n1).div (n1.sub hx)
private lemma w_at : (w X S).Contains (Extended.w x s) :=
  n1.div (n1.add ((hx.mul (n1.sub (n2.mul hx))).div (n1.sub hs)))
omit hs in
private lemma edge_at : (edge X).Contains (Extended.edge x) :=
  hx.mul (((n8.mul (n1.add (n4.mul hx))).div ((n1.add hx).mul (n1.add (n2.mul hx)))).add
    (n2.div ((n1.sub (n2.mul hx)).mul (n1.sub (n3.mul hx)))))
omit hs in
private lemma cube_at : (cube X).Contains (Extended.cube x) :=
  (((n2.mul (n1.sub hx).sq).mul hx).mul ((n3.div (n1.add hx)).sub (n1.div (n1.sub hx)))).div
    ((n1.sub (n2.mul hx)).mul (n1.sub (n3.mul hx)))
omit hs in
private lemma incident_at : (incident X).Contains (Extended.incident x) :=
  (hx.mul (n1.sub hx)).div (n1.sub (n2.mul hx))

include hp

private lemma tilt_at : (tilt X S).Contains (Extended.tilt x s) := by
  have hf := n1.add (hx.mul (n5.sub (n12.mul hx)))
  have hw := ((n1.sub (n4.mul hx.sq)).mul (n1.add hx)).div hf
  have hr := hf.div (((n1.sub hs).mul (n1.add hx)).mul (n1.add (n2.mul hx)))
  exact n1.div (((n1.sub hw).mul (hx.power hr ((n1.add hx).div n2) hp)).add
    (hw.mul (n1.add (hx.mul hr))))

private lemma kappa_at : (kappa X S).Contains (Extended.kappa x s) :=
  ((n1.sub hx).div (((n4.mul (n1.sub hs).sq).mul (n1.add hx)).mul (n1.add (n3.mul hx)))).mul
    (hx.power (hs.div ((n1.sub hs).mul (n1.add hx))) (n1.div n2) hp)

private lemma target_at (ha : A.Contains a) : (target X S A).Contains (Extended.target x s a) :=
  (((n1.sub hs).div ((n1.sub hs).add hx)).mul
    (n1.sub (hx.power (((n1.sub hx).mul ha).div (n1.sub hs)) (negC (n1.div n2)) hp))).div ha

private lemma vol_at (ha : A.Contains a) (j : Bool) : (vol X S A j).Contains (Extended.vol x s a j) := by
  have he := (n1.add (n4.mul hx)).mul (n1.add (n5.mul hx))
  have hf := (n1.add (n6.mul hx)).mul (n1.add (n7.mul hx))
  have hv := negC ((n1.div n2).add (n2.mul hx))
  have hl := hx.power (((n1.sub hx).mul ha).div (n1.sub hs)) hv hp
  have h₁ := (norm_at hx hs).sub (hx.mul ha)
  have h₂ := (n1.sub hs).add (((n1.sub hx).mul hx).mul ha)
  cases j
  · have h₃ := n1.add (hx.mul (n15.sub (n20.mul hx)))
    have h₄ := n1.add (hx.mul (n38.add (hx.mul (n475.sub (hx.mul (n1378.sub (n840.mul hx)))))))
    have hg := (hf.mul h₃.sq).div (h₄.mul (he.mul n1))
    have ht := (h₁.mul (h₄.div (h₃.mul hf))).div h₂
    exact hl.mul (n1.sub (hg.mul (n1.sub (hx.power ht hv hp))))
  have h₃ := n1.add (hx.mul (n10.sub (hx.mul (n27.sub (n20.mul hx)))))
  have h₄ := n1.add (hx.mul (n29.add (hx.mul (n253.sub (hx.mul (n1117.sub
    (hx.mul (n1546.sub (n840.mul hx)))))))))
  have hg := (hf.mul h₃.sq).div (h₄.mul (he.mul (n1.sub hx)))
  have ht := (h₁.mul (h₄.div (h₃.mul hf))).div h₂
  exact hl.mul (n1.sub (hg.mul (n1.sub (hx.power ht hv hp))))

omit hx hs hp in
private lemma num (i j : ℕ) : (ratio i j).Contains ((i:ℝ)/j) := by
  simpa only [Int.cast_natCast] using ratio_at i j

structure Step where
  right : ℕ
  slope : ℕ
  shift : ℕ

def unit (i : ℕ) := ratio i 100000
noncomputable def value (i : ℕ) : ℝ := i/100000
omit hx hs hp in
lemma unit_at (i : ℕ) : (unit i).Contains (value i) := by simpa [unit,value] using num i 100000

def entropy (X S : FixedBox) (j : ℕ) :=
  if j ≤ 28 then 2+2*ratio j 10*norm X S/3 else 6

omit hp in
private lemma entropy_at (j : ℕ) :
    (entropy X S j).Contains (H x s (j/10)) := by
  have he : (j:ℝ)/10 ≤ 2.8 ↔ j ≤ 28 := by
    rw [div_le_iff₀ (by norm_num),show (2.8:ℝ)*10 = 28 by norm_num]
    exact_mod_cast Iff.rfl
  simp only [H,he,entropy]
  split
  · have hn : (ratio j 10).Contains ((j:ℝ)/10) := by simpa using num j 10
    exact n2.add (((n2.mul hn).mul (norm_at hx hs)).div n3)
  exact n6

def variance (X S U : FixedBox) (j m : ℕ) :=
  let h := ratio j 10
  let z := ratio m 4
  let c := 1+4*h*(1-norm X S)
  let v := 2*h+2*(1-norm X S+X*U)*h.sq
  let p := entropy X S j*h.sq*X/scale X S + (0:FixedBox).max (h.sq*(1-z)*slope X S-4*h)*U*X
  scale X S*(c*tilt X S-v*((norm X S+(S*X*U/(1-X)).sqrt)*cube X)-p-h.sq*edge X/4)

def row (X S U : FixedBox) (j m : ℕ) :=
  let h := ratio j 10
  let z := ratio m 4
  let c := 1+4*h*(1-norm X S)
  let v := 2*h+2*(1-norm X S+X*U)*h.sq
  let p := entropy X S j*h.sq*X/scale X S + (0:FixedBox).max (h.sq*(1-z)*slope X S-4*h)*U*X
  scale X S*(c*(w X S-X)-v*((S*X*U/(1-X)).sqrt+X*U)-(8*h+2*h.sq)*incident X-p)

def cross (X S U : FixedBox) (j : ℕ) :=
  let h := ratio j 10
  let v := 2*h+2*(1-norm X S+X*U)*h.sq
  scale X S*(3*v*S)

private lemma link_at (hu : A.Contains a) (j m : ℕ) :
    (variance X S A j m).Contains (sigma x s a (j/10) (m/4)) ∧
    (row X S A j m).Contains (rows x s a (j/10) (m/4)) ∧
    (cross X S A j).Contains (mixed x s a (j/10)) := by
  have hh : (ratio j 10).Contains ((j:ℝ)/10) := by simpa using num j 10
  have hz : (ratio m 4).Contains ((m:ℝ)/4) := by simpa using num m 4
  have hn := norm_at hx hs
  have hc := scale_at hx hs
  have ht := n1.add ((n4.mul hh).mul (n1.sub hn))
  have hv := (n2.mul hh).add ((n2.mul ((n1.sub hn).add (hx.mul hu))).mul hh.sq)
  have hm := (((hs.mul hx).mul hu).div (n1.sub hx)).sqrt
  have he := ((((entropy_at hx hs j).mul hh.sq).mul hx).div hc).add
    (((n0.max (((hh.sq.mul (n1.sub hz)).mul (slope_at hx hs)).sub (n4.mul hh))).mul hu).mul hx)
  exact ⟨hc.mul ((((ht.mul (tilt_at hx hs hp)).sub (hv.mul ((hn.add hm).mul (cube_at hx)))).sub he).sub
    ((hh.sq.mul (edge_at hx)).div n4)),hc.mul ((((ht.mul ((w_at hx hs).sub hx)).sub
    (hv.mul (hm.add (hx.mul hu)))).sub (((n8.mul hh).add (n2.mul hh.sq)).mul (incident_at hx))).sub he),
    hc.mul ((n3.mul hv).mul hs)⟩

def stats (X S : FixedBox) (i : ℕ) (t : Step) :=
  let j := t.slope
  let m := t.shift
  let z := ratio m 4
  let L := unit i
  let U := unit t.right
  let A := z*scale X S*slope X S
  let R := (1-z)*scale X S*slope X S
  let bot := (-A*U).exp
  let top := (-A*L).exp
  let Q := if i = 0 then A else (1-top)/L
  let V := (vol X S L true).max (vol X S L false)
  let k := kappa X S*(1+2*V)/3
  let sig := variance X S U j m
  let F := bot*sig-k
  let r := row X S U j m
  let J := cross X S U j
  let loss := 2*(1-X)*k-(bot*r).min (top*r)+X*(top*J).sq/(4*F)
  let gap := target X S U-Q-top*R-norm X S*(0:FixedBox).max loss
  (sig,V,F,gap)

noncomputable def band (x s : ℝ) (i : ℕ) (t : Step) :=
  trial x s (value i) (value t.right) (t.slope/10) (t.shift/4)

set_option maxHeartbeats 1000000 in
private lemma stats_at (i : ℕ) (t : Step) :
    let p := stats X S i t
    let b := band x s i t
    p.1.Contains b.sigma ∧ p.2.1.Contains b.rV ∧ p.2.2.1.Contains b.F ∧ p.2.2.2.Contains (margin x s b) := by
  have hl := unit_at i
  have hu := unit_at t.right
  have hz : (ratio t.shift 4).Contains ((t.shift:ℝ)/4) := by simpa using num t.shift 4
  have hc := scale_at hx hs
  have hd := slope_at hx hs
  have ha := (hz.mul hc).mul hd
  have hr := ((n1.sub hz).mul hc).mul hd
  have hb := ((negC ha).mul hu).exp
  have ht := ((negC ha).mul hl).exp
  have hq : (if i = 0 then (ratio t.shift 4)*scale X S*slope X S else
      (1-(-(ratio t.shift 4*scale X S*slope X S)*unit i).exp)/unit i).Contains
      (charge (band x s i t).amount (value i)) := by
    have he : value i = 0 ↔ i = 0 := by simp [value]
    simp only [charge,he]
    split
    · exact ha
    exact (n1.sub ht).div hl
  have hv := (vol_at hx hs hp hl true).max (vol_at hx hs hp hl false)
  have hk := ((kappa_at hx hs hp).mul (n1.add (n2.mul hv))).div n3
  obtain ⟨hσ,hρ,hJ⟩ := link_at hx hs hp hu t.slope t.shift
  have hF := (hb.mul hσ).sub hk
  have hL := ((((n2.mul (n1.sub hx)).mul hk).sub ((hb.mul hρ).min (ht.mul hρ))).add
    ((hx.mul (ht.mul hJ).sq).div (n4.mul hF)))
  exact ⟨hσ,hv,hF,(((target_at hx hs hp hu).sub hq).sub (ht.mul hr)).sub
    ((norm_at hx hs).mul (n0.max hL))⟩

def pos (A : FixedBox) := A.ok && decide (0 < A.lo)
def nonneg (A : FixedBox) := A.ok && decide (0 ≤ A.lo)

def check (X S : FixedBox) (i : ℕ) (t : Step) : Bool :=
  let p := stats X S i t
  let h := ratio t.slope 10
  let cost := if t.slope ≤ 28 then 2-h*(2*S-norm X S) else (27/10:FixedBox).sq-(1+2*h*S)
  decide (i ≤ t.right ∧ t.shift ≤ 4) && nonneg cost && nonneg p.1 && nonneg p.2.1 &&
    pos p.2.2.1 && pos p.2.2.2

omit hx hs hp in
private lemma of_nonneg (ha : A.Contains a) (h : nonneg A) : 0 ≤ a := by
  simp only [nonneg,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (div_nonneg (by exact_mod_cast h.2) (by norm_num [FixedBox.S])).trans (ha h.1).1

omit hx hs hp in
private lemma of_pos (ha : A.Contains a) (h : pos A) : 0 < a := by
  simp only [pos,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (div_pos (by exact_mod_cast h.2) (by norm_num [FixedBox.S])).trans_le (ha h.1).1

theorem check_sound {i : ℕ} {t : Step} (hc : check X S i t) :
    Meets x s (value i) (value t.right) (t.slope/10) (t.shift/4) := by
  obtain ⟨ha,hb,hd,he⟩ := stats_at hx hs hp i t
  unfold check at hc
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hi,hz⟩,ht⟩,hsig⟩,hv⟩,hf⟩,hg⟩ := hc
  refine ⟨by unfold value;positivity,div_le_div_of_nonneg_right (by exact_mod_cast hi) (by norm_num),
    by positivity,⟨by positivity,(div_le_one (by norm_num)).mpr (by exact_mod_cast hz)⟩,?_,
    of_nonneg ha hsig,of_nonneg hb hv,of_pos hd hf,of_pos he hg⟩
  have hh : (ratio t.slope 10).Contains ((t.slope:ℝ)/10) := by simpa using num t.slope 10
  have hi' : (t.slope:ℝ)/10 ≤ 2.8 ↔ t.slope ≤ 28 := by
    rw [div_le_iff₀ (by norm_num),show (2.8:ℝ)*10 = 28 by norm_num]
    exact_mod_cast Iff.rfl
  simp only [hi']
  split at ht <;> rename_i h
  · rw [ite_eq_left h]
    exact sub_nonneg.mp (of_nonneg (n2.sub (hh.mul ((n2.mul hs).sub (norm_at hx hs)))) ht)
  rw [ite_eq_right h]
  exact sub_nonneg.mp (of_nonneg ((n27.div n10).sq.sub (n1.add ((n2.mul hh).mul hs))) ht)

/-- A terminal step is checked against the enclosure of the exact L2 radius. -/
def column (X S : FixedBox) (i : ℕ) : List Step → Bool
  | [] => pos (unit i - radius X S)
  | t::ts => check X S i t && column X S t.right ts

def Covered (x s : ℝ) : Prop :=
  ∀ y ∈ Set.Icc 0 (Extended.radius x s),
    ∃ l r h z : ℝ, Meets x s l r h z ∧ y ∈ Set.Icc l r

theorem column_sound {ts : List Step} (hc : column X S 0 ts) : Covered x s := by
  intro y hy
  have step (ls : List Step) (i : ℕ) (h : column X S i ls) (hl : value i ≤ y) :
      ∃ l r h z : ℝ, Meets x s l r h z ∧ y ∈ Set.Icc l r := by
    induction ls generalizing i with
    | nil =>
      have hu := sub_pos.mp (of_pos ((unit_at i).sub (radius_at hx hs)) h)
      exact False.elim (hu.not_ge (hl.trans hy.2))
    | cons t ls ih =>
      rw [column,Bool.and_eq_true] at h
      rcases le_or_gt y (value t.right) with hq|hq
      · exact ⟨_,_,_,_,check_sound hx hs hp h.1,hl,hq⟩
      exact ih _ h.2 hq.le
  exact step _ _ hc (by simpa [value] using hy.1)

/-- Interior split points are integer multiples of 10⁻⁷. Both adjoining
boxes include the split point itself. -/
inductive Tree where
  | leaf (ts : List Step)
  | dim (i : ℕ) (left right : Tree)
  | cap (i : ℕ) (left right : Tree)

def splitLeft (A : FixedBox) (i : ℕ) : FixedBox := ⟨A.lo,i*100000,A.ok⟩
def splitRight (A : FixedBox) (i : ℕ) : FixedBox := ⟨i*100000,A.hi,A.ok⟩

def Tree.accept (X S : FixedBox) : Tree → Bool
  | .leaf ts => column X S 0 ts
  | .dim i l r => l.accept (splitLeft X i) S && r.accept (splitRight X i) S
  | .cap i l r => l.accept X (splitLeft S i) && r.accept X (splitRight S i)

omit hx hs hp in
private lemma split (ha : A.Contains a) (i : ℕ) :
    (splitLeft A i).Contains a ∨ (splitRight A i).Contains a := by
  rcases le_total a (((↑i*100000:ℤ):ℝ)/FixedBox.S) with h|h
  · exact .inl (fun h₀ => ⟨(ha h₀).1,h⟩)
  exact .inr (fun h₀ => ⟨h,(ha h₀).2⟩)

theorem Tree.sound {t : Tree} (h : t.accept X S) : Covered x s := by
  induction t generalizing X S with
  | leaf ts => exact column_sound hx hs hp h
  | dim i l r hl hr =>
    rw [accept,Bool.and_eq_true] at h
    rcases split hx i with h'|h'
    · exact hl h' hs h.1
    exact hr h' hs h.2
  | cap i l r hl hr =>
    rw [accept,Bool.and_eq_true] at h
    rcases split hs i with h'|h'
    · exact hl hx h' h.1
    exact hr hx h' h.2

omit hx hs hp in
theorem Covered.extended {d : ℕ} {K : ℝ} (hd : 40 ≤ d) (g : Range (d+1) K K)
    (hs : 0.52 ≤ ExteriorHigh.s (d+1) K)
    (hc : Covered (LinkBounds.x d) (ExteriorHigh.s (d+1) K)) :
    ∀ y ∈ Set.Icc 0 (Localization.radius (d+1) K),
      ∃ b : Band, b.Extended d K ∧ y ∈ Set.Icc b.lo b.hi := by
  rw [← radius_eq hd]
  intro y hy
  obtain ⟨l,r,h,z,h₀,h₁⟩ := hc y hy
  exact ⟨_,h₀.extended hd g hs,h₁⟩

end SphericalCovering.ExteriorHigh.Weights.Arithmetic.Extended.Replay
