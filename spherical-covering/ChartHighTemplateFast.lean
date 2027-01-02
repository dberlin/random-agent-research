module

public import ChartHighTemplateGroup

@[expose] public section
namespace SphericalCovering.ChartHighTemplate.Fast
open ChartGaussian.TestData ChartGaussian.Moments.Mass.Taylor.JetBall ChartConcentration
open ChartFixed ChartDerivBox ChartHighTree ChartHighWide ChartAdaptive ChartQuotient.Input
open ChartPartition ChartShared Real

variable {n N a b stride i j : ℕ}

/-- A derivative block does not use its midpoint value. Supply the exact
point to `Group.Check` rather than evaluating a third pair of recurrences. -/
noncomputable def exactNode (n : ℕ) (x : ℝ) : Node :=
  ⟨⟨Bound.pt (exitH n x),Bound.pt (ChartIdent.exitL n x),Bound.pt (kappaOne n x),Bound.pt (kappaTwo n x)⟩,
   Bound.pt (exitH (n-1) x),Bound.pt (exitH (n-1) x-x),Bound.pt (exitH n x-x)⟩

lemma exactNode_at (n : ℕ) (x : ℝ) : (exactNode n x).At n x :=
  ⟨⟨Bound.point _,Bound.point _,Bound.point _,Bound.point _⟩,Bound.point _,Bound.point _,Bound.point _⟩

def segment (n N a b : ℕ) :=
  decide (3 < n ∧ a ≤ b ∧ b < N ∧ valid n N a = true ∧ valid n N b = true ∧
    (hc n N a b).ok = true ∧ 0 < (hc n N a b).lo ∧ ok (rates n N a b) = true)

lemma segment_sound (h : segment n N a b = true) : Wide n N a b (boxes (rates n N a b)) := by
  obtain ⟨hn,hab,hb,vl,vr,hc,hp,hs⟩ := of_decide_eq_true h
  have d : Data n N a b := ⟨hn,vl,vr⟩
  let G : Group := ⟨node n N a,node n N b,exactNode n (grid N (mid a b))⟩
  have e : G.Check n N a b := ⟨hn,hab,hb,node_at vl,node_at vr,exactNode_at _ _,
    lt_min (precise vl).2.2.1 (precise vr).2.2.1,d.speed.pos hc hp⟩
  exact .widen (.leaf e) (d.rates_at.covers hs)

/-- Consecutive segments start at the preceding endpoint. Only the final
segment may be shorter than the selected stride. -/
def edge (stride a b k : ℕ) := min (a+k*stride) b

def walk (n N stride a b : ℕ) : ℕ → Bool × Four FixedBox
  | 0 => (segment n N a (edge stride a b 1),rates n N a (edge stride a b 1))
  | k+1 =>
    let prev := walk n N stride a b k
    let i := edge stride a b (k+1)
    let j := edge stride a b (k+2)
    (prev.1 && segment n N i j,merge prev.2 (rates n N i j))

lemma walk_sound {k : ℕ} (h : (walk n N stride a b k).1 = true) :
    Wide n N a (edge stride a b (k+1)) (boxes (walk n N stride a b k).2) := by
  induction k with
  | zero => exact segment_sound h
  | succ k ih =>
    rw [walk] at h ⊢
    obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true _ _).mp h
    rw [join_boxes]
    exact .split (ih h₁) (segment_sound h₂)

variable {l u : ℤ} {F : Frame} {I : Hull} {μ : Enclosure} {ch : Channel}
  {d mass : FixedBox} {D M t₀ t₁ : ℝ}

def near (stride n : ℕ) (F : Frame) (ch : Channel) (d : FixedBox) (l u : ℤ) (i k : ℕ) :=
  let b := i+k+1
  let w := walk n 4096 stride i b (k/stride)
  decide (0 ≤ l ∧ l ≤ u ∧ i ≤ l.toNat ∧ u.toNat ≤ b ∧ i ≤ F.lo ∧ F.hi ≤ b ∧
    edge stride i b (k/stride+1) = b ∧ valid n 4096 l.toNat = true ∧ w.1 = true ∧
    charge n 4096 l.toNat w.2 ch F.mu F.gap F.h d = true)

lemma near_sound (s : Fits F I μ t₀ t₁) (hd : d.Contains D)
    (h : near stride n F ch d l u i j = true) : Tree n I μ t₀ t₁ ch D (atGrid l) (atGrid u) := by
  unfold near at h
  obtain ⟨hl,hu,hi,hj,h₁,h₂,he,v,r,p⟩ := of_decide_eq_true h
  have w := walk_sound r
  rw [he] at w
  rw [at_nat hl,at_nat (hl.trans hu)]
  exact ChartHighWide.deriv w (by omega) v hi hj ((grid_mono _ h₁).trans s.lo)
    (s.hi.trans (grid_mono _ h₂)) s.mu s.gap s.h.hi hd p

def eval (stride n : ℕ) (F : Frame) (ch : Channel) (d : FixedBox) : {l u : ℤ} → Plan l u → Bool
  | l,u,.direct p => evaluate n F ch d (a := l) (b := u) (.direct p)
  | l,u,.deriv i k => near stride n F ch d l u i k
  | _,_,.split _ p q => eval stride n F ch d p && eval stride n F ch d q

lemma eval_sound (s : Fits F I μ t₀ t₁) (hd : d.Contains D) {p : Plan l u}
    (h : eval stride n F ch d p = true) : Tree n I μ t₀ t₁ ch D (atGrid l) (atGrid u) := by
  induction p with
  | direct p => exact tree s hd (p := .direct p) h
  | deriv i k => exact near_sound s hd (stride := stride) (i := i) (j := k) h
  | split c l r hl hr =>
    rw [eval,Bool.and_eq_true] at h
    exact .split (hl h.1) (hr h.2)

def test (stride n : ℕ) (F : Frame) (mass : FixedBox) (ch : Channel) (w : Witness l) :=
  let d := FixedBox.point w.coeff
  ChartHighPrice.tailTest ch w.tail F.h F.gap d mass (FixedBox.point w.err) &&
    eval stride n F ch d w.plan

lemma channel (s : Fits F I μ t₀ t₁) (hm : mass.Contains M) {w : Witness l}
    (h : test stride n F mass ch w = true) : ChannelTest n I μ t₀ t₁ (atGrid l) M ch w.error := by
  obtain ⟨ht,hp⟩ := (Bool.and_eq_true _ _).mp h
  apply ChartHighPrice.channel s.h.hi s.gap (FixedBox.point_at w.coeff) hm (FixedBox.point_at w.err) ht
  rw [← show atGrid 3584 = 7/8 by norm_num [atGrid]]
  exact eval_sound s (FixedBox.point_at _) hp

def pass (stride : ℕ) (m : Mesh l) (n : ℕ) (F : Frame) (mass : FixedBox) :=
  test stride n F mass .kappa m.kappa && test stride n F mass .line m.line &&
    test stride n F mass .transverse m.transverse && test stride n F mass .correction m.correction

theorem grouped (stride : ℕ) {s : Card} {q : Costs} {m : Mesh s.start} {order : ℕ}
    (psi : Enclosure) (path : PricePath s.n order s.center)
    (h : s.valid q m = true) (hw : window F s.frame = true) (hm : pass stride m s.n F s.mass = true)
    (bounds : (Card.data (Card.affine_of_valid h) path).input.Quotients (s.hull psi))
    (rows : Rows s.n s.left s.U s.δ q.real 0 (√((s.n:ℝ)-2))) :
    Checked s.n s.left s.right := by
  refine Card.checkedBy psi path h ?_ bounds rows
  intro hl hu hn hmass
  simp only [Card.valid,Bool.and_eq_true] at h
  have hf := fits hw (Card.fits psi h.1.1.2)
  simp only [pass,Bool.and_eq_true] at hm
  have hp : 0 < (s.n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  exact ⟨sub_nonneg.mpr ((div_le_one hp).mpr (sub_le_sub hu le_rfl)),
    sub_le_self _ (div_nonneg (sub_nonneg.mpr hl) hp.le),channel hf hmass hm.1.1.1,
    channel hf hmass hm.1.1.2,channel hf hmass hm.1.2,channel hf hmass hm.2⟩

end SphericalCovering.ChartHighTemplate.Fast
