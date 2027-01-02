module

public import ChartEndpoint

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartAdaptive
open Real Set ChartConcentration ChartIdent ChartMesh ChartExitGrid ChartExitTail ChartDerivBox ChartEndpoint
open ChartGaussian.TestData ChartQuotient.Input

/-! A certificate uses fixed endpoint enclosures and scalar comparisons.
The four channels can switch independently between the direct and the
wide derivative estimates, including on the same unit cell. -/
variable {n N : ℕ} {r a b c K x z p t₀ t₁ M e D u l U : ℝ} {I : Hull} {μ : Enclosure}
  {B : Four Enclosure} {ch : Channel} {h : Initial n r}

inductive Values (n : ℕ) : ℝ → ℝ → Four Enclosure → Prop where
  | south {a b : ℝ} {v w : Edge} : -1 < a → b ≤ 0 → v.At n a → w.At n b →
      0 ≤ v.H.lo → b ≤ w.h.lo → Values n a b (v.southern w n a b)
  | group {N i j : ℕ} {G : Group} : G.Check n N i j →
      Values n (grid N i) (grid N j) (G.values n N i j)

lemma Values.sound (v : Values n a b B) (hn : 3 < n) (hc : c ∈ Icc a b) :
    c ∈ Ioo (-1:ℝ) 1 ∧ B.At (exitH n c) (exitL n c) (kappaOne n c) (kappaTwo n c) := by
  cases v with
  | south ha hb hv hw hp hq =>
    exact ⟨⟨ha.trans_le hc.1,(hc.2.trans hb).trans_lt zero_lt_one⟩,Edge.south hv hw hn ha hb hc hp hq⟩
  | group hg =>
    have hm := hg.inside hc
    exact ⟨⟨neg_one_lt_zero.trans_le hm.1,hm.2⟩,hg.values hc⟩

inductive Floor (n : ℕ) (I : Hull) (a b p : ℝ) : Prop where
  | left {v : Edge} : b ∈ Ioo (-1:ℝ) 1 → v.At n b → Edge.Left I v p → Floor n I a b p
  | right {A : Enclosure} {z : ℝ} : a ∈ Ioo (-1:ℝ) 1 → A.Contains (exitH (n-1) a) →
      0 ≤ z → z*I.gap.hi ≤ A.lo-I.h.hi → p ≤ exp z-1-z → Floor n I a b p

lemma Floor.sound (f : Floor n I a b p) (hi : I.Contains n h.t K)
    (hc : c ∈ Ioo (-1:ℝ) 1) (hab : c ∈ Icc a b) : p ≤ exitP h.ref c := by
  cases f with
  | left hb hv hx => exact hx.floor hi hv hb hc hab.2
  | @right A z ha hv hz hh hp =>
    have ht := (hv.1.trans (H_mono (by have := h.dim; omega : 2 < n-1) ha hc hab.1))
    have hm : z*I.gap.hi ≤ exitH (n-1) c-I.h.hi := hh.trans (sub_le_sub ht le_rfl)
    exact hp.trans (Price.right hi (Bound.point _) hc hz hm)

inductive Tree (n : ℕ) (I : Hull) (μ : Enclosure) (t₀ t₁ : ℝ) (ch : Channel) (D : ℝ) :
    ℝ → ℝ → Prop where
  | direct {a b p : ℝ} {B : Four Enclosure} : Values n a b B → Floor n I a b p →
      (ch.directBound B I μ)^2 ≤ D^2*p → Tree n I μ t₀ t₁ ch D a b
  | deriv {N i j v w : ℕ} {B : Four Enclosure} {A : Node} :
      Wide n N i j B → A.At n (grid N v) → i ≤ v → w ≤ j →
      grid N i ≤ t₀ → t₁ ≤ grid N j → Bound.mag (ch.range B μ)^2*Wide.scale I A ≤ D^2 →
      Tree n I μ t₀ t₁ ch D (grid N v) (grid N w)
  | split {a b c : ℝ} : Tree n I μ t₀ t₁ ch D a b → Tree n I μ t₀ t₁ ch D b c →
      Tree n I μ t₀ t₁ ch D a c

lemma Tree.sound (q : Tree n I μ t₀ t₁ ch D a b) (hi : I.Contains n h.t K)
    (ht : h.t ∈ Icc t₀ t₁) (hm : μ.Contains (ChartRefine.mu n u)) :
    Mesh h.ref (ch.error n (ChartRefine.mu n u) h.t) D a b := by
  induction q with
  | direct hv hf hs =>
    exact .leaf (ChartDerivBox.direct h ch hi hm (fun _ hc => (hv.sound h.dim hc).2)
      (fun _ hc => hf.sound hi (hv.sound h.dim hc).1 hc) hs)
  | deriv hw ha hi' hj hlo hhi hs =>
    exact .leaf (hw.block h ch hi hm ha hi' hj ⟨hlo.trans ht.1,ht.2.trans hhi⟩ hs)
  | split _ _ q₁ q₂ => exact .split q₁ q₂

structure ChannelTest (n : ℕ) (I : Hull) (μ : Enclosure) (t₀ t₁ a M : ℝ) (ch : Channel) (e : ℝ) : Prop where
  sign : 0 ≤ e
  budget : ∃ D x z : ℝ, D^2*M ≤ e^2 ∧ x ∈ Ioo (0:ℝ) 1 ∧ 0 ≤ z ∧
    z*I.gap.hi ≤ x-I.h.hi ∧ cost ch ^ 2 ≤ D^2*(exp z-1-z) ∧ Tree n I μ t₀ t₁ ch D a x

lemma ChannelTest.sound (q : ChannelTest n I μ t₀ t₁ a M ch e) (hi : I.Contains n h.t K)
    (ht : h.t ∈ Icc t₀ t₁) (hm : μ.Contains (ChartRefine.mu n u))
    (hmu : ChartRefine.mu n u ∈ Icc (0:ℝ) 1) :
    Charge h.ref (ch.error n (ChartRefine.mu n u) h.t) a M e := by
  obtain ⟨d,y,v,hd,hy,hv,hh,hs,hq⟩ := q.budget
  exact ⟨q.sign,d,y,hd,hq.sound hi ht hm,ChartEndpoint.tail ch hi hmu hy hv hh hs⟩

def band (n : ℕ) (l U : ℝ) : Enclosure := ⟨ChartRefine.mu n U,ChartRefine.mu n l⟩

structure Tests (n : ℕ) (I : Hull) (t₀ t₁ l U a M eκ eL eT eJ : ℝ) : Prop where
  low : 0 ≤ (band n l U).lo
  high : (band n l U).hi ≤ 1
  kappa : ChannelTest n I (band n l U) t₀ t₁ a M .kappa eκ
  line : ChannelTest n I (band n l U) t₀ t₁ a M .line eL
  transverse : ChannelTest n I (band n l U) t₀ t₁ a M .transverse eT
  correction : ChannelTest n I (band n l U) t₀ t₁ a M .correction eJ

theorem Tests.charges {eκ eL eT eJ : ℝ} (q : Tests n I t₀ t₁ l U a M eκ eL eT eJ)
    (hi : I.Contains n h.t K) (ht : h.t ∈ Icc t₀ t₁) (hu : u ∈ Icc l U) :
    Charges h u a M eκ eL eT eJ := by
  have hd : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by have := h.dim; omega))
  have hmono : Antitone (ChartRefine.mu n) := fun _ _ hle =>
    sub_le_sub_left (div_le_div_of_nonneg_right (sub_le_sub hle le_rfl) hd) _
  have hm : (band n l U).Contains (ChartRefine.mu n u) := ⟨hmono hu.2,hmono hu.1⟩
  have hr : ChartRefine.mu n u ∈ Icc (0:ℝ) 1 := ⟨q.low.trans hm.1,hm.2.trans q.high⟩
  exact ⟨q.kappa.sound hi ht hm hr,q.line.sound hi ht hm hr,
    q.transverse.sound hi ht hm hr,q.correction.sound hi ht hm hr⟩

end SphericalCovering.ChartAdaptive
