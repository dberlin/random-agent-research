module

public import AngularRootMiddle

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Real Set Exterior

/-- The left two charts use the linear minorant. At the shared endpoint
`x = 0` only the positive chart supplies the physical weight. -/
inductive Box where
  | far
  | near
  | positive
  deriving DecidableEq

namespace Box

/-- The endpoints in the polynomial coordinate `x / 3.5`. -/
def lo : Box → ℚ
  | .far => -1
  | .near => -1/2
  | .positive => 0

def hi : Box → ℚ
  | .far => -1/2
  | .near => 0
  | .positive => 1

def top : Box → ℚ
  | .far => 4/5
  | _ => 1

noncomputable section
variable {b : Box} {x T : ℝ}

/-- Physical rectangles, with the abscissa first and the projection second. -/
def rect (b : Box) : Set (ℝ × ℝ) :=
  Icc (3.5*(b.lo:ℝ)) (3.5*(b.hi:ℝ)) ×ˢ Icc (0:ℝ) b.top

def xAt (b : Box) (s : ℝ) := 3.5*((b.lo:ℝ)+((b.hi:ℝ)-b.lo)*s)
def tAt (b : Box) (t : ℝ) := (b.top:ℝ)*t

def Side (b : Box) (x : ℝ) : Prop := if b = .positive then 0 ≤ x else x < 0

def weight (b : Box) (x : ℝ) :=
  if b = .positive then angularM 46 x else
    2.67*((6-1)/(1-1/((46:ℕ):ℝ))-6*x*angularN 46 x)-angularM 46 x

lemma minorant_eq (hs : b.Side x) : minorant x = b.weight x := by
  unfold Side at hs
  unfold weight minorant
  split_ifs at hs ⊢ <;> first | rfl | linarith

/-- The quadratic projection alone removes the top fifth of the far-left
rectangle. The bound remains strict at the join `x = -1.75`. -/
lemma far_cap (hx : x ≤ -1.75) (hp : T ≤ 1-(√6.5-x)^2/(2*46)) : T < 0.8 := by
  have hr : 2.54 ≤ √6.5 := le_sqrt_of_sq_le (by norm_num)
  have h : 4.29 ≤ √6.5-x := by linarith only [hr,hx]
  linarith only [hp,pow_le_pow_left₀ (by norm_num) h 2]

theorem cover (ht : T ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (-3.5:ℝ) 3.5)
    (hp : T ≤ 1-(√6.5-x)^2/(2*46)) : ∃ b : Box, (x,T) ∈ b.rect ∧ b.Side x := by
  rcases le_or_gt x (-1.75) with h|h
  · refine ⟨.far,?_,h.trans_lt (by norm_num : (-1.75:ℝ) < 0)⟩
    norm_num [rect,lo,hi,top,mem_Icc]
    exact ⟨⟨by linarith only [hx.1],ht.1⟩,by linarith only [h],by linarith only [far_cap h hp]⟩
  rcases lt_or_ge x 0 with h'|h'
  · refine ⟨.near,?_,h'⟩
    norm_num [rect,lo,hi,top,mem_Icc]
    exact ⟨⟨by linarith only [h],ht.1⟩,h'.le,ht.2⟩
  · refine ⟨.positive,?_,h'⟩
    norm_num [rect,lo,hi,top,mem_Icc]
    exact ⟨⟨h',ht.1⟩,by linarith only [hx.2],ht.2⟩

/-- The two independent unit coordinates include both Bernstein endpoints. -/
lemma coordinates (h : (x,T) ∈ b.rect) :
    ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, x = b.xAt s ∧ T = b.tAt t := by
  obtain ⟨⟨hl,hu⟩,⟨ht,hT⟩⟩ := h
  dsimp only at hl hu
  have hw : (0:ℝ) < (b.hi:ℝ)-b.lo := by cases b <;> norm_num [lo,hi]
  have hp : (0:ℝ) < b.top := by cases b <;> norm_num [top]
  refine ⟨(x/3.5-b.lo)/((b.hi:ℝ)-b.lo),⟨div_nonneg ?_ hw.le,(div_le_one hw).mpr ?_⟩,
    T/b.top,⟨div_nonneg ht hp.le,(div_le_one hp).mpr hT⟩,?_,?_⟩
  · exact sub_nonneg.mpr ((le_div_iff₀' (by norm_num : (0:ℝ) < 3.5)).mpr hl)
  · exact sub_le_sub ((div_le_iff₀' (by norm_num : (0:ℝ) < 3.5)).mpr hu) le_rfl
  · rw [xAt,mul_div_cancel₀ _ hw.ne',add_sub_cancel]
    ring
  · rw [tAt,mul_div_cancel₀ _ hp.ne']

/-- Local proof obligation after removing the geometric feasibility tests. -/
def Control (b : Box) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∀ {x T : ℝ}, x = b.xAt s → T = b.tAt t →
    x ≠ axis 46 6.5 T → T ∈ Icc (0:ℝ) 1 → x ∈ Icc (-3.5:ℝ) 3.5 →
    b.Side x → minorant x = b.weight x → Nonempty (ControlAt T x)

end
end Box

theorem controls_of_boxes (hfar : Box.Control .far) (hnear : Box.Control .near)
    (hpositive : Box.Control .positive) : Controls := by
  intro T ht x hx _ hp hne
  have hxc := Ioo_subset_Icc_self hx
  obtain ⟨b,hb,hs⟩ := Box.cover ht hxc hp
  obtain ⟨s,hs',t,ht',ex,et⟩ := Box.coordinates hb
  have h : b.Control := by cases b <;> assumption
  exact h s hs' t ht' ex et hne ht hxc hs (Box.minorant_eq hs)

end SphericalCovering.AngularLoss.AngularRoot.Cell
