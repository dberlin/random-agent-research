module

public import FaceMatchingSchur

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Matching
open Real Finset Disphenoid

/-- Simultaneously clip the absolute opposite differences at a common
threshold. On each affine piece exactly the largest gaps move. -/
def clip (a A t : ℝ) := (a+A+max (-t) (min t (a-A)))/2

lemma clip_fixed {a A t : ℝ} (h : |a-A| ≤ t) : clip a A t = a := by
  rw [clip,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]; ring

lemma clip_gap {a A t : ℝ} (ht : 0 ≤ t) (ha : t ≤ a-A) :
    clip a A t = (a+A+t)/2 ∧ clip A a t = (a+A-t)/2 := by
  rw [clip,clip,min_eq_left ha,max_eq_right (by linarith),min_eq_right (by linarith),
    max_eq_left (by linarith)]
  exact ⟨rfl,by ring⟩

lemma clip_cap {a A t m : ℝ} (ht : 0 ≤ t) (ha : a ≤ m) (hA : A ≤ m) : clip a A t ≤ m := by
  have he : max (-t) (min t (a-A)) ≤ 2*m-a-A :=
    max_le (by linarith) ((min_le_right _ _).trans (by linarith))
  unfold clip; linarith only [he]

lemma clip_sum {a A t : ℝ} (ht : 0 ≤ t) : clip a A t + clip A a t = a+A := by
  rcases le_total |a-A| t with h|h
  · rw [clip_fixed h,clip_fixed (by rw [abs_sub_comm]; exact h)]
  rcases le_total A a with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)] at h
    rw [(clip_gap ht h).1,(clip_gap ht h).2]; ring
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he)] at h
  rw [(clip_gap ht h).1,(clip_gap ht h).2]; ring

variable {a A u v t : ℝ}

def mix (x y t : ℝ) := (1-t)*x+t*y

lemma mix_between (ht : t ∈ Set.Ioo (0:ℝ) 1) (h : u ≤ v) : mix v u t ∈ Set.Icc u v := by
  unfold mix
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr h)]
  · linarith only [mul_nonneg ht.1.le (sub_nonneg.mpr h)]

def Piece (u v d : ℝ) : Prop := d ≤ u ∨ v ≤ d

def interpolated (a A v u t : ℝ) := mix (clip a A v) (clip a A u) t

lemma gap_dichotomy (hu : 0 ≤ u) (huv : u ≤ v) (hp : Piece u v |a-A|) (t : ℝ) :
    (interpolated a A v u t = a ∧ interpolated A a v u t = A ∧ |a-A| ≤ u ∧
      clip a A v = clip a A u ∧ clip A a v = clip A a u) ∨
    (interpolated a A v u t - interpolated A a v u t = mix v u t ∧
      clip a A v-clip a A u = (v-u)/2 ∧ clip A a v-clip A a u = -(v-u)/2) ∨
    (interpolated A a v u t - interpolated a A v u t = mix v u t ∧
      clip A a v-clip A a u = (v-u)/2 ∧ clip a A v-clip a A u = -(v-u)/2) := by
  rcases hp with hs|hl
  · left
    have hs' := (abs_sub_comm A a).trans_le hs
    unfold interpolated mix
    rw [clip_fixed hs,clip_fixed hs',clip_fixed (hs.trans huv),clip_fixed (hs'.trans huv)]
    exact ⟨by ring,by ring,hs,rfl,rfl⟩
  right
  have aux {x y : ℝ} (h : v ≤ x-y) :
      interpolated x y v u t - interpolated y x v u t = mix v u t ∧
      clip x y v-clip x y u = (v-u)/2 ∧ clip y x v-clip y x u = -(v-u)/2 := by
    unfold interpolated mix
    rw [(clip_gap (hu.trans huv) h).1,(clip_gap (hu.trans huv) h).2,
      (clip_gap hu (huv.trans h)).1,(clip_gap hu (huv.trans h)).2]
    exact ⟨by ring,by ring,by ring⟩
  rcases le_total A a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hl
    exact Or.inl (aux hl)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at hl
  exact Or.inr (aux hl)

lemma interpolated_gap (hu : 0 ≤ u) (huv : u ≤ v) (hp : Piece u v |a-A|)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    |interpolated a A v u t-interpolated A a v u t| ≤ mix v u t := by
  have hm := (mix_between ht huv).1
  rcases gap_dichotomy hu huv hp t with ⟨h,h',hl,_⟩|⟨h,_⟩|⟨h,_⟩
  · rw [h,h']; exact hl.trans hm
  · rw [h,abs_of_nonneg (hu.trans hm)]
  · rw [abs_sub_comm,h,abs_of_nonneg (hu.trans hm)]

lemma clip_contribution (hu : 0 ≤ u) (huv : u ≤ v) (hp : Piece u v |a-A|) (t f g : ℝ)
    (h : interpolated a A v u t-interpolated A a v u t = mix v u t → g ≤ f)
    (h' : interpolated A a v u t-interpolated a A v u t = mix v u t → f ≤ g) :
    0 ≤ (clip a A v-clip a A u)*f+(clip A a v-clip A a u)*g := by
  rcases gap_dichotomy hu huv hp t with ⟨_,_,_,he,he'⟩|⟨he,h₁,h₂⟩|⟨he,h₁,h₂⟩
  · rw [he,he']; simp
  · rw [h₁,h₂]; linarith only [mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr (h he))]
  · rw [h₁,h₂]; linarith only [mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr (h' he))]

/-- Three possible knots suffice; their order and multiplicity do not
require a choice of enumeration of the coordinates. -/
lemma three_cells (a b c : ℝ) (p : ℝ → ℝ) (h : ∀ u v : ℝ, 0 ≤ u → u < v →
    v ≤ max |a| (max |b| |c|) → Piece u v |a| → Piece u v |b| → Piece u v |c| → p v ≤ p u) :
    p (max |a| (max |b| |c|)) ≤ p 0 := by
  let M := max |a| (max |b| |c|)
  have splitK (r u v : ℝ) (hu : u < v)
      (hc : ∀ x y, u ≤ x → x < y → y ≤ v → Piece x y r → p y ≤ p x) : p v ≤ p u := by
    rcases le_or_gt r u with hr|hr
    · exact hc u v le_rfl hu le_rfl (Or.inl hr)
    rcases le_or_gt v r with he|he
    · exact hc u v le_rfl hu le_rfl (Or.inr he)
    exact (hc r v hr.le he le_rfl (Or.inl le_rfl)).trans (hc u r le_rfl hr he.le (Or.inr le_rfl))
  have liftPiece {x y r u v : ℝ} (hx : u ≤ x) (hy : y ≤ v) (he : Piece u v r) : Piece x y r :=
    he.imp (fun hh => hh.trans hx) (fun hh => hy.trans hh)
  have hm : 0 ≤ M := (abs_nonneg a).trans (le_max_left _ _)
  rcases hm.eq_or_lt with he|he
  · exact le_of_eq (congrArg p he.symm)
  refine splitK |a| 0 M he fun x y hx hxy hy ha => ?_
  refine splitK |b| x y hxy fun u v hu huv hv hb => ?_
  refine splitK |c| u v huv fun i j hi hij hj hc => ?_
  exact h i j ((hx.trans hu).trans hi) hij (hj.trans (hv.trans hy))
    (liftPiece (hu.trans hi) (hj.trans hv) ha) (liftPiece hi hj hb) hc

end PachSelection.Orthant.Matching
