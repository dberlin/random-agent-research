module

public import ExteriorAxisTable

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.Roots
open Axis Axis.Certificate SignedTangent Real Set ConeTransfer
open scoped Classical
local notation "H" => SignedTangent.H

/-! Eliminate K at the common root. For logarithmic rates p and q the
reciprocal kernels are a/n and b/n. In particular K = b/d, and the
reference is √(bd)/n. This avoids division by K-1 near the open endpoint. -/

def a (n t p : ℝ) := (n-1)*t+rad n t*p
def d (n t q : ℝ) := t+rad n t*q
def b (n t q : ℝ) := (n-1)*t+d n t q

def ceiling (s : Strip) := if s = .first then (0.90:ℝ) else 0.96

variable {n : ℕ} {s : Strip} {K t c ε : ℝ}

private lemma flux_L (hn : 3 < (n:ℝ)) (ht : t ∈ band n) :
    0 < b n t (logRate n n t) ∧
    b n t (logRate n n t)*L n t = H n t*d n t (logRate n n t) := by
  have hp : 0 < (n:ℝ) := by linarith
  have hm : 2 < (n:ℝ) := by linarith
  have hj := J_pos hp hm ht
  have hq := q_pos hp hm ht
  have hb : b n t (logRate n n t) = n*J n n t/q n n t := by
    rw [← logRate_flux hp hm ht,b,d]; ring
  refine ⟨by rw [hb]; positivity,?_⟩
  have hd : d n t (logRate n n t) = b n t (logRate n n t)-((n:ℝ)-1)*t := by rw [b]; ring
  rw [hd,hb,L_formula,SignedTangent.R]
  field_simp

/-- Transfer certified endpoint tests on q to a half-open bracket on t.
No uniqueness or endpoint limit for an approximate root is needed. -/
theorem bracket_root (hs : s.Covers n K) (ht : t ∈ band n) (he : H n t = K*L n t)
    {l r y : ℝ} (hy : 0 ≤ y) (hn : (n:ℝ) = 41*(1+y)) (hl : 0 ≤ l) (hlr : l < r)
    (hr : r ≤ 2.1)
    (hL : b n l (lowQ.atX y l) ≤ s.b.lo*d n l (lowQ.atX y l))
    (hR : (s.b.hi+0.000001)*d n r (highQ.atX y r) ≤ b n r (highQ.atX y r)) :
    t ∈ Ico l r := by
  have hn₃ : 3 < (n:ℝ) := by linarith [hs.1]
  have hp : 0 < (n:ℝ) := by linarith
  have hk := zero_lt_one.trans hs.2.1
  have hkb : 1 ≤ s.b.lo := by cases s <;> norm_num [Strip.b]
  have hr₀ := hl.trans_lt hlr
  have hr₁ : 2.1 < √(n:ℝ) := lt_sqrt_of_sq_lt (by linarith [hs.1])
  have hlb : l ∈ band n := ⟨by linarith,by linarith⟩
  have hrb : r ∈ band n := ⟨by linarith,by linarith⟩
  obtain ⟨bl,el⟩ := flux_L hn₃ hlb
  obtain ⟨br,er⟩ := flux_L hn₃ hrb
  have hdl := mul_le_mul_of_nonneg_left (Axis.Certificate.bracket hs.1 hlb hl hy hn).2.2.1
    (rad_pos hp hlb).le
  have hdr := mul_le_mul_of_nonneg_left (Axis.Certificate.bracket hs.1 hrb hr₀.le hy hn).2.2.2
    (rad_pos hp hrb).le
  have hd (z : ℝ) (hz : z ∈ band n) : 0 < d n z (logRate n n z) := by
    obtain ⟨hb,hf⟩ := flux_L hn₃ hz
    exact pos_of_mul_pos_right (hf ▸ mul_pos hb (L_pos hn₃ hz) : 0 < H n z*d n z (logRate n n z))
      (H_pos hn₃ hz).le
  constructor
  · by_contra! h
    have h₀ : b n l (logRate n n l) ≤ K*d n l (logRate n n l) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hs.2.2.1 (hd l hlb).le)
      unfold b d at hL ⊢
      linarith only [hL,hdl,mul_le_mul_of_nonneg_right hkb (sub_nonneg.mpr hdl)]
    have h₁ : H n l ≤ K*L n l := by
      apply le_of_mul_le_mul_right _ (hd l hlb)
      linarith only [el,mul_le_mul_of_nonneg_right h₀ (L_pos hn₃ hlb).le]
    exact (H_strict hn₃ ht hlb h).not_ge (h₁.trans (he.symm ▸
      mul_le_mul_of_nonneg_left (order hn₃ ht hlb h.le).2.2 hk.le))
  · by_contra! h
    have h₀ : K*d n r (logRate n n r) < b n r (logRate n n r) := by
      refine lt_of_lt_of_le (mul_lt_mul_of_pos_right
        (show K < s.b.hi+0.000001 by linarith [hs.2.2.2]) (hd r hrb)) ?_
      have hh : 1 ≤ s.b.hi+0.000001 := by linarith [hs.2.1,hs.2.2.2]
      unfold b d at hR ⊢
      linarith only [hR,hdr,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hdr)]
    have h₁ : K*L n r < H n r := by
      apply lt_of_mul_lt_mul_right _ (hd r hrb).le
      linarith only [er,mul_lt_mul_of_pos_right h₀ (L_pos hn₃ hrb)]
    have h₂ := order hn₃ hrb ht h
    linarith only [he,h₁,h₂.2.1,mul_le_mul_of_nonneg_left h₂.2.2 hk.le]

/-- Cleared scalar checks. Using opposite corners in the products avoids
assuming monotonicity of either of the two derivatives. -/
structure Checks (s : Strip) (n t p P q Q : ℝ) : Prop where
  left : (Slope.row s).left^2*n^2 ≤ b n t q*d n t q
  right : b n t Q*d n t Q ≤ (Slope.row s).right^2*n^2
  lower : s.b.root^2*(n-1)^2*b n t Q ≤ a n t p^2*d n t q
  upper : a n t P^2*d n t Q ≤ ceiling s^2*(n-1)^2*b n t q
  beta : s.b.beta^2*b n t Q*(n-t*d n t q)^2 ≤ (0.995:ℝ)^2*d n t q^3
  slope : n*(n-1)-a n t p*d n t q ≤ s.b.slope*b n t q*(rad n t*p)
  curvature : s.b.curvature*(n-1)*(rad n t*P)*(n-t*d n t q) ≤
    0.995*a n t p*(n*(n-1)-a n t P*d n t Q)

private lemma checks_mono {n x p P q Q u v : ℝ} (hn : 41 ≤ n) (hx : 0 ≤ x)
    (hr : 0 < rad n x) (hp : 0 < p) (hq : 0 < q)
    (hu : p ≤ u) (hu' : u ≤ P) (hv : q ≤ v) (hv' : v ≤ Q)
    (hd : 0 < n-x*d n x v) (h : Checks s n x p P q Q) : Checks s n x u u v v := by
  have hm : 0 < n-1 := by linarith
  have hsl : 0 ≤ s.b.slope := by cases s <;> norm_num [Strip.b]
  have hcu : 0 ≤ s.b.curvature := by cases s <;> norm_num [Strip.b]
  have hu₀ := hp.trans_le hu
  have hu₁ := hu₀.trans_le hu'
  have ha : 0 < a n x p := by unfold a; positivity
  have hd₀ : 0 < d n x q := by unfold d; positivity
  have hb : 0 < b n x q := by unfold b; positivity
  have ha₁ : a n x p ≤ a n x u := by unfold a; gcongr
  have ha₂ : a n x u ≤ a n x P := by unfold a; gcongr
  have hd₁ : d n x q ≤ d n x v := by unfold d; gcongr
  have hd₂ : d n x v ≤ d n x Q := by unfold d; gcongr
  have hb₁ : b n x q ≤ b n x v := by unfold b; gcongr
  have hb₂ : b n x v ≤ b n x Q := by unfold b; gcongr
  have hA := ha.trans_le ha₁
  have hD := hd₀.trans_le hd₁
  have hB := hb.trans_le hb₁
  have hA' := hA.trans_le ha₂
  have hB' := hB.trans_le hb₂
  have hj : n-x*d n x v ≤ n-x*d n x q := by gcongr
  have hJ := hd.trans_le hj
  have ht : 0 ≤ n*(n-1)-a n x P*d n x Q := nonneg_of_mul_nonneg_right
    ((show 0 ≤ s.b.curvature*(n-1)*(rad n x*P)*(n-x*d n x q) by positivity).trans h.curvature)
    (by positivity)
  refine ⟨h.left.trans ?_,le_trans ?_ h.right,le_trans ?_ (h.lower.trans ?_),
    le_trans ?_ (h.upper.trans ?_),le_trans ?_ (h.beta.trans ?_),
    le_trans ?_ (h.slope.trans ?_),le_trans ?_ (h.curvature.trans ?_)⟩ <;> gcongr

private lemma kernel_eq (hn : 3 < (n:ℝ)) (ht : t ∈ band n) :
    angularM n t = n/a n t (logRate n (n-1) t) ∧
    angularN n t = n/b n t (logRate n n t) := by
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hm : 2 < (n:ℝ)-1 := by linarith
  have hm₀ : 0 < (n:ℝ)-1 := by linarith
  have hn' : 2 < (n:ℝ) := by linarith
  rw [mass_eq hn ht,retained_eq hn ht,a,logRate_flux hn₀ hm ht,
    show b n t (logRate n n t) = n*J n n t/q n n t by
      rw [← logRate_flux hn₀ hn' ht,b,d]; ring]
  unfold SignedTangent.R
  have hj := J_pos hn₀ hm ht
  have hq := q_pos hn₀ hm ht
  have hj' := J_pos hn₀ hn' ht
  have hq' := q_pos hn₀ hn' ht
  constructor <;> field_simp

structure Result (s : Strip) (n : ℕ) (K t : ℝ) : Prop where
  reference_mem : reference n K t ∈ Icc (Slope.row s).left (Slope.row s).right
  signs : ∀ c, 0.995 ≤ tangentValue n c t → RootSigns s n K c t 0.995

private lemma recover (hs : s.Covers n K) (ht : t ∈ band n)
    {p q : ℝ} (ha : 0 < a n t p) (hb : 0 < b n t q) (hd : 0 < d n t q)
    (hm : angularM n t = n/a n t p) (hn : angularN n t = n/b n t q)
    (hk : K*d n t q = b n t q) (h : Checks s n t p p q q) : Result s n K t := by
  have h₃ : 3 < (n:ℝ) := by linarith [hs.1]
  have hp : 0 < (n:ℝ) := by linarith
  have hm₀ : 0 < (n:ℝ)-1 := by linarith
  have hk₁ := sub_pos.mpr hs.2.1
  have hk₀ := zero_lt_one.trans hs.2.1
  have hkd : K = b n t q/d n t q := (eq_div_iff hd.ne').mpr hk
  have he : (K-1)*d n t q = ((n:ℝ)-1)*t := by rw [sub_mul,hk,b]; ring
  have href : reference n K t = √K*d n t q/n := by
    rw [reference,regularA]
    field_simp
    linarith only [he]
  have href₂ : reference n K t^2 = b n t q*d n t q/(n:ℝ)^2 := by
    rw [href,div_pow,mul_pow,sq_sqrt hk₀.le,← hk]; ring
  have hM : centerM n t = ((n:ℝ)-1)/a n t p := by rw [centerM,hm]; field_simp
  have hQ : centerQ n t = rad n t*p/a n t p := by
    rw [centerQ,hm]; field_simp; unfold a; ring
  have hB : centerB n t = -(n*(n-1)-a n t p*d n t q)/(a n t p*b n t q) := by
    rw [centerB,hm,hn]; field_simp; unfold b; ring
  have hD : centerD n K t = ((n:ℝ)-1)*(n-t*d n t q)/(a n t p*d n t q) := by
    rw [centerD,hQ,hB,hkd]; field_simp; unfold a; ring
  constructor
  · constructor
    · apply le_of_sq_le_sq _ (by rw [href]; positivity)
      rw [href₂,le_div_iff₀ (by positivity)]
      exact h.left
    apply le_of_sq_le_sq _ (by cases s <;> norm_num [Slope.row])
    rw [href₂,div_le_iff₀ (by positivity)]
    exact h.right
  intro c hc
  have hprice := hc
  rw [tangentValue_eq h₃ ht,le_div_iff₀ (mass_pos_ray h₃ ht)] at hprice
  have hc₀ : 0 < c := by
    unfold tangentValue at hc
    have hpos := q_pos hp (by linarith : 2 < (n:ℝ)-1) ht
    have hz := q_pos hp (by linarith : 2 < (n:ℝ)-1)
      (show (0:ℝ) ∈ band n from ⟨neg_lt_zero.mpr (sqrt_pos.mpr hp),sqrt_pos.mpr hp⟩)
    rw [le_div_iff₀ hpos] at hc
    exact pos_of_mul_pos_left ((show 0 < 0.995*SignedTangent.q n (n-1) t by positivity).trans_le hc)
      (by positivity)
  refine ⟨hc₀,by norm_num,hprice,?_,?_,?_,?_,?_⟩
  · rw [hM,hkd]; field_simp; linarith only [h.lower]
  · change 1 ≤ ceiling s^2*K*centerM n t^2
    rw [hM,hkd]; field_simp; linarith only [h.upper]
  · rw [hM,hD,hkd]; field_simp; linarith only [h.beta]
  · rw [hB,hQ]; field_simp; linarith only [h.slope]
  · rw [hB,hQ,hD,hkd]; field_simp; linarith only [h.curvature]

/-- The seven checks need only be certified at the supplied rational barriers. -/
theorem from_checks (hs : s.Covers n K) (ht : t ∈ band n) (ht₀ : 0 < t)
    (he : H n t = K*L n t) {y : ℝ} (hy : 0 ≤ y) (hn : (n:ℝ) = 41*(1+y))
    (h : Checks s n t (lowP.atX y t) (highP.atX y t) (lowQ.atX y t) (highQ.atX y t)) :
    Result s n K t := by
  have hn₃ : 3 < (n:ℝ) := by linarith [hs.1]
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hn₁ : 0 < (n:ℝ)-1 := by linarith
  have hrad := rad_pos hn₀ ht
  have hp : 0 < lowP.atX y t := div_pos (lowP.num.pos (by decide) ht₀.le hy)
    (lowP.den.pos (by decide) ht₀.le hy)
  have hq : 0 < lowQ.atX y t := div_pos (lowQ.num.pos (by decide) ht₀.le hy)
    (lowQ.den.pos (by decide) ht₀.le hy)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Axis.Certificate.bracket hs.1 ht ht₀.le hy hn
  have hu := hp.trans_le h₁
  have hv := hq.trans_le h₃
  have ha : 0 < a n t (logRate n (n-1) t) := by unfold a; positivity
  have hd : 0 < d n t (logRate n n t) := by unfold d; positivity
  obtain ⟨hb,hb'⟩ := flux_L hn₃ ht
  rw [he] at hb'
  have hk : K*d n t (logRate n n t) = b n t (logRate n n t) := by
    apply mul_right_cancel₀ (L_pos hn₃ ht).ne'
    linarith only [hb']
  obtain ⟨hm,hN⟩ := kernel_eq hn₃ ht
  have hj : 0 < (n:ℝ)-t*d n t (logRate n n t) := by
    have h₅ := R_lower hn₀ (by linarith : 2 < (n:ℝ)) ht
    rw [← retained_eq hn₃ ht,hN] at h₅
    field_simp at h₅
    unfold b at h₅
    apply pos_of_mul_pos_left _ (show 0 ≤ (n:ℝ)+2 by positivity)
    unfold rad at hrad
    linarith only [h₅,hrad]
  exact recover hs ht ha hb hd hm hN hk
    (checks_mono hs.1 ht₀.le hrad hp hq h₁ h₂ h₃ h₄ hj h)

lemma Result.ref (h : Result s n K t) (hl : 999*Slope.nano ≤ ε) (hu : ε ≤ 1001*Slope.nano) :
    Slope.Reference s ε (reference n K t) := ⟨h.reference_mem.1,h.reference_mem.2,hl,hu⟩

/-- The cost bound and the first residual pay for the price margin.
This step needs neither a new root test nor a separate sign assumption on c. -/
lemma Result.price (h : Result s n K t) (hs : s.Covers n K)
    {f g j : ℝ → ℝ} (hl : 999*Slope.nano ≤ ε) (hu : ε ≤ 1001*Slope.nano)
    (hc : -(n:ℝ)*diagonalCorrection n K (reference n K t) t f ≤ s.b.delta-0.001)
    (hr : Slope.Residuals s n K ε (Kernel.F n K c f) g j) :
    0.995 ≤ tangentValue n c t := by
  let z := reference n K t
  have hz : z ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self (h.ref hl hu).mem
  have hm := (Axis.mass hs).mass.val z hz
  have h₁ := (abs_le.mp (hr.F.val z hz)).1
  have h₂ : 0.38 ≤ Slope.M n K z := le_trans (by cases s <;> norm_num [Slope.row]) hm
  have h₃ : (Slope.row s).n₁*Slope.pico ≤ 0.000000001 := by cases s <;> norm_num [Slope.row,Slope.pico]
  have h₄ : 1 ≤ Slope.guide s ε z := by
    have he : 0 ≤ ε := le_trans (by norm_num [Slope.nano]) hl
    unfold Slope.guide
    exact le_add_of_nonneg_right (by positivity)
  have hF : 0.9999 ≤ Kernel.F n K c f z := by
    apply le_of_mul_le_mul_left _ (show 0 < Slope.M n K z by linarith)
    linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left h₄ (show 0 ≤ Slope.M n K z by linarith)]
  have hδ : s.b.delta ≤ 0.159 := by cases s <;> norm_num [Strip.b]
  have hD : -0.004 ≤ diagonalCorrection n K (reference n K t) t f := by
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by linarith [hs.1])
    linarith only [hc,hδ,hs.1]
  rw [Kernel.F,show axis n K z = t from axis_reference hs t] at hF
  unfold z at hF
  linarith

end SphericalCovering.AngularLoss.Exterior.Roots
