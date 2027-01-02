module

public import ChartPrimitive
public import FixedBox

@[expose] public section
namespace SphericalCovering.ChartFixed
open FixedBox ChartPrimitive ChartDerivBox ChartEndpoint ChartGaussian.TestData Set

/-! # Executable grid-node certificates -/

def ofGrid (N : ℕ) (i : ℤ) := ratio i N

def root (X : FixedBox) := ((nat 1).sub X.sq).sqrt

def pow (X : FixedBox) : ℕ → FixedBox
  | 0 => nat 1
  | k+1 => (pow X k).mul X

def atan (X : FixedBox) : ℕ → FixedBox
  | 0 => nat 0
  | k+1 => (atan X k).add ((ratio ((-1)^k) (2*k+1)).mul (pow X (2*k+1)))

def first (C : FixedBox) (k : ℕ) :=
  let A := root C
  let T := C.div A
  let e := pow T (2*k+1)
  let r := Max.max (-e.lo) e.hi
  let p : FixedBox := ⟨1570796326794,1570796326795,true⟩
  ((p.sub (atan T k)).add ⟨-r,r,e.ok⟩).div A

def second (C : FixedBox) := (nat 2).div ((nat 1).add C)

def weight (C : FixedBox) (m : ℕ) := ((nat 1).sub C.sq).mul (ratio (m+1) (m+2))

def up (C : FixedBox) (j : ℕ) (A : FixedBox) : ℕ → FixedBox
  | 0 => A
  | k+1 => ((up C j A k).sub C).div (weight C (j+2*k))

/-- For the long backward chains do a single directed natural division
per endpoint. The normalized coefficient is always nonnegative. -/
def unit : ℕ := S.toNat

def step (N j m v : ℕ) :=
  (unit*j*N*(m+2)+(N^2-j^2)*(m+1)*v)/(N^2*(m+2))

def low (N j m : ℕ) : ℕ → ℕ
  | 0 => unit
  | k+1 => step N j m (low N j (m+2) k)

def high (N j m : ℕ) : ℕ → ℕ
  | 0 => unit*N/j+1
  | k+1 => step N j m (high N j (m+2) k)+1

def back (N j m k : ℕ) : FixedBox := ⟨low N j m k, high N j m k, true⟩

/-- At the thresholds the analytic tail decreases as `(1-c²)^k`.
Using more terms or changing the switching points does not affect soundness. -/
def depth (N : ℕ) (i : ℤ) : ℕ :=
  if 6*N ≤ 7*i then 24 else if 3*N ≤ 4*i then 36 else if N ≤ 2*i then 96
  else if N ≤ 3*i then 240 else if N ≤ 4*i then 432 else if N ≤ 5*i then 672
  else if N ≤ 6*i then 992 else 1792

def oddSeed (N : ℕ) (i : ℤ) :=
  let C := ofGrid N i
  if 4*(-i) < N then first C 11 else
    let X := ofGrid N (-i)
    (((nat 2).mul (first (nat 0) 1)).div (root X)).sub (back N (-i).toNat 1 (depth N (-i)))

def reciprocal (m N : ℕ) (i : ℤ) :=
  let C := ofGrid N i
  if N ≤ 4*i ∨ (N ≤ 8*i ∧ 6*(N:ℤ)^2 ≤ m*i^2) then back N i.toNat m (depth N i) else
    let k := (m-1)/2
    if m%2 = 0 then up C 2 (second C) k else up C 1 (oddSeed N i) k

def mean (m N : ℕ) (i : ℤ) := (reciprocal m N i).inv

def valid (n N : ℕ) (i : ℤ) : Bool :=
  let A := mean (n-1) N i
  let B := mean n N i
  decide (2 ≤ n ∧ -↑N < i ∧ i < ↑N ∧ 0 < (root (ofGrid N i)).lo ∧
    0 < (root (ofGrid N (-i))).lo ∧ A.ok = true ∧ B.ok = true)

noncomputable section

def box (A : FixedBox) : Enclosure := ⟨A.lo/(S:ℝ),A.hi/(S:ℝ)⟩

variable {N n m k : ℕ} {i : ℤ} {x c : ℝ} {A B C : FixedBox} {E F : Enclosure}

lemma S_pos : 0 < (S:ℝ) := by norm_num [S]

lemma grid_at (N : ℕ) (i : ℤ) : (ofGrid N i).Contains ((i:ℝ)/N) := by
  simpa only [ofGrid,Int.cast_natCast] using ratio_at i N

lemma one : (nat 1).Contains 1 := by simpa using nat_at 1
lemma two : (nat 2).Contains 2 := by simpa using nat_at 2

lemma pow_at (h : A.Contains x) (k : ℕ) : (pow A k).Contains (x^k) := by
  induction k with
  | zero => rw [pow,pow_zero];exact one
  | succ k ih => rw [pow,pow_succ];exact ih.mul h

lemma atan_at (h : A.Contains x) (k : ℕ) : (atan A k).Contains (atanPoly k x) := by
  induction k with
  | zero => simpa [atan,atanPoly] using nat_at 0
  | succ k ih =>
    rw [atan,atanPoly]
    refine ih.add ?_
    have h₁ := (ratio_at ((-1)^k) (2*k+1)).mul (pow_at h (2*k+1))
    push_cast at h₁ ⊢
    convert h₁ using 1
    ring

lemma root_at (hc : c ∈ Ioo (-1:ℝ) 1) (h : C.Contains c) (hv : C.ok = true)
    (hp : 0 < (root C).lo) : Root c (box (root C)) := by
  have he : (root C).ok = true := by simp [root,FixedBox.sqrt,FixedBox.sq,FixedBox.sub,nat,point,hv]
  have hu := ((one.sub h.sq).sqrt he)
  have hh : 0 < (box (root C)).lo := div_pos (by exact_mod_cast hp) S_pos
  have hd : 0 ≤ 1-c^2 := by nlinarith [hc.1,hc.2]
  exact ⟨hh,(Real.sqrt_nonneg _).trans hu.2,
    (pow_le_pow_left₀ hh.le hu.1 2).trans_eq (Real.sq_sqrt hd),
    (Real.sq_sqrt hd).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hu.2 2)⟩

/-- Both directed endpoints, not merely the actual analytic value. -/
structure Spans (B : FixedBox) (E : Enclosure) : Prop where
  lo : B.Contains E.lo
  hi : B.Contains E.hi

lemma spans_of_order (h : (box A).lo ≤ (box A).hi) : Spans A (box A) :=
  ⟨fun _ => ⟨le_rfl,h⟩,fun _ => ⟨h,le_rfl⟩⟩

private lemma contains_min {x y : ℝ} (h : A.Contains x) (g : A.Contains y) :
    A.Contains (Min.min x y) := by
  rcases le_total x y with he|he
  · rwa [min_eq_left he]
  · rwa [min_eq_right he]

private lemma contains_max {x y : ℝ} (h : A.Contains x) (g : A.Contains y) :
    A.Contains (Max.max x y) := by
  rcases le_total x y with he|he
  · rwa [max_eq_right he]
  · rwa [max_eq_left he]

lemma Spans.div (ha : Spans A E) (hb : Spans B F) :
    Spans (A.div B) (Bound.quot E F) := by
  have f (x y : ℝ) (h : A.Contains x) (g : B.Contains y) : (A.div B).Contains (x*y⁻¹) :=
    h.mul g.inv
  exact ⟨contains_min (contains_min (f _ _ ha.lo hb.hi) (f _ _ ha.hi hb.hi))
      (contains_min (f _ _ ha.lo hb.lo) (f _ _ ha.hi hb.lo)),
    contains_max (contains_max (f _ _ ha.lo hb.hi) (f _ _ ha.hi hb.hi))
      (contains_max (f _ _ ha.lo hb.lo) (f _ _ ha.hi hb.lo))⟩

lemma first_at (h : C.Contains c) (hr : Root c (box (root C))) (k : ℕ) :
    Spans (first C k) (Bound.quot (angle k c (box (root C))) (box (root C))) := by
  have hs := spans_of_order (A := root C) (hr.sound.1.trans hr.sound.2)
  have ht := Spans.div (E := Bound.pt c) (A := C) ⟨h,h⟩ hs
  let T := C.div (root C)
  let e := pow T (2*k+1)
  let r := Max.max (-e.lo) e.hi
  let p : FixedBox := ⟨1570796326794,1570796326795,true⟩
  have hl : p.Contains (3.14159265358979323846/2) := by intro;norm_num [p,S]
  have hu : p.Contains (3.14159265358979323847/2) := by intro;norm_num [p,S]
  have herr {x : ℝ} (hx : T.Contains x) :
      (⟨-r,r,e.ok⟩ : FixedBox).Contains (-|x|^(2*k+1)) ∧
      (⟨-r,r,e.ok⟩ : FixedBox).Contains (|x|^(2*k+1)) := by
    have he : e.Contains (x^(2*k+1)) := pow_at hx _
    have hb (ho : e.ok = true) : |x|^(2*k+1) ≤ (r:ℝ)/S := by
      rw [← abs_pow,abs_le]
      obtain ⟨h₁,h₂⟩ := he ho
      dsimp only [r]
      rw [Int.cast_max,Int.cast_neg]
      constructor
      · rw [← neg_div]
        exact le_trans (div_le_div_of_nonneg_right (neg_le.mp (le_max_left _ _)) S_pos.le) h₁
      exact h₂.trans (div_le_div_of_nonneg_right (le_max_right _ _) S_pos.le)
    constructor <;> intro ho <;> simp only [Int.cast_neg,neg_div] <;>
      constructor <;> linarith only [hb ho,pow_nonneg (abs_nonneg x) (2*k+1)]
  apply Spans.div _ hs
  constructor
  · have h₁ := (hl.sub (atan_at ht.hi k)).add (herr ht.hi).1
    unfold angle
    dsimp only
    convert h₁ using 1
    ring
  · have h₂ := (hu.sub (atan_at ht.lo k)).add (herr ht.lo).2
    unfold angle
    dsimp only
    convert h₂ using 1
    ring

lemma weight_at (h : C.Contains c) (m : ℕ) : (weight C m).Contains (factor m c) := by
  refine (one.sub h.sq).mul ?_
  simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one,Int.cast_ofNat] using ratio_at (m+1) (m+2)

private lemma quot_bounds (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a:ℝ)/b ∈ Icc ((a/b:ℕ):ℝ) ((a/b+1:ℕ):ℝ) := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  rw [mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
  exact ⟨by exact_mod_cast Nat.div_mul_le_self a b,
    by exact_mod_cast ((Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (a/b))).le⟩

lemma unit_eq : (unit:ℝ) = S := by norm_num [unit,S]

lemma step_at {j : ℕ} (h : j < N) (m v : ℕ) :
    j/(N:ℝ)+factor m (j/(N:ℝ))*((v:ℝ)/S) ∈
      Icc ((step N j m v:ℝ)/S) (((step N j m v+1:ℕ):ℝ)/S) := by
  have hn : 0 < N := (Nat.zero_le _).trans_lt h
  have ht := quot_bounds (unit*j*N*(m+2)+(N^2-j^2)*(m+1)*v)
    (by positivity : 0 < N^2*(m+2))
  have he : ((↑(unit*j*N*(m+2)+(N^2-j^2)*(m+1)*v : ℕ):ℝ)/(↑(N^2*(m+2):ℕ):ℝ))/S =
      j/(N:ℝ)+factor m (j/(N:ℝ))*((v:ℝ)/S) := by
    have hs := S_pos
    rw [factor]
    push_cast [Nat.cast_sub (Nat.pow_le_pow_left h.le 2),unit_eq]
    field_simp
  rw [← he]
  exact ⟨div_le_div_of_nonneg_right ht.1 S_pos.le,div_le_div_of_nonneg_right ht.2 S_pos.le⟩

lemma back_bounds {j : ℕ} (hj : 0 < j) (h : j < N) (m k : ℕ) :
    (low N j m k:ℝ)/S ≤ down m (j/(N:ℝ)) 1 k ∧
    down m (j/(N:ℝ)) (1/(j/(N:ℝ))) k ≤ (high N j m k:ℝ)/S := by
  have hn : 0 < N := hj.trans h
  have hc : (j:ℝ)/N ∈ Ioo (-1:ℝ) 1 := ⟨lt_trans (by norm_num : (-1:ℝ) < 0) (by positivity),
    (div_lt_one (by positivity)).mpr (by exact_mod_cast h)⟩
  induction k generalizing m with
  | zero =>
    rw [low,high,down,down,unit_eq,div_self S_pos.ne']
    have he := (quot_bounds (unit*N) hj).2
    rw [Nat.cast_mul,unit_eq] at he
    exact ⟨le_rfl,(le_div_iff₀ S_pos).mpr ((by field_simp : 1/((j:ℝ)/N)*S = S*N/(j:ℝ)).trans_le he)⟩
  | succ k ih =>
    rw [low,high,down,down]
    have hf := (factor_pos m hc).le
    exact ⟨(step_at h _ _).1.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (ih (m+2)).1 hf)),
      le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih (m+2)).2 hf)) (step_at h _ _).2⟩

lemma back_at (hi : 0 < i) (h : i < N) (m k : ℕ) :
    (back N i.toNat m k).Contains (down m ((i:ℝ)/N) 1 k) ∧
    (back N i.toNat m k).Contains (down m ((i:ℝ)/N) (1/((i:ℝ)/N)) k) := by
  have he := back_bounds (j := i.toNat) (by omega) (by omega : i.toNat < N) m k
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hc : (i:ℝ)/N ∈ Ioo (0:ℝ) 1 := ⟨div_pos (by exact_mod_cast hi) hn,
    (div_lt_one hn).mpr (by exact_mod_cast h)⟩
  rw [show (i.toNat:ℝ) = (i:ℝ) by exact_mod_cast Int.toNat_of_nonneg hi.le] at he
  have hle : down m ((i:ℝ)/N) 1 k ≤ down m ((i:ℝ)/N) (1/((i:ℝ)/N)) k := by
    clear he
    induction k generalizing m with
    | zero => exact (one_le_div hc.1).mpr hc.2.le
    | succ k ih =>
      rw [down,down]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih _) (factor_pos _ ⟨by linarith [hc.1],hc.2⟩).le)
  simp only [FixedBox.Contains,back,Int.cast_natCast,true_implies]
  exact ⟨⟨he.1,hle.trans he.2⟩,he.1.trans hle,he.2⟩

def Bounds (m : ℕ) (c : ℝ) (A : FixedBox) : Prop :=
  ∃ l u : ℝ, Primitive c m l u ∧ A.Contains l ∧ A.Contains u

lemma first_bounds (h : C.Contains c) (hr : Root c (box (root C))) (k : ℕ) :
    Bounds 1 c (first C k) :=
  ⟨_,_,.first k hr,(first_at h hr k).lo,(first_at h hr k).hi⟩

lemma second_bounds (h : C.Contains c) : Bounds 2 c (second C) :=
  ⟨_,_,.second,two.div (one.add h),two.div (one.add h)⟩

lemma up_bounds (h : C.Contains c) (hm : 0 < m) (q : Bounds m c A) (k : ℕ) :
    Bounds (m+2*k) c (up C m A k) := by
  induction k with
  | zero => simpa [up] using q
  | succ k ih =>
    obtain ⟨l,u,hs,hl,hu⟩ := ih
    rw [up,show m+2*(k+1) = m+2*k+2 by omega]
    exact ⟨_,_,.next (by omega) hs,(hl.sub h).div (weight_at h _),(hu.sub h).div (weight_at h _)⟩

lemma grid_ok (hN : 0 < N) (i : ℤ) : (ofGrid N i).ok = true :=
  decide_eq_true (by exact_mod_cast hN : 0 < (N:ℤ))

structure Site (N : ℕ) (i : ℤ) : Prop where
  lower : -(N:ℤ) < i
  upper : i < N
  pos : 0 < (root (ofGrid N i)).lo
  neg : 0 < (root (ofGrid N (-i))).lo

namespace Site
variable (s : Site N i)
include s

lemma den : 0 < N := by have := s.lower;have := s.upper;omega

lemma inside : (i:ℝ)/N ∈ Ioo (-1:ℝ) 1 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast s.den
  rw [mem_Ioo,lt_div_iff₀ hp,div_lt_one hp,neg_one_mul]
  exact ⟨by exact_mod_cast s.lower,by exact_mod_cast s.upper⟩

lemma flip : Site N (-i) := by
  have ht := s.pos
  exact ⟨neg_lt_neg s.upper,neg_lt.mp s.lower,s.neg,by simpa only [neg_neg]⟩

lemma rad : Root ((i:ℝ)/N) (box (root (ofGrid N i))) :=
  root_at s.inside (grid_at N i) (grid_ok s.den i) s.pos

lemma odd : Bounds 1 ((i:ℝ)/N) (oddSeed N i) := by
  unfold oddSeed
  split
  · exact first_bounds (grid_at N i) s.rad _
  rename_i h
  have hp : 0 < (↑(-i):ℝ)/N := by
    have hi : 0 < -i := by have := s.den;omega
    exact div_pos (by exact_mod_cast hi) (by exact_mod_cast s.den)
  have hz : Root 0 (box (root (nat 0))) := root_at (by norm_num)
    (by simpa using nat_at 0) rfl (by decide +kernel)
  have hz' := first_at (C := nat 0) (by simpa using nat_at 0) hz 1
  have h₀ : 0 ≤ (Bound.quot (angle 1 0 (box (root (nat 0)))) (box (root (nat 0)))).lo := by
    have hok : (first (nat 0) 1).ok = true := by decide +kernel
    exact (div_nonneg (by exact_mod_cast (show 0 ≤ (first (nat 0) 1).lo by decide +kernel))
      S_pos.le).trans (hz'.lo hok).1
  have hr := s.flip.rad
  have hs := spans_of_order (A := root (ofGrid N (-i))) (hr.sound.1.trans hr.sound.2)
  obtain ⟨hl,hu⟩ := back_at (show 0 < -i by have := s.den;omega) s.flip.upper 1 (depth N (-i))
  have he := Primitive.mirror hr h₀
    (Primitive.back (m := 1) (k := depth N (-i)) (by decide) hp) (Primitive.first 1 hz)
  rw [Int.cast_neg,neg_div,neg_neg] at he
  rw [Int.cast_neg,neg_div] at hl hu
  simp only [pow_one] at he
  exact ⟨_,_,he,((two.mul hz'.lo).div hs.hi).sub hu,((two.mul hz'.hi).div hs.lo).sub hl⟩

lemma bounds (hm : 0 < m) : Bounds m ((i:ℝ)/N) (reciprocal m N i) := by
  have h := grid_at N i
  unfold reciprocal
  split
  · rename_i hi
    have hp : 0 < (i:ℝ)/N := div_pos (by exact_mod_cast (show 0 < i by have := s.den;omega))
      (by exact_mod_cast s.den)
    exact ⟨_,_,.back hm hp,back_at (by have := s.den;omega) s.upper m (depth N i)⟩
  dsimp only
  split
  · convert up_bounds h (by decide : 0 < 2) (second_bounds h) ((m-1)/2) using 1
    omega
  · convert up_bounds h (by decide : 0 < 1) s.odd ((m-1)/2) using 1
    omega

end Site

/-! ## Exact inversion and the fixed-point output

Keep the rational reciprocal for the signed denominator. The fixed-point
lower bound on a tiny positive mean may round to zero. -/

def tight (A : FixedBox) : Enclosure := ⟨(box A).hi⁻¹,(box A).lo⁻¹⟩

theorem Bounds.certify (h : Bounds m c A) (ok : A.inv.ok = true) :
    Check m c (box A.inv) ∧ Check m c (tight A) ∧ 0 < (tight A).lo := by
  obtain ⟨ha,hp⟩ := (Bool.and_eq_true _ _).mp (show (A.ok && decide (0 < A.lo)) = true from ok)
  have hl : 0 < A.lo := of_decide_eq_true hp
  have hl' : 0 < (box A).lo := div_pos (by exact_mod_cast hl) S_pos
  obtain ⟨l,u,hq,h₁,h₂⟩ := h
  have hw : (box A).lo ≤ (box A).hi := (h₁ ha).1.trans (h₁ ha).2
  have hu := hl'.trans_le hw
  have he := spans_of_order hw
  have ht := Primitive.round hq (h₁ ha).1 (h₂ ha).2
  refine ⟨⟨_,_,ht,hl',?_,?_⟩,⟨_,_,ht,hl',?_,?_⟩,inv_pos.mpr hu⟩
  · exact (le_div_iff₀ hu).mp (by rw [one_div];exact (he.hi.inv ok).1)
  · exact (inv_le_iff_one_le_mul₀ hl').mp (he.lo.inv ok).2
  · exact (inv_mul_cancel₀ hu.ne').le
  · exact (inv_mul_cancel₀ hl'.ne').ge

def exactMean (m N : ℕ) (i : ℤ) := tight (reciprocal m N i)

theorem site (hv : valid n N i = true) : Site N i ∧ 2 ≤ n ∧
    (mean (n-1) N i).ok = true ∧ (mean n N i).ok = true := by
  unfold valid at hv
  obtain ⟨hn,hl,hu,hr,hs,ha,hb⟩ := of_decide_eq_true hv
  exact ⟨⟨hl,hu,hr,hs⟩,hn,ha,hb⟩

theorem pair (hv : valid n N i = true) :
    Check (n-1) ((i:ℝ)/N) (box (mean (n-1) N i)) ∧ Check n ((i:ℝ)/N) (box (mean n N i)) := by
  obtain ⟨s,hn,ha,hb⟩ := site hv
  exact ⟨((s.bounds (m := n-1) (by omega)).certify ha).1,
    ((s.bounds (m := n) (by omega)).certify hb).1⟩

theorem precise (hv : valid n N i = true) :
    Check (n-1) ((i:ℝ)/N) (exactMean (n-1) N i) ∧ Check n ((i:ℝ)/N) (exactMean n N i) ∧
    0 < (exactMean (n-1) N i).lo ∧ 0 < (exactMean n N i).lo := by
  obtain ⟨s,hn,ha,hb⟩ := site hv
  obtain ⟨_,hl,h₁⟩ := (s.bounds (m := n-1) (by omega)).certify ha
  obtain ⟨_,hu,h₂⟩ := (s.bounds (m := n) (by omega)).certify hb
  exact ⟨hl,hu,h₁,h₂⟩

def node (n N i : ℕ) : Node :=
  Node.fromMeans n (grid N i) (exactMean (n-1) N i) (exactMean n N i)

def endpoint (n N : ℕ) (i : ℤ) : Edge :=
  edge n ((i:ℝ)/N) (exactMean (n-1) N i) (exactMean n N i)

theorem node_at {j : ℕ} (hv : valid n N j = true) :
    (node n N j).At n (grid N j) := by
  obtain ⟨ha,hb,h₁,h₂⟩ := precise hv
  have hi := (site hv).1.inside.2
  rw [Int.cast_natCast] at ha hb hi
  exact ha.node hb ⟨by positivity,hi⟩ h₁ h₂

theorem edge_at (hv : valid n N i = true) : (endpoint n N i).At n ((i:ℝ)/N) := by
  obtain ⟨ha,hb,_,h₂⟩ := precise hv
  exact ha.edge_at hb (site hv).1.inside h₂

end

/-! ## Kernel-checked grid samples -/

def narrow (n N : ℕ) (i : ℤ) (w : ℤ) : Bool :=
  let A := mean (n-1) N i
  let B := mean n N i
  valid n N i && decide (A.hi-A.lo ≤ w ∧ B.hi-B.lo ≤ w)

lemma narrow_valid {n N : ℕ} {i w : ℤ} (h : narrow n N i w = true) : valid n N i = true :=
  ((Bool.and_eq_true _ _).mp h).1

set_option maxRecDepth 20000 in
theorem sample :
    narrow 101 4096 0 10 = true ∧ narrow 101 4096 64 17 = true ∧
    narrow 101 4096 (-128) 11 = true ∧ narrow 101 4096 (-2048) 1 = true ∧
    narrow 101 4096 2048 5 = true ∧ narrow 101 4096 3584 4 = true := by
  decide +kernel

end SphericalCovering.ChartFixed
