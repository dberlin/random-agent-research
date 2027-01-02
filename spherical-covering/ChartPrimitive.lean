module

public import ChartEndpoint
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartPrimitive
open Real Set ChartConcentration ChartIdent ChartDerivBox ChartEndpoint ChartGaussian.TestData
open ChartDerivBox.Bound

/-! # Fixed cosine primitives

The normalized primitive `R` is `1 / exitH`. Downward recurrence has
positive coefficients in the northern hemisphere. Never divide a tiny
power by an independently rounded tiny integral. Near the equator one
can instead ascend from a low-order primitive. -/
variable {m n k : ℕ} {c x y l u : ℝ} {A B : Enclosure}

/-- A single reflection gives the complementary cap. -/
theorem reflect (m : ℕ) (c : ℝ) : exitI m (-c)+exitI m c = 2*exitI m 0 := by
  have he (v : ℝ) : exitI m (-v)+exitI m v = ∫ t in (0:ℝ)..π, sin t^(m-1) := by
    have hi (x y : ℝ) : IntervalIntegrable (fun t => sin t^(m-1)) MeasureTheory.volume x y :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hs := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := arccos v)
      (fun t => sin t^(m-1)) π
    simp only [sin_pi_sub,sub_zero] at hs
    rw [exitI,exitI,arccos_neg,hs,intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  rw [he,← he 0,neg_zero,two_mul]

/-- Sine-power integration by parts including the signed boundary term. -/
theorem recurrence (hm : 0 < m) (hc : c ∈ Icc (-1:ℝ) 1) :
    (m:ℝ)*exitI m c-((m:ℝ)+1)*exitI (m+2) c = sin (arccos c)^m*c := by
  have hd (v : ℝ) : HasDerivAt (fun u => sin u^m*cos u)
      ((m:ℝ)*sin v^(m-1)-(m+1:ℝ)*sin v^(m+1)) v := by
    refine (((hasDerivAt_sin v).fun_pow m).mul (hasDerivAt_cos v)).congr_deriv ?_
    have he : sin v^(m-1)*sin v = sin v^m := by rw [← pow_succ,Nat.sub_add_cancel hm]
    rw [pow_succ,← he]
    nlinarith only [congrArg (fun z => (m:ℝ)*sin v^(m-1)*z) (sin_sq_add_cos_sq v)]
  have hi (j : ℕ) : IntervalIntegrable (fun v => sin v^j) MeasureTheory.volume 0 (arccos c) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [exitI,exitI,show m+2-1 = m+1 by omega,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub ((hi _).const_mul _)
      ((hi _).const_mul _),intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [hm.ne',cos_arccos hc.1 hc.2]

def R (m : ℕ) (c : ℝ) := (m:ℝ)*exitI m c/sin (arccos c)^m

def factor (m : ℕ) (c : ℝ) := (1-c^2)*(((m:ℝ)+1)/((m:ℝ)+2))

lemma sin_pos (hc : c ∈ Ioo (-1:ℝ) 1) : 0 < sin (arccos c) := by
  rw [sin_arccos];exact sqrt_pos.mpr (by nlinarith [hc.1,hc.2])

lemma sin_sq (hc : c ∈ Ioo (-1:ℝ) 1) : sin (arccos c)^2 = 1-c^2 := by
  rw [sin_arccos,sq_sqrt (by nlinarith [hc.1,hc.2])]

lemma R_pos (hm : 0 < m) (hc : c ∈ Ioo (-1:ℝ) 1) : 0 < R m c :=
  div_pos (mul_pos (by positivity) (exitI_pos m hc.2)) (pow_pos (sin_pos hc) _)

lemma R_inv (m : ℕ) (c : ℝ) : (R m c)⁻¹ = exitH m c := by rw [R,inv_div,exitH]

lemma R_reflect (m : ℕ) (c : ℝ) :
    R m (-c) = 2*R m 0/sin (arccos c)^m-R m c := by
  rw [R,R,R,arccos_zero,sin_pi_div_two,one_pow,div_one,arccos_neg,sin_pi_sub,
    eq_sub_of_add_eq (reflect m c)]
  ring

lemma factor_pos (m : ℕ) (hc : c ∈ Ioo (-1:ℝ) 1) : 0 < factor m c := by
  rw [factor,← sin_sq hc];have := sin_pos hc;positivity

lemma R_step (hm : 0 < m) (hc : c ∈ Ioo (-1:ℝ) 1) :
    R m c = c+factor m c*R (m+2) c := by
  have hs := sin_pos hc
  rw [R,R,factor,← sin_sq hc,pow_add,Nat.cast_add,Nat.cast_ofNat,
    eq_add_of_sub_eq (recurrence hm (Ioo_subset_Icc_self hc))]
  field_simp

lemma R_one (c : ℝ) : R 1 c = arccos c/√(1-c^2) := by
  simp [R,exitI,sin_arccos]

lemma R_two (hc : c ∈ Ioo (-1:ℝ) 1) : R 2 c = 2/(1+c) := by
  have he : exitI 2 c = 1-c := by
    simp [exitI,integral_sin,cos_arccos hc.1.le hc.2.le]
  have h₁ : 0 < 1-c := sub_pos.mpr hc.2
  have h₂ : 0 < 1+c := by linarith [hc.1]
  rw [R,he,sin_sq hc,show 1-c^2 = (1-c)*(1+c) by ring,Nat.cast_ofNat]
  field_simp

/-- Horner form of the first `k` terms, with a normalized endpoint `z`. -/
def down (m : ℕ) (c z : ℝ) : ℕ → ℝ
  | 0 => z
  | k+1 => c+factor m c*down (m+2) c z k

lemma down_bounds (hm : 0 < m) (hc : c ∈ Ioo (0:ℝ) 1) (k : ℕ) :
    R m c ∈ Icc (down m c 1 k) (down m c (1/c) k) := by
  have hi : c ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hc.1],hc.2⟩
  induction k generalizing m with
  | zero =>
    have he := exitH_bounds hm (show c ∈ Ico (0:ℝ) 1 from ⟨hc.1.le,hc.2⟩)
    have hp := R_pos hm hi
    rw [← R_inv] at he
    have hu := he.1.le
    rw [← one_div,le_div_iff₀ hp,mul_comm] at hu
    exact ⟨(inv_le_one₀ hp).mp he.2,(le_div_iff₀ hc.1).mpr hu⟩
  | succ k ih =>
    rw [down,down,R_step hm hi]
    have ht := ih (m := m+2) (by omega)
    exact ⟨by gcongr;exacts [(factor_pos m hi).le,ht.1],by gcongr;exacts [(factor_pos m hi).le,ht.2]⟩

lemma down_width (hc : c ∈ Ioo (0:ℝ) 1) (m k : ℕ) :
    down m c (1/c) k-down m c 1 k ≤ (1-c^2)^k*(1/c-1) := by
  have hi : c ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hc.1],hc.2⟩
  have hd : 0 < 1-c^2 := by nlinarith [hc.1,hc.2]
  have hr : 0 ≤ 1/c-1 := sub_nonneg.mpr ((one_le_div hc.1).mpr hc.2.le)
  induction k generalizing m with
  | zero => simp [down]
  | succ k ih =>
    rw [down,down,add_sub_add_left_eq_sub,← mul_sub,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (m+2)) (factor_pos m hi).le).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd.le
        ((div_le_one (by positivity : 0 < (m:ℝ)+2)).mpr (by linarith))) (by positivity))

/-! ## The equatorial seed

Only low-order polynomial evaluation and square checks are needed. -/

def atanPoly : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k+1, x => atanPoly k x + (-1:ℝ)^k*x^(2*k+1)/((2*k+1:ℕ):ℝ)

lemma atanPoly_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (atanPoly k) ((1-(-x^2)^k)/(1+x^2)) x := by
  induction k with
  | zero => simpa [atanPoly] using hasDerivAt_const x (0:ℝ)
  | succ k ih =>
    refine (ih.add ((((hasDerivAt_id' x).pow (2*k+1)).const_mul ((-1:ℝ)^k)).div_const
      ((2*k+1:ℕ):ℝ))).congr_deriv ?_
    simp only [Nat.add_sub_cancel,mul_one,pow_succ (-x^2),pow_mul]
    rw [show (-x^2)^k = (-1:ℝ)^k*(x^2)^k by rw [← mul_pow,neg_one_mul]]
    field_simp
    ring

lemma atanPoly_error (k : ℕ) (x : ℝ) :
    |arctan x-atanPoly k x| ≤ |x|^(2*k+1) := by
  have he : atanPoly k 0 = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [atanPoly,ih]
  let f := fun t => arctan t-atanPoly k t
  let d := fun t : ℝ => (-t^2)^k/(1+t^2)
  have hd (t : ℝ) : HasDerivAt f (d t) t := by
    refine ((hasDerivAt_arctan t).sub (atanPoly_deriv k t)).congr_deriv ?_
    unfold d;ring
  have hz : f 0 = 0 := by simp [f,he]
  have aux {a b : ℝ} (he : a < b) (ha : -|x| ≤ a) (hb : b ≤ |x|) :
      |f b-f a| ≤ |b-a| * |x|^(2*k) := by
    obtain ⟨t,ht,hd'⟩ := exists_hasDerivAt_eq_slope f d he
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    have ht' : |t| ≤ |x| := _root_.abs_le.mpr ⟨ha.trans ht.1.le,ht.2.le.trans hb⟩
    have he' : f b-f a = (b-a)*d t := by rw [hd',mul_div_cancel₀ _ (sub_pos.mpr he).ne']
    rw [he',abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold d
    rw [abs_div,abs_pow,abs_neg,abs_pow,abs_of_pos (by positivity : 0 < 1+t^2),← pow_mul]
    exact (div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg t))).trans
      (pow_le_pow_left₀ (abs_nonneg _) ht' _)
  change |f x| ≤ _
  rw [pow_succ,mul_comm]
  rcases lt_trichotomy 0 x with h|h|h
  · simpa [hz] using aux h (neg_nonpos.mpr (abs_nonneg x)) (le_abs_self x)
  · rw [← h,hz,abs_zero,zero_mul]
  · simpa [hz] using aux h (neg_abs_le x) (abs_nonneg x)

/-- Bounds on `√(1-c²)`, with both signs of `c` handled by interval division. -/
structure Root (c : ℝ) (A : Enclosure) : Prop where
  pos : 0 < A.lo
  upper : 0 ≤ A.hi
  low : A.lo^2 ≤ 1-c^2
  high : 1-c^2 ≤ A.hi^2

lemma Root.sound (q : Root c A) : A.Contains (√(1-c^2)) :=
  ⟨le_sqrt_of_sq_le q.low,sqrt_le_iff.mpr ⟨q.upper,q.high⟩⟩

def angle (k : ℕ) (c : ℝ) (A : Enclosure) : Enclosure :=
  let T := quot (pt c) A
  ⟨3.14159265358979323846/2-(atanPoly k T.hi+|T.hi|^(2*k+1)),
    3.14159265358979323847/2-(atanPoly k T.lo-|T.lo|^(2*k+1))⟩

lemma angle_at (k : ℕ) (hc : c ∈ Ioo (-1:ℝ) 1) (hr : Root c A) :
    (angle k c A).Contains (arccos c) := by
  let T := quot (pt c) A
  have ht := divide (point c) hr.sound hr.pos
  have h₁ := arctan_mono ht.1
  have h₂ := arctan_mono ht.2
  rw [arccos_eq_pi_div_two_sub_arcsin,arcsin_eq_arctan hc]
  unfold angle Enclosure.Contains
  dsimp only
  constructor
  · linarith only [pi_gt_d20,h₂,(_root_.abs_le.mp (atanPoly_error k T.hi)).2]
  · linarith only [pi_lt_d20,h₁,(_root_.abs_le.mp (atanPoly_error k T.lo)).1]

/-- Primitive certificate: both bounds refer to the same exact `R`. -/
inductive Primitive : ℝ → ℕ → ℝ → ℝ → Prop where
  | first {c : ℝ} {A : Enclosure} (k : ℕ) : Root c A →
      Primitive c 1 (quot (angle k c A) A).lo (quot (angle k c A) A).hi
  | second {c : ℝ} : Primitive c 2 (2/(1+c)) (2/(1+c))
  | next {c : ℝ} {m : ℕ} {l u : ℝ} : 0 < m → Primitive c m l u →
      Primitive c (m+2) ((l-c)/factor m c) ((u-c)/factor m c)
  | back {c : ℝ} {m k : ℕ} : 0 < m → 0 < c → Primitive c m (down m c 1 k) (down m c (1/c) k)
  | round {c : ℝ} {m : ℕ} {l u a b : ℝ} : Primitive c m a b → l ≤ a → b ≤ u → Primitive c m l u
  | mirror {c x y l u : ℝ} {A : Enclosure} {m : ℕ} : Root c A → 0 ≤ x →
      Primitive c m l u → Primitive 0 m x y →
      Primitive (-c) m (2*x/A.hi^m-u) (2*y/A.lo^m-l)

lemma Primitive.sound (q : Primitive c m l u) (hc : c ∈ Ioo (-1:ℝ) 1) : R m c ∈ Icc l u := by
  induction q with
  | first k h => rw [R_one];exact divide (angle_at k hc h) h.sound h.pos
  | second => rw [R_two hc];exact ⟨le_rfl,le_rfl⟩
  | next hm _ ih =>
    specialize ih hc
    rw [R_step hm hc] at ih
    exact ⟨(div_le_iff₀ (factor_pos _ hc)).mpr (by linarith only [ih.1]),
      (le_div_iff₀ (factor_pos _ hc)).mpr (by linarith only [ih.2])⟩
  | back hm hp => exact down_bounds hm ⟨hp,hc.2⟩ _
  | round _ ha hb ih => exact ⟨ha.trans (ih hc).1,(ih hc).2.trans hb⟩
  | @mirror c x y l u A m hA hx _ _ ih hr =>
    have hi : c ∈ Ioo (-1:ℝ) 1 := by constructor <;> linarith [hc.1,hc.2]
    specialize hr (by norm_num)
    specialize ih hi
    have hp := sin_pos hi
    have hs := hA.sound
    rw [← sin_arccos] at hs
    rw [R_reflect]
    exact ⟨sub_le_sub (div_le_div₀ (mul_nonneg (by norm_num) (hx.trans hr.1))
        (mul_le_mul_of_nonneg_left hr.1 (by norm_num)) (by positivity)
        (pow_le_pow_left₀ hp.le hs.2 _)) ih.2,
      sub_le_sub (div_le_div₀ (mul_nonneg (by norm_num) ((hx.trans hr.1).trans hr.2))
        (mul_le_mul_of_nonneg_left hr.2 (by norm_num)) (pow_pos hA.pos _)
        (pow_le_pow_left₀ hA.pos.le hs.1 _)) ih.1⟩

structure Check (m : ℕ) (c : ℝ) (E : Enclosure) : Prop where
  bounds : ∃ l u : ℝ, Primitive c m l u ∧ 0 < l ∧ E.lo*u ≤ 1 ∧ 1 ≤ E.hi*l

lemma Check.mean (q : Check m c A) (hc : c ∈ Ioo (-1:ℝ) 1) : A.Contains (exitH m c) := by
  obtain ⟨l,u,q,hp,hl,hu⟩ := q.bounds
  obtain ⟨ha,hb⟩ := q.sound hc
  have hr := hp.trans_le ha
  rw [← R_inv,← one_div]
  exact ⟨((le_div_iff₀ (hr.trans_le hb)).mpr hl).trans (one_div_le_one_div_of_le hr hb),
    (one_div_le_one_div_of_le hp ha).trans ((div_le_iff₀ hp).mpr hu)⟩

lemma Check.node (q : Check (n-1) c A) (p : Check n c B) (hc : c ∈ Ico (0:ℝ) 1)
    (ha : 0 < A.lo) (hb : 0 < B.lo) : (Node.fromMeans n c A B).At n c := by
  have hi : c ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hc.1],hc.2⟩
  exact Node.fromMeans_at hc ha hb (q.mean hi) (p.mean hi)

def edge (n : ℕ) (c : ℝ) (A B : Enclosure) : Edge :=
  ⟨A,B,times A (minus (pt 1) (quot (pt (((n:ℝ)-1)/n*c)) B))⟩

lemma Check.edge_at (q : Check (n-1) c A) (p : Check n c B) (hc : c ∈ Ioo (-1:ℝ) 1)
    (hb : 0 < B.lo) : (edge n c A B).At n c :=
  ⟨q.mean hc,p.mean hc,mul (q.mean hc) (sub (point 1) (divide (point _) (p.mean hc) hb))⟩


lemma back_check (hm : 0 < m) (hc : 0 < c) (k : ℕ)
    (hp : 0 < down m c 1 k) (hl : A.lo*down m c (1/c) k ≤ 1)
    (hu : 1 ≤ A.hi*down m c 1 k) : Check m c A :=
  ⟨_,_,.back hm hc,hp,hl,hu⟩

/-- The last positive node of the 4096 mesh. Both adjacent moments and
all signed combinations are checked in the kernel. -/
theorem sample :
    (Node.fromMeans 101 (grid 4096 3584) ⟨0.877610957,0.877610961⟩
      ⟨0.877585747,0.877585750⟩).At 101 (grid 4096 3584) := by
  rw [show grid 4096 3584 = 7/8 by norm_num [grid]]
  apply Check.node
  · apply back_check (k := 12) <;> norm_num [down,factor]
  · apply back_check (k := 12) <;> norm_num [down,factor]
  all_goals norm_num

end SphericalCovering.ChartPrimitive
end
