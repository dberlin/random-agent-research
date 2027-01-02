module

public import ChartMiddleRegularPower
public import ChartEarlyConcentrationJet
public import ChartPi

@[expose] public section
namespace SphericalCovering.ChartMiddle.Regular
open ChartGaussian ChartGaussian.Moments ChartGaussian.Moments.Mass
open ChartGaussian.Moments.Mass.Taylor ChartGaussian.Moments.Mass.Taylor.JetBall
open ChartMiddle.Cost ChartGaussian.TestData

variable {m n N J : ℕ} {j : Bool} {s : Starts} {a : ℚ} {F : Base}

def product (x y : Box) : Box :=
  ⟨min (min (x.lo*y.lo) (x.hi*y.lo)) (min (x.lo*y.hi) (x.hi*y.hi)),
   max (max (x.lo*y.lo) (x.hi*y.lo)) (max (x.lo*y.hi) (x.hi*y.hi))⟩

lemma At.product {X Y : Box} {x y : ℝ} (hx : At X x) (hy : At Y y) :
    At (product X Y) (x*y) := by
  have H (z : ℝ) := ChartGaussian.Envelope.endpoint_mem (I := X.real) hx z
  have h₁ := H Y.real.lo
  have h₂ := H Y.real.hi
  change Y.real.lo ≤ y ∧ y ≤ Y.real.hi at hy
  apply And.intro
  · change (((min _ _:ℚ)):ℝ) ≤ x*y
    rw [Rat.cast_min]
    rcases le_total 0 x with h|h
    · exact min_le_of_left_le ((by simpa [Box.real,ChartGaussian.Envelope.endpoint] using h₁.1 :
        ((min (X.lo*Y.lo) (X.hi*Y.lo):ℚ):ℝ) ≤ x*Y.real.lo).trans (mul_le_mul_of_nonneg_left hy.1 h))
    · exact min_le_of_right_le ((by simpa [Box.real,ChartGaussian.Envelope.endpoint] using h₂.1 :
        ((min (X.lo*Y.hi) (X.hi*Y.hi):ℚ):ℝ) ≤ x*Y.real.hi).trans (mul_le_mul_of_nonpos_left hy.2 h))
  · change x*y ≤ (((max _ _:ℚ)):ℝ)
    rw [Rat.cast_max]
    rcases le_total 0 x with h|h
    · exact le_max_of_le_right ((mul_le_mul_of_nonneg_left hy.2 h).trans
        (by simpa [Box.real,ChartGaussian.Envelope.endpoint] using h₂.2))
    · exact le_max_of_le_left ((mul_le_mul_of_nonpos_left hy.1 h).trans
        (by simpa [Box.real,ChartGaussian.Envelope.endpoint] using h₁.2))

def piLo : ℚ := 3141592653589793238/10^18
def piHi : ℚ := 3141592653589793239/10^18

set_option exponentiation.threshold 2500 in
lemma pi_mem : (piLo:ℝ) ≤ Real.pi ∧ Real.pi ≤ (piHi:ℝ) := by
  refine ⟨le_trans ?_ ChartPi.bound.1,le_trans ChartPi.bound.2 ?_⟩ <;>
    norm_num [ChartPi.numerator,piLo,piHi]

/-- The single-chamber row subtracts `m` copies of the ordinary row.
Keep the result scaled by the factor of its own dimension for now. -/
def ratSpan (x : JetBall) : Box :=
  ⟨((x.mid:ℚ)-x.err)/JetBall.scale,((x.mid:ℚ)+x.err)/JetBall.scale⟩

def linkBox (s : Starts) (m : ℕ) (j : Bool) : Box :=
  if j then sub (ratSpan (s true m)) (scale m (ratSpan (s false m))) else ratSpan (s false m)

def ratio (a : ℚ) (t : ℕ) : Box :=
  ⟨((1-a)/(2*piHi))^t,((1-a)/(2*piLo))^t⟩

def normalized (n : ℕ) (a : ℚ) (s : Starts) : BaseQ := fun m j =>
  product (ratio a ((n-m)/2)) (linkBox s m j)

noncomputable section

lemma ratio_at (ha : (a:ℝ) < 1) (hm : Active n m) :
    At (ratio a ((n-m)/2)) (Mass.factor n a / Mass.factor m a) := by
  have hp := sub_pos.mpr ha
  have hz : 0 < (piLo:ℝ) := by norm_num [piLo]
  have eq (t : ℕ) : Mass.factor (m+2*t) a / Mass.factor m a =
      ((1-(a:ℝ))/(2*Real.pi))^t := by
    unfold Mass.factor
    have hpi := Real.pi_pos
    rw [pow_add,pow_add,pow_mul,pow_mul,Real.sq_sqrt hp.le,Real.sq_sqrt (by positivity),div_pow]
    field_simp
  have he : m+2*((n-m)/2) = n := by unfold Active at hm; omega
  have hv := eq ((n-m)/2)
  rw [he] at hv
  rw [hv]
  unfold At ratio Box.real Enclosure.Contains
  dsimp only; push_cast
  exact ⟨pow_le_pow_left₀ (by have := hz.trans_le (pi_mem.1.trans pi_mem.2); positivity)
    (div_le_div_of_nonneg_left hp.le (by positivity)
      (mul_le_mul_of_nonneg_left pi_mem.2 (by norm_num))) _,
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hp.le (by positivity)
      (mul_le_mul_of_nonneg_left pi_mem.1 (by norm_num))) _⟩

lemma span_eq (x : JetBall) : (ratSpan x).real = x.span := by
  dsimp only [Box.real,ratSpan,JetBall.span]
  push_cast
  rfl

lemma eval_zero (j : Bool) (m : ℕ) : (panel N J a s).eval j m 0 = (s j m).span := by
  simp [Panel.eval,Data.eval,Finset.sum_range_succ',tail,panel_zero,Enclosure.lower,
    not_le.mpr (zero_lt_one : (0:ℝ) < 1)]

private lemma lower_neg (I : Enclosure) {x : ℝ} (hx : x ≤ 0) : I.lower x = I.hi*x := by
  rcases hx.eq_or_lt with h|h
  · simp [h,Enclosure.lower]
  · rw [Enclosure.lower,ite_eq_right (not_le.mpr h)]

private lemma lower_pos (I : Enclosure) {x : ℝ} (hx : 0 ≤ x) : I.lower x = I.lo*x := by
  rw [Enclosure.lower,ite_eq_left hx]

/-- The unnormalized bounds are chosen as analytic expressions, so the
radical and the common high-dimensional normalization cancel exactly. -/
def record (N J n : ℕ) (a : ℚ) (s : Starts) (m : ℕ) (j : Bool) : Moments.Entry :=
  ⟨n,m,j,1-a,a,panel N J a s,0,
    ⟨(linkBox s m j).lo/Mass.factor m a,(linkBox s m j).hi/Mass.factor m a⟩⟩

lemma record_valid (h : Chain n (panel N J a s)) (ha : (a:ℝ) < 1) (hm : Active n m) (j : Bool) :
    (record N J n a s m j).Valid := by
  have hp : 0 < Mass.factor m a := by have := sub_pos.mpr ha; unfold Mass.factor; positivity
  refine ⟨h,hm,by norm_num [record],by norm_num [record],?_,?_⟩
  · simp [record,panel]
  · dsimp only [record,Panel.MassCheck,Fits]
    rw [eval_zero,eval_zero,show (panel N J a s).c + (panel N J a s).r*0 = (a:ℝ) by simp [panel]]
    have h₁ : 0 < (1:ℝ)/Mass.factor m a := by positivity
    have h₂ : -(m:ℝ)*(1/Mass.factor m a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (by simp) h₁.le
    cases j <;> simp only [linkBox,sub,scale,ratSpan,JetBall.span,
      Bool.false_eq_true,ite_false,ite_true,sub_add_cancel,Real.sqrt_one,one_pow,inv_one,
      lower_pos _ h₁.le,lower_neg _ (neg_nonpos.mpr h₁.le),lower_neg _ h₂,
      lower_pos _ (neg_nonneg.mpr h₂),lower_pos _ (le_refl 0),neg_zero]
    all_goals push_cast
    all_goals constructor <;> apply le_of_eq <;> ring

lemma record_at (ha : (a:ℝ) < 1) (hm : Active n m)
    (h : (record N J n a s m j).Matches F) :
    At (normalized n a s m j) (Mass.factor n a * F (1-a) a m j) := by
  have hp : 0 < Mass.factor m a := by have := sub_pos.mpr ha; unfold Mass.factor; positivity
  have hh : At (linkBox s m j) (Mass.factor m a*F (1-a) a m j) := by
    unfold Moments.Entry.Matches record Enclosure.Contains at h
    dsimp only at h
    rw [div_le_iff₀ hp,le_div_iff₀ hp] at h
    rw [mul_comm]
    exact h
  simpa only [normalized,← mul_assoc,div_mul_cancel₀ _ hp.ne'] using (ratio_at ha hm).product hh

theorem ledger (h : Chain n (panel N J a s)) (ha : (a:ℝ) < 1) {P : Base → Prop}
    (check : ∀ F, Seed (normalized n a s) F a (Mass.factor n a) n 6 → P F) : Certified P := by
  classical
  let indices := (Finset.range (n+1)).filter (fun m => Active n m ∧ n ≤ m+6)
  let rows := (indices ×ˢ (Finset.univ : Finset Bool)).toList
  let build := fun z : ℕ × Bool => record N J n a s z.1 z.2
  refine ⟨rows.map build,?_,?_⟩
  · intro r hr
    obtain ⟨⟨m,j⟩,hm,rfl⟩ := List.mem_map.mp hr
    have hi := (Finset.mem_product.mp (Finset.mem_toList.mp hm)).1
    exact record_valid h ha (Finset.mem_filter.mp hi).2.1 j
  · intro F hf
    apply check F
    intro m hm h₁ h₂ j
    have hv : Active n m := ⟨hm,by omega⟩
    have hi : (m,j) ∈ rows := Finset.mem_toList.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hv,h₁⟩,Finset.mem_univ _⟩)
    exact record_at ha hv (hf _ (List.mem_map_of_mem (f := build) hi))

end
end SphericalCovering.ChartMiddle.Regular
