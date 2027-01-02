module

public import ChartMiddleRegularMass
public import ChartHighQuotientBall

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartHighRegular
open ChartGaussian ChartGaussian.Moments ChartGaussian.Moments.Mass
open ChartGaussian.Moments.Mass.Taylor ChartGaussian.TestData ChartQuotient Real

variable {P : Panel} {n m N : ℕ} {z τ : ℝ}

def coord (P : Panel) (τ z : ℝ) := P.c+P.r*(τ*z)

def power (b : Ball) : ℕ → Ball
  | 0 => Ball.scalar 1
  | i+1 => (power b i).mul b

lemma power_has {b : Ball} {x : ℝ} (hz : |z| ≤ 1) (h : b.Has z x) (i : ℕ) :
    (power b i).Has z (x^i) := by
  induction i with
  | zero => rw [power,pow_zero]; exact Ball.scalar_has _ _
  | succ i ih => rw [power,pow_succ]; exact ih.mul h hz

/-- The diagonal powers cancel in the quotient of two adjacent parity roots.
A shared polynomial multiplier can flatten both rows before division. -/
def scaling (P : Panel) (τ : ℝ) (n m : ℕ) :=
  power (Ball.affine ((1-P.c)/(2*π)) (-(P.r*τ)/(2*π))) ((n-m)/2)

def link (P : Panel) (τ : ℝ) (m : ℕ) (j : Bool) :=
  let b := fun k => rowBall (P.d k m) P.J τ
  if j then (b true).sub ((Ball.scalar m).mul (b false)) else b false

def scaled (P : Panel) (τ : ℝ) (n : ℕ) (mult : Ball) (m : ℕ) (j : Bool) :=
  (mult.mul (scaling P τ n m)).mul (link P τ m j)

private lemma ratio (ha : 0 < 1-coord P τ z) (hm : Active n m) (hz : |z| ≤ 1) :
    (scaling P τ n m).Has z (Mass.factor n (coord P τ z) / Mass.factor m (coord P τ z)) := by
  have eq (t : ℕ) : Mass.factor (m+2*t) (coord P τ z) / Mass.factor m (coord P τ z) =
      ((1-coord P τ z)/(2*π))^t := by
    unfold Mass.factor
    have hpi := Real.pi_pos
    rw [pow_add,pow_add,pow_mul,pow_mul,sq_sqrt ha.le,sq_sqrt (by positivity),div_pow]
    field_simp
  have he : m+2*((n-m)/2) = n := by unfold Active at hm; omega
  have hv := eq ((n-m)/2)
  rw [he] at hv
  rw [hv,show (1-coord P τ z)/(2*π) = (1-P.c)/(2*π)+-(P.r*τ)/(2*π)*z by unfold coord; ring]
  exact power_has hz (Ball.affine_has _ _ _) _

private lemma endpoints {I K O : Enclosure} {a b x y : ℝ} (hi : I.Contains x) (hk : K.Contains y)
    (h : ∀ v w, I.Contains v → K.Contains w → O.Contains (v*a+w*b)) : Taylor.Fits I a K b O := by
  have hl : I.Contains I.lo := ⟨le_rfl,hi.1.trans hi.2⟩
  have hr : I.Contains I.hi := ⟨hi.1.trans hi.2,le_rfl⟩
  have hl' : K.Contains K.lo := ⟨le_rfl,hk.1.trans hk.2⟩
  have hr' : K.Contains K.hi := ⟨hk.1.trans hk.2,le_rfl⟩
  constructor
  · unfold Enclosure.lower
    split <;> split
    · exact (h _ _ hl hl').1
    · exact (h _ _ hl hr').1
    · exact (h _ _ hr hl').1
    · exact (h _ _ hr hr').1
  · simp only [Enclosure.lower,mul_neg]
    split <;> split <;> rw [← neg_add,neg_neg]
    · exact (h _ _ hl hl').2
    · exact (h _ _ hl hr').2
    · exact (h _ _ hr hl').2
    · exact (h _ _ hr hr').2

def unscale (b : Ball) (z k : ℝ) : Enclosure :=
  ⟨(b.poly.eval z-b.err)/k,(b.poly.eval z+b.err)/k⟩

lemma unscale_iff {b : Ball} {k x : ℝ} (hk : 0 < k) :
    (unscale b z k).Contains x ↔ b.Has z (k*x) := by
  simp only [unscale,Enclosure.Contains,div_le_iff₀ hk,le_div_iff₀ hk,Ball.Has,abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

def record (P : Panel) (N : ℕ) (τ z k : ℝ) (b : ℕ → Bool → Ball) (m : ℕ) (j : Bool) :
    Moments.Entry := ⟨N,m,j,1-coord P τ z,coord P τ z,P,τ*z,unscale (b m j) z k⟩

variable {b : ℕ → Bool → Ball} {k : ℝ}

private lemma valid (chain : Chain N P) (hz : |z| ≤ 1) (ht : |τ| < 1) (hk : 0 < k)
    (hM : ∀ j, 0 ≤ (P.d j m).M) (hm : Active N m) (j : Bool)
    (h : ∀ x, (link P τ m j).Has z x → (b m j).Has z (k*(x/Mass.factor m (coord P τ z)))) :
    (record P N τ z k b m j).Valid := by
  have hu : |τ*z| < 1 := by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans_lt ht
  refine ⟨chain,hm,hu,by simp [record],by simp [record,coord],?_⟩
  dsimp only [record,Panel.MassCheck]
  rw [sub_add_cancel,sqrt_one,one_pow,inv_one]
  apply endpoints (chain.sound hm hu j) (chain.sound hm hu false)
  intro v w hv hw
  rw [unscale_iff hk]
  have hv' := rowBall_has (hM j) ht hz hv
  have hw' := rowBall_has (hM false) ht hz hw
  cases j
  · simpa only [Bool.false_eq_true,ite_false,mul_zero,add_zero,← div_eq_mul_one_div,coord] using h v hv'
  · have hh := h _ (hv'.sub ((Ball.scalar_has z m).mul hw' hz))
    simp only [ite_true]
    convert hh using 2
    unfold coord
    ring

/-- The ledger checks all four rows of either chamber at the same coordinate,
including the endpoints of each linear mass check. -/
theorem ledger {P₀ : Base → Prop} {mult : Ball} {v : ℝ}
    (chain : Chain N P) (hn : Active N n) (hz : |z| ≤ 1) (ht : |τ| < 1)
    (hM : ∀ m j, 0 ≤ (P.d j m).M) (hv : 0 < v) (hmult : mult.Has z v)
    (hb : ∀ m, m ≤ n → n ≤ m+6 → m%2 = n%2 → ∀ j x,
      (scaled P τ n mult m j).Has z x → (b m j).Has z x)
    (check : ∀ F, (∀ m, m ≤ n → n ≤ m+6 → m%2 = n%2 → ∀ j,
        (b m j).Has z (v*Mass.factor n (coord P τ z)*F (1-coord P τ z) (coord P τ z) m j)) → P₀ F) :
    Certified P₀ := by
  classical
  have hu : |τ*z| < 1 := by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans_lt ht
  have ha : 0 < 1-coord P τ z := (chain.valid hn hu).1
  have hk : 0 < v*Mass.factor n (coord P τ z) := by unfold Mass.factor; positivity
  let indices := (Finset.range (n+1)).filter (fun m => Active n m ∧ n ≤ m+6)
  let rows := (indices ×ˢ (Finset.univ : Finset Bool)).toList
  let build := fun pair : ℕ × Bool => record P N τ z (v*Mass.factor n (coord P τ z)) b pair.1 pair.2
  refine ⟨rows.map build,?_,?_⟩
  · intro r hr
    obtain ⟨⟨m,j⟩,hm,rfl⟩ := List.mem_map.mp hr
    have hi := (Finset.mem_product.mp (Finset.mem_toList.mp hm)).1
    obtain ⟨hm',hlo⟩ := (Finset.mem_filter.mp hi).2
    apply valid chain hz ht hk (hM m) ⟨hm'.1.trans hn.1,hm'.2.trans hn.2⟩ j
    intro x hx
    apply hb m hm'.1 hlo hm'.2 j
    rw [show v*Mass.factor n (coord P τ z)*(x/Mass.factor m (coord P τ z)) =
        v*(Mass.factor n (coord P τ z)/Mass.factor m (coord P τ z))*x by ring]
    exact (hmult.mul (ratio ha hm' hz) hz).mul hx hz
  · intro F hf
    apply check F
    intro m hm h₁ h₂ j
    have hi : (m,j) ∈ rows := Finset.mem_toList.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),⟨hm,h₂⟩,h₁⟩,Finset.mem_univ _⟩)
    exact (unscale_iff hk).mp (hf _ (List.mem_map_of_mem (f := build) hi))

end SphericalCovering.ChartHighRegular
end
