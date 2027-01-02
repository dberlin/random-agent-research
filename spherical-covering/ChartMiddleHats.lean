module

public import ChartMiddleQuartic

@[expose] public section
namespace SphericalCovering.ChartMiddle
open ChartGaussian ChartGaussian.Dirichlet ChartGaussian.TestData Finset

/-- Fixed-point upper endpoints for the absolute values of the 24 weighted
inverse powers. Pair `i` is the left and right side of the `i`th subinterval. -/
abbrev Witness := List (ℕ × ℕ)

def unit : ℚ := 1 / 2^96

def gamma (n : ℕ) (u : ℚ) := ((n:ℚ)-u)/((n-1:ℚ)*u)

def weight (a d : ℚ) := a^3/144 + 3*a^2*d/432 + 3*a*d^2/864 + d^3/1440

def rise (n j : ℕ) : ℚ := if j = 0 then 1 else n/2+4

def side (n j : ℕ) (g v a d : ℚ) (t : ℕ) : Bool :=
  let w := weight a d * ((a*g)^j * rise n j)
  let z := 1+a*g*v
  let b := t*unit
  let p := z^(n+8+2*j)
  decide (0 < z ∧ 0 ≤ w ∧ (b-unit)^2*p ≤ w^2 ∧ w^2 ≤ b^2*p)

def check (n j : ℕ) (u v : ℚ) (s : Witness) : Bool :=
  (List.range 12).all fun i =>
    let a := (i:ℚ)/12
    let t := s[i]?.getD (0,0)
    side n j (gamma n u) v a (1/12) t.1 && side n j (gamma n u) v (a+1/12) (-1/12) t.2

def center (j : ℕ) (s : Witness) : ℚ :=
  ∑ i ∈ range 12, let t := s[i]?.getD (0,0)
                  (-1:ℚ)^j * (t.1*unit + t.2*unit)

def valid (n : ℕ) (u : ℚ) (x : Five Witness) : Bool :=
  check n 0 u 0 x.a && check n 0 u (81/100) x.b && check n 1 u (81/100) x.c &&
    check n 0 u (133/100) x.d && check n 1 u (133/100) x.e

def values (s : Five Witness) : Five ℚ :=
  ⟨center 0 s.a, center 0 s.b, center 1 s.c, center 0 s.d, center 1 s.e⟩

noncomputable section

variable {n j : ℕ} {u v a d g : ℚ} {s : Witness} {x : Five Witness}

private lemma inverse_sq {z : ℝ} (hz : 0 < z) (n j : ℕ) :
    (z ^ (-((n:ℝ)/2+4+j)))^2 * z^(n+8+2*j) = 1 := by
  rw [sq, ← Real.rpow_add hz, ← Real.rpow_natCast, ← Real.rpow_add hz]
  push_cast
  ring_nf
  exact Real.rpow_zero _

private lemma close {z w b e : ℝ} (hz : 0 < z) (hw : 0 ≤ w) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hl : (b-e)^2*z^(n+8+2*j) ≤ w^2) (hu : w^2 ≤ b^2*z^(n+8+2*j)) :
    |w * z ^ (-((n:ℝ)/2+4+j)) - b| ≤ e := by
  let y := w * z ^ (-((n:ℝ)/2+4+j))
  have hy : 0 ≤ y := by unfold y; positivity
  have eq : y^2*z^(n+8+2*j) = w^2 := by
    rw [show y = _ from rfl,mul_pow,mul_assoc,inverse_sq hz, mul_one]
  have hp : 0 < z^(n+8+2*j) := by positivity
  have hl' := (mul_le_mul_iff_left₀ hp).mp (hl.trans_eq eq.symm)
  have hu' := (mul_le_mul_iff_left₀ hp).mp (eq.le.trans hu)
  change |y-b| ≤ e
  rw [abs_le]
  constructor
  · by_cases h : 0 ≤ b-e
    · nlinarith only [h,hy,hl']
    · linarith
  · nlinarith only [hy,hb,hu',he]

private lemma side_sound (hj : j ≤ 1) {t : ℕ} (h : side n j g v a d t = true) :
    |hat a d * powerJet n ((a:ℝ)*g) j v - (-1:ℝ)^j * (t*unit)| ≤ unit := by
  simp only [side, decide_eq_true_eq] at h
  obtain ⟨hz,hw,hl,hu⟩ := h
  have hh : (weight a d : ℝ) = hat a d := by unfold weight hat; push_cast; rfl
  have hr : (rise n j : ℝ) = rising n j := by
    interval_cases j <;> norm_num [rise,rising]
  have hv : 0 ≤ (unit:ℝ) := by unfold unit; positivity
  have h' := close (n := n) (j := j)
    (show 0 < ((1+a*g*v:ℚ):ℝ) by exact_mod_cast hz)
    (show 0 ≤ ((weight a d * ((a*g)^j * rise n j):ℚ):ℝ) by exact_mod_cast hw)
    (show 0 ≤ ((t*unit:ℚ):ℝ) by push_cast; positivity) hv (by exact_mod_cast hl) (by exact_mod_cast hu)
  push_cast at h'
  rw [hh,hr] at h'
  rw [powerJet,neg_eq_neg_one_mul,mul_pow]
  have hm (y : ℝ) (hy : |y| ≤ (unit:ℝ)) : |(-1:ℝ)^j*y| ≤ unit := by
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]; exact hy
  convert hm _ h' using 2
  ring

lemma check_sound (hj : j ≤ 1) (h : check n j u v s = true) :
    |hatJet n (shape n u) j v - (center j s:ℝ)| ≤ 24*(unit:ℝ) := by
  have hg : (gamma n u:ℝ) = shape n u := by unfold gamma shape; push_cast; rfl
  unfold hatJet center
  push_cast
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hx : 24*(unit:ℝ) = ∑ _i ∈ range 12, ((unit:ℝ)+unit) := by simp; ring
  rw [hx]
  refine sum_le_sum fun i hi => ?_
  have z := List.all_eq_true.mp h i (List.mem_range.mpr (mem_range.mp hi))
  simp only [Bool.and_eq_true] at z
  have h₁ := side_sound hj z.1
  have h₂ := side_sound hj z.2
  push_cast at h₁ h₂
  rw [hg] at h₁ h₂
  rw [mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

def realValues (s : Five Witness) : Five ℝ :=
  let f := values s
  ⟨f.a,f.b,f.c,f.d,f.e⟩

def bounds (s : Five Witness) (j : ℕ) : Enclosure :=
  let c := (solve (values s)).get j
  ⟨((c-695*24*unit:ℚ):ℝ), ((c+695*24*unit:ℚ):ℝ)⟩

lemma valid_sound (h : valid n u x = true) (hj : j ∈ range 5) :
    (bounds x j).Contains (((polynomial n u).comp (Polynomial.X-1)).coeff j) := by
  simp only [valid, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩ := h
  have hx : ∀ i ∈ range 5, |(samples n u).get i - (realValues x).get i| ≤ 24*(unit:ℝ) := by
    intro i hi
    replace hi := mem_range.mp hi
    interval_cases i
    · simpa [samples,realValues,values,Five.get] using check_sound (by decide) ha
    · simpa [samples,realValues,values,Five.get] using check_sound (by decide) hb
    · simpa [samples,realValues,values,Five.get] using check_sound (by decide) hc
    · simpa [samples,realValues,values,Five.get] using check_sound (by decide) hd
    · simpa [samples,realValues,values,Five.get] using check_sound (by decide) he
  have eq : ((solve (values x)).get j:ℝ) = (solve (realValues x)).get j := by
    have hj' := mem_range.mp hj
    interval_cases j <;> simp only [Five.get,solve,realValues] <;> push_cast <;> rfl
  have hs := abs_le.mp (stability _ _ hx hj)
  rw [coeff hj]
  unfold bounds Enclosure.Contains
  dsimp only
  push_cast
  rw [eq]
  constructor <;> linarith only [hs.1,hs.2]

end
end SphericalCovering.ChartMiddle
