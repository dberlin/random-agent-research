module

public import ExteriorC16Row
public import ExteriorSlope

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Arithmetic

/-! A shifted-Chebyshev norm for signed integer polynomials in increasing
power order. For `|z| = 1` put `T = (1+z)²/(4z)`. After multiplication by
`(4z)^d`, the Laurent coefficients are ordinary integers. We compute all
of them at once by evaluation at an integer radix. The no-carry proof is
independent of the signs of the input and of the degree. -/

def mass : List ℤ → ℤ
  | [] => 0
  | a :: p => |a| + mass p

lemma mass_nonneg (p : List ℤ) : 0 ≤ mass p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih => exact add_nonneg (abs_nonneg a) ih

private def plus : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: plus p q

private def bump (p : List ℤ) := plus p (0 :: p)

private def term (a : ℤ) : ℕ → List ℤ
  | 0 => [a]
  | d+1 => 0 :: term a d

private def transform : List ℤ → List ℤ
  | [] => []
  | a :: p =>
    plus (term (a * 4^(p.length+1)) (p.length+1)) (bump (bump (transform p)))

private lemma mass_plus (p q : List ℤ) : mass (plus p q) ≤ mass p + mass q := by
  induction p generalizing q with
  | nil => simp [mass,plus]
  | cons a p ih =>
    cases q with
    | nil => simp [mass,plus]
    | cons b q =>
      simp only [plus,mass]
      linarith only [ih q,abs_add_le a b]

private lemma length_plus (p q : List ℤ) :
    (plus p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [plus]
  | cons a p ih => cases q <;> simp [plus,ih]

private lemma mass_bump (p : List ℤ) : mass (bump p) ≤ 2*mass p := by
  simpa [bump,mass,two_mul] using mass_plus p (0 :: p)

private lemma mass_term (a : ℤ) (d : ℕ) : mass (term a d) = |a| := by
  induction d <;> simp_all [mass,term]

private lemma length_term (a : ℤ) (d : ℕ) : (term a d).length = d+1 := by
  induction d <;> simp_all [term]

private lemma length_transform (p : List ℤ) :
    (transform p).length ≤ 2*p.length+1 := by
  induction p with
  | nil => decide
  | cons a p ih =>
    simp only [transform,length_plus,length_term,bump,List.length_cons]
    omega

private lemma mass_transform (p : List ℤ) :
    mass (transform p) ≤ 4^p.length * mass p := by
  induction p with
  | nil => simp [transform,mass]
  | cons a p ih =>
    rw [transform]
    refine (mass_plus _ _).trans ?_
    rw [mass_term,abs_mul,abs_of_pos (by positivity : (0:ℤ) < 4^(p.length+1)),
      List.length_cons,mass,pow_succ]
    linarith only [ih,mass_bump (transform p),mass_bump (bump (transform p))]

section Evaluation
variable {R : Type} [CommRing R] (z : R)

private lemma power_plus (p q : List ℤ) :
    power z (plus p q) = power z p + power z q := by
  induction p generalizing q with
  | nil => simp [plus,power]
  | cons a p ih => cases q <;> simp [plus,power,ih];ring

private lemma power_bump (p : List ℤ) :
    power z (bump p) = (1+z)*power z p := by
  simp [bump,power_plus,power,add_mul]

private lemma power_term (a : ℤ) (d : ℕ) :
    power z (term a d) = a * z^d := by
  induction d with
  | zero => simp [term,power]
  | succ d ih => simp [term,power,ih,pow_succ];ring

private lemma transform_cons (a : ℤ) (p : List ℤ) :
    power z (transform (a :: p)) =
      a * (4*z)^(p.length+1) + (1+z)^2 * power z (transform p) := by
  rw [transform,power_plus,power_term,power_bump,power_bump,mul_pow]
  push_cast
  ring

private lemma transform_eq {t : R} (h : (1+z)^2 = 4*z*t) (p : List ℤ) :
    power z (transform p) = (4*z)^p.length * power t p := by
  induction p with
  | nil => simp [transform,power]
  | cons a p ih =>
    rw [transform_cons,ih,h,List.length_cons,power,pow_succ]
    ring

end Evaluation

/-- Integer evaluation of the transformed polynomial; `b` is the radix. -/
def packed (b : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: p => a*(4*b)^(p.length+1) + (1+b)^2 * packed b p

private lemma packed_eq (b : ℤ) (p : List ℤ) :
    packed b p = power b (transform p) := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [packed,transform_cons,ih,Int.cast_id]

/-- Balanced digits in `[-m,m]`, read from the least significant end. -/
def digits (m : ℤ) : ℕ → ℤ → ℤ
  | 0, _ => 0
  | k+1, x =>
    let b := 2*m+1
    let q := (x+m)/b
    |x-b*q| + digits m k q

private lemma read_digit {m a : ℤ} (ha : |a| ≤ m) (y : ℤ) :
    (a + (2*m+1)*y + m)/(2*m+1) = y := by
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  have hb : 0 < 2*m+1 := by omega
  rw [show a+(2*m+1)*y+m = a+m+(2*m+1)*y by ring,
    Int.add_mul_ediv_left _ _ hb.ne',Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]

private lemma digits_eq (m : ℤ) (p : List ℤ) (k : ℕ) (hm : mass p ≤ m)
    (hk : p.length ≤ k) : digits m k (power (2*m+1) p) = mass p := by
  induction k generalizing p with
  | zero =>
    have h : p = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
    rw [h];rfl
  | succ k ih =>
    cases p with
    | nil =>
      have hz := read_digit (a := 0) (by simpa [mass] using hm) 0
      simp only [mul_zero,add_zero,zero_add] at hz
      simp only [power,digits,zero_add,hz,mul_zero,sub_zero,abs_zero]
      exact ih [] hm (Nat.zero_le _)
    | cons a p =>
      rw [mass] at hm
      have ha : |a| ≤ m := by linarith only [hm,mass_nonneg p]
      have hp : mass p ≤ m := by linarith only [hm,abs_nonneg a]
      simp only [power,Int.cast_id,digits,read_digit ha,add_sub_cancel_right,
        ih p hp (by simpa using hk),mass]

/-- The resulting bound has scale `4^p.length`. The majorant used to
separate digits has no effect on the charged size. -/
def charge (p : List ℤ) : ℤ :=
  let m := 4^p.length * mass p
  digits m (2*p.length+1) (packed (2*m+1) p)

private lemma charge_eq (p : List ℤ) : charge p = mass (transform p) := by
  unfold charge
  dsimp only
  rw [packed_eq]
  exact digits_eq _ _ _ (mass_transform p) (length_transform p)

private lemma unit_point {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (1+z)^2 = 4*z*t := by
  let x := 2*t-1
  let y := Real.sqrt (1-x^2)
  have hy : y^2 = 1-x^2 := Real.sq_sqrt (by
    unfold x
    nlinarith [ht.1,ht.2])
  refine ⟨⟨x,y⟩,?_,?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    dsimp only
    linarith only [hy]
  apply Complex.ext <;> simp only [sq,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.re_ofNat,Complex.im_ofNat]
  all_goals unfold x at *;linarith only [hy]

private lemma unit_norm {z : ℂ} (hz : ‖z‖ = 1) (p : List ℤ) :
    ‖power z p‖ ≤ (mass p:ℝ) := by
  induction p with
  | nil => simp [power,mass]
  | cons a p ih =>
    rw [power,mass]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,hz,one_mul,Complex.norm_intCast,Int.cast_add,Int.cast_abs]
    exact add_le_add le_rfl ih

private lemma power_real (t : ℝ) (p : List ℤ) :
    power (t:ℂ) p = Complex.ofReal (power t p) := by
  induction p with
  | nil => simp [power]
  | cons a p ih => simp [power,ih]

theorem charge_bound (p : List ℤ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (4:ℝ)^p.length * |power t p| ≤ (charge p:ℝ) := by
  obtain ⟨z,hz,he⟩ := unit_point ht
  have h := unit_norm hz (transform p)
  rw [transform_eq z he,power_real,norm_mul,norm_pow,norm_mul,hz,mul_one,
    Complex.norm_real,Real.norm_eq_abs] at h
  rw [charge_eq]
  simpa using h

/-- A mode with denominator coefficient `d` and requested tolerance `e/f`. -/
def check (p : List ℤ) (d e f : ℤ) : Bool :=
  decide (f * charge p ≤ e * d * 4^p.length)

variable {p : List ℤ} {d e f : ℤ} {t : ℝ}

theorem power_bound (h : check p d e f) (hf : 0 < f) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |power t p| ≤ ((e:ℝ)/f) * d := by
  have hs : f * charge p ≤ e * d * 4^p.length := of_decide_eq_true h
  have hr : (f:ℝ) * charge p ≤ (e:ℝ) * d * 4^p.length := by exact_mod_cast hs
  have hf' : (0:ℝ) < f := by exact_mod_cast hf
  rw [div_mul_eq_mul_div,le_div_iff₀ hf']
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (4:ℝ)^p.length)
  linarith only [hr,mul_le_mul_of_nonneg_left (charge_bound p ht) hf'.le]

/-- Formal derivative in the power basis, before the exact signed transform. -/
def scaleIndex : ℕ → List ℤ → List ℤ
  | _, [] => []
  | k, a :: q => (k*a) :: scaleIndex (k+1) q

def diff (p : List ℤ) := scaleIndex 1 p.tail

private lemma scaleIndex_eq (k : ℕ) (q : List ℤ) :
    power t (scaleIndex (k+1) q) = power t q + power t (scaleIndex k q) := by
  induction q generalizing k with
  | nil => simp [power,scaleIndex]
  | cons a q ih =>
    simp only [scaleIndex,power]
    rw [ih (k+1)]
    push_cast
    ring

lemma power_deriv (p : List ℤ) (t : ℝ) :
    HasDerivAt (fun u => power u p) (power t (diff p)) t := by
  induction p with
  | nil => simpa [power,diff,scaleIndex] using hasDerivAt_const t (0:ℝ)
  | cons a q ih =>
    refine (((hasDerivAt_id' t).mul ih).const_add (a:ℝ)).congr_deriv ?_
    simp only [diff,List.tail_cons,one_mul]
    cases q with
    | nil => simp [power,scaleIndex]
    | cons b q =>
      simp only [power,List.tail_cons,scaleIndex,scaleIndex_eq 1]
      push_cast
      ring

/-! Reduce large common projective scales only after collecting signed
power coefficients. Discard coefficients smaller than the scale in either
direction, so that the high-degree tail can be dropped before packing.
Differentiate before doing any rounding. -/

def shrinkCoeff (m a : ℤ) := if |a| < m then 0 else a / m

def shrink (m : ℤ) (p : List ℤ) := p.map (shrinkCoeff m)

def trim : List ℤ → List ℤ
  | [] => []
  | a :: p =>
    let q := trim p
    if a == 0 && q.isEmpty then [] else a :: q

lemma power_trim (t : ℝ) (p : List ℤ) : power t (trim p) = power t p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [trim]
    split
    · rename_i h
      simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at h
      rw [power,power,← ih,h.1,h.2,power]
      simp
    rw [power,power,ih]

lemma shrink_bound {m : ℤ} (hm : 0 < m) (ht : t ∈ Set.Icc (0:ℝ) 1) (p : List ℤ) :
    |power t p - m * power t (shrink m p)| ≤ ((m:ℝ)-1) * p.length := by
  induction p with
  | nil => simp [power,shrink]
  | cons a p ih =>
    have ha : |(a:ℝ) - m * (shrinkCoeff m a:ℝ)| ≤ m - 1 := by
      have hr : |a - m * shrinkCoeff m a| ≤ m-1 := by
        unfold shrinkCoeff
        split
        · simpa using Int.le_sub_one_of_lt (by assumption : |a| < m)
        rw [← Int.emod_def,abs_of_nonneg (Int.emod_nonneg _ hm.ne')]
        exact Int.le_sub_one_of_lt (Int.emod_lt_of_pos _ hm)
      exact_mod_cast hr
    have he : |t * (power t p - m * power t (shrink m p))| ≤ ((m:ℝ)-1)*p.length := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans ih
    change |power t (a :: p) - m * power t (shrinkCoeff m a :: shrink m p)| ≤ _
    rw [power,power,List.length_cons,Nat.cast_add,Nat.cast_one,
      show (a:ℝ) + t*power t p - m*((shrinkCoeff m a:ℝ) + t*power t (shrink m p)) =
        ((a:ℝ)-m*(shrinkCoeff m a:ℝ)) + t*(power t p - m*power t (shrink m p)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add ha he).trans_eq (by ring))

def roundedCheck (p : List ℤ) (d e f : ℤ) : Bool :=
  let m := d / 2^90
  if m ≤ 1 then check p d e f else
    check (trim (shrink m p)) 1 (e*d - f*(m-1)*p.length) (f*m)

theorem rounded_bound (h : roundedCheck p d e f) (hf : 0 < f)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : |power t p| ≤ ((e:ℝ)/f) * d := by
  unfold roundedCheck at h
  dsimp only at h
  split at h
  · exact power_bound h hf ht
  let m := d / 2^90
  have hm : 0 < m := by unfold m;omega
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hf' : 0 < (f:ℝ) := by exact_mod_cast hf
  have hb := power_bound h (mul_pos hf hm) ht
  rw [power_trim] at hb
  change |power t (shrink m p)| ≤ (↑(e*d - f*(m-1)*p.length):ℝ) / ↑(f*m) * ↑(1:ℤ) at hb
  push_cast at hb
  rw [mul_one] at hb
  have ha := shrink_bound hm ht p
  have hc := abs_sub_abs_le_abs_sub (power t p) (m * power t (shrink m p))
  rw [abs_mul,abs_of_pos hm'] at hc
  rw [le_div_iff₀ (mul_pos hf' hm')] at hb
  rw [div_mul_eq_mul_div,le_div_iff₀ hf']
  linarith only [mul_le_mul_of_nonneg_right (hc.trans ha) hf'.le,hb]

/-! In the other two coordinates we use a common nonnegative basis for
numerator and denominator. Compare *corresponding* modes, so very different
sizes of the denominator at the ends of a strip cause no loss. -/

def diffRows (rows : List Row) := rows.map fun r => { r with coeff := diff r.coeff }

def test (rows : List Row) (D : ℕ → ℕ → ℤ) (e f : ℤ) : Bool :=
  rows.all fun r => roundedCheck r.coeff (D r.i r.j) e f

variable {u v : ℕ → ℝ} {rows : List Row} {D : ℕ → ℕ → ℤ} {a b c : ℤ}

/-- Assemble checks on independently reduced blocks. -/
lemma test_append {r s : List Row} (hr : test r D e f) (hs : test s D e f) :
    test (r ++ s) D e f := by
  simpa [test,List.all_append] using And.intro hr hs

lemma field_bound (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hf : 0 < f) (h : test rows D e f) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |field u v rows t| ≤ ((e:ℝ)/f) * denom u v rows D := by
  induction rows with
  | nil => simp [field,denom]
  | cons r rows ih =>
    simp only [test,List.all_cons,Bool.and_eq_true] at h
    have hr := rounded_bound h.1 hf ht
    have hw := mul_nonneg (hu r.i) (hv r.j)
    change |u r.i * v r.j * power t r.coeff + field u v rows t| ≤
      ((e:ℝ)/f) * (u r.i * v r.j * D r.i r.j + denom u v rows D)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hw,mul_add ((e:ℝ)/f),mul_left_comm ((e:ℝ)/f) (u r.i * v r.j)]
    exact add_le_add (mul_le_mul_of_nonneg_left hr hw) (ih h.2)

lemma field_deriv (u v : ℕ → ℝ) (rows : List Row) (t : ℝ) :
    HasDerivAt (field u v rows) (field u v (diffRows rows) t) t := by
  induction rows with
  | nil => exact hasDerivAt_const t (0:ℝ)
  | cons r rows ih =>
    exact ((power_deriv r.coeff t).const_mul (u r.i * v r.j)).add ih

lemma denom_diffRows (u v : ℕ → ℝ) (rows : List Row) (D : ℕ → ℕ → ℤ) :
    denom u v (diffRows rows) D = denom u v rows D := by
  simp [denom,diffRows,Function.comp_def]

lemma normalized_bound (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hd : 0 < denom u v rows D) (hf : 0 < f) (h : test rows D e f)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |field u v rows t / denom u v rows D| ≤ (e:ℝ)/f := by
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
  exact field_bound hu hv hf h ht

theorem one (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hd : 0 < denom u v rows D) (hf : 0 < f)
    (h : test rows D a f) (h' : test (diffRows rows) D b f) :
    Slope.One (fun t => field u v rows t / denom u v rows D) ((a:ℝ)/f) ((b:ℝ)/f) := by
  refine ⟨fun _ ht => normalized_bound hu hv hd hf h ht,
    fun t _ => ((field_deriv u v rows t).div_const _).differentiableAt,fun t ht => ?_⟩
  rw [((field_deriv u v rows t).div_const _).deriv,← denom_diffRows u v rows D]
  exact normalized_bound hu hv (by rwa [denom_diffRows]) hf h' ht

theorem two (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hd : 0 < denom u v rows D) (hf : 0 < f)
    (h : test rows D a f) (h' : test (diffRows rows) D b f)
    (h'' : test (diffRows (diffRows rows)) D c f) :
    Slope.Two (fun t => field u v rows t / denom u v rows D)
      ((a:ℝ)/f) ((b:ℝ)/f) ((c:ℝ)/f) := by
  have he : deriv (fun t => field u v rows t / denom u v rows D) =
      fun t => field u v (diffRows rows) t / denom u v (diffRows rows) D := by
    rw [denom_diffRows]
    exact funext fun t => ((field_deriv u v rows t).div_const _).deriv
  have h₂ := one hu hv (by rwa [denom_diffRows]) hf h' h''
  refine ⟨one hu hv hd hf h h',fun _ _ => Filter.Eventually.of_forall fun t =>
    ((field_deriv u v rows t).div_const _).differentiableAt,?_,?_⟩
  · rw [he];exact h₂.diff
  rw [he];exact h₂.slope

end SphericalCovering.AngularLoss.Exterior.C16.Arithmetic
