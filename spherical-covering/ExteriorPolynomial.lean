module

public import ExteriorJensen

@[expose] public section

/-! Exterior volume estimates (L8)–(L9). We use the two eigenspaces
of the centered edge representation, so that the two Jensen tests
suffice even though neither alone bounds the row coefficient. -/
noncomputable section
namespace SphericalCovering.ExteriorHigh.Weights.Polynomial
open Module Real Finset ChartGaussian ChartGaussian.Dirichlet Jensen
open scoped Classical

variable {n d : ℕ} {u K : ℝ}

/-! Ordinary moments for the three possible edge-pair coincidences.
`rise k` is the multiplier from incrementing exponent `k` by two. -/
namespace Ordinary

def rise (k : ℕ) : ℝ := ((k:ℝ)+1)*(k+2)
def jump (k : ℕ) := rise k * (rise (k+2)-rise k)

def prod₀ (p : Fin n → ℕ) := ∏ i, ((p i).factorial:ℝ)
def sum₁ (p : Fin n → ℕ) := ∑ i,rise (p i)
def sum₂ (p : Fin n → ℕ) := ∑ i,jump (p i)

private lemma prod_inc (p : Fin n → ℕ) (i : Fin n) :
    prod₀ (bump p i) = prod₀ p * rise (p i) := by
  have h (j : Fin n) : ((bump p i j).factorial:ℝ) =
      ((p j).factorial:ℝ) * (if j = i then rise (p i) else 1) := by
    by_cases hj : j = i
    · subst j
      simp only [bump,ite_true,rise,Nat.factorial_succ]
      push_cast;ring
    simp [bump,hj]
  simp only [prod₀,h,prod_mul_distrib]
  simp

private lemma sum_inc (p : Fin n → ℕ) (i : Fin n) :
    sum₁ (bump p i) = sum₁ p + (rise (p i+2)-rise (p i)) := by
  have h (j : Fin n) : rise (bump p i j) =
      rise (p j) + (if j = i then rise (p i+2)-rise (p i) else 0) := by
    by_cases hj : j = i <;> simp [bump,hj]
  simp [sum₁,h,sum_add_distrib]

lemma moment₁ (p : Fin n → ℕ) : (momentA p 1:ℝ) = prod₀ p*sum₁ p := by
  rw [momentA,Nat.cast_sum,sum₁,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← prod_inc,momentA,prod₀,Nat.cast_prod]

lemma moment₂ (p : Fin n → ℕ) : (momentA p 2:ℝ) = prod₀ p*(sum₁ p^2+sum₂ p) := by
  rw [momentA,Nat.cast_sum]
  simp only [moment₁,prod_inc,sum_inc,mul_add,sum_add_distrib,← sum_mul]
  simp only [mul_assoc,← mul_sum]
  unfold sum₁ sum₂ jump
  ring

open Indices
variable (hn : 4 ≤ n)

private lemma first_four (p : Pattern) (f : ℕ → ℝ) :
    ∑ i,f (exponents hn p i) = (n-4:ℝ)*f 0+f p.a+f p.b+f p.c+f p.e := by
  have he (i : Fin n) : f (exponents hn p i) = f 0 +
      (if i = i₀ hn then f p.a-f 0 else 0) + (if i = i₁ hn then f p.b-f 0 else 0) +
      (if i = i₂ hn then f p.c-f 0 else 0) + (if i = i₃ hn then f p.e-f 0 else 0) := by
    by_cases ha : i = i₀ hn
    · subst i;simp [exponents,i₀,i₁,i₂,i₃]
    by_cases hb : i = i₁ hn
    · subst i;simp [exponents,i₀,i₁,i₂,i₃]
    by_cases hc : i = i₂ hn
    · subst i;simp [exponents,i₀,i₁,i₂,i₃]
    by_cases he : i = i₃ hn
    · subst i;simp [exponents,i₀,i₁,i₂,i₃]
    simp [exponents,ha,hb,hc,he]
  simp only [he,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true]
  ring

private lemma factorial (p : Pattern) : prod₀ (exponents hn p) =
    (p.a.factorial:ℝ)*p.b.factorial*p.c.factorial*p.e.factorial := by
  have he (i : Fin n) : ((exponents hn p i).factorial:ℝ) =
      (if i = i₀ hn then (p.a.factorial:ℝ) else 1) * (if i = i₁ hn then (p.b.factorial:ℝ) else 1) *
      (if i = i₂ hn then (p.c.factorial:ℝ) else 1) * (if i = i₃ hn then (p.e.factorial:ℝ) else 1) := by
    by_cases ha : i = i₀ hn
    · subst i;simp [exponents,i₀,i₁,i₂,i₃]
    by_cases hb : i = i₁ hn
    · subst i;simp [exponents,i₀,i₁,i₂,i₃]
    by_cases hc : i = i₂ hn
    · subst i;simp [exponents,i₀,i₁,i₂,i₃]
    by_cases he : i = i₃ hn
    · subst i;simp [exponents,i₀,i₁,i₂,i₃]
    simp [exponents,ha,hb,hc,he]
  simp only [prod₀,he,prod_mul_distrib]
  simp

def spreadC (n : ℕ) : Fun n := ⟨Dirichlet.spread,by unfold Dirichlet.spread;fun_prop⟩

def radial (n j : ℕ) : Radial n := ⟨spreadC n ^ j,fun v => v^j,by intro z;simp [spreadC]⟩

def den (n : ℕ) := (n:ℝ)*(n+1)*(n+2)*(n+3)

def m₁ (n : ℕ) (A : ℝ) := (n:ℝ)*(2*n+A)/((n+4)*(n+5))-1

def m₂ (n : ℕ) (A B : ℝ) := (n:ℝ)^2*((2*n+A)^2+20*n+B)/((n+4)*(n+5)*(n+6)*(n+7)) -
  2*(n:ℝ)*(2*n+A)/((n+4)*(n+5))+1

structure Moments (n : ℕ) (mass mean second : ℝ) (f : ℕ → ℝ) : Prop where
  zero : f 0 = mass
  one : f 1 = mass*mean
  two : f 2 = mass*second

private lemma moments (p : Pattern) (H A B : ℝ) (hd : p.a+p.b+p.c+p.e = 4)
    (h₀ : (p.a.factorial:ℝ)*p.b.factorial*p.c.factorial*p.e.factorial = H)
    (h₁ : rise p.a+rise p.b+rise p.c+rise p.e-8 = A)
    (h₂ : jump p.a+jump p.b+jump p.c+jump p.e-80 = B) :
    Moments n (H/den n) (m₁ n A) (m₂ n A B) (fun j => value hn (radial n j) p) := by
  let q := exponents hn p
  have hq : (∑ i,q i) = 4 := by simpa [q,exponents,sum_add_distrib] using hd
  have h₀' : prod₀ q = H := (factorial hn p).trans h₀
  have h₁' : sum₁ q = 2*n+A := by
    rw [sum₁,first_four,show rise 0 = 2 by norm_num [rise]]
    linarith only [h₁]
  have h₂' : sum₂ q = 20*n+B := by
    rw [sum₂,first_four,show jump 0 = 20 by norm_num [jump,rise]]
    linarith only [h₂]
  let M := avg (by omega : 0 < n)
  let f := product hn p
  let v := spreadC n
  have hadd (j : ℕ) : M (f*(v+1)^j) = (n:ℝ)^j * (momentA q j:ℝ) / (n.ascFactorial (4+2*j):ℝ) := by
    rw [← hq,← uniform_mixed (by omega)]
    unfold M
    rw [avg_eq]
    congr 1
    funext z
    simp only [f,v,product_eq,ContinuousMap.mul_apply,ContinuousMap.pow_apply,ContinuousMap.add_apply,
      ContinuousMap.one_apply,spreadC,ContinuousMap.coe_mk,Dirichlet.spread,sub_add_cancel]
    rfl
  have hv (j : ℕ) : value hn (radial n j) p = M (f*v^j) := by
    change uniform (fun z => (v^j) z * f z) = _
    rw [mul_comm f];exact (avg_eq (by omega) (v^j*f)).symm
  have hz : M f = H/den n := by
    have h := hadd 0
    simp only [pow_zero,mul_one,one_mul,momentA,Nat.cast_prod] at h
    unfold prod₀ at h₀'
    rw [h,h₀']
    norm_num [Nat.ascFactorial_succ,den];ring
  have ho : M (f*v) = H/den n*m₁ n A := by
    have h := hadd 1
    simp only [pow_one,mul_add,mul_one,map_add,hz,moment₁,h₀',h₁'] at h
    rw [eq_sub_of_add_eq h,m₁]
    norm_num [Nat.ascFactorial_succ,den]
    have : 0 < n := by omega
    field_simp
  refine ⟨by rw [hv,pow_zero,mul_one,hz],by rw [hv,pow_one,ho],?_⟩
  have h := hadd 2
  rw [show f*(v+1)^2 = f*v^2 + (f*v+f*v) + f by ring,map_add,map_add,map_add,ho,hz,
    moment₂,h₀',h₁',h₂'] at h
  rw [hv,eq_sub_of_add_eq (eq_sub_of_add_eq h),m₂,m₁]
  norm_num [Nat.ascFactorial_succ,den]
  have : 0 < n := by omega
  field_simp;ring

private lemma edge : Moments n (4/den n) (m₁ n 20) (m₂ n 20 392)
    (fun j => value hn (radial n j) ⟨2,2,0,0⟩) := by
  apply moments <;> norm_num [rise,jump,Nat.factorial]
private lemma adjacent : Moments n (2/den n) (m₁ n 18) (m₂ n 18 324)
    (fun j => value hn (radial n j) ⟨2,1,1,0⟩) := by
  apply moments <;> norm_num [rise,jump,Nat.factorial]
private lemma disjoint : Moments n (1/den n) (m₁ n 16) (m₂ n 16 256)
    (fun j => value hn (radial n j) ⟨1,1,1,1⟩) := by
  apply moments <;> norm_num [rise,jump,Nat.factorial]

/-- `true` is the row component (j=1), `false` the residual (j=2). -/
def mean (n : ℕ) (row : Bool) :=
  if row then ((n:ℝ)^3+10*n^2-27*n+20)/((n+4)*(n+5)*(n-1))
  else ((n:ℝ)^2+15*n-20)/((n+4)*(n+5))

def second (n : ℕ) (row : Bool) :=
  if row then ((n:ℝ)^5+29*n^4+253*n^3-1117*n^2+1546*n-840)/
    ((n+4)*(n+5)*(n+6)*(n+7)*(n-1))
  else ((n:ℝ)^4+38*n^3+475*n^2-1378*n+840)/((n+4)*(n+5)*(n+6)*(n+7))

def mass (A : Mat n) := 2*(F A+2*J A)/den n

def Pure (A : Mat n) (row : Bool) := J A = if row then (n-2:ℝ)*F A/2 else 0

theorem pure_moments {A : Mat n} {row : Bool} (ha : Array A) (hz : ∑ i,R A i = 0)
    (hr : Pure A row) : Moments n (mass A) (mean n row) (second n row)
    (fun j => avg (by omega : 0 < n) ((quad A)^2 * spreadC n^j)) := by
  have h (j : ℕ) : avg (by omega : 0 < n) (quad A^2 * spreadC n^j) =
      2*(value hn (radial n j) ⟨2,2,0,0⟩-2*value hn (radial n j) ⟨2,1,1,0⟩+
        value hn (radial n j) ⟨1,1,1,1⟩)*F A +
      4*(value hn (radial n j) ⟨2,1,1,0⟩-value hn (radial n j) ⟨1,1,1,1⟩)*J A := by
    rw [avg_eq,mul_comm]
    have he := (Indices.four hn (radial n j)).sq ha
    rw [hz,zero_pow (by decide),mul_zero,add_zero] at he
    exact he
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : 0 < (n:ℝ)-1 := by linarith
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hd : 0 < den n := by unfold den;positivity
  unfold Pure at hr
  constructor
  · rw [h,(edge hn).zero,(adjacent hn).zero,(disjoint hn).zero,mass];ring
  · rw [h,(edge hn).one,(adjacent hn).one,(disjoint hn).one,mass,hr,mean]
    cases row <;> simp only [m₁,ite_true,Bool.false_eq_true,ite_false] <;> field_simp <;> ring
  · rw [h,(edge hn).two,(adjacent hn).two,(disjoint hn).two,mass,hr,second]
    cases row <;> simp only [m₂,ite_true,Bool.false_eq_true,ite_false] <;> field_simp <;> ring

include hn
theorem mean_pos (row : Bool) : 0 < mean n row := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : 0 < (n:ℝ)-1 := by linarith
  cases row <;> simp [mean] <;> apply div_pos _ (by positivity)
  · nlinarith
  · linarith only [mul_nonneg (show (0:ℝ) ≤ n by positivity) (show (0:ℝ) ≤ 10*n-27 by linarith),
      pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3]

theorem second_pos (row : Bool) : 0 < second n row := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : 0 < (n:ℝ)-1 := by linarith
  cases row <;> simp [second] <;> apply div_pos _ (by positivity)
  · linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (show 0 ≤ 475*(n:ℝ)-1378 by linarith),pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3,
      pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4]
  · have hx : 4*(n:ℝ)^2 ≤ (n:ℝ)^3 := by
      simpa [pow_succ',mul_assoc] using mul_le_mul_of_nonneg_right hn' (sq_nonneg (n:ℝ))
    have hy : 4*(n:ℝ)^3 ≤ (n:ℝ)^4 := by
      simpa [pow_succ',mul_assoc] using mul_le_mul_of_nonneg_right hn' (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3)
    linarith only [hx,hy,hn',sq_nonneg (n:ℝ),pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 5]

end Ordinary
open Ordinary

/-! Orthogonal splitting into a centered row vector and a matrix
with all row sums zero. This is used for *both* the tilted and
untilted quadratic forms; their row coefficients need not be ordered. -/
section Split
variable {A : Mat n}

private theorem split (hn : 4 ≤ n) (ha : Array A) (hz : ∑ i,R A i = 0) :
    ∃ L U : Mat n, Array L ∧ Array U ∧ (∑ i,R L i = 0) ∧ (∑ i,R U i = 0) ∧
      Pure L true ∧ Pure U false ∧ F A = F L+F U ∧ J A = J L+J U := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (n:ℝ)-2 ≠ 0 := by linarith
  let c := fun i => R A i / (n-2:ℝ)
  let L : Mat n := fun i j => if i = j then 0 else c i+c j
  let U : Mat n := fun i j => A i j-L i j
  have hl : Array L := by
    refine ⟨fun i j => ?_,by simp [L]⟩
    by_cases he : i = j
    · subst j;rfl
    simp [L,he,Ne.symm he,add_comm]
  have hu : Array U := ⟨fun i j => by rw [show U i j = A i j-L i j from rfl,ha.symm i,hl.symm i],
    fun i => by simp [U,ha.diag,hl.diag]⟩
  have hc : ∑ i,c i = 0 := by simp only [c,← sum_div,hz,zero_div]
  have hr (i : Fin n) : R L i = R A i := by
    have he (j : Fin n) : L i j = c i+c j-(if i = j then 2*c i else 0) := by
      by_cases h : i = j <;> simp [L,h];ring
    rw [R]
    simp only [he,sum_sub_distrib,sum_add_distrib,hc,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,sum_ite_eq,mem_univ,ite_true]
    exact (show (n:ℝ)*c i+0-2*c i = ((n:ℝ)-2)*c i by ring).trans (mul_div_cancel₀ _ h₂)
  have hr₀ (i : Fin n) : R U i = 0 := by
    change ∑ j,(A i j-L i j) = 0
    rw [sum_sub_distrib];exact sub_eq_zero.mpr (hr i).symm
  have dot (B : Mat n) (hb : Array B) : (∑ i, ∑ j,B i j*L i j) = 2*(∑ i,R B i*c i) := by
    have he (i j) : B i j * L i j = B i j*c i+B j i*c j := by
      by_cases h : i = j
      · simp [h,hb.diag]
      rw [show L i j = c i+c j from ite_eq_right h,mul_add,hb.symm j]
    simp only [he,sum_add_distrib,← sum_mul]
    rw [sum_comm (f := fun i j => B j i*c j)]
    simp only [← sum_mul,R,two_mul]
  have j₀ : J U = 0 := by simp [J,hr₀]
  refine ⟨L,U,hl,hu,by simpa only [hr] using hz,by simp [hr₀],?_,j₀,?_,by simp [J,hr,hr₀]⟩
  · have hf : F L = 2*(∑ i, R L i*c i) := by simpa only [F,pow_two] using dot L hl
    simp only [Ordinary.Pure,ite_true,J,hf,hr,c,← pow_two,← mul_div_assoc,← sum_div]
    field_simp
  · have he (i j) : A i j^2 = L i j^2+U i j^2+2*(U i j*L i j) := by unfold U;ring
    unfold F
    simp only [he,sum_add_distrib,← mul_sum,dot U hu,hr₀,zero_mul,sum_const_zero,mul_zero,add_zero]

end Split

def p (n : ℕ) := -(n:ℝ)/2

def regular (g : Range n K u) (q : ℝ) : Indices.Radial n :=
  ⟨volPower g q,fun v => Indices.norm n u v ^ q,by
    intro z
    have hp : 0 < (n:ℝ) := by exact_mod_cast g.dim0
    simp only [Indices.norm,Indices.b,Dirichlet.spread,sub_add_cancel,mul_div_cancel_left₀ _ hp.ne']
    rfl⟩

lemma norm_eq (g : Range n K u) (z : Vec n) :
    normAt n u z = (u/n)*(1+shape n u*Dirichlet.spread z) := by
  have hd : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast g.dim)
  have hn : 0 < (n:ℝ) := by exact_mod_cast g.dim0
  have hu : 0 < u := (zero_lt_one.trans g.lower).trans_le g.order
  unfold normAt sqNorm ExteriorHigh.a Dirichlet.spread shape
  field_simp
  ring

/-- The first and second arguments of the Jensen test are the two
rational polynomials `pⱼ/eⱼ` and `qⱼ/(eⱼ f₀)` in `Vol`, in powers of n. -/
def argument (n : ℕ) (row : Bool) := Ordinary.second n row / mean n row

def ratio (n : ℕ) (K u : ℝ) (row : Bool) :=
  ((u/n)/(K/n))^(p n-2) *
    (1-(mean n row/argument n row)*(1-(1+shape n u*argument n row)^(p n-2)))

def weighted (g : Range n K u) (A : Mat n) (q : ℝ) :=
  avg g.dim0 ((quad A)^2 * volPower g q)

private theorem ratio_pure (hn : 4 ≤ n) (g : Range n K u) {A : Mat n} {row : Bool}
    (ha : Array A) (hz : ∑ i,R A i = 0) (hr : Pure A row) {r : ℝ} (hb : ratio n K u row ≤ r) :
    weighted g A (p n-2) ≤ mass A * (r*(K/n)^(p n-2)) := by
  let q := p n-2
  let a := argument n row
  let m := mean n row
  let w := (quad A)^2
  let v := spreadC n
  let h := (u/n)^q
  let y := h⁻¹ • volPower g q
  have hd : 0 < (n:ℝ) := by exact_mod_cast g.dim0
  have hK := zero_lt_one.trans g.lower
  have hu := hK.trans_le g.order
  have h₀ : 0 < h := Real.rpow_pos_of_pos (by positivity) _
  have h₁ : 0 < (K/n)^q := Real.rpow_pos_of_pos (by positivity) _
  have hc := shape_pos g.dim hu g.upper
  have hm : 0 < m := mean_pos hn _
  have hq : q ≤ 0 := by unfold q p;linarith
  have ha₀ : 0 < a := div_pos (second_pos hn _) hm
  have hw (z : Vec n) (_ : z ∈ positiveCone n) (_ : total z = 1) : 0 ≤ w z := by
    simp [w,sq_nonneg]
  have hv (z : Vec n) (_ : z ∈ positiveCone n) (ht : total z = 1) : 0 ≤ v z := spread_nonneg ht
  have hy (z : Vec n) (_ : z ∈ positiveCone n) (ht : total z = 1) :
      y z = (1+shape n u*v z)^q := by
    have hz₀ := spread_nonneg ht
    change h⁻¹*normAt n u z^q = _
    rw [norm_eq g,Real.mul_rpow (by positivity) (by positivity)]
    exact inv_mul_cancel_left₀ h₀.ne' _
  obtain ⟨hbase,hfirst,hsecond⟩ := pure_moments hn ha hz hr
  simp only [pow_zero,pow_one,mul_one] at hbase hfirst
  have hmass : 0 ≤ mass A := by
    rw [← hbase,← map_zero (avg g.dim0)]
    exact avg_mono _ (fun z hx ht => hw z hx ht)
  have hsub : avg g.dim0 (w*v^2) = avg g.dim0 w*m*a := by
    rw [show avg g.dim0 w = mass A from hbase,show a = Ordinary.second n row/m from rfl]
    rw [mul_assoc,mul_div_cancel₀ _ hm.ne']
    exact hsecond
  have hj := Jensen.upper g.dim0 hw hv hy hc.le hq ha₀
    (show avg g.dim0 (w*v) = avg g.dim0 w*m by rw [hfirst,hbase]) hsub
  rw [show avg g.dim0 w = mass A from hbase] at hj
  have he : avg g.dim0 (w*y) = h⁻¹*weighted g A q := by
    unfold y
    rw [mul_smul_comm,map_smul,smul_eq_mul];rfl
  rw [he,inv_mul_le_iff₀ h₀] at hj
  unfold ratio at hb
  rw [Real.div_rpow (by positivity) (by positivity)] at hb
  have heq := mul_le_mul_of_nonneg_right hb h₁.le
  change h / (K/n)^q * (1-m/a*(1-(1+shape n u*a)^q)) * (K/n)^q ≤ _ at heq
  rw [mul_right_comm,div_mul_cancel₀ _ h₁.ne'] at heq
  exact hj.trans ((by ring : _ = mass A * (h*(1-m/a*(1-(1+shape n u*a)^q)))).trans_le
    (mul_le_mul_of_nonneg_left heq hmass))

/-- (L9), with just two scalar endpoint inequalities independent of `A`. -/
theorem weighted_bound (hn : 4 ≤ n) (g : Range n K u) {A : Mat n}
    (ha : Array A) (hz : ∑ i,R A i = 0) {r : ℝ} (hb : ∀ j, ratio n K u j ≤ r) :
    weighted g A (p n-2) ≤ mass A * (r*(K/n)^(p n-2)) := by
  obtain ⟨L,U,hl,hu,hl₀,hu₀,hlp,hup,hf,hj⟩ := split hn ha hz
  have hm : mass A = mass L+mass U := by rw [mass,hf,hj,mass,mass];ring
  have he : weighted g A (p n-2) = weighted g L (p n-2)+weighted g U (p n-2) := by
    have h := Indices.four hn (regular g (p n-2))
    have hw (B : Mat n) : weighted g B (p n-2) =
        law g.dim0 (regular g (p n-2)).body (quad B^2) := by
      rw [weighted,avg_eq,mul_comm];rfl
    rw [hw,hw,hw,h.sq ha,h.sq hl,h.sq hu,hz,hl₀,hu₀,hf,hj]
    ring
  rw [he,hm,add_mul]
  exact add_le_add (ratio_pure hn g hl hl₀ hlp (hb _)) (ratio_pure hn g hu hu₀ hup (hb _))

/-! Constant term in (L8). For `b=∑ξᵢ²`, the deviation of the chord
parameter from `θ` is proportional to `(2−(n+1)b)/Tₐ`. Multiplication
by the regular weight preserves the favorable sign of its average. -/

def theta (K : ℝ) := K/(K+1)
def psi (n : ℕ) (K u : ℝ) := (u/K)^(p n)
def constant (n : ℕ) (K u : ℝ) := 1-theta K*(1-psi n K u)
def bar (n : ℕ) (K : ℝ) := (K+1)/(n+1:ℝ)
def slope (n : ℕ) (K u : ℝ) :=
  (1-psi n K u)*K/((n-1:ℝ)*(K+1))*(bar n K)^(p n-1)

private def center (n : ℕ) : Fun n :=
  ⟨fun z => 2-(n+1:ℝ)*sqNorm z,by unfold sqNorm;fun_prop⟩

private theorem center_zero (hn : 0 < n) : avg hn (center n) = 0 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : center n = (2:ℝ) • (1:Fun n) - (n+1:ℝ) • (∑ i : Fin n,coord i^2) := by
    ext z
    simp [center,sqNorm,coord]
  have h₂ (i : Fin n) : avg hn (coord i^2) = 2/(n*(n+1:ℝ)) := by
    rw [avg_eq];simpa only [coord,ContinuousMap.coe_pow,ContinuousMap.coe_mk,Pi.pow_def] using
      uniform_sq hn i
  rw [h,map_sub,map_smul,map_smul,map_sum]
  simp only [avg_one,h₂,smul_eq_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

variable (g : Range n K u)
include g

private theorem reference_pos (z : Vec n) : 0 < normAt n K z := by
  have ha := g.pos
  have hb := sub_pos.mpr (g.mono.trans_lt g.lt_one)
  unfold normAt sqNorm
  positivity

private theorem diff_bar (z : Vec n) :
    normAt n K z = bar n K -
      ((1-ExteriorHigh.a n K)/(n+1:ℝ))*center n z := by
  have hd : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast g.dim)
  simp only [bar,normAt,ExteriorHigh.a,center,ContinuousMap.coe_mk]
  field_simp;ring

theorem volume_lower : bar n K ^ p n ≤ regularVolume n K := by
  let l := bar n K
  let a := (1-ExteriorHigh.a n K)/(n+1:ℝ)
  let c := -(l^p n*p n*a/l)
  have h₀ := zero_lt_one.trans g.lower
  have hl : 0 < l := by unfold l bar;positivity
  have hp : p n ≤ 0 := by
    unfold p
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)
  have h : avg g.dim0 ((l^p n) • (1:Fun n)+c • center n) ≤
      avg g.dim0 (Indices.Radial.reference g).body := by
    apply avg_mono
    intro z _ _
    simp only [ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.one_apply,smul_eq_mul]
    change _ ≤ normAt n K z ^ p n
    refine le_trans (le_of_eq ?_) (tangent hl (reference_pos g z) hp)
    rw [show normAt n K z = l-a*center n z from diff_bar g z]
    unfold c
    field_simp;ring
  rw [map_add,map_smul,map_smul,center_zero,avg_one,smul_eq_mul,smul_eq_mul,mul_zero,mul_one,
    add_zero,avg_eq,Indices.Radial.regular] at h
  exact h

private theorem base_point {z : Vec n} (hz : z ∈ positiveCone n) (ht : total z = 1) :
    normAt n u z ^ p n ≤ constant n K u * normAt n K z ^ p n - slope n K u * center n z := by
  let T := normAt n K z
  let t := K*(1-sqNorm z)/((n-1:ℝ)*T)
  let l := bar n K
  have hK := zero_lt_one.trans g.lower
  have hd : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast g.dim)
  have hl : 0 < l := by unfold l bar;positivity
  have hT : 0 < T := reference_pos g z
  have hq : 1 ≤ u/K := (one_le_div hK).mpr g.order
  have hu := zero_lt_one.trans_le hq
  have hp : p n ≤ 0 := by
    unfold p
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)
  have hb : sqNorm z ≤ 1 := by
    simpa only [show ∑ i,z i = 1 from ht,one_pow,sqNorm] using
      sum_sq_le_sq_sum_of_nonneg (s := univ) (f := z) (fun i _ => (hz i).le)
  have hb' : 1 ≤ (n:ℝ)*sqNorm z := sub_nonneg.mp (spread_nonneg ht)
  have h₀ : 0 ≤ t := div_nonneg (mul_nonneg hK.le (sub_nonneg.mpr hb)) (by positivity)
  have h₁ : t ≤ 1 := by
    unfold t
    rw [div_le_iff₀ (mul_pos hd hT)]
    unfold T normAt ExteriorHigh.a
    field_simp
    linarith only [hb']
  have he : (1-t)*1+t*(u/K) = normAt n u z/T := by
    field_simp
    unfold t
    field_simp
    unfold T normAt ExteriorHigh.a
    field_simp;ring
  have hc := invPower_chord one_pos hu h₀ h₁ hp
  rw [he,Real.div_rpow (by
    have h₂ := g.pos.trans_le g.mono
    have h₃ := sub_pos.mpr g.lt_one
    unfold normAt sqNorm;positivity) hT.le,one_rpow,div_le_iff₀ (Real.rpow_pos_of_pos hT _)] at hc
  refine hc.trans ?_
  have hψ : 0 ≤ 1-psi n K u := sub_nonneg.mpr (rpow_le_one_of_one_le_of_nonpos hq hp)
  have h₂ : t-theta K = K/((n-1:ℝ)*(K+1))*center n z/T := by
    unfold t theta
    simp only [center,ContinuousMap.coe_mk]
    field_simp
    unfold T normAt ExteriorHigh.a
    field_simp;ring
  have h₃ : (l^(p n-1))*center n z ≤ (T^(p n-1))*center n z := by
    have hs₀ := sub_nonneg.mpr (g.mono.trans g.lt_one.le)
    have hs : 0 ≤ (1-ExteriorHigh.a n K)/(n+1:ℝ) := by positivity
    have heq : T = l-((1-ExteriorHigh.a n K)/(n+1:ℝ))*center n z := diff_bar g z
    rcases le_total 0 (center n z) with he|he
    · have htl : T ≤ l := heq.trans_le (sub_le_self _ (mul_nonneg hs he))
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hT htl (by linarith)) he
    · have hlt : l ≤ T := by linarith only [heq,mul_nonpos_of_nonneg_of_nonpos hs he]
      exact mul_le_mul_of_nonpos_right (Real.rpow_le_rpow_of_nonpos hl hlt (by linarith)) he
  have hh := mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ (1-psi n K u)*K/((n-1:ℝ)*(K+1)) by positivity)
  rw [Real.rpow_sub_one hT.ne'] at hh
  have h₄ := congrArg (fun x => x*(1-psi n K u)*T^p n) h₂
  unfold slope constant
  unfold l at hh
  unfold psi at hh h₄ ⊢
  simp only [div_eq_mul_inv] at hh h₄ ⊢
  linarith only [hh,h₄]

theorem base_upper : uniform (volPower g (p n)) ≤ regularVolume n K * constant n K u := by
  have h : avg g.dim0 (volPower g (p n)) ≤
      avg g.dim0 (constant n K u • (Indices.Radial.reference g).body - slope n K u • center n) := by
    apply avg_mono
    exact fun _ hz ht => base_point g hz ht
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,center_zero,mul_zero,sub_zero,
    avg_eq,avg_eq,Indices.Radial.regular,mul_comm] at h
  exact h

omit g

def kappa (n : ℕ) (K : ℝ) :=
  n*(n-1:ℝ)/(4*(n+1)*(n+3)*(K/n)^2)*((K/n)/bar n K)^p n

def cost (n : ℕ) (K r : ℝ) := kappa n K*(1+2*r)/3

/-- On a closed interval of excesses one may use its *lower* endpoint
for both tilted tests, as `Vol.upper` does. The geometric matrix does
not have to be realizable at the lower parameter. -/
theorem weighted_bound_at (hn : 4 ≤ n) (g : Range n K u) {A : Mat n}
    (ha : Array A) (hz : ∑ i,R A i = 0) {v r : ℝ} (hv : v ∈ Set.Icc K u)
    (hb : ∀ j, ratio n K v j ≤ r) :
    weighted g A (p n-2) ≤ mass A * (r*(K/n)^(p n-2)) := by
  have g' : Range n K v := ⟨g.dim,g.lower,hv.1,hv.2.trans_lt g.upper⟩
  have g₀ : Range n v u := ⟨g.dim,g.lower.trans_le hv.1,hv.2,g.upper⟩
  refine le_trans ?_ (weighted_bound hn g' ha hz hb)
  apply avg_mono
  intro z hpos ht
  simp only [ContinuousMap.mul_apply,ContinuousMap.pow_apply,volPower,ContinuousMap.coe_mk]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h₀ := reference_pos g₀ z
  have h₁ : sqNorm z ≤ 1 := by
    simpa only [show ∑ i,z i = 1 from ht,one_pow,sqNorm] using
      sum_sq_le_sq_sum_of_nonneg (s := univ) (f := z) (fun i _ => (hpos i).le)
  have h₂ : normAt n v z ≤ normAt n u z := by
    unfold normAt
    linarith only [mul_nonneg (sub_nonneg.mpr g₀.mono) (sub_nonneg.mpr h₁)]
  exact Real.rpow_le_rpow_of_nonpos h₀ h₂ (by unfold p;linarith [Nat.cast_nonneg (α := ℝ) n])

/-- The finite checks in (L8)–(L9), with slack allowed on each
coefficient, including the small-strip choice `r=ψ`. -/
structure Budget (n : ℕ) (K u : ℝ) (k : Coeff) where
  r : ℝ
  pos : 0 ≤ r
  origin : ℝ
  range : origin ∈ Set.Icc K u
  row : ratio n K origin true ≤ r
  residual : ratio n K origin false ≤ r
  base : constant n K u ≤ k.V
  variance : cost n K r ≤ k.Vσ
  rows : 2*D n*cost n K r ≤ k.Vρ

variable {k : Coeff} {r : ℝ}

theorem small_ratio (hn : 4 ≤ n) (g : Range n K u) (row : Bool) :
    ratio n K u row ≤ psi n K u := by
  have hk := zero_lt_one.trans g.lower
  have hp : (0:ℝ) < n := by exact_mod_cast g.dim0
  have hu := hk.trans_le g.order
  have hs := shape_pos g.dim hu g.upper
  have hm := mean_pos hn row
  have ha : 0 < argument n row := div_pos (second_pos hn _) hm
  have h₀ : 1 ≤ u/K := (one_le_div hk).mpr g.order
  have h₁ : 1 ≤ 1+shape n u*argument n row := le_add_of_nonneg_right (by positivity)
  have h₂ := Real.rpow_le_one_of_one_le_of_nonpos h₁ (show p n-2 ≤ 0 by unfold p;linarith)
  rw [ratio,div_div_div_cancel_right₀ hp.ne',psi]
  exact (mul_le_of_le_one_right (by positivity : 0 ≤ (u/K)^(p n-2))
    (sub_le_self _ (mul_nonneg (div_nonneg hm.le ha.le) (sub_nonneg.mpr h₂)))).trans
    (Real.rpow_le_rpow_of_exponent_le h₀ (by linarith))

def Budget.small (hn : 4 ≤ n) (g : Range n K u)
    (hb : constant n K u ≤ k.V) (hv : kappa n K ≤ k.Vσ)
    (hr : 2*D n*cost n K (psi n K u) ≤ k.Vρ) : Budget n K u k := by
  have hk := zero_lt_one.trans g.lower
  have hu := hk.trans_le g.order
  have hp : (0:ℝ) < n := by exact_mod_cast g.dim0
  have hd : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast g.dim)
  have h₁ : 0 < bar n K := by unfold bar;positivity
  have hκ : 0 ≤ kappa n K := by unfold kappa;positivity
  have hψ : psi n K u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    ((one_le_div hk).mpr g.order) (by unfold p;linarith)
  refine ⟨psi n K u,by unfold psi;positivity,u,⟨g.order,le_rfl⟩,small_ratio hn g _,
    small_ratio hn g _,hb,?_,hr⟩
  apply le_trans _ hv
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left hψ hκ]

private theorem untilted (hn : 4 ≤ n) {A : Mat n} (ha : Array A) (hz : ∑ i,R A i = 0) :
    avg (by omega : 0 < n) (quad A^2) = mass A := by
  have h := (Indices.four hn (Ordinary.radial n 0)).sq ha
  rw [(Ordinary.edge hn).zero,(Ordinary.adjacent hn).zero,(Ordinary.disjoint hn).zero,hz] at h
  have he : (Ordinary.radial n 0).body = 1 := pow_zero (spreadC n)
  rw [he] at h
  unfold avg
  rw [h,mass]
  ring

private theorem second_eq (hn : 4 ≤ n) (g : Range n K u) {A : Mat n} (ha : Array A)
    (hz : ∑ i,R A i = 0) :
    law g.dim0 (volSecond g) (quad A^2) =
      p n*(p n-1)*(weighted g A (p n-2)/3+(K/n)^(p n-2)/6*mass A) := by
  have hw (w : Fun n) : law g.dim0 w (quad A^2) = avg g.dim0 (quad A^2*w) := by
    rw [avg_eq,mul_comm];rfl
  rw [hw,volSecond]
  simp only [mul_smul_comm,mul_add,mul_one,map_smul,map_add,smul_eq_mul,untilted hn ha hz]
  unfold p weighted
  ring

private theorem scale (g : Range n K u) (r : ℝ) :
    p n*(p n-1) * (2*(n-1:ℝ)/((n+1)*(n+2)*(n+3))) * ((K/n)^(p n-2)*(r/3+1/6)) =
    bar n K ^ p n * cost n K r := by
  have hp : (0:ℝ) < n := by exact_mod_cast g.dim0
  have hk := zero_lt_one.trans g.lower
  have h₀ : 0 < K/n := by positivity
  have h₁ : 0 < bar n K := by unfold bar;positivity
  have h₂ : 0 < bar n K ^ p n := Real.rpow_pos_of_pos h₁ _
  rw [cost,kappa,Real.rpow_sub h₀,Real.rpow_two,Real.div_rpow h₀.le h₁.le]
  field_simp
  unfold p
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem matrix_mass (hn : 4 ≤ n) (B : Basis (Fin n) ℝ E) :
    mass (matrix B) = (2*(n-1:ℝ)/((n+1)*(n+2)*(n+3))) * (σ B^2+2*(n-1:ℝ)*ρ B^2) := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [mass,matrix_F B (by omega),matrix_J B (by omega),den]
  field_simp

theorem Budget.volume (b : Budget n K u k) (hn : 4 ≤ n) (g : Range n K u)
    {B : Basis (Fin n) ℝ E} (he : u = parameter B) (hb : ∀ i, ‖B i‖ = 1) :
    volumeMoment B K ≤ regularVolume n K*k.upper n (σ B) (ρ B) := by
  have hA := matrix_array B hb
  have hz := matrix_total B g.dim
  have hr : ∀ row,ratio n K b.origin row ≤ b.r := by intro row;cases row;exact b.residual;exact b.row
  have hw := weighted_bound_at hn g hA hz b.range hr
  have h₀ : 0 ≤ p n*(p n-1) := by
    unfold p
    apply mul_nonneg_of_nonpos_of_nonpos <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₁ : law g.dim0 (volSecond g) (quad (matrix B)^2) ≤
      bar n K ^ p n * cost n K b.r * (σ B^2+2*(n-1:ℝ)*ρ B^2) := by
    rw [second_eq hn g hA hz,← scale g]
    rw [matrix_mass hn B] at hw ⊢
    linarith only [mul_le_mul_of_nonneg_left hw h₀]
  have hk := zero_lt_one.trans g.lower
  have hp : (0:ℝ) < n := by exact_mod_cast g.dim0
  have hd : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast g.dim)
  have hl : 0 < bar n K := by unfold bar;positivity
  have hV := (Real.rpow_pos_of_pos hl (p n)).le.trans (volume_lower g)
  have hκ : 0 ≤ cost n K b.r := by
    have := b.pos
    unfold cost kappa
    positivity
  have hw' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (volume_lower g) hκ)
    (show 0 ≤ σ B^2+2*(n-1:ℝ)*ρ B^2 by positivity)
  have hv := mul_le_mul_of_nonneg_left b.variance hV
  have hr' := mul_le_mul_of_nonneg_left b.rows hV
  rw [D] at hr'
  have hr₀ : regularVolume n K*(2*(n-1:ℝ)*cost n K b.r) ≤ regularVolume n K*k.Vρ*n := by
    convert mul_le_mul_of_nonneg_right hr' hp.le using 1
    field_simp
  have hlin : law g.dim0 (volLinear g) (quad (matrix B)) = 0 := by
    exact ((Indices.pair hn (.volLin g)).quad hA).trans (by rw [hz,mul_zero])
  rw [volume_decomposition B g he,hlin,add_zero,Coeff.upper]
  change uniform (volPower g (p n)) + _ ≤ _
  linarith only [base_upper g,mul_le_mul_of_nonneg_left b.base hV,h₁,hw',
    mul_le_mul_of_nonneg_right hv (sq_nonneg (σ B)),
    mul_le_mul_of_nonneg_right hr₀ (sq_nonneg (ρ B))]

/-- Joint transfer for the link certificate and the two scalar
Jensen tests. No coefficientwise overestimate of the row class is
assumed; (L9) prices the two orthogonal summands together. -/
theorem test (hn : 4 ≤ d+1) {B : Basis (Fin (d+1)) ℝ E} {r : ℝ}
    (hs : SignedCondition B r) (hk : K = capParameter (d+1) r)
    (hb : ∀ i, ‖B i‖ = 1) (g : Range (d+1) K (parameter B))
    (hv : k.P.Valid (d+1) K) (hp : k.Pass (d+1) K (Q B K))
    (hl : Nonempty (Link g k)) (hV : Nonempty (Budget (d+1) K (parameter B) k)) :
    Test B K := by
  obtain ⟨l⟩ := hl
  obtain ⟨v⟩ := hV
  exact ⟨k,hv,⟨l.bound hs hk hb,v.volume hn g rfl hb⟩,hp⟩

/-- The link and volume use one common set of comparison coefficients.
Only the link still calls for a weighted law in this interface. -/
def Checks : {n : ℕ} → {K u : ℝ} → Range n K u → Prop
  | 0, _, _, _ => False
  | d+1, K, u, g => ∃ k : Coeff, k.P.Valid (d+1) K ∧ Nonempty (Link g k) ∧
      Nonempty (Budget (d+1) K u k) ∧ k.Pass (d+1) K (gap (d+1) K u)

theorem Checks.test {B : Basis (Fin n) ℝ E} {g : Range n K (parameter B)}
    (p : Checks g) (hn : 4 ≤ n) (hs : SignedCondition B r) (hk : K = capParameter n r)
    (hb : ∀ i, ‖B i‖ = 1) : Test B K := by
  cases n with
  | zero => omega
  | succ d =>
    obtain ⟨_,hv,hl,hV,hp⟩ := p
    exact Polynomial.test hn hs hk hb g hv hp hl hV

structure Inputs (n : ℕ) (K : ℝ) : Prop where
  small : s n K ≤ 0.52 → ∀ u (g : Range n K u), ((n:ℝ)-1)*gap n K u < 2.18 → Checks g
  large : 0.52 < s n K → s n K ≤ ExteriorHigh.upper n → ∀ u (g : Range n K u),
    (n:ℝ)*gap n K u ≤ Localization.radius n K → Checks g

theorem Inputs.localized {B : Basis (Fin n) ℝ E} (p : Inputs n K) (hn : 41 ≤ n)
    (he : (exteriorCut n : ℝ)*n ≤ 1000*K) (hs : SignedCondition B r) (hk : K = capParameter n r)
    (hk₁ : 1 < K) (hb : ∀ i, ‖B i‖ = 1) : Localized B K := by
  obtain ⟨hl,hu⟩ := parameter_bounds B (by omega) hb hs
  have g : Range n K (parameter B) := ⟨by omega,hk₁,hk.trans_le hl,hu⟩
  exact Localized.of_strips hn (g.order.trans_lt hu) he
    (fun h₁ h₂ => (p.small h₁ _ g h₂).test (by omega) hs hk hb)
    (fun h₁ h₂ h₃ => (p.large h₁ h₂ _ g h₃).test (by omega) hs hk hb)

theorem Inputs.strict [FiniteDimensional ℝ E] {B : Basis (Fin n) ℝ E}
    (p : Inputs n K) (hn : 41 ≤ n) (he : (exteriorCut n : ℝ)*n ≤ 1000*K)
    (hs : SignedCondition B r) (hk : K = capParameter n r) (hk₁ : 1 < K)
    (hb : ∀ i, ‖B i‖ = 1) (hne : ¬RegularChamber B K) :
    regularPrice n K < price (basisForm B) :=
  (p.localized hn he hs hk hk₁ hb).strict hn hs hk hk₁ hb hne

end SphericalCovering.ExteriorHigh.Weights.Polynomial
