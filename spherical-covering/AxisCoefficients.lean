module

public import AxisBarriers
public import AxisPolynomial

@[expose] public section

namespace SphericalCovering.AngularLoss.Exterior.Axis.Certificate
open AxisPolynomial P Real SignedTangent Set

/-! A degree-(4,5) rational barrier for each negative log derivative.
Each coefficient is affine in `y = n/41-1 ≥ 0`. All defects are evaluated
as bivariate integer polynomials with their denominators cleared. -/

structure Form where
  a : ℕ × ℕ
  b : ℕ × ℕ
  c : ℕ × ℕ
  d : ℕ × ℕ
  e : ℕ × ℕ
  f : ℕ × ℕ := (0,0)

structure Pair where
  num : Form
  den : Form

def lowP : Pair :=
  ⟨⟨(7816212665956,7978451959859),(5342797543401,5367404493625),(1719036554396,1810645364033),
    (297544731115,330894721908),(23245094321,27062241371),(0,0)⟩,
   ⟨(9980806874851,10000000000000),(11437317751185,11282683371832),(5988697089888,6040254145157),
    (1772926967518,1865257307649),(297470366271,330819757969),(23250634056,27068376163)⟩⟩

def highP : Pair :=
  ⟨⟨(7817531809505,7979705783564),(5343329203419,5367994438043),(1719201763152,1810777144393),
    (297561513153,330908381547),(23246811976,27062623317),(0,0)⟩,
   ⟨(9980433194666,10000000000000),(11436840313588,11281983817090),(5987893398976,6039579402696),
    (1772683672132,1864973212665),(297416015588,330758412196),(23246811487,27062622776)⟩⟩

def lowQ : Pair :=
  ⟨⟨(8089889702115,7978451959859),(5500527449640,5367404493601),(1772066495490,1810645364025),
    (307168857425,330894721906),(24277157560,27062241371),(0,0)⟩,
   ⟨(10202000342228,10000000000000),(11709342533725,11282683371802),(6150781833168,6040254145133),
    (1826818770591,1865257307640),(307093932690,330819757968),(24282798580,27068376163)⟩⟩

def highQ : Pair :=
  ⟨⟨(8091181823162,7979705783561),(5500929453078,5367994438050),(1772233085546,1810777144398),
    (307191369322,330908381546),(24278428051,27062623317),(0,0)⟩,
   ⟨(10201504707985,10000000000000),(11708725274394,11281983817092),(6149877903528,6039579402708),
    (1826571598783,1864973212667),(307045012683,330758412196),(24278427553,27062622776)⟩⟩

def line (v : ℕ × ℕ) : P := c v.1 + c v.2*Y

def Form.poly (f : Form) : P :=
  line f.a + X*(line f.b + X*(line f.c + X*(line f.d + X*(line f.e + X*line f.f))))

def Form.prime (f : Form) : P :=
  line f.b + X*(P.c 2*line f.c + X*(P.c 3*line f.d + X*(P.c 4*line f.e + X*(P.c 5*line f.f))))

def dim : P := c 41*(c 1+Y)

def Pair.defect (p : Pair) (m : P) : P :=
  let a := p.num.poly
  let b := p.den.poly
  (dim-X*X)*(p.num.prime*b-a*p.den.prime-a*a)-(m+c 2)*X*a*b + m*b*b

set_option maxHeartbeats 2000000 in
lemma barriers : (c 1*lowP.defect (dim-c 1)).ok = true ∧ (c (-1)*highP.defect (dim-c 1)).ok = true ∧
    (c 1*lowQ.defect dim).ok = true ∧ (c (-1)*highQ.defect dim).ok = true := by decide +kernel

noncomputable section
variable {x y n : ℝ}

lemma Form.deriv (f : Form) (x y : ℝ) :
    HasDerivAt (fun u => f.poly.eval u y) (f.prime.eval x y) x := by
  simp only [poly,prime,line,eval_add,eval_mul,eval_X,eval_Y,eval_c,Int.cast_ofNat]
  have hv (a : ℝ) := hasDerivAt_const x a
  have ht := hasDerivAt_id' x
  refine ((ht.mul ((ht.mul ((ht.mul ((ht.mul ((ht.mul (hv _)).const_add _)).const_add _)).const_add _)).const_add _)).const_add _).congr_deriv ?_
  simp only [Pi.mul_apply]
  ring

lemma Form.pos (f : Form) (ha : 0 < f.a.1) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 < f.poly.eval x y := by
  simp only [poly,line,eval_add,eval_mul,eval_X,eval_Y,eval_c,Int.cast_natCast]
  positivity

noncomputable def Pair.atX (p : Pair) (y x : ℝ) := p.num.poly.eval x y/p.den.poly.eval x y

lemma Pair.bound (p : Pair) {σ : ℤ} {m : P} (hb : 0 < p.den.a.1)
    (hd : (c σ * p.defect m).ok = true) (hn : 41 ≤ n) (hx : x ∈ band n) (hx₀ : 0 ≤ x)
    (hy : 0 ≤ y) (he : n = 41*(1+y)) (hm : 2 < m.eval x y) (hm' : ∀ u, m.eval u y = m.eval x y) :
    0 ≤ σ*(logRate n (m.eval x y) x-p.atX y x) := by
  apply compare (by linarith) hm hx hx₀
  · exact fun u hu => (((p.num.deriv u y).div (p.den.deriv u y)
      (p.den.pos hb hu hy).ne').continuousAt).continuousWithinAt
  intro u hu
  have hpos := p.den.pos hb hu.le hy
  refine ⟨_,(p.num.deriv u y).div (p.den.deriv u y) hpos.ne',?_⟩
  have hh := P.nonneg _ hd hu.le hy
  simp only [defect,dim,eval_add,eval_mul,eval_X,eval_Y,eval_sub,eval_c,Int.cast_ofNat,
    Int.cast_one,← he,hm' u] at hh
  unfold atX rad
  field_simp
  linarith only [hh]

lemma bracket (hn : 41 ≤ n) (hx : x ∈ band n) (hx₀ : 0 ≤ x) (hy : 0 ≤ y)
    (he : n = 41*(1+y)) :
    lowP.atX y x ≤ logRate n (n-1) x ∧ logRate n (n-1) x ≤ highP.atX y x ∧
    lowQ.atX y x ≤ logRate n n x ∧ logRate n n x ≤ highQ.atX y x := by
  have h₁ (u : ℝ) : (dim-c 1).eval u y = n-1 := by simp [dim,he]
  have h₂ (u : ℝ) : dim.eval u y = n := by simp [dim,he]
  obtain ⟨a,b,d,e⟩ := barriers
  have hl := lowP.bound (by decide) a hn hx hx₀ hy he (by rw [h₁];linarith)
    (by intro u;rw [h₁,h₁])
  have hu := highP.bound (by decide) b hn hx hx₀ hy he (by rw [h₁];linarith)
    (by intro u;rw [h₁,h₁])
  have hl' := lowQ.bound (by decide) d hn hx hx₀ hy he (by rw [h₂];linarith)
    (by intro u;rw [h₂,h₂])
  have hu' := highQ.bound (by decide) e hn hx hx₀ hy he (by rw [h₂];linarith)
    (by intro u;rw [h₂,h₂])
  simp only [h₁,h₂,Int.cast_neg,Int.cast_one] at hl hu hl' hu'
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end

/-- `x = U/V` maps the positive half-line onto `[0, 2.11)`. -/
def U := c 211*X
def V := c 1+c 100*X

def Form.hom (f : Form) : P :=
  let v₂ := V*V
  let v₃ := V*v₂
  let v₄ := V*v₃
  line f.a*(V*v₄) + U*(line f.b*v₄ + U*(line f.c*v₃ + U*(line f.d*v₂ +
    U*(line f.e*V + U*line f.f))))

def w := dim*V*V-U*U

def rnum (m a b : P) := w*a*a+(m+c 2)*U*V*a*b-m*V*V*b*b

def gnum (a b : P) := dim*U*V*b+w*a

def inner (a b c d : P) := rnum (dim-P.c 1) a b*d+w*a*b*c

def ePoly (a b c d : P) := a*d-c*b
def ePrime (a b c d : P) := rnum (dim-P.c 1) a b*d*d-rnum dim c d*b*b
def zNum (a b d : P) := ((dim-c 1)*U*V*b+w*a)*d
def aNum (a b c d : P) := (dim-P.c 1)*V*V*b*d-a*gnum c d

def crossLow (a b r d : P) : List P :=
  [ (c 17*dim+c 41100)*b*d + c 100000*dim*ePoly a b r d,
    c 103*V*V*b*d+(c 10000*V*V+c 8500*U*V+c 4000*U*U)*ePoly a b r d,
    c 35*w*b*b*d*d+c 100000*ePrime a b r d,
    c 10000*dim*zNum a b d - (c 9995*dim-c 10000)*gnum r d*b ]

def crossHigh (a b r d : P) : List P :=
  [ c 2*b*d-c 10000*ePoly a b r d,
    w*b*b*d*d-c 100*ePrime a b r d,
    (c 1001*dim-c 450)*gnum r d*b-c 1000*dim*zNum a b d ]

def sameLow (a b r d : P) : List P :=
  [ inner a b r d,
    c 364*dim*V*V*b*d-c 1000*aNum a b r d ]

def sameHigh (a b r d : P) : List P :=
  [ (c 2184*dim-c 5150)*w*V*V*b*b*d*d-gnum r d*inner a b r d*c 10000,
    (c 1000*V*V+c 613*U*V+c 224*U*U)*aNum a b r d - c 354*dim*V*V*V*V*b*d ]

def checks (f : P → P → P → P → List P) (p q : Pair) : Bool :=
  (f p.num.hom p.den.hom q.num.hom q.den.hom).all P.ok

set_option maxHeartbeats 4000000 in
lemma checked : checks crossLow lowP highQ ∧ checks crossHigh highP lowQ ∧
    checks sameLow lowP lowQ ∧ checks sameHigh highP highQ := by decide +kernel

noncomputable section

variable {n x y u v : ℝ}

lemma Form.eval_hom (f : Form) (hu : U.eval u y = x*v) (hv : V.eval u y = v) :
    f.hom.eval u y = f.poly.eval x y * v^5 := by
  simp only [hom,poly,line,eval_add,eval_mul,eval_Y,eval_X,eval_c,hu,hv]
  ring

lemma Pair.den_pos (p : Pair) (hh : 0 < p.den.a.1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : U.eval u y = x*v) (hv : V.eval u y = v) (hv₀ : 0 < v) : 0 < p.den.hom.eval u y := by
  rw [Form.eval_hom _ hu hv]
  exact mul_pos (p.den.pos hh hx hy) (pow_pos hv₀ _)

lemma Pair.num_eq (p : Pair) (hh : 0 < p.den.a.1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : U.eval u y = x*v) (hv : V.eval u y = v) :
    p.num.hom.eval u y = p.atX y x * p.den.hom.eval u y := by
  rw [Form.eval_hom _ hu hv,Form.eval_hom _ hu hv,atX,← mul_assoc,
    div_mul_cancel₀ _ (p.den.pos hh hx hy).ne']

private def holds (x y : ℝ) (l : List P) := ∀ p ∈ l, 0 ≤ p.eval x y

private lemma cons (x y : ℝ) (p : P) (l : List P) : holds x y (p::l) ↔ 0 ≤ p.eval x y ∧ holds x y l := by
  simp [holds]

private lemma valid {f : P → P → P → P → List P} {p q : Pair} (h : checks f p q)
    (hu : 0 ≤ u) (hy : 0 ≤ y) : holds u y (f p.num.hom p.den.hom q.num.hom q.den.hom) :=
  fun r hr => P.nonneg _ (List.all_eq_true.mp h r hr) hu hy

structure Window (n x u v y : ℝ) : Prop where
  hn : 0 < n
  hx : 0 ≤ x
  hr : 0 < rad n x
  hu₀ : 0 ≤ u
  hy : 0 ≤ y
  hv₀ : 0 < v
  hu : U.eval u y = x*v
  hv : V.eval u y = v
  he : dim.eval u y = n

set_option maxHeartbeats 800000 in
private lemma crossLow_valid {L R : Pair} (h : Window n x u v y)
    (hl : 0 < L.den.a.1) (hr : 0 < R.den.a.1) (hc : checks crossLow L R) :
    let p := L.atX y x
    let q := R.atX y x
    0 ≤ (0.00017+0.411/n)+(p-q) ∧
    0 ≤ 0.0103+(1+0.85*x+0.4*x^2)*(p-q) ∧
    0 ≤ 0.00035+(ric n (n-1) x p - ric n n x q) ∧
    0 ≤ ((n-1)*x+rad n x*p)-(1-1/n-0.0005)*(n*x+rad n x*q) := by
  intro p q
  obtain ⟨hn,hx,hw,hu₀,hy,hv₀,hu,hv,he⟩ := h
  have h := valid hc hu₀ hy
  simp only [crossLow,cons] at h
  obtain ⟨h0,h1,h2,h3,_⟩ := h
  let b := L.den.hom.eval u y
  let d := R.den.hom.eval u y
  have hb : 0 < b := L.den_pos hl hx hy hu hv hv₀
  have hd : 0 < d := R.den_pos hr hx hy hu hv hv₀
  have h₁ : L.num.hom.eval u y = p*b := L.num_eq hl hx hy hu hv
  have h₂ : R.num.hom.eval u y = q*d := R.num_eq hr hx hy hu hv
  refine ⟨?_,?_,?_,?_⟩
  · apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 100000*n*v^0*b*d)
    have hh := h0
    simp only [ePoly,eval_sub,eval_add,eval_mul,eval_c,Int.cast_ofNat,he,h₁,h₂] at hh
    convert hh using 1
    field_simp
    ring
  · apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 10000*v^2*b*d)
    have hh := h1
    simp only [ePoly,eval_sub,eval_add,eval_mul,eval_c,Int.cast_ofNat,hu,hv,h₁,h₂] at hh
    convert hh using 1
    ring
  · apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 100000*rad n x*v^2*b^2*d^2)
    have hh := h2
    simp only [ePrime,w,rnum,eval_sub,eval_add,eval_mul,eval_c,Int.cast_ofNat,Int.cast_one,hu,hv,he,h₁,h₂] at hh
    convert hh using 1
    unfold ric
    field_simp
    unfold rad
    ring
  · apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 10000*n*v^2*b*d)
    have hh := h3
    simp only [w,gnum,zNum,eval_sub,eval_add,eval_mul,eval_c,Int.cast_ofNat,Int.cast_one,hu,hv,he,h₁,h₂] at hh
    convert hh using 1
    field_simp
    unfold rad
    ring

set_option maxHeartbeats 800000 in
private lemma crossHigh_valid {L R : Pair} (h : Window n x u v y)
    (hl : 0 < L.den.a.1) (hr : 0 < R.den.a.1) (hc : checks crossHigh L R) :
    let p := L.atX y x
    let q := R.atX y x
    0 ≤ 0.0002-(p-q) ∧
    0 ≤ 0.01-(ric n (n-1) x p - ric n n x q) ∧
    0 ≤ (1.001-0.45/n)*(n*x+rad n x*q)-((n-1)*x+rad n x*p) := by
  intro p q
  obtain ⟨hn,hx,hw,hu₀,hy,hv₀,hu,hv,he⟩ := h
  have h := valid hc hu₀ hy
  simp only [crossHigh,cons] at h
  obtain ⟨h0,h1,h2,_⟩ := h
  let b := L.den.hom.eval u y
  let d := R.den.hom.eval u y
  have hb : 0 < b := L.den_pos hl hx hy hu hv hv₀
  have hd : 0 < d := R.den_pos hr hx hy hu hv hv₀
  have h₁ : L.num.hom.eval u y = p*b := L.num_eq hl hx hy hu hv
  have h₂ : R.num.hom.eval u y = q*d := R.num_eq hr hx hy hu hv
  refine ⟨?_,?_,?_⟩
  · apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 10000*b*d)
    have hh := h0
    simp only [ePoly,eval_sub,eval_mul,eval_c,Int.cast_ofNat,h₁,h₂] at hh
    convert hh using 1
    ring
  · apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 100*rad n x*v^2*b^2*d^2)
    have hh := h1
    simp only [ePrime,w,rnum,eval_sub,eval_add,eval_mul,eval_c,Int.cast_ofNat,hu,hv,he,h₁,h₂] at hh
    convert hh using 1
    unfold ric
    field_simp
    unfold rad
    ring
  · apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 1000*n*v^2*b*d)
    have hh := h2
    simp only [w,gnum,zNum,eval_sub,eval_add,eval_mul,eval_c,Int.cast_ofNat,Int.cast_one,hu,hv,he,h₁,h₂] at hh
    convert hh using 1
    field_simp
    unfold rad
    ring

set_option maxHeartbeats 800000 in
private lemma sameLow_valid {L R : Pair} (h : Window n x u v y)
    (hl : 0 < L.den.a.1) (hr : 0 < R.den.a.1) (hc : checks sameLow L R) :
    let p := L.atX y x
    let q := R.atX y x
    0 ≤ ric n (n-1) x p+p*q ∧
    0 ≤ 0.364-(1-1/n-p*((n*x+rad n x*q)/n)) := by
  intro p q
  obtain ⟨hn,hx,hw,hu₀,hy,hv₀,hu,hv,he⟩ := h
  have h := valid hc hu₀ hy
  simp only [sameLow,cons] at h
  obtain ⟨h0,h1,_⟩ := h
  let b := L.den.hom.eval u y
  let d := R.den.hom.eval u y
  have hb : 0 < b := L.den_pos hl hx hy hu hv hv₀
  have hd : 0 < d := R.den_pos hr hx hy hu hv hv₀
  have h₁ : L.num.hom.eval u y = p*b := L.num_eq hl hx hy hu hv
  have h₂ : R.num.hom.eval u y = q*d := R.num_eq hr hx hy hu hv
  refine ⟨?_,?_⟩
  · apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < rad n x*v^2*b^2*d)
    have hh := h0
    simp only [w,rnum,inner,eval_sub,eval_add,eval_mul,eval_c,Int.cast_ofNat,Int.cast_one,hu,hv,he,h₁,h₂] at hh
    convert hh using 1
    unfold ric
    field_simp
    unfold rad
    ring
  · apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 1000*n*v^2*b*d)
    have hh := h1
    simp only [w,gnum,aNum,eval_sub,eval_add,eval_mul,eval_c,Int.cast_ofNat,Int.cast_one,hu,hv,he,h₁,h₂] at hh
    convert hh using 1
    field_simp
    unfold rad
    ring

set_option maxHeartbeats 800000 in
private lemma sameHigh_valid {L R : Pair} (h : Window n x u v y)
    (hl : 0 < L.den.a.1) (hr : 0 < R.den.a.1) (hc : checks sameHigh L R) :
    let p := L.atX y x
    let q := R.atX y x
    0 ≤ (0.2184-0.515/n)-((n*x+rad n x*q)/n)*(ric n (n-1) x p+p*q) ∧
    0 ≤ (1+0.613*x+0.224*x^2)*(1-1/n-p*((n*x+rad n x*q)/n))-0.354 := by
  intro p q
  obtain ⟨hn,hx,hw,hu₀,hy,hv₀,hu,hv,he⟩ := h
  have h := valid hc hu₀ hy
  simp only [sameHigh,cons] at h
  obtain ⟨h0,h1,_⟩ := h
  let b := L.den.hom.eval u y
  let d := R.den.hom.eval u y
  have hb : 0 < b := L.den_pos hl hx hy hu hv hv₀
  have hd : 0 < d := R.den_pos hr hx hy hu hv hv₀
  have h₁ : L.num.hom.eval u y = p*b := L.num_eq hl hx hy hu hv
  have h₂ : R.num.hom.eval u y = q*d := R.num_eq hr hx hy hu hv
  refine ⟨?_,?_⟩
  · apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 10000*n*rad n x*v^4*b^2*d^2)
    have hh := h0
    simp only [w,rnum,gnum,inner,eval_sub,eval_add,eval_mul,eval_c,Int.cast_ofNat,Int.cast_one,hu,hv,he,h₁,h₂] at hh
    convert hh using 1
    unfold ric
    field_simp
    unfold rad
    ring
  · apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 1000*n*v^4*b*d)
    have hh := h1
    simp only [w,gnum,aNum,eval_sub,eval_add,eval_mul,eval_c,Int.cast_ofNat,Int.cast_one,hu,hv,he,h₁,h₂] at hh
    convert hh using 1
    field_simp
    unfold rad
    ring

end

noncomputable section
variable {n x m : ℝ}

private lemma ric_mono (hm : 0 ≤ m) (hx : 0 ≤ x) (hr : 0 < rad n x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : ric n m x a ≤ ric n m x b :=
  add_le_add (pow_le_pow_left₀ ha hab 2) (div_le_div_of_nonneg_right (sub_le_sub
    (mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ (m+2)*x)) le_rfl) hr.le)

set_option maxHeartbeats 1000000 in
/-- Uniform, dimension-dependent bounds for the five cancellation-sensitive
quantities entering the diagonal response. No quadrature of the tails is needed. -/
theorem estimates (hn : 41 ≤ n) (hx : x ∈ band n) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 2.1) :
    let p := logRate n (n-1) x
    let q := logRate n n x
    let g := (n*x+rad n x*q)/n
    let z := ((n-1)*x+rad n x*p)/(n*x+rad n x*q)
    let a := 1-1/n-p*g
    let f := g*(ric n (n-1) x p+p*q);
    -(0.00017+0.411/n) ≤ p-q ∧ p-q ≤ 0.0002 ∧
    -0.0103 ≤ (1+0.85*x+0.4*x^2)*(p-q) ∧
    -0.00035 ≤ ric n (n-1) x p-ric n n x q ∧ ric n (n-1) x p-ric n n x q ≤ 0.01 ∧
    0 ≤ f ∧ f ≤ 0.2184-0.515/n ∧
    0.354 ≤ (1+0.613*x+0.224*x^2)*a ∧ a ≤ 0.364 ∧
    1-1/n-0.0005 ≤ z ∧ z ≤ 1.001-0.45/n := by
  intro p q g z a f
  have hp : 0 < n := by linarith
  have hm : 0 ≤ n-1 := by linarith
  have hr := rad_pos hp hx
  let y := n/41-1
  have hy : 0 ≤ y := by unfold y;linarith
  have hy' : n = 41*(1+y) := by unfold y;ring
  let u := x/(211-100*x)
  have ht : 0 < 211-100*x := by linarith
  have hu : 0 ≤ u := div_nonneg hx₀ ht.le
  have H : Window n x u (1+100*u) y := by
    refine ⟨hp,hx₀,hr,hu,hy,by positivity,?_,by simp [V],by simp [dim,← hy']⟩
    simp only [U,eval_mul,eval_X,eval_c,Int.cast_ofNat]
    have h : u*(211-100*x) = x := div_mul_cancel₀ _ ht.ne'
    linarith only [h]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := checked
  obtain ⟨hl₁,hl₂,hl₃,hl₄⟩ := crossLow_valid H (by decide) (by decide) h₁
  obtain ⟨hu₁,hu₂,hu₃⟩ := crossHigh_valid H (by decide) (by decide) h₂
  obtain ⟨hfl,hal⟩ := sameLow_valid H (by decide) (by decide) h₃
  obtain ⟨hfu,hau⟩ := sameHigh_valid H (by decide) (by decide) h₄
  have pos (r : Pair) (a : 0 < r.num.a.1) (b : 0 < r.den.a.1) : 0 < r.atX y x :=
    div_pos (r.num.pos a hx₀ hy) (r.den.pos b hx₀ hy)
  have hₚ := pos lowP (by decide) (by decide)
  have hᵩ := pos lowQ (by decide) (by decide)
  obtain ⟨pl,pu,ql,qu⟩ := bracket hn hx hx₀ hy hy'
  have p₀ : 0 < p := hₚ.trans_le pl
  have q₀ : 0 < q := hᵩ.trans_le ql
  have pg := hᵩ.trans_le (ql.trans qu)
  have pp := hₚ.trans_le (pl.trans pu)
  have qd : 0 < n*x+rad n x*q := by positivity
  have g₀ : 0 ≤ g := (div_pos qd hp).le
  have gel : (n*x+rad n x*lowQ.atX y x)/n ≤ g :=
    div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left ql hr.le)) hp.le
  have geu : g ≤ (n*x+rad n x*highQ.atX y x)/n :=
    div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left qu hr.le)) hp.le
  have rpl := ric_mono hm hx₀ hr hₚ.le pl
  have rpu := ric_mono hm hx₀ hr p₀.le pu
  have rql := ric_mono hp.le hx₀ hr hᵩ.le ql
  have rqu := ric_mono hp.le hx₀ hr q₀.le qu
  have fl : 0 ≤ ric n (n-1) x p+p*q := hfl.trans
    (add_le_add rpl (mul_le_mul pl ql hᵩ.le p₀.le))
  have hg : 0 ≤ (n*x+rad n x*highQ.atX y x)/n := g₀.trans geu
  refine ⟨?_,?_,?_,?_,?_,mul_nonneg g₀ fl,?_,?_,?_,?_,?_⟩
  · exact le_trans (neg_le_iff_add_nonneg'.mpr hl₁) (sub_le_sub pl qu)
  · exact (sub_le_sub pu ql).trans (sub_nonneg.mp hu₁)
  · exact le_trans (neg_le_iff_add_nonneg'.mpr hl₂)
      (mul_le_mul_of_nonneg_left (sub_le_sub pl qu) (by positivity))
  · exact le_trans (neg_le_iff_add_nonneg'.mpr hl₃) (sub_le_sub rpl rqu)
  · exact (sub_le_sub rpu rql).trans (sub_nonneg.mp hu₂)
  · exact le_trans (mul_le_mul geu (add_le_add rpu (mul_le_mul pu qu q₀.le pp.le)) fl hg)
      (sub_nonneg.mp hfu)
  · exact le_trans (sub_nonneg.mp hau) (mul_le_mul_of_nonneg_left
      (sub_le_sub le_rfl (mul_le_mul pu geu g₀ pp.le)) (by positivity))
  · exact le_trans (sub_le_sub le_rfl (mul_le_mul pl gel (by positivity) p₀.le)) (sub_nonneg.mp hal)
  · refine (le_div_iff₀ qd).mpr ?_
    have hlo : 0 ≤ 1-1/n-0.0005 := by linarith [one_div_le_one_div_of_le (by norm_num) hn]
    exact le_trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left qu hr.le)) hlo)
      ((sub_nonneg.mp hl₄).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left pl hr.le)))
  refine (div_le_iff₀ qd).mpr ?_
  have hup : 0 ≤ 1.001-0.45/n := by field_simp;linarith
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left pu hr.le))
    ((sub_nonneg.mp hu₃).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ql hr.le)) hup))
end
end SphericalCovering.AngularLoss.Exterior.Axis.Certificate
