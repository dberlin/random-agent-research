module

public import ExteriorC16Poly
public import ExteriorC16Arithmetic
public import AxisPolynomial
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Compiler
open Arithmetic AxisPolynomial Finset

/-! The two box coordinates use *unnormalized* homogeneous Bernstein
weights. Binomial multiplicities are in the integer coefficients, not
in the weights. A block stores a function producing a single power row,
not an expanded trivariate rational tensor. -/

structure Box where
  r₀ : ℚ
  r₁ : ℚ
  t₀ : ℚ
  t₁ : ℚ

noncomputable def weight (n : ℕ) (x : ℝ) (i : ℕ) := x^i * (1-x)^(n-i)

lemma weight_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (n i : ℕ) :
    0 ≤ weight n x i := mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)

noncomputable def bez (n : ℕ) (x : ℝ) (f : ℕ → ℝ) :=
  ∑ i ∈ range (n+1), weight n x i * f i

private lemma bez_add (n : ℕ) (x : ℝ) (f g : ℕ → ℝ) :
    bez n x (fun i => f i + g i) = bez n x f + bez n x g := by
  simp only [bez,mul_add,sum_add_distrib]

private lemma bez_mul (n : ℕ) (x : ℝ) (f : ℕ → ℝ) (c : ℝ) :
    bez n x (fun i => f i * c) = bez n x f * c := by
  simp only [bez,Finset.sum_mul,mul_assoc]

private lemma mul_bez (n : ℕ) (x : ℝ) (c : ℝ) (f : ℕ → ℝ) :
    bez n x (fun i => c * f i) = c * bez n x f := by
  simp only [bez,Finset.mul_sum,mul_left_comm c]

private lemma bez_zero (x : ℝ) (f : ℕ → ℝ) : bez 0 x f = f 0 := by
  simp [bez,weight]

private lemma bez_one (x : ℝ) (f : ℕ → ℝ) : bez 1 x f = (1-x)*f 0+x*f 1 := by
  norm_num [bez,weight,sum_range_succ]

private lemma bez_choose (n : ℕ) (x : ℝ) : bez n x (fun i => (n.choose i:ℝ)) = 1 := by
  simpa only [bez,weight,show x+(1-x) = 1 by ring,one_pow] using (add_pow x (1-x) n).symm

section Convolution
variable {α : Type}

def total (z : α) (add : α → α → α) (f : ℕ → α) : ℕ → α
  | 0 => z
  | n+1 => add (total z add f n) (f n)

/-- Only indices in `[max 0 (k-m), min n k]` can contribute. -/
def mix (z : α) (add : α → α → α) (n m : ℕ) (f : ℕ → ℕ → α) (k : ℕ) :=
  total z add (fun h => let i := k-m+h; f i (k-i)) (min n k+1-(k-m))

private lemma total_eval (E : α → ℝ) {z : α} {add : α → α → α}
    (hz : E z = 0) (ha : ∀ a b, E (add a b) = E a + E b) (f : ℕ → α) (n : ℕ) :
    E (total z add f n) = ∑ i ∈ range n, E (f i) := by
  induction n with
  | zero => simp [total,hz]
  | succ n ih => rw [total,ha,ih,sum_range_succ]

private lemma mix_eval (E : α → ℝ) {z : α} {add : α → α → α}
    (hz : E z = 0) (ha : ∀ a b, E (add a b) = E a + E b)
    (x : ℝ) (n m : ℕ) (f : ℕ → ℕ → α) :
    bez (n+m) x (fun k => E (mix z add n m f k)) =
      bez n x (fun i => bez m x (fun j => E (f i j))) := by
  simp only [bez,mix,total_eval E hz ha,Finset.mul_sum]
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij' (fun a _ => ⟨a.1-m+a.2,a.1-(a.1-m+a.2)⟩)
    (fun b _ => ⟨b.1+b.2,b.1-(b.1+b.2-m)⟩) ?_ ?_ ?_ ?_ ?_
  · intro a ha'
    simp only [mem_sigma,mem_range] at ha' ⊢
    omega
  · intro b hb
    simp only [mem_sigma,mem_range] at hb ⊢
    omega
  · rintro ⟨k,h⟩ hk
    simp only [mem_sigma,mem_range] at hk
    dsimp only
    congr 1 <;> omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range] at hij
    dsimp only
    congr 1 <;> omega
  rintro ⟨k,h⟩ hk
  simp only [mem_sigma,mem_range] at hk
  have hi : k-m+h + (k-(k-m+h)) = k := by omega
  have hj : n-(k-m+h) + (m-(k-(k-m+h))) = n+m-k := by omega
  simp only [weight,← mul_assoc]
  rw [show x^k = x^(k-m+h) * x^(k-(k-m+h)) by rw [← pow_add,hi],
    show (1-x)^(n+m-k) = (1-x)^(n-(k-m+h))*(1-x)^(m-(k-(k-m+h))) by rw [← pow_add,hj]]
  ring

end Convolution

abbrev Series := List ℤ

private lemma power_row (T : ℝ) (p : Series) : power T p = P.row T p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [power,ih]; rfl

private lemma power_add (T : ℝ) (p q : Series) :
    power T (P.addRow p q) = power T p + power T q := by simp only [power_row,P.row_add]

private lemma power_mul (T : ℝ) (p q : Series) :
    power T (P.mulRow p q) = power T p * power T q := by simp only [power_row,P.row_mul]

def scaleRow (a : ℤ) (p : Series) := p.map (a * ·)

private lemma power_scale (T : ℝ) (a : ℤ) (p : Series) :
    power T (scaleRow a p) = (a:ℝ)*power T p := by
  simp only [power_row]
  exact Dense.scale (f := fun z : ℤ => (z:ℝ)) Int.cast_mul a p

structure Block where
  dr : ℕ
  dt : ℕ
  scale : ℕ
  coeff : ℕ → ℕ → Series

namespace Block

noncomputable def value (p : Block) (x y T : ℝ) :=
  bez p.dr x (fun i => bez p.dt y (fun j => power T (p.coeff i j)))

def addFiber (a b : ℕ → Series) (j : ℕ) := P.addRow (a j) (b j)

def mul (p q : Block) : Block :=
  ⟨p.dr+q.dr,p.dt+q.dt,p.scale*q.scale,
    mix (fun _ => []) addFiber p.dr q.dr (fun i k =>
      mix [] P.addRow p.dt q.dt (fun j l => P.mulRow (p.coeff i j) (q.coeff k l)))⟩

variable (p q : Block) (x y T : ℝ)

lemma value_mul : (p.mul q).value x y T = p.value x y T * q.value x y T := by
  let E (v : ℕ → Series) := bez (p.dt+q.dt) y (fun j => power T (v j))
  have hz : E (fun _ => []) = 0 := by simp [E,bez,power]
  have ha : ∀ a b, E (addFiber a b) = E a + E b := by
    intro a b
    simp only [E,addFiber,power_add,bez_add]
  unfold value mul
  dsimp only
  rw [mix_eval E hz ha]
  simp only [E,mix_eval (power T) (show power T [] = 0 by rfl) (power_add T),
    power_mul,mul_bez,bez_mul]

/-- The homogeneous constant `(x+(1-x))^n (y+(1-y))^m`. -/
def unit (n m : ℕ) : Block :=
  ⟨n,m,1,fun i j => [((n.choose i:ℤ) * m.choose j)]⟩

def pad (p : Block) (n m : ℕ) : Block :=
  if n ≤ p.dr ∧ m ≤ p.dt then p else p.mul (unit (n-p.dr) (m-p.dt))

def rescale (p : Block) (s : ℕ) : Block :=
  if s = p.scale then p else
  ⟨p.dr,p.dt,s,fun i j => scaleRow (s/p.scale : ℕ) (p.coeff i j)⟩

def fit (p : Block) (n m s : ℕ) := (p.pad n m).rescale s

def join (p q : Block) (n m : ℕ) :=
  let a := max n (max p.dr q.dr)
  let b := max m (max p.dt q.dt)
  let s := p.scale.lcm q.scale
  (p.fit a b s,q.fit a b s)

def add (p q : Block) : Block :=
  let (a,b) := join p q 0 0
  ⟨a.dr,a.dt,a.scale,fun i j => P.addRow (a.coeff i j) (b.coeff i j)⟩

def neg (p : Block) : Block :=
  ⟨p.dr,p.dt,p.scale,fun i j => P.negRow (p.coeff i j)⟩

/-- Materialize only a single-parameter line. This shares the coefficients
of long univariate recurrences without expanding a two-parameter grid. -/
def line (n : ℕ) (f : ℕ → Series) : ℕ → Series :=
  let a := (List.range (n+1)).map f
  fun i => a[i]?.getD []

def cache (p : Block) : Block :=
  let c := if p.dr = 0 then
      let v := line p.dt (p.coeff 0)
      fun _ => v
    else if p.dt = 0 then
      let u := line p.dr (fun i => p.coeff i 0)
      fun i _ => u i
    else p.coeff
  {p with coeff := c}

def pow (p : Block) : ℕ → Block
  | 0 => unit 0 0
  | 1 => p
  | k+2 => (p.mul (pow p (k+1))).cache

def Rep (p : Block) (x y T a : ℝ) : Prop :=
  0 < p.scale ∧ p.value x y T = (p.scale:ℝ)*a

private lemma value_unit (n m : ℕ) : (unit n m).value x y T = 1 := by
  simp only [value,unit,power,mul_zero,add_zero,Int.cast_mul,Int.cast_natCast,
    mul_bez,bez_choose,mul_one]

variable {p q x y T} {a b : ℝ}

lemma Rep.mul (hp : p.Rep x y T a) (hq : q.Rep x y T b) : (p.mul q).Rep x y T (a*b) := by
  refine ⟨Nat.mul_pos hp.1 hq.1,?_⟩
  rw [value_mul,hp.2,hq.2]
  simp only [Block.mul,Nat.cast_mul]
  ring

lemma Rep.pad (hp : p.Rep x y T a) (n m : ℕ) : (p.pad n m).Rep x y T a := by
  unfold Block.pad
  split
  · exact hp
  simpa using hp.mul (q := unit (n-p.dr) (m-p.dt)) (b := 1)
    ⟨Nat.zero_lt_one,by rw [value_unit];simp [unit]⟩

lemma Rep.rescale (hp : p.Rep x y T a) {s : ℕ} (hs : 0 < s) (hd : p.scale ∣ s) :
    (p.rescale s).Rep x y T a := by
  unfold Block.rescale
  split
  · exact hp
  refine ⟨hs,?_⟩
  have hv : ((s/p.scale:ℕ):ℝ) * p.scale = s := by exact_mod_cast Nat.div_mul_cancel hd
  simp only [value,power_scale,mul_bez,Int.cast_natCast]
  rw [← value,hp.2,← mul_assoc,hv]

private lemma fit_shape (p : Block) {n m s : ℕ} (hn : p.dr ≤ n) (hm : p.dt ≤ m) :
    (p.fit n m s).dr = n ∧ (p.fit n m s).dt = m ∧ (p.fit n m s).scale = s := by
  have h : (p.pad n m).dr = n ∧ (p.pad n m).dt = m := by
    unfold pad
    split
    · omega
    exact ⟨Nat.add_sub_of_le hn,Nat.add_sub_of_le hm⟩
  unfold fit rescale
  split
  · exact ⟨h.1,h.2,Eq.symm (by assumption)⟩
  exact ⟨h.1,h.2,rfl⟩

lemma Rep.fit (hp : p.Rep x y T a) (n m : ℕ) {s : ℕ} (hs : 0 < s) (hd : p.scale ∣ s) :
    (p.fit n m s).Rep x y T a := by
  apply (hp.pad n m).rescale hs
  unfold Block.pad
  split <;> simpa [Block.mul,unit] using hd

lemma Rep.join (hp : p.Rep x y T a) (hq : q.Rep x y T b) (n m : ℕ) :
    let (u,v) := Block.join p q n m
    u.Rep x y T a ∧ v.Rep x y T b ∧ u.dr = v.dr ∧ u.dt = v.dt ∧ u.scale = v.scale := by
  have hs := Nat.lcm_pos hp.1 hq.1
  have hu := fit_shape (s := p.scale.lcm q.scale) p
    (le_max_of_le_right (le_max_left _ q.dr) : p.dr ≤ max n (max p.dr q.dr))
    (le_max_of_le_right (le_max_left _ q.dt) : p.dt ≤ max m (max p.dt q.dt))
  have hv := fit_shape (s := p.scale.lcm q.scale) q
    (le_max_of_le_right (le_max_right _ _) : q.dr ≤ max n (max p.dr q.dr))
    (le_max_of_le_right (le_max_right _ _) : q.dt ≤ max m (max p.dt q.dt))
  exact ⟨hp.fit _ _ hs (Nat.dvd_lcm_left _ _),hq.fit _ _ hs (Nat.dvd_lcm_right _ _),
    hu.1.trans hv.1.symm,hu.2.1.trans hv.2.1.symm,hu.2.2.trans hv.2.2.symm⟩

lemma Rep.add (hp : p.Rep x y T a) (hq : q.Rep x y T b) : (p.add q).Rep x y T (a+b) := by
  have h := hp.join hq 0 0
  unfold Block.add
  generalize Block.join p q 0 0 = uv at h ⊢
  obtain ⟨u,v⟩ := uv
  obtain ⟨hu,hv,hr,ht,hs⟩ := h
  refine ⟨hu.1,?_⟩
  simp only [value,power_add,bez_add]
  rw [← value,hu.2,hr,ht,hs,← value,hv.2,mul_add]

lemma Rep.neg (hp : p.Rep x y T a) : p.neg.Rep x y T (-a) := by
  refine ⟨hp.1,?_⟩
  have he (w : Series) : power T (P.negRow w) = (-1:ℝ) * power T w := by
    simp only [power_row,P.row_neg,neg_one_mul]
  simp only [value,Block.neg,he,mul_bez]
  rw [← value,hp.2]
  ring

private lemma line_eq {i n : ℕ} (f : ℕ → Series) (hi : i < n+1) : line n f i = f i := by
  simp [line,hi]

lemma Rep.cache (hp : p.Rep x y T a) : p.cache.Rep x y T a := by
  refine ⟨hp.1,Eq.trans ?_ hp.2⟩
  unfold value bez
  refine sum_congr rfl fun i hi => congrArg (_ * ·) (sum_congr rfl fun j hj => ?_)
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  change i < p.dr + 1 at hi'
  change j < p.dt + 1 at hj'
  have he : p.cache.coeff i j = p.coeff i j := by
    simp only [Block.cache]
    split
    · rw [show i = 0 by omega]
      exact line_eq _ hj'
    split
    · rw [show j = 0 by omega]
      exact line_eq _ hi'
    rfl
  dsimp only
  rw [he]
  rfl

lemma Rep.pow (hp : p.Rep x y T a) (k : ℕ) : (p.pow k).Rep x y T (a^k) := by
  induction k with
  | zero => exact ⟨Nat.zero_lt_one,by rw [Block.pow,value_unit];simp [unit]⟩
  | succ k ih =>
    cases k with
    | zero => rw [Block.pow,pow_one];exact hp
    | succ k => rw [Block.pow,pow_succ']; exact (hp.mul ih).cache

/-- Emit rows in lexicographic order. A slice of outer indices can be
checked independently without evaluating coefficients of any other slice. -/
def slice (p : Block) (is : List ℕ) : List Row :=
  is.flatMap fun i => (List.range (p.dt+1)).map fun j => ⟨i,j,p.coeff i j⟩

def rows (p : Block) := p.slice (List.range (p.dr+1))

def den (p : Block) (i j : ℕ) : ℤ := (p.coeff i j).headD 0

lemma slice_append (p : Block) (is js : List ℕ) :
    p.slice (is ++ js) = p.slice is ++ p.slice js := by simp [slice]

private lemma sum_range (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ];simp

private lemma sum_slice (p : Block) (is : List ℕ) (f : Row → ℝ) :
    ((p.slice is).map f).sum =
      (is.map fun i => ∑ j ∈ range (p.dt+1), f ⟨i,j,p.coeff i j⟩).sum := by
  induction is with
  | nil => simp [slice]
  | cons i is ih =>
    change (((List.range (p.dt+1)).map (fun j => Row.mk i j (p.coeff i j)) ++
      p.slice is).map f).sum = _
    rw [List.map_append,List.sum_append,ih,List.map_map,sum_range,List.map_cons,List.sum_cons]
    rfl

lemma field_eq (p : Block) (x y T : ℝ) :
    field (weight p.dr x) (weight p.dt y) p.rows T = p.value x y T := by
  rw [field,rows,sum_slice,sum_range]
  simp only [value,bez,Finset.mul_sum,mul_assoc]

lemma denom_eq (p q : Block) (x y : ℝ) (hr : p.dr = q.dr) (ht : p.dt = q.dt) :
    denom (weight p.dr x) (weight p.dt y) p.rows q.den = q.value x y 0 := by
  have h (v : Series) : ((v.headD 0:ℤ):ℝ) = power (0:ℝ) v := by
    cases v <;> simp [power,List.headD]
  rw [denom,rows,sum_slice,sum_range]
  simp only [den,h,hr,ht,value,bez,Finset.mul_sum,mul_assoc]

end Block

def ends (a b : ℚ) (i : ℕ) : Series :=
  [if i = 0 then a.num*b.den else b.num*a.den]

/-- Distribute powers over products *before* taking the two convolutions.
In particular `(r*(1-t))^181` takes two univariate powers, not 181
successive bivariate products. -/
def compilePow (b : Box) : Poly → ℕ → Block
  | .lit a, k => ⟨0,0,a.den^k,fun _ _ => [a.num^k]⟩
  | .r, k => Block.pow ⟨1,0,b.r₀.den*b.r₁.den,fun i _ => ends b.r₀ b.r₁ i⟩ k
  | .t, k => Block.pow ⟨0,1,b.t₀.den*b.t₁.den,fun _ j => ends b.t₀ b.t₁ j⟩ k
  | .T, k => ⟨0,0,1,fun _ _ => List.replicate k 0 ++ [1]⟩
  | .add p q, k => ((compilePow b p 1).add (compilePow b q 1)).cache.pow k
  | .mul p q, k => ((compilePow b p k).mul (compilePow b q k)).cache
  | .neg p, k => (compilePow b p 1).neg.pow k
  | .pow p n, k => compilePow b p (n*k)

def compile (b : Box) (p : Poly) := compilePow b p 1

noncomputable def affine (a b x : ℝ) := (1-x)*a+x*b

private lemma ends_eq (a b : ℚ) (x T : ℝ) :
    bez 1 x (fun i => power T (ends a b i)) = ((a.den*b.den:ℕ):ℝ)*affine a b x := by
  rw [bez_one,affine,Rat.cast_def,Rat.cast_def]
  have ha : (a.den:ℝ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have hb : (b.den:ℝ) ≠ 0 := by exact_mod_cast b.den_ne_zero
  simp [ends,power]
  field_simp

private lemma power_monomial (T : ℝ) (k : ℕ) :
    power T (List.replicate k 0 ++ [1]) = T^k := by
  induction k with
  | zero => simp [power]
  | succ k ih => simp [List.replicate_succ,power,ih,pow_succ']

theorem compilePow_correct (b : Box) (p : Poly) (x y T : ℝ) (k : ℕ) :
    (compilePow b p k).Rep x y T (p.eval (affine b.r₀ b.r₁ x) (affine b.t₀ b.t₁ y) T ^ k) := by
  induction p generalizing k with
  | lit a =>
    refine ⟨pow_pos a.den_pos k,?_⟩
    have ha : (a.den:ℝ) ≠ 0 := by exact_mod_cast a.den_ne_zero
    simp [compilePow,Block.value,bez_zero,power,Poly.eval,Rat.cast_def,div_pow]
    field_simp
  | r =>
    rw [compilePow,Poly.eval]
    apply Block.Rep.pow
    exact ⟨Nat.mul_pos b.r₀.den_pos b.r₁.den_pos,by simp only [Block.value,bez_zero,ends_eq]⟩
  | t =>
    rw [compilePow,Poly.eval]
    apply Block.Rep.pow
    exact ⟨Nat.mul_pos b.t₀.den_pos b.t₁.den_pos,by simp only [Block.value,bez_zero,ends_eq]⟩
  | T => exact ⟨Nat.zero_lt_one,by simp [compilePow,Block.value,bez_zero,power_monomial,Poly.eval]⟩
  | add p q hp hq =>
    rw [compilePow,Poly.eval]
    simpa only [pow_one] using ((hp 1).add (hq 1)).cache.pow k
  | mul p q hp hq => rw [compilePow,Poly.eval,mul_pow]; exact ((hp k).mul (hq k)).cache
  | neg p hp =>
    rw [compilePow,Poly.eval]
    simpa only [pow_one] using (hp 1).neg.pow k
  | pow p n hp => rw [compilePow,Poly.eval,← pow_mul]; exact hp _

theorem compile_correct (b : Box) (p : Poly) (x y T : ℝ) :
    (compile b p).Rep x y T (p.eval (affine b.r₀ b.r₁ x) (affine b.t₀ b.t₁ y) T) := by
  simpa only [compile,pow_one] using compilePow_correct b p x y T 1

/-- Closed intervals, including the degenerate interval. No division by
a vanishing projective coordinate is needed at the right endpoint. -/
theorem coordinate {a b x : ℝ} (h : x ∈ Set.Icc a b) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, affine a b u = x := by
  rcases h.1.eq_or_lt with he | hl
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [affine,he]⟩
  have hp := sub_pos.mpr (hl.trans_le h.2)
  refine ⟨(x-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr h.1) hp.le,
    (div_le_one hp).mpr (by linarith only [h.2])⟩,?_⟩
  unfold affine
  field_simp
  ring

/-- Common homogeneous degree at least `(dr,dt)` in both blocks. -/
def aligned (b : Box) (p d : Poly) (dr dt : ℕ) :=
  Block.join (compile b p) (compile b d) dr dt

def rows (b : Box) (p d : Poly) (dr dt : ℕ) := (aligned b p d dr dt).1.rows
def den (b : Box) (p d : Poly) (dr dt : ℕ) := (aligned b p d dr dt).2.den

/-- The denominator is sampled at `T=0`. This requires no syntactic
independence assumption: the theorem states exactly which quotient is
represented, even for input containing redundant occurrences of `T`. -/
theorem representation (b : Box) (p d : Poly) (dr dt : ℕ) {r t : ℝ}
    (hr : r ∈ Set.Icc (b.r₀:ℝ) b.r₁) (ht : t ∈ Set.Icc (b.t₀:ℝ) b.t₁)
    (hd : 0 < d.eval r t 0) :
    ∃ u v : ℕ → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ v j) ∧
      0 < denom u v (rows b p d dr dt) (den b p d dr dt) ∧
      ∀ T, field u v (rows b p d dr dt) T / denom u v (rows b p d dr dt) (den b p d dr dt) =
        p.eval r t T / d.eval r t 0 := by
  obtain ⟨x,hx,rfl⟩ := coordinate hr
  obtain ⟨y,hy,rfl⟩ := coordinate ht
  let a := (aligned b p d dr dt).1
  let c := (aligned b p d dr dt).2
  have H (T : ℝ) :
      a.Rep x y T (p.eval (affine b.r₀ b.r₁ x) (affine b.t₀ b.t₁ y) T) ∧
      c.Rep x y T (d.eval (affine b.r₀ b.r₁ x) (affine b.t₀ b.t₁ y) T) ∧
      a.dr = c.dr ∧ a.dt = c.dt ∧ a.scale = c.scale :=
    (compile_correct b p x y T).join (compile_correct b d x y T) dr dt
  obtain ⟨_,hc,hr',ht',hs⟩ := H 0
  refine ⟨weight a.dr x,weight a.dt y,weight_nonneg hx _,weight_nonneg hy _,?_,?_⟩
  · change 0 < denom _ _ a.rows c.den
    rw [Block.denom_eq a c x y hr' ht',hc.2]
    exact mul_pos (by exact_mod_cast hc.1) hd
  intro T
  change field _ _ a.rows T / denom _ _ a.rows c.den = _
  have hp := (H T).1
  rw [Block.field_eq,Block.denom_eq a c x y hr' ht',hp.2,hc.2,hs]
  exact mul_div_mul_left _ _ (by exact_mod_cast hc.1.ne')

/-- A mode-wise proof interface: the caller can split either index into
arbitrary chunks. The input to the arithmetic checker is just one signed
integer power series and one integer denominator. -/
def Pass (b : Box) (p d : Poly) (dr dt : ℕ) (op : Series → Series) (e f : ℤ) : Prop :=
  let a := (aligned b p d dr dt).1
  ∀ i ≤ a.dr, ∀ j ≤ a.dt, roundedCheck (op (a.coeff i j)) (den b p d dr dt i j) e f = true

variable {b : Box} {p d : Poly} {dr dt : ℕ} {e f g h : ℤ} {r t : ℝ}

/-- Stream a rectangle of modes. Only the two small lists of indices
are allocated here; the arithmetic test consumes a single row at a time. -/
def verify (b : Box) (p d : Poly) (dr dt : ℕ) (op : Series → Series) (e f : ℤ)
    (is js : List ℕ) : Bool :=
  let (a,c) := aligned b p d dr dt
  is.all fun i => js.all fun j => roundedCheck (op (a.coeff i j)) (c.den i j) e f

theorem verified {op : Series → Series} {is js : List ℕ}
    (hc : verify b p d dr dt op e f is js) {i j : ℕ} (hi : i ∈ is) (hj : j ∈ js) :
    roundedCheck (op ((aligned b p d dr dt).1.coeff i j)) (den b p d dr dt i j) e f := by
  unfold verify at hc
  exact List.all_eq_true.mp (List.all_eq_true.mp hc i hi) j hj

theorem pass_of_verify {op : Series → Series}
    (hc : verify b p d dr dt op e f (List.range ((aligned b p d dr dt).1.dr+1))
      (List.range ((aligned b p d dr dt).1.dt+1))) : Pass b p d dr dt op e f :=
  fun _ hi _ hj => verified hc (List.mem_range.mpr (Nat.lt_succ_of_le hi))
    (List.mem_range.mpr (Nat.lt_succ_of_le hj))

private lemma pass_test {op : Series → Series} (hc : Pass b p d dr dt op e f) :
    test ((rows b p d dr dt).map (fun a => {a with coeff := op a.coeff})) (den b p d dr dt) e f := by
  rw [test,List.all_eq_true]
  intro a ha
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
  unfold rows Block.rows Block.slice at hw
  obtain ⟨i,hi,hi'⟩ := List.mem_flatMap.mp hw
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi'
  exact hc i (Nat.le_of_lt_succ (List.mem_range.mp hi)) j (Nat.le_of_lt_succ (List.mem_range.mp hj))

theorem Pass.test (hc : Pass b p d dr dt id e f) :
    Arithmetic.test (rows b p d dr dt) (den b p d dr dt) e f := by
  simpa using pass_test hc

theorem Pass.first (hc : Pass b p d dr dt diff e f) :
    Arithmetic.test (diffRows (rows b p d dr dt)) (den b p d dr dt) e f :=
  pass_test hc

theorem Pass.second (hc : Pass b p d dr dt (diff ∘ diff) e f) :
    Arithmetic.test (diffRows (diffRows (rows b p d dr dt))) (den b p d dr dt) e f := by
  simpa only [diffRows,List.map_map,Function.comp_def] using pass_test hc

theorem one (hr : r ∈ Set.Icc (b.r₀:ℝ) b.r₁) (ht : t ∈ Set.Icc (b.t₀:ℝ) b.t₁)
    (hd : 0 < d.eval r t 0) (hf : 0 < f)
    (h₀ : Pass b p d dr dt id e f) (h₁ : Pass b p d dr dt diff g f) :
    Slope.One (fun T => p.eval r t T / d.eval r t 0) ((e:ℝ)/f) ((g:ℝ)/f) := by
  obtain ⟨u,v,hu,hv,hpos,he⟩ := representation b p d dr dt hr ht hd
  rw [← funext he]
  exact Arithmetic.one hu hv hpos hf h₀.test h₁.first

theorem two (hr : r ∈ Set.Icc (b.r₀:ℝ) b.r₁) (ht : t ∈ Set.Icc (b.t₀:ℝ) b.t₁)
    (hd : 0 < d.eval r t 0) (hf : 0 < f)
    (h₀ : Pass b p d dr dt id e f) (h₁ : Pass b p d dr dt diff g f)
    (h₂ : Pass b p d dr dt (diff ∘ diff) h f) :
    Slope.Two (fun T => p.eval r t T / d.eval r t 0) ((e:ℝ)/f) ((g:ℝ)/f) ((h:ℝ)/f) := by
  obtain ⟨u,v,hu,hv,hpos,he⟩ := representation b p d dr dt hr ht hd
  rw [← funext he]
  exact Arithmetic.two hu hv hpos hf h₀.test h₁.first h₂.second

/-- Cancellation with unequal rational endpoints and independently
padded degrees, at the sharp bound `|T-1/2| ≤ 1/2`. -/
example :
    let d := (Poly.r*(1-Poly.t))^2
    Pass ⟨1,3/2,0,1/41⟩ (d*(Poly.T - .lit (1/2))) d 3 4 id 1 2 := by
  apply pass_of_verify
  decide +kernel

end SphericalCovering.AngularLoss.Exterior.C16.Compiler
