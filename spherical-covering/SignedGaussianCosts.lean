module

public import SignedGaussianKernel

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedGaussianCosts
open Real SignedGaussianKernel

/-! An unreduced nonnegative fraction is sufficient for the frame tests.
Keeping subtraction out of the arithmetic kernel lets every comparison
reduce to a pair of natural-number products. -/
structure F where
  p : ℕ
  q : ℕ
  pos : 0 < q

namespace F

def nat (n : ℕ) : F := ⟨n,1,by decide⟩
instance (n : ℕ) : OfNat F n := ⟨nat n⟩
instance : Add F := ⟨fun x y => ⟨x.p*y.q+y.p*x.q,x.q*y.q,Nat.mul_pos x.pos y.pos⟩⟩
instance : Mul F := ⟨fun x y => ⟨x.p*y.p,x.q*y.q,Nat.mul_pos x.pos y.pos⟩⟩
instance : Div F := ⟨fun x y => if h : 0 < y.p then
    ⟨x.p*y.q,x.q*y.p,Nat.mul_pos x.pos h⟩ else 0⟩
instance : Pow F ℕ := ⟨fun x k => ⟨x.p^k,x.q^k,Nat.pow_pos x.pos⟩⟩

def val (x : F) : ℝ := (x.p:ℝ)/x.q
def le (x y : F) := decide (x.p*y.q ≤ y.p*x.q)

lemma pos' (x : F) : 0 < (x.q:ℝ) := by exact_mod_cast x.pos
lemma nonneg (x : F) : 0 ≤ x.val := by unfold val; positivity
lemma le_of {x y : F} (h : le x y) : x.val ≤ y.val := by
  rw [val,val,div_le_div_iff₀ x.pos' y.pos']
  have hh : x.p*y.q ≤ y.p*x.q := of_decide_eq_true h
  exact_mod_cast hh

@[simp] lemma val_nat (k : ℕ) : (nat k).val = k := by simp [val,nat]
lemma val_num (k : ℕ) : (OfNat.ofNat k : F).val = (k:ℝ) := val_nat k
@[simp] lemma val_one : (1:F).val = 1 := (val_nat 1).trans Nat.cast_one
@[simp] lemma val_two : (2:F).val = 2 := (val_nat 2).trans (by norm_num)
@[simp] lemma val_three : (3:F).val = 3 := (val_nat 3).trans (by norm_num)
@[simp] lemma val_hundred : (100:F).val = 100 := (val_nat 100).trans (by norm_num)
@[simp] lemma val_thousand : (1000:F).val = 1000 := (val_nat 1000).trans (by norm_num)
@[simp] lemma val_scale : (1000000000000:F).val = 1000000000000 :=
  (val_nat 1000000000000).trans (by norm_num)
@[simp] lemma val_mul (x y : F) : (x*y).val = x.val*y.val := by
  change ((x.p*y.p:ℕ):ℝ)/(↑(x.q*y.q:ℕ):ℝ) = _
  unfold val
  push_cast
  ring
@[simp] lemma val_add (x y : F) : (x+y).val = x.val+y.val := by
  change ((x.p*y.q+y.p*x.q:ℕ):ℝ)/(↑(x.q*y.q:ℕ):ℝ) = _
  have hx := x.pos'
  have hy := y.pos'
  unfold val
  push_cast
  field_simp
@[simp] lemma val_div (x y : F) : (x/y).val = x.val/y.val := by
  change (if h : 0 < y.p then (⟨x.p*y.q,x.q*y.p,Nat.mul_pos x.pos h⟩ : F) else 0).val = _
  split
  · unfold val
    dsimp only
    push_cast
    rw [div_div_eq_mul_div]
    ring
  rename_i h
  rw [show y.val = 0 by simp [val,Nat.eq_zero_of_not_pos h],div_zero]
  exact_mod_cast (val_nat 0)
@[simp] lemma val_pow (x : F) (n : ℕ) : (x^n).val = x.val^n := by
  change ((x.p^n:ℕ):ℝ)/(↑(x.q^n:ℕ):ℝ) = _
  unfold val
  push_cast
  rw [div_pow]

/-- Positive partial sum, used on the denominator side. -/
def series (x : F) : ℕ → F
  | 0 => 1
  | k+1 => series x k + x^(k+1)/nat (k+1).factorial

lemma series_pos (x : F) (k : ℕ) : 0 < (series x k).val := by
  induction k with
  | zero => norm_num [series]
  | succ k ih => rw [series,val_add]; exact add_pos_of_pos_of_nonneg ih (nonneg _)

lemma inv_exp (x : F) : exp (-x.val) ≤ (1/series x 20).val := by
  have he (k : ℕ) : (series x k).val = ∑ i ∈ Finset.range (k+1), x.val^i/i.factorial := by
    induction k with
    | zero => simp [series]
    | succ k ih => rw [series,val_add,ih,Finset.sum_range_succ _ (k+1),val_div,val_nat,val_pow]
  rw [exp_neg,val_div,val_one,← one_div]
  apply one_div_le_one_div_of_le (series_pos x 20)
  rw [he]
  exact sum_le_exp_of_nonneg x.nonneg _

end F

structure Data where
  c : Band
  N : ℕ
  W : F
  θ : F
  D : F

namespace Data
open F
variable (p : Data)

def ρ : ℝ := 1/(p.N:ℝ)
def rate : ℝ := (1-3*p.ρ)/2
def tail : ℝ := exp (-p.rate*p.c.B)
def H (i : ℕ) := 1/(1+p.c.B*p.c.L i)
def trace (i : ℕ) := (1+2*p.ρ)*(2+p.c.B*p.H i-(p.H i-p.ρ)*p.W.val)
def pair (i : ℕ) := p.D.val*(1+2*p.ρ)/(1-4*p.ρ) *
  (p.c.B*p.H i*(1+p.c.L i/(1-3*p.ρ))*(1+p.c.B*p.ρ+2/((p.N:ℝ)-1))+p.D.val*p.tail)
def clip := 1+(1+2*p.ρ)*(3*p.ρ+(p.c.B-p.θ.val+1/p.rate)*p.tail)
def result (i : ℕ) (J : ℝ) := (J-p.ρ*((1-p.c.P)*p.trace i+p.pair i+p.c.a*p.clip))/(1+p.c.a)

structure Valid : Prop where
  band : p.c.Valid
  dim : 200 ≤ p.N
  width : 2 ≤ p.c.B
  ratio : p.W.val ≤ 1
  threshold : p.θ.val ≤ p.c.B

/-- Cross-multiplied frame inequality, with both negative terms moved
across the comparison rather than truncated. -/
def check (i v : ℕ) (β target : F) : Bool :=
  let N := nat p.N
  let r := 1/N
  let a := nat p.c.charge/1000
  let P := nat (100-p.c.prob)/100
  let B := (nat p.c.b/100)^2
  let decay := nat (p.N-3)/(2*N)
  let t := 1/series (decay*B) 20
  let L := nat i/nat p.c.G
  let H := 1/(1+B*L)
  let C := p.D*(1+2*r)*(N/nat (p.N-4)) *
    (B*H*(1+L*(N/nat (p.N-3)))*(1+B*r+2/nat (p.N-1))+p.D*t)
  let clip := 1+(1+2*r)*(3*r+(B+1/decay)*t)
  let T := (1+2*r)*(2+B*H+r*p.W)
  let J := β*B/2*(nat v/1000000000000)
  le (target*(1+a)+r*(P*T+C+a*clip)) (J+r*(1+2*r)*(P*H*p.W+a*p.θ*t))

variable {p : Data} (hp : p.Valid)
include hp

lemma dim : 200 ≤ (p.N:ℝ) := by exact_mod_cast hp.dim
lemma Npos : 0 < (p.N:ℝ) := by linarith [dim hp]
lemma rho_pos : 0 < p.ρ := by unfold ρ; have := Npos hp; positivity
lemma rho_le : p.ρ ≤ 1/200 := one_div_le_one_div_of_le (by norm_num) (dim hp)
lemma rate_pos : 0 < p.rate := by unfold rate; linarith only [rho_le hp]


private lemma lifting (i : ℕ) (β target : F) (v : ℕ) (hc : p.check i v β target) :
    target.val ≤ p.result i (β.val*p.c.B/2*((v:ℝ)/1000000000000)) := by
  have hn := hp.dim
  have hn' := Npos hp
  have hd := dim hp
  have hρ := rho_pos hp
  have h₃ : 0 < 1-3*p.ρ := by linarith [rho_le hp]
  have h₄ : 0 < 1-4*p.ρ := by linarith [rho_le hp]
  have hD := p.D.nonneg
  have ha : 0 ≤ p.c.a := by unfold Band.a; positivity
  let B := (nat p.c.b/100)^2
  let decay := nat (p.N-3)/(2*nat p.N)
  let t := 1/series (decay*B) 20
  have he : decay.val = p.rate := by
    rw [rate,ρ]
    simp only [decay,val_div,val_mul,val_nat,val_two,Nat.cast_sub (by omega : 3 ≤ p.N)]
    push_cast
    field_simp
  have hb : B.val = p.c.B := by simp [B,Band.B]
  have ht : p.tail ≤ t.val := by
    have h := inv_exp (decay*B)
    rw [val_mul,he,hb,← neg_mul] at h
    exact h
  have hr : (1/nat p.N).val = p.ρ := by simp [ρ]
  have hv : (nat (100-p.c.prob)/100).val = 1-p.c.P := by
    simp [Band.P,Nat.cast_sub hp.band.prob]
    ring
  have h4 : (nat p.N/nat (p.N-4)).val = 1/(1-4*p.ρ) := by
    have hh : 0 < (p.N:ℝ)-4 := by linarith
    simp [ρ,Nat.cast_sub (by omega : 4 ≤ p.N)]
    field_simp
  have h3 : (nat p.N/nat (p.N-3)).val = 1/(1-3*p.ρ) := by
    have hh : 0 < (p.N:ℝ)-3 := by linarith
    simp [ρ,Nat.cast_sub (by omega : 3 ≤ p.N)]
    field_simp
  have hs : (2/nat (p.N-1)).val = 2/((p.N:ℝ)-1) := by
    simp [Nat.cast_sub (by omega : 1 ≤ p.N)]
  have hl : (nat i/nat p.c.G).val = p.c.L i := by simp [Band.L]
  have hH : (1/(1+B*(nat i/nat p.c.G))).val = p.H i := by
    rw [val_div,val_add,val_mul,hb,hl]; simp [H]
  have hv' : (nat p.c.charge/1000).val = p.c.a := by simp [Band.a]
  have h₀ := le_of hc
  have hdec : (1/decay).val = 1/p.rate := by rw [val_div,he,val_one]
  have hbb : (β*B/2).val = β.val*p.c.B/2 := by rw [val_div,val_mul,hb,val_two]
  unfold B at hH hb hbb
  unfold decay at hdec
  simp only [val_add,val_mul,hr,hv,h4,h3,hs,hl,hH,hv',hb,
    val_one,val_two,val_three,hdec,hbb,
    show (nat v/1000000000000).val = (v:ℝ)/1000000000000 by norm_num] at h₀
  unfold t decay B at ht
  have hp₁ := mul_le_mul_of_nonneg_left ht (show 0 ≤ p.ρ *
    (p.D.val*(1+2*p.ρ)/(1-4*p.ρ))*p.D.val by positivity)
  have hp₂ := mul_le_mul_of_nonneg_left ht (show 0 ≤ p.ρ*p.c.a*(1+2*p.ρ)*
    (p.c.B-p.θ.val+1/p.rate) by
      have := rate_pos hp
      have := sub_nonneg.mpr hp.threshold
      positivity)
  rw [result,le_div_iff₀ (by positivity)]
  unfold trace pair clip
  linear_combination h₀ + hp₁ + hp₂

variable {i j : ℕ}

omit hp in
private lemma H_anti (h : i ≤ j) : p.H j ≤ p.H i := by
  have hb : 0 ≤ p.c.B := sq_nonneg _
  have hl : 0 ≤ p.c.L i := by unfold Band.L; positivity
  unfold H
  gcongr
  exact p.c.L_mono h

private lemma trace_anti (h : i ≤ j) : p.trace j ≤ p.trace i := by
  have hr := rho_pos hp
  unfold trace
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [mul_nonneg (show 0 ≤ p.c.B-p.W.val by linarith [hp.ratio,hp.width])
    (sub_nonneg.mpr (H_anti (p := p) h))]

private lemma pair_anti (h : i ≤ j) : p.pair j ≤ p.pair i := by
  have hr := rho_pos hp
  have hr₁ := rho_le hp
  have hn : 0 < (p.N:ℝ)-1 := by linarith [dim hp]
  have hb : 0 ≤ p.c.B := sq_nonneg _
  have hD := p.D.nonneg
  have h₃ : 0 < 1-3*p.ρ := by linarith
  have h₄ : 0 < 1-4*p.ρ := by linarith
  have hi : 0 ≤ p.c.L i := by unfold Band.L; positivity
  have hj : 0 ≤ p.c.L j := by unfold Band.L; positivity
  have hs : p.H j*(1+p.c.L j/(1-3*p.ρ)) ≤ p.H i*(1+p.c.L i/(1-3*p.ρ)) := by
    have hB : 0 ≤ (1-3*p.ρ)*p.c.B-1 := by
      linarith only [hr₁,mul_le_mul_of_nonneg_left hp.width h₃.le]
    unfold H
    field_simp
    linarith only [mul_nonneg hB (sub_nonneg.mpr (p.c.L_mono h))]
  unfold pair
  rw [mul_assoc p.c.B,mul_assoc p.c.B (p.H i)]
  gcongr

lemma monotone_result (h : i ≤ j) {x y : ℝ} (hxy : x ≤ y) : p.result i x ≤ p.result j y := by
  have hr := rho_pos hp
  have hP := sub_nonneg.mpr (Band.P_le hp.band)
  have ha : 0 ≤ p.c.a := by unfold Band.a; positivity
  have hT := trace_anti hp h
  have hC := pair_anti hp h
  unfold result
  gcongr

theorem bound {l v : ℕ} {β target : F} {γ : ℝ} (h : l ≤ i)
    (hnum : p.check l v β target) (hm : β.val ≤ γ)
    (hs : (v:ℝ)/1000000000000 ≤ Band.sum hp.band i) :
    target.val ≤ p.result i (γ*p.c.B/2*Band.sum hp.band i) := by
  apply (lifting hp l β target v hnum).trans
  apply monotone_result hp h
  have hb : 0 ≤ p.c.B := sq_nonneg _
  have hg := β.nonneg.trans hm
  gcongr

end Data
end SphericalCovering.SignedGaussianCosts
