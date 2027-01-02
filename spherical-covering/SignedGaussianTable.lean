module

public import SignedGaussianCosts
public import SignedGaussianGridA

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedGaussianTable
open Real Set SignedIntensityBounds SignedUniform SignedUniformNormal SignedIntensity
  SignedGaussianKernel SignedGaussianGridA SignedGaussianCosts SignedGaussianCosts.F

/-! Unbounded frame table. Each application of a grouped certificate uses
both the least coefficient and the largest costs on the entire group. -/

def costs (p : Row) : Data :=
  ⟨p.band,400,nat (398*(p.start+1)-800)/nat (400*(p.start+1)),nat 5/nat 6,nat 244/nat 1000⟩

def factor (p : Row) (i : ℕ) : F :=
  nat 399/nat 400 * (1+(costs p).W*(nat i/nat 500))

def target (p : Row) : F := nat p.target/nat 10000000

def bound (p : Row) (hp : (costs p).Valid) (i : ℕ) :=
  (costs p).result i ((factor p i).val*p.band.B/2*Band.sum hp.band i)

theorem factor_eq (p : Row) (i : ℕ) : (factor p i).val =
    (1-1/400)*(1+(costs p).W.val*p.band.L i) := by
  norm_num [factor,Band.L,Row.band]

private lemma pass {p : Row} (hp : (costs p).Valid) {i l r v : ℕ}
    (cell : Entry p l r v) (hl : l ≤ i) (hr : i ≤ r)
    (h : (costs p).check l v (factor p l) (target p)) :
    (p.target:ℝ)/10000000 ≤ bound p hp i := by
  rw [show (p.target:ℝ)/10000000 = (target p).val by simp [target]]
  refine Data.bound hp hl h ?_ (Band.certified hp.band hl hr cell)
  rw [factor_eq,factor_eq]
  have hW := (costs p).W.nonneg
  have he : (0:ℝ) ≤ 1-1/400 := by norm_num
  gcongr
  exact p.band.L_mono hl

theorem valid6 : (costs row6).Valid := by
  constructor
  · constructor <;> decide
  · decide
  all_goals norm_num [costs,row6,Row.band,Band.B]

theorem table6 {i : ℕ} (hl : 70 ≤ i) (hr : i ≤ 140) :
    645251/10000000 ≤ bound row6 valid6 i := by
  by_cases h70 : i ≤ 70
  · exact pass valid6 cell6_70 (by omega) h70 (by decide +kernel)
  by_cases h71 : i ≤ 71
  · exact pass valid6 cell6_71 (by omega) h71 (by decide +kernel)
  by_cases h72 : i ≤ 73
  · exact pass valid6 cell6_72 (by omega) h72 (by decide +kernel)
  by_cases h74 : i ≤ 76
  · exact pass valid6 cell6_74 (by omega) h74 (by decide +kernel)
  by_cases h77 : i ≤ 81
  · exact pass valid6 cell6_77 (by omega) h77 (by decide +kernel)
  by_cases h82 : i ≤ 90
  · exact pass valid6 cell6_82 (by omega) h82 (by decide +kernel)
  by_cases h91 : i ≤ 105
  · exact pass valid6 cell6_91 (by omega) h91 (by decide +kernel)
  by_cases h106 : i ≤ 128
  · exact pass valid6 cell6_106 (by omega) h106 (by decide +kernel)
  exact pass valid6 cell6_129 (by omega) hr (by decide +kernel)

theorem valid8 : (costs row8).Valid := by
  constructor
  · constructor <;> decide
  · decide
  all_goals norm_num [costs,row8,Row.band,Band.B]

theorem table8 {i : ℕ} (hl : 34 ≤ i) (hr : i ≤ 92) :
    606596/10000000 ≤ bound row8 valid8 i := by
  by_cases h34 : i ≤ 34
  · exact pass valid8 cell8_34 (by omega) h34 (by decide +kernel)
  by_cases h35 : i ≤ 36
  · exact pass valid8 cell8_35 (by omega) h35 (by decide +kernel)
  by_cases h37 : i ≤ 40
  · exact pass valid8 cell8_37 (by omega) h37 (by decide +kernel)
  by_cases h41 : i ≤ 48
  · exact pass valid8 cell8_41 (by omega) h41 (by decide +kernel)
  by_cases h49 : i ≤ 64
  · exact pass valid8 cell8_49 (by omega) h49 (by decide +kernel)
  exact pass valid8 cell8_65 (by omega) hr (by decide +kernel)

theorem valid15 : (costs row15).Valid := by
  constructor
  · constructor <;> decide
  · decide
  all_goals norm_num [costs,row15,Row.band,Band.B]

theorem table15 {i : ℕ} (hl : 15 ≤ i) (hr : i ≤ 41) :
    584550/10000000 ≤ bound row15 valid15 i := by
  by_cases h15 : i ≤ 15
  · exact pass valid15 cell15_15 (by omega) h15 (by decide +kernel)
  by_cases h16 : i ≤ 17
  · exact pass valid15 cell15_16 (by omega) h16 (by decide +kernel)
  by_cases h18 : i ≤ 21
  · exact pass valid15 cell15_18 (by omega) h18 (by decide +kernel)
  by_cases h22 : i ≤ 29
  · exact pass valid15 cell15_22 (by omega) h22 (by decide +kernel)
  exact pass valid15 cell15_30 (by omega) hr (by decide +kernel)

theorem valid30 : (costs row30).Valid := by
  constructor
  · constructor <;> decide
  · decide
  all_goals norm_num [costs,row30,Row.band,Band.B]

theorem table30 {i : ℕ} (hl : 8 ≤ i) (hr : i ≤ 18) :
    579259/10000000 ≤ bound row30 valid30 i := by
  by_cases h8 : i ≤ 8
  · exact pass valid30 cell30_8 (by omega) h8 (by decide +kernel)
  by_cases h9 : i ≤ 10
  · exact pass valid30 cell30_9 (by omega) h9 (by decide +kernel)
  by_cases h11 : i ≤ 14
  · exact pass valid30 cell30_11 (by omega) h11 (by decide +kernel)
  exact pass valid30 cell30_15 (by omega) hr (by decide +kernel)

theorem valid50 : (costs row50).Valid := by
  constructor
  · constructor <;> decide
  · decide
  all_goals norm_num [costs,row50,Row.band,Band.B]

def grid : Mesh 0 1 where
  size := 2048
  node j := j/2048
  left := by norm_num
  right := by norm_num
  mono := fun j k hj => by dsimp; gcongr

namespace A50

variable {i : ℕ}

def L (i : ℕ) := (i:ℝ)/500
def R (i : ℕ) := ((i:ℝ)+1)/500
def z (j : ℕ) := (j:ℝ)/2048

def sum (i : ℕ) :=
  uniformSum grid 0.185 0.44 400 1.51 4.84 (L i) (R i)

/-! Exact band formulas. The scalar bounds below are rounded outward
before doing the final comparison to 567322/10⁷. -/
def W : ℝ := 1-2/400-2/51
def Hf (i : ℕ) := 1/(1+4.84*L i)
def hf (i : ℕ) := (1-1/400)*(1+W*L i)
def Jf (i : ℕ) := hf i*4.84/2*sum i
def rate : ℝ := (1-3/400)/2
def tail : ℝ := Real.exp (-rate*4.84)
def Tf (i : ℕ) := (1+2/400)*(2+4.84*Hf i-(Hf i-1/400)*W)
def Cf (i : ℕ) := 0.244*(1+2/400)/(1-4/400) *
  (4.84*Hf i*(1+L i/(1-3/400))*(1+4.84/400+2/399)+0.244*tail)
def Lc : ℝ := 1+(1+2/400)*(3/400+(4.84-5/6+1/rate)*tail)
def Bf (i : ℕ) := (Jf i-1/400*((1-0.44)*Tf i+Cf i+0.185*Lc))/(1+0.185)

theorem tail_bound : tail ≤ 0.090551 := by
  have he := Band.T_bound 14 (by norm_num [rate] : (0:ℝ) ≤ rate*4.84)
  rw [← neg_mul,← show tail = exp (-rate*4.84) from rfl] at he
  have ht : Band.T 14 (rate*4.84) ≤ 0.090551 := by
    norm_num [Band.T,rate,Finset.sum_range_succ,Nat.factorial]
  norm_num at he
  linarith only [ht,he]

theorem clip_bound : Lc ≤ 1.55555 := by
  unfold Lc rate
  linarith only [tail_bound]

theorem trace_bound (i : ℕ) : Tf i ≤ 5.91604 := by
  have hl : 0 ≤ L i := by unfold L; positivity
  have hh : Hf i ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  unfold Tf W
  linarith only [hh]

theorem pair_bound (i : ℕ) : Cf i ≤ 1.22485 := by
  have hl : 0 ≤ L i := by unfold L; positivity
  have hh : Hf i*(1+L i/(1-3/400)) ≤ 1 := by
    unfold Hf
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    norm_num
    linarith only [hl]
  unfold Cf
  linarith only [tail_bound,hh]

def affine (i : ℕ) := (3284750-1600*(i:ℝ))/100000000

private lemma affine_benefit (hi : i ≤ 10) (h : affine i ≤ sum i) : 0.0792922 ≤ Jf i := by
  have hi₀ : 0 ≤ (i:ℝ) := by positivity
  have hi₁ : (i:ℝ) ≤ 10 := by exact_mod_cast hi
  have hW : 0 < W := by norm_num [W]
  have hf₀ : 0 ≤ hf i*4.84/2 := by unfold hf L; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hf₀)
  unfold hf L affine W
  nlinarith only [hi₀,mul_nonneg hi₀ (sub_nonneg.mpr hi₁)]

private lemma pointwise {v : ℕ} (cell : Entry row50 i i v) (h : affine i ≤ (v:ℝ)/1000000000000) :
    affine i ≤ sum i := by
  have ht := Band.certified valid50.band (i := i) le_rfl le_rfl (v := v) cell
  refine h.trans ?_
  convert ht using 1
  unfold sum Band.sum
  congr 1
  all_goals norm_num [grid,Band.grid,Band.z,Band.L,Band.R,Band.P,Band.B,Band.d₁,Band.a,
    costs,row50,Row.band,L,R]

theorem sum_bound (hi : i ≤ 10) : affine i ≤ sum i := by
  interval_cases i
  · exact pointwise cell50_0 (by norm_num [affine])
  · exact pointwise cell50_1 (by norm_num [affine])
  · exact pointwise cell50_2 (by norm_num [affine])
  · exact pointwise cell50_3 (by norm_num [affine])
  · exact pointwise cell50_4 (by norm_num [affine])
  · exact pointwise cell50_5 (by norm_num [affine])
  · exact pointwise cell50_6 (by norm_num [affine])
  · exact pointwise cell50_7 (by norm_num [affine])
  · exact pointwise cell50_8 (by norm_num [affine])
  · exact pointwise cell50_9 (by norm_num [affine])
  · exact pointwise cell50_10 (by norm_num [affine])

theorem sum₀ : 0.03284750 ≤ sum 0 := by
  have he := sum_bound (by decide : 0 ≤ 10)
  norm_num [affine] at he ⊢
  exact he

theorem benefit (hi : i ≤ 10) : 0.0792922 ≤ Jf i :=
  affine_benefit hi (sum_bound hi)

/-- Case A, band starting at 50. Covers the eleven consecutive ℓ-cells
[0,1]/500 through [10,11]/500 with all 2048 subintervals per cell. -/
theorem table (hi : i ≤ 10) : 567322/10000000 ≤ Bf i ∧
    (1-0.44+0.185)/(1+0.185:ℝ) ≤ 0.65 := by
  refine ⟨?_,by norm_num⟩
  rw [Bf,le_div_iff₀ (by norm_num)]
  linarith only [benefit hi,trace_bound i,pair_bound i,clip_bound]

end A50

theorem table50 {i : ℕ} (hr : i ≤ 10) : 567322/10000000 ≤ bound row50 valid50 i := by
  have he := (A50.table hr).1
  unfold bound
  rw [factor_eq]
  have hs : Band.sum valid50.band i = A50.sum i := by
    unfold A50.sum Band.sum
    congr 1
    all_goals norm_num [grid,Band.grid,Band.z,Band.L,Band.R,Band.P,Band.B,Band.d₁,Band.a,
      costs,row50,Row.band,A50.L,A50.R]
  rw [hs]
  convert he using 1
  unfold Data.result Data.trace Data.pair Data.clip Data.tail Data.rate Data.ρ Data.H
  unfold A50.Bf A50.Jf A50.hf A50.Cf A50.Tf A50.W A50.Hf A50.Lc A50.tail A50.rate A50.L
  norm_num [costs,row50,Row.band,Band.L,Band.P,Band.B,Band.a]

/-- Right-continuous frame-band selection at the start of the box. -/
def select (k : ℝ) : Row :=
  if k < 8 then row6 else if k < 15 then row8 else if k < 30 then row15
  else if k < 50 then row30 else row50

def upper (k : ℝ) : ℝ :=
  if k < 8 then 8 else if k < 15 then 15 else if k < 30 then 30 else 50

structure Certified (p : Row) : Prop where
  valid : (costs p).Valid
  price : (1-p.band.P+p.band.a)/(1+p.band.a) ≤ 0.65
  pass : ∀ i, p.lo ≤ i → i ≤ p.hi → (p.target:ℝ)/10000000 ≤ bound p valid i

theorem table (k : ℝ) : Certified (select k) := by
  unfold select
  split
  · refine ⟨valid6,by norm_num [row6,Row.band,Band.P,Band.a],?_⟩
    intro i hl hr
    simpa only [row6,Nat.cast_ofNat] using table6 hl hr
  split
  · refine ⟨valid8,by norm_num [row8,Row.band,Band.P,Band.a],?_⟩
    intro i hl hr
    simpa only [row8,Nat.cast_ofNat] using table8 hl hr
  split
  · refine ⟨valid15,by norm_num [row15,Row.band,Band.P,Band.a],?_⟩
    intro i hl hr
    simpa only [row15,Nat.cast_ofNat] using table15 hl hr
  split
  · refine ⟨valid30,by norm_num [row30,Row.band,Band.P,Band.a],?_⟩
    intro i hl hr
    simpa only [row30,Nat.cast_ofNat] using table30 hl hr
  refine ⟨valid50,by norm_num [row50,Row.band,Band.P,Band.a],?_⟩
  intro i hl hr
  simpa only [row50,Nat.cast_ofNat] using table50 hr

theorem endpoints {k K e : ℝ} (hk : 6 ≤ k) (hK : k ≤ K) (hu : K ≤ upper k ∨ 50 ≤ k)
    (he : 0 ≤ e) (hl : 1-K/400 ≤ e*(K-1))
    (hr : e*(K-1)*(costs (select k)).W.val ≤ 1) :
    (select k).band.L (select k).lo ≤ e ∧ e ≤ (select k).band.R (select k).hi := by
  unfold select at hr ⊢
  unfold upper at hu
  split_ifs at hu hr ⊢
  all_goals norm_num [costs,row6,row8,row15,row30,row50,Row.band,Band.L,Band.R] at hr ⊢
  all_goals rcases hu with hu|hu <;> constructor <;> nlinarith

theorem choose {k K e : ℝ} (hk : 6 ≤ k) (hK : k ≤ K) (hu : K ≤ upper k ∨ 50 ≤ k)
    (he : 0 ≤ e) (hl : 1-K/400 ≤ e*(K-1))
    (hr : e*(K-1)*(costs (select k)).W.val ≤ 1) :
    ∃ i : ℕ, (select k).lo ≤ i ∧ i ≤ (select k).hi ∧
      (select k).band.L i ≤ e ∧ e ≤ (select k).band.R i ∧
      ((select k).target:ℝ)/10000000 ≤ bound (select k) (table k).valid i := by
  obtain ⟨h₁,h₂⟩ := endpoints hk hK hu he hl hr
  let p := select k
  have hh : p.lo ≤ p.hi := by unfold p select; split_ifs <;> decide
  have h₃ : (p.lo:ℝ) ≤ e*500 := (div_le_iff₀ (by norm_num : (0:ℝ)<500)).mp h₁
  have h₄ : e*500 ≤ ((p.hi+1:ℕ):ℝ) := (le_div_iff₀ (by norm_num : (0:ℝ)<500)).mp h₂
  let i := min p.hi ⌊e*500⌋₊
  have hi : p.lo ≤ i := le_min hh (Nat.le_floor h₃)
  have hi' : i ≤ p.hi := min_le_left _ _
  refine ⟨i,hi,hi',?_,?_,(table k).pass i hi hi'⟩
  · exact (div_le_iff₀ (by norm_num : (0:ℝ)<500)).mpr
      ((Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity)))
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<500)).mpr
  unfold i
  rcases le_total p.hi ⌊e*500⌋₊ with h|h
  · rw [min_eq_left h]; exact h₄
  rw [min_eq_right h,Nat.cast_add,Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

end SphericalCovering.SignedGaussianTable
