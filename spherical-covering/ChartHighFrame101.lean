module

public import ChartPartition

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartHighFrame101
open ChartGaussian.TestData ChartBudget ChartQuotient.Input ChartProjection ChartShared ChartMesh
open ChartGaussian.Moments.Mass.Taylor.JetBall Real

/- The first nonempty chart at n=101 has correlation centre 43/250.
The affine reference is rounded independently of the price polynomial. -/

def standard (order : ℕ) : PricePath 101 order (43/250) :=
  PricePath.shared (by decide) (by norm_num) (by norm_num) order

def data (order : ℕ) (path : PricePath 101 order (43/250)) : CellData 101 where
  center := 43/250
  half := 1/500
  order := order
  path := path
  c := 0.396873523682489548
  v := 0.002535512081669251
  nonneg := by norm_num
  upper := by norm_num
  width := by norm_num
  cap := by constructor <;> norm_num [ChartSeries.u₁]

def hull (psi : Enclosure) : Hull :=
  ⟨⟨0.41284,0.41909⟩,⟨0.41265,0.41893⟩,⟨0.022642,0.023068⟩,
   ⟨0.018896,0.019280⟩,⟨1171,1226⟩,⟨0.022434,0.022861⟩,
   ⟨0.0004721,0.00048899⟩,⟨0.00038941,0.00040679⟩,psi,⟨-100,0.277⟩⟩

def budget : Budget := ⟨0.277,0.048,0.0522,0.00352,0.18⟩

def costs : ChartRadiusBox.Box := ⟨0.113,-1.038,0.241,0.739,1.81,0.049⟩

variable (psi : Enclosure)

theorem mass_bounds : 0 ≤ budget.mass (hull psi) ∧ budget.mass (hull psi) ≤ 0.28 := by
  norm_num [budget,hull,Budget.mass,Budget.w,Budget.q,shrink,min_def]

theorem pass : budget.Pass 101 (hull psi) := by
  constructor
  case small =>
    rw [div_le_iff₀ (by norm_num [hull]),Real.sqrt_le_iff]
    norm_num [hull,budget]
  all_goals norm_num [hull,budget,Budget.mass,Budget.q,Budget.w,shrink,min_def]

theorem loss : ChartShared.shift 101 budget (hull psi) ≤ 0.0005 := by
  have h₁ : √(0.277/1171) ≤ 0.01539 := by rw [Real.sqrt_le_iff]; norm_num
  have h₂ : √(101:ℝ) ≤ 10.05 := by rw [Real.sqrt_le_iff]; norm_num
  unfold ChartShared.shift
  simp only [budget,hull]
  norm_cast
  apply le_trans (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
    (add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ (by norm_num : (0:ℝ) ≤ 0.00352)))
    (by positivity : (0:ℝ) ≤ 101*0.022642)) 2)
  norm_num

theorem components : Components 101 (hull psi) costs budget.e 0.000053 0.02279 0.03922 0.002332 := by
  have hn : nu 101 ≤ 1.408 := by rw [nu,Real.sqrt_le_iff]; norm_num
  have hk : (0.02172:ℝ) ≤ √0.0004721 := by apply Real.le_sqrt_of_sq_le; norm_num
  have hp : 0 < √(0.0004721:ℝ) := lt_of_lt_of_le (by norm_num) hk
  constructor
  case fourth =>
    simp only [hull,costs]
    rw [div_le_iff₀ (by positivity)]
    linarith only [hn,hk]
  case fifth =>
    simp only [hull,costs]
    rw [div_le_iff₀ hp]
    linarith only [hk]
  all_goals norm_num [hull,costs,budget]
  rw [div_le_iff₀ (by positivity)]
  linarith only [hn]

lemma left (order : ℕ) (path : PricePath 101 order (43/250)) :
    (data order path).input.k - |(data order path).input.w| = 18 := by
  norm_num [data,CellData.input,midK,widthK]

lemma right (order : ℕ) (path : PricePath 101 order (43/250)) :
    (data order path).input.k + |(data order path).input.w| = 18.4 := by
  norm_num [data,CellData.input,midK,widthK]

theorem clip : max (ChartPartition.start 101) (ChartPartition.edge 101 43) = 18 ∧
    min (ChartPartition.stop 101) (ChartPartition.edge 101 44) = 18.4 := by
  norm_num [ChartPartition.start,ChartPartition.stop,ChartPartition.edge,highStart,exteriorCut]

end SphericalCovering.ChartHighFrame101
