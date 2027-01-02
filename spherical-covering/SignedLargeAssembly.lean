module

public import SignedCalibrationLarge
public import SignedFiniteAssembly

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedLargeAssembly
open Real SignedTangent SignedGate SignedFiniteAssembly
open SignedGaussianTransfer (Root)
open SignedRegularMoments SignedRegularShape

/-! # Large frame assembly

The root inequalities are shared with the finite assembly. The large rows
use a smaller `A` than the finite normalization and a fixed product floor.
At a common endpoint of two rows the Gaussian price must be selected by
the start of the chosen row, rather than by the actual value of `K`. -/

variable {i : Large} {n : ℕ} {r K T : ℝ}
local notation "N" => (n:ℝ)
local notation "K₀" => capParameter n r

/-- Only the square and one-sided cube certificates and the scalar regular
price comparison are still needed for the large row. -/
def Regular (n : ℕ) (K : ℝ) (i : Large) : Prop :=
  ∃ S B U : ℝ, Nonempty (Certificate (n-1) K (sq S) B) ∧
    Nonempty (Certificate (n-1) K (leftCube S) U) ∧
    1+lossA B U ≤ (1+i.δ.val)*(1-sigma i.k.val*B)

def Prices (n : ℕ) (K : ℝ) : Prop :=
  ∀ i ∈ Large.rows, i.k.val ≤ K → (K ≤ i.u.val ∨ i.first = 100) → Regular n K i

private lemma range (hi : i ∈ Large.rows) : 6 ≤ i.k.val ∧
    (i.u.val ≤ SignedGaussianTable.upper i.k.val ∧ i.first ≠ 100 ∨ 50 ≤ i.k.val) := by
  change 6 ≤ (i.first:ℝ) ∧
    ((i.stop:ℝ) ≤ SignedGaussianTable.upper i.first ∧ i.first ≠ 100 ∨ 50 ≤ (i.first:ℝ))
  simp only [Large.rows,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with h|h|h|h|h|h|h|h|h|h <;> subst i <;> norm_num [SignedGaussianTable.upper]

section Bounds
variable (g : Bounds n K T 400 i.k.val)
include g

private lemma beta_eq : i.β.val = beta 400 i.k.val := by
  have hk := g.kp
  change 1/(2-1/((1-1/400:ℝ)^2*(1-1/400))*(1+(1+1/400)/i.k.val)) = _
  unfold beta prod scale
  congr 2
  field_simp
  ring

private lemma product_floor : 0.852 ≤ K*L N T^2 := by
  have hk := g.kp
  have h : 0.852 ≤ prod 400 i.k.val := by
    rw [prod,scale,le_div_iff₀ (by positivity)]
    linarith only [g.start_le]
  refine (h.trans g.prod_le).trans_eq ?_
  rw [g.root];ring

private lemma A_pos : 0 < i.A.val := by
  have hk : 0 < i.k.val-1 := by linarith only [g.start_le]
  have := g.kp
  change 0 < (i.k.val-1)^2/(i.k.val+1+1/400)/2
  positivity

private lemma A_le : i.A.val ≤ i.k.val/2 := by
  have hk := g.kp
  change (i.k.val-1)^2/(i.k.val+1+1/400)/2 ≤ i.k.val/2
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  linarith only [g.start_le]

private lemma first : coeffA 400 i.k.val ≤ i.a.val := by
  have hp := A_pos g
  change 1/((1-2*(1/400:ℝ))*(i.k.val/2)) ≤ 1/((1-2*(1/400:ℝ))*i.A.val)
  exact one_div_le_one_div_of_le (mul_pos (by norm_num) hp)
    (mul_le_mul_of_nonneg_left (A_le g) (by norm_num))

private lemma second : coeffB 400 i.k.val ≤ i.b.val := by
  change i.k.val/(i.k.val/2*((400:ℝ)-2)) ≤ i.k.val/(i.A.val*(400-2))
  exact div_le_div_of_nonneg_left g.kp.le (mul_pos (A_pos g) (by norm_num))
    (mul_le_mul_of_nonneg_right (A_le g) (by norm_num))

end Bounds

lemma Regular.scores (u : SignedLargeAssembly.Regular n K i) (hi : i ∈ Large.rows)
    (hl : i.k.val ≤ K) : SignedRegularShape.Scores (n-1) K i.δ.val := by
  obtain ⟨S,B,U,h₂,h₃,hp⟩ := u
  have hd : 0 ≤ i.δ.val := by
    change 0 ≤ (i.loss:ℝ)/1000000/400
    positivity
  exact ⟨i.k.val,S,B,U,by linarith only [(range hi).1],hl,by linarith,h₂,Or.inl ⟨h₃,hp⟩⟩

theorem at_root {h : i.ready} (hp : i.Pass h) (hi : i ∈ Large.rows)
    (hn : 400 ≤ N) (w : Root n K₀ T) (hl : i.k.val ≤ K₀) (hu : K₀ ≤ i.u.val ∨ i.first = 100)
    (hs : SignedRegularShape.Scores (n-1) K₀ i.δ.val) : Nonempty (FrameTest n r) := by
  have he := range hi
  have g : Bounds n K₀ T 400 i.k.val := ⟨w,by norm_num,hn,he.1,hl⟩
  have hd := cap_eq g.hn (r := r) rfl
  have hprice : K₀ ≤ SignedGaussianTable.upper i.k.val ∨ 50 ≤ i.k.val := by
    rcases he.2 with ⟨h₁,h₂⟩|h₁
    · exact Or.inl ((hu.resolve_right h₂).trans h₁)
    exact Or.inr h₁
  refine ⟨{
    p := (i.band h).large
    t := T
    q₀ := SignedPerpLaw.tail n (T/√N)
    A₀ := i.A.val
    h := 0.852
    a := i.a.val
    b := i.b.val
    β := i.β.val
    P := 0.65
    δ₀ := i.δ.val
    R := i.R.val
    m₀ := 0.72*√(i.band h).μ
    k₀ := i.k.val
    hk := by linarith only [he.1]
    hk' := ?_
    ht := w.start.le
    band := w.level
    hq := g.prob
    regular := hs
    cap := rfl
    hβ := (beta_eq g).symm ▸ g.beta_ge
    product := ?_
    hroot := w.root
    hh := by norm_num
    hr := product_floor g
    hA₀ := A_pos g
    hl := (A_le g).trans g.price_unscaled
    ha := ?_
    hb := ?_
    ha₀ := g.coeffA_pos.trans (first g)
    hb₀ := g.coeffB_pos.trans (second g)
    regime := Or.inr ⟨hp.budget,le_rfl,le_rfl⟩
    cost := hp.cost
    frame := ?_
    rho := g.rho
    scores := SignedCalibrationLarge.test hp hi hn w.lower w.upper hl hu w.level w.root le_rfl
    positive := hp.positive
    gate := hp.gate }⟩
  · rw [hd];exact (mul_le_of_le_one_right g.kp.le g.d_le).trans hl
  · rw [beta_eq g];exact g.product
  · rw [hd];exact g.first.trans (first g)
  · rw [hd,angle_eq g.hn (r := r) rfl]
    exact g.second.trans (second g)
  · rw [hd,i.price_eq hi]
    exact SignedGaussianTransfer.Large.frame w hn he.1 hl hprice

/-- A chosen large row needs only the two regular moment certificates and
price inequality packaged by `Scores`. The root and cap law are internal. -/
theorem frame (hi : i ∈ Large.rows) (hn : 400 ≤ N) (hk : 6 ≤ K₀) (hkn : K₀ < N)
    (hl : i.k.val ≤ K₀) (hu : K₀ ≤ i.u.val ∨ i.first = 100)
    (hs : SignedRegularShape.Scores (n-1) K₀ i.δ.val) : Nonempty (FrameTest n r) := by
  obtain ⟨T,⟨ht,ht₀,hr⟩,_⟩ := SignedTangent.threshold (by linarith : 3 < N)
    (by linarith : 1 < K₀) hkn
  obtain ⟨h,hp⟩ := i.table hi
  exact at_root hp hi hn ⟨by linarith,hk,hkn,ht₀,ht,hr⟩ hl hu hs

theorem assemble (hn : 400 ≤ n) (hk : 6 ≤ K₀) (hkn : K₀ < N)
    (hs : SignedLargeAssembly.Prices n K₀) : Nonempty (FrameTest n r) := by
  obtain ⟨i,hi,hl,hu,_⟩ := Large.choose hk
  exact frame hi (by exact_mod_cast hn) hk hkn hl hu ((hs i hi hl hu).scores hi hl)

end SphericalCovering.SignedLargeAssembly
