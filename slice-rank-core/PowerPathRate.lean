module

public import PowerPath

/-! Extract a common first-order rate from a damaged constraint. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Finset

variable {ι : Type*} {X : ι → Type*} [Fintype ι] [∀ i, Fintype (X i)]
variable {s h : ℝ} {ρ : ι → ℝ} {w v : ∀ i, X i → ℝ}

def lossScale (s : ℝ) (ρ : ι → ℝ) := s * (∑ i, (ρ i)^(-1/(s-1)))^(s-1) / (2*(s-1))

theorem lossScale_nonneg (hs : 1 < s) (hr : ∀ i, 0 < ρ i) : 0 ≤ lossScale s ρ := by
  have sp : 0 < s-1 := by linarith
  have sum := sum_nonneg (s := univ) fun i _ => Real.rpow_nonneg (hr i).le (-1/(s-1))
  unfold lossScale
  positivity

private theorem rate_arithmetic {D Δ B : ℝ} (hs : 1 < s) (hp : 0 < h) (hb : 0 < B)
    (hd : 0 < Δ) (loss : s*(s-1)*h^2/(2*B^(s-1)) ≤ D-Δ) :
    Real.sqrt (Δ / (s*B^(s-1)/(2*(s-1)))) ≤ D/(s*h) := by
  let K := s*(s-1)*h^2/(2*B^(s-1))
  have sp : 0 < s-1 := by linarith
  have bp : 0 < B^(s-1) := Real.rpow_pos_of_pos hb _
  have kp : 0 < K := by unfold K; positivity
  have le : Δ+K ≤ D := by unfold K; linarith only [loss]
  have dp : 0 < D := lt_of_lt_of_le (by positivity) le
  have sh : 0 < s*h := by positivity
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  rw [div_pow,le_div_iff₀ (sq_pos_of_pos sh)]
  calc
    _ = 4*Δ*K := by unfold K; field_simp; norm_num
    _ ≤ (Δ+K)^2 := by linarith only [sq_nonneg (Δ-K)]
    _ ≤ D^2 := by gcongr

/-- A positive loss is the only case in which an affected edge is needed.
For unit multipliers and s=1+1/a the scale is (a+1) k^(1/a) / 2. -/
theorem rate_bound (hs : 1 < s) (hs' : s ≤ 2) (hr : ∀ i, 0 < ρ i)
    (hw : ∀ i j, 0 ≤ w i j) (hv : ∀ i j, 0 ≤ v i j)
    (hp : 0 < h) (hd : pathEnergy s ρ v < pathEnergy s ρ w)
    (e : ∀ i, X i) (cover : 1 ≤ ∑ i, w i (e i)) (deficit : ∑ i, v i (e i) ≤ 1-h) :
    0 < lossScale s ρ ∧
    Real.sqrt ((pathEnergy s ρ w-pathEnergy s ρ v)/lossScale s ρ) ≤ pathDrop s ρ w v/(s*h) := by
  have ne : (univ : Finset ι).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty,sum_empty] at cover
    norm_num at cover
  have hb : 0 < ∑ i, (ρ i)^(-1/(s-1)) := sum_pos (fun i _ => Real.rpow_pos_of_pos (hr i) _) ne
  constructor
  · have : 0 < s-1 := by linarith
    unfold lossScale
    positivity
  · apply rate_arithmetic hs hp hb (sub_pos.mpr hd)
    have g := loss_axes ρ w v e hs hs' hr hw hv cover deficit hp.le
    dsimp only at g
    simp_rw [mul_sub (ρ _),Finset.sum_sub_distrib] at g
    exact g

#check lossScale_nonneg
#print axioms lossScale_nonneg
#check rate_bound
#print axioms rate_bound
end SliceCore.TensorTransport.Power
