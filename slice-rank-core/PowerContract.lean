module

public import PowerCoreAxes
public import PowerTrim
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Unit-demand nonlinear trimming of one simultaneous cover, followed
by a genuine axiswise action. Destroyed generators pay nothing. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset Module TwoFlags

variable {I F R P : Type*} [Fintype I] [Field F] {X J Y : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, Fintype (J i)] [∀ i, Fintype (Y i)]
  {s h : ℝ} {ρ : I → ℝ} {T : R → (∀ i, X i) → F}
  {a : ∀ i, Basis (J i) F (X i → F)} {w v : ∀ i, J i → ℝ}

def allowance (s : ℝ) := 1-(2 : ℝ)^(-s/2)
def payment (s : ℝ) := 8*(2 : ℝ)^s/(s*(s-1))
def gap (s x y : ℝ) := (x^s+y^s)/2-((x+y)/2)^s

theorem allowance_pos (hs : 1 < s) : 0 < allowance s :=
  sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

theorem payment_pos (hs : 1 < s) : 0 < payment s := by
  have : 0 < s-1 := by linarith
  unfold payment; positivity

theorem gap_nonneg {x y : ℝ} (hs : 1 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ gap s x y := by
  have c := (convexOn_rpow hs.le).2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul,show (1 : ℝ)/2*x+1/2*y = (x+y)/2 by ring] at c
  unfold gap; linarith only [c]

theorem trim_cover {T : (∀ i, X i) → F} (hc : Covers a T w 1) (hs : 1 < s) (hs' : s ≤ 2)
    (hh : 0 ≤ h) (cap : Fintype.card I*h ≤ allowance s) :
    Covers a T (fun i j => trim s h (w i j)) 1 := by
  refine ⟨fun i j => trim_nonneg _ _ (hc.1 i j),fun e he => ?_⟩
  have full := hc.2 e he
  refine trim_sum univ (fun i => w i (e i)) (fun i _ => hc.1 i _) hs hs' hh
    (b:=(2 : ℝ)^(-s/2)) (by positivity) ?_ ?_
  · rw [card_univ]
    exact cap.trans (le_mul_of_one_le_left (allowance_pos hs).le full)
  · have sp : 0 < s := by linarith
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),show -s/2*(2/s) = -1 by field_simp,
      Real.rpow_neg_one]
    linarith only [full]

private theorem survives {A V : Type*} [Fintype A] [Zero V] (f : A → V) {j : A}
    (hj : j ∈ univ.filter (fun k => f k ≠ 0)) : f j ≠ 0 := (mem_filter.mp hj).2

/-- The comparison only controls reference levels on surviving basis
positions. The assembled reference need not itself cover anything. -/
theorem survivor_payment [Nonempty I] (hs : 1 < s) (hs' : s ≤ 2) (hr : ∀ i, 0 < ρ i)
    (hw : 0 ≤ w) (hv : 0 ≤ v)
    {z : ∀ i, J i → ℝ} (hz : 0 ≤ z) (hc : ∀ r, Covers a (T r) z 1)
    (M : ∀ i, (X i → F) →ₗ[F] (Y i → F)) (g : P → R)
    (dom : ∀ i j, z i j ≤ trim s h (w i j))
    (low : ∀ i j, M i (a i j) ≠ 0 → v i j ≤ h) :
    energy s ρ (fun p => act M (T (g p))) ≤ payment s *
      ∑ i, ∑ j, ρ i*gap s (w i j) (v i j) := by
  choose b u _ hu _ using fun i => exists_common_transport (Pi.basisFun F (Y i))
    (M i ∘ a i) (z i) (M i ∘ a i) (z i)
  have cov : Simultaneous b (fun p => act M (T (g p))) u :=
    ⟨fun i => (hu i).nonneg,fun p => ((hc (g p)).transport hu).2⟩
  refine (cov.energy_le hs hr).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left ((hu i).sum_le (hz i) (fun t => t^s)
    (Real.zero_rpow (by linarith : s ≠ 0)) (fun _ ht => Real.rpow_nonneg ht.le _)) (hr i).le).trans ?_
  rw [Finset.mul_sum]
  refine le_trans (sum_le_sum (g:=fun j => payment s * (ρ i*gap s (w i j) (v i j))) fun j hj => ?_)
    (sum_le_sum_of_subset_of_nonneg (fun j _ => mem_univ j)
      (fun j _ _ => mul_nonneg (payment_pos hs).le (mul_nonneg (hr i).le (gap_nonneg hs (hw i j) (hv i j)))))
  have point := trim_payment hs hs' (hw i j) (hv i j) (low i j (survives (M i ∘ a i) hj))
  have sp : 0 < s-1 := by linarith
  rw [mul_left_comm (payment s) (ρ i)]
  apply mul_le_mul_of_nonneg_left _ (hr i).le
  refine (Real.rpow_le_rpow (hz i j) (dom i j) (by linarith : 0 ≤ s)).trans ?_
  rw [payment,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < s*(s-1)),mul_comm]
  exact point

theorem survivor_bound [Nonempty I] (hs : 1 < s) (hs' : s ≤ 2) (hr : ∀ i, 0 < ρ i)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hc : ∀ r, Covers a (T r) w 1)
    (M : ∀ i, (X i → F) →ₗ[F] (Y i → F)) (g : P → R) (hh : 0 ≤ h)
    (cap : Fintype.card I*h ≤ allowance s)
    (low : ∀ i j, M i (a i j) ≠ 0 → v i j ≤ h) :
    energy s ρ (fun p => act M (T (g p))) ≤ payment s *
      ∑ i, ∑ j, ρ i*gap s (w i j) (v i j) := by
  exact survivor_payment hs hs' hr hw hv (z:=fun i j => trim s h (w i j))
    (fun i j => trim_nonneg _ _ (hw i j)) (fun r => trim_cover (hc r) hs hs' hh cap)
    M g (fun _ _ => le_rfl) low

#check allowance_pos
#print axioms allowance_pos
#check payment_pos
#print axioms payment_pos
#check gap_nonneg
#print axioms gap_nonneg
#check trim_cover
#print axioms trim_cover
#check survivor_bound
#print axioms survivor_bound
end SliceCore.TensorTransport.Power
