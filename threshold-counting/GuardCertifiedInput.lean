module
public import GuardCertifiedScale
public import GcostMainSolve

@[expose] public section
namespace ThresholdCounting.Gcost.CertifiedRows
open Finset Counted ProjectionGuard ProjectionGuard.GuardPanel ProductPanel
open scoped Classical
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (L E : I → J → ℚ) (θ : I → ℚ) (β : K → I → ℚ) (τ : K → ℚ)
    (M U : I → ℕ) (N V : K → ℕ) (μ : J → Bool → ℚ) (ε : ℚ)

/-- Charge the certificate encodings as well as both input matrices. -/
def input := sourceSize L E θ β τ μ ε + Certified.certificateSize M U + Certified.certificateSize N V

structure Paid (T : ℕ) : Prop where
  big : 2 ≤ T
  rows : Fintype.card I ≤ T
  cols : Fintype.card J ≤ T
  tests : Fintype.card K ≤ T
  left : ∀ i j, Fits (L i j) T
  residual : ∀ i j, Fits (E i j) T
  bottom : ∀ i, Fits (θ i) T
  top : ∀ k i, Fits (β k i) T
  threshold : ∀ k, Fits (τ k) T
  botDen : ∀ i, Fits (M i : ℚ) T
  topDen : ∀ k, Fits (N k : ℚ) T
  rest : 2 + Fintype.card I + Fintype.card J + Fintype.card K +
    (∑ j, ∑ b, scalarBits (μ j b)) + scalarBits ε ≤ T

lemma paid {T : ℕ} (h : input L E θ β τ M U N V μ ε ≤ T) : Paid L E θ β τ M N μ ε T := by
  unfold input sourceSize at h
  have g : gdata L E θ ≤ T := by omega
  have top (k : K) : scalarBits (τ k) + ∑ i, scalarBits (β k i) ≤ T := by
    have := single_le_sum (f:=fun l => scalarBits (τ l) + ∑ i, scalarBits (β l i))
      (fun _ _ => Nat.zero_le _) (mem_univ k)
    omega
  refine ⟨by omega,by omega,by omega,by omega,fun i j => (fits_L i j).mono g,
    fun i j => (fits_E i j).mono g,fun i => (fits_theta i).mono g,?_,?_,?_,?_,by omega⟩
  · intro k i
    exact Fits.ofBits ((single_le_sum (f:=fun i => scalarBits (β k i))
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans ((Nat.le_add_left _ _).trans (top k)))
  · exact fun k => Fits.ofBits ((Nat.le_add_right _ _).trans (top k))
  · intro i; have := Certified.certificate_le M U i; exact Fits.ofBits (by omega)
  · intro k; have := Certified.certificate_le N V k; exact Fits.ofBits (by omega)

private lemma sumBudget {A : Type} [Fintype A] {g : A → ℕ} {T P : ℕ} (n : Fintype.card A ≤ T)
    (h : ∀ a, g a ≤ P) : ∑ a, g a ≤ T * P := by
  have s := sum_le_card_nsmul univ g P (fun a _ => h a)
  rw [card_univ,smul_eq_mul] at s
  exact s.trans (Nat.mul_le_mul_right _ n)

private lemma size_arith {T : ℕ} (h : 2 ≤ T) :
    let A := 2*(T+T+1)
    T + (T*(T*A)+T*(T*A)+T*A) + T*(A+T*A) ≤ T^10 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  dsimp
  ring_nf
  omega

variable {L E θ β τ M N μ ε} {T : ℕ}

lemma Paid.scaled_size (h : Paid L E θ β τ M N μ ε T) :
    sourceSize (scale L M) (scale E M) (offset θ M) (scale β N) (offset τ N) μ ε ≤ T^10 := by
  have left := sumBudget h.rows fun i => sumBudget h.cols fun j => ((h.botDen i).mul (h.left i j)).bits
  have resid := sumBudget h.rows fun i => sumBudget h.cols fun j =>
    ((h.botDen i).mul (h.residual i j)).bits
  have shift := sumBudget h.rows fun i => ((h.botDen i).mul (h.bottom i)).bits
  have top := sumBudget h.tests fun k => Nat.add_le_add ((h.topDen k).mul (h.threshold k)).bits
    (sumBudget h.rows fun i => ((h.topDen k).mul (h.top k i)).bits)
  have rest := h.rest
  unfold sourceSize gdata scale offset
  refine le_trans ?_ (size_arith h.big)
  omega

variable (L E θ β τ M N)

/-- For one matrix entry, read its row multiplier and traverse the two
    matrix dictionaries. Both coefficients and thresholds retain their
    rational type: only the final sum L+E has to be integral. -/
def matrix (W : I → J → ℚ) (R : I → ℕ) := ctotal2 (0:ℚ) fun i j => do
  tick (2*Fintype.card I + Fintype.card J)
  cmul (R i) (W i j)

def vector (a : I → ℚ) (R : I → ℕ) := ctotal (0:ℚ) fun i => do
  tick (2*Fintype.card I)
  cmul (R i) (a i)

abbrev cell (T : ℕ) := 3*T + opB T

lemma matrix_spec {W : I → J → ℚ} {R : I → ℕ} (n : Fintype.card I ≤ T) (m : Fintype.card J ≤ T)
    (hr : ∀ i, Fits (R i : ℚ) T) (hw : ∀ i j, Fits (W i j) T) :
    (matrix W R).val = scale W R ∧ (matrix W R).cost ≤ T*(T*(cell T+1)+1) := by
  constructor
  · funext i j; simp only [matrix,ctotal2_val,bind_val,cmul_val,scale]
  · unfold matrix
    refine (ctotal2_cost _ _ (c:=cell T) ?_).trans ?_
    · intro i j
      rw [bind_cost,tick_cost,cmul_cost]
      exact Nat.add_le_add (by omega) (opCost_fits (hr i) (hw i j))
    · gcongr

lemma vector_spec {a : I → ℚ} {R : I → ℕ} (n : Fintype.card I ≤ T) (hr : ∀ i, Fits (R i : ℚ) T)
    (ha : ∀ i, Fits (a i) T) :
    (vector a R).val = offset a R ∧ (vector a R).cost ≤ T*(cell T+1) := by
  constructor
  · funext i; simp only [vector,ctotal_val,bind_val,cmul_val,offset]
  · unfold vector
    refine (ctotal_cost _ _ (c:=cell T) ?_).trans (Nat.mul_le_mul_right _ n)
    intro i
    rw [bind_cost,tick_cost,cmul_cost]
    exact Nat.add_le_add (by omega) (opCost_fits (hr i) (ha i))

/-- The downstream dictionaries have exactly the same dimensions as the
    original ones; their reads are charged by the ordinary guard clock. -/
def prepare : Counted ((I → J → ℚ) × (I → J → ℚ) × (I → ℚ) × (K → I → ℚ) × (K → ℚ)) := do
  let l ← matrix L M
  let e ← matrix E M
  let a ← vector θ M
  let b ← matrix β N
  let t ← vector τ N
  pure (l,e,a,b,t)

lemma prepare_val : (prepare L E θ β τ M N).val =
    (scale L M,scale E M,offset θ M,scale β N,offset τ N) := by
  simp only [prepare,matrix,vector,bind_val,ctotal2_val,ctotal_val,pure_val,cmul_val]
  rfl

variable {L E θ β τ M N}

lemma Paid.prepare_cost (h : Paid L E θ β τ M N μ ε T) : (prepare L E θ β τ M N).cost ≤ T^12 := by
  have a := (matrix_spec h.rows h.cols h.botDen h.left).2
  have b := (matrix_spec h.rows h.cols h.botDen h.residual).2
  have c := (vector_spec h.rows h.botDen h.bottom).2
  have d := (matrix_spec h.tests h.rows h.topDen h.top).2
  have e := (vector_spec h.tests h.topDen h.threshold).2
  simp only [prepare,bind_cost,pure_cost,Nat.add_zero]
  refine (Nat.add_le_add a (Nat.add_le_add b (Nat.add_le_add c (Nat.add_le_add d e)))).trans ?_
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h.big
  unfold cell opB
  ring_nf
  omega

end
end ThresholdCounting.Gcost.CertifiedRows
