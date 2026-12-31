module

public import GcostBudget
public import GcostFinalEst
public import GcostDraw
public import Guard7Enum

@[expose] public section

/-! Exact rational evaluation on words and the alternative exact-law estimator.
Only the regime v < 2^d needs to pay for traversing the Boolean cube. -/

namespace ThresholdCounting.Gcost
open Finset Counted ProductPanel Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Gcost
open scoped Classical
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 100000

section Compare
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

def ccompareRows (W : I → J → ℚ) (θ : I → ℚ) (x : J → Bool) : Counted (I → Bool) :=
  ctotal false fun i => do
    tick 1
    let y ← csumFin (fun j => do
      -- Two levels of W, one lookup of the stored word, and the column visit.
      tick (Fintype.card I + Fintype.card J + Fintype.card J + 1)
      pure (if x j then W i j else 0)) univ
    cle (θ i) y

lemma ccompareRows_val (W : I → J → ℚ) (θ : I → ℚ) (x : J → Bool) :
    (ccompareRows W θ x).val = test W θ x := by
  funext i
  simp only [ccompareRows, ctotal_val, bind_val, csumFin_val, pure_val, cle_val,
    test, originalAnswer, ite_true]
  apply decide_eq_decide.mpr
  rw [← Rat.cast_le (K := ℝ), Rat.cast_sum]
  have eq (j : J) : ((if x j then W i j else 0 : ℚ) : ℝ) = realRows W i j * bitVector x j := by
    cases hx : x j <;> simp [hx, realRows, bitVector]
  simp only [eq, dotProduct, realVec]

abbrev compareRowsB (m n g : ℕ) :=
  m * (1 + (sumB n (m+n+n+1) g + (4 * (g + (g+1)*n) + 5)^2) + 1)

lemma ccompareRows_cost {W : I → J → ℚ} {θ : I → ℚ} {g : ℕ} (x : J → Bool)
    (hW : ∀ i j, Fits (W i j) g) (hθ : ∀ i, Fits (θ i) g) :
    (ccompareRows W θ x).cost ≤ compareRowsB (Fintype.card I) (Fintype.card J) g := by
  refine ctotal_cost _ _ fun i => ?_
  refine bind_add_le _ _ le_rfl ?_
  have hs : ∀ j, Fits (if x j then W i j else 0) g := by
    intro j; split; exact hW i j; exact Fits.zero
  refine bind_add_le _ _ (csumFin_cost _ _ (fun _ _ => by simp)
    (fun j _ => hs j) (le_of_eq card_univ)) ?_
  simp only [csumFin_val, bind_val, pure_val, cle_cost]
  exact opCost_le' (hθ i) (Fits.sum univ _ hs) (Nat.le_add_right _ _)
    (by rw [card_univ]; exact Nat.le_add_left _ _)
end Compare

variable {ι D K : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    [Fintype K] [DecidableEq K] {d : ℕ} {L E : ι → D → ℚ} {θ : ι → ℚ}
    {β : K → ι → ℚ} {τ : K → ℚ} {μ : D → Bool → ℚ} {ε ξ : ℚ} {T : ℕ}

def csumRows (L E : ι → D → ℚ) : Counted (ι → D → ℚ) := do
  -- ctotal2 pays for writes; visit each row and each column of that row.
  tick (Fintype.card ι * (Fintype.card D + 1))
  ctotal2 0 (fun i j => cadd (L i j) (E i j))

lemma csumRows_val (L E : ι → D → ℚ) : (csumRows L E).val = L + E := by
  simp only [csumRows, bind_val, ctotal2_val, cadd_val]; rfl

def canswer (L E : ι → D → ℚ) (θ : ι → ℚ) (β : K → ι → ℚ) (τ : K → ℚ)
    (x : D → Bool) : Counted (K → Bool) := do
  let W ← csumRows L E
  let y ← ccompareRows W θ x
  ccompareRows β τ y

lemma canswer_val (x : D → Bool) : (canswer L E θ β τ x).val = GuardList.answer L E θ β τ x := by
  simp only [canswer, bind_val, csumRows_val, ccompareRows_val, GuardList.answer]

lemma canswer_cost (h : Budget L E θ β τ μ ε T) (x : D → Bool) :
    (canswer L E θ β τ x).cost ≤ T^80 := by
  have hL (i : ι) (j : D) := (fits_L i j).mono h.gdata_le
  have hE (i : ι) (j : D) := (fits_E i j).mono h.gdata_le
  have hb (l : K) (i : ι) : Fits (β l i) (T^10) := by
    have hi := single_le_sum (f := fun i => scalarBits (β l i)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have := (dataBits_top (L+E) θ β τ l).trans h.data
    exact Fits.ofBits (by omega)
  have ht (l : K) : Fits (τ l) (T^10) :=
    Fits.ofBits ((Nat.le_add_right _ _).trans ((dataBits_top (L+E) θ β τ l).trans h.data))
  have hw (i : ι) (j : D) : Fits ((L+E) i j) (T+T+1) := (hL i j).add (hE i j)
  have hθ (i : ι) : Fits (θ i) (T+T+1) := (fits_theta i).mono (h.gdata_le.trans (by omega))
  unfold canswer
  simp only [bind_cost, csumRows_val]
  unfold csumRows
  rw [bind_cost, tick_cost]
  refine (Nat.add_le_add (Nat.add_le_add le_rfl (ctotal2_cost (0 : ℚ) (fun i j => cadd (L i j) (E i j))
    (fun i j => opCost_le' (hL i j) (hE i j) le_rfl le_rfl))) (Nat.add_le_add
      (ccompareRows_cost x hw hθ) (ccompareRows_cost _ hb ht))).trans ?_
  have : Fact (2 ≤ T) := ⟨h.two⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le (le_refl T)
  have := pw_of_le h.rows
  have := pw_of_le h.cols
  have := pw_of_le h.tests
  exact Pw.bound1 T _ h.two (by decide)

/-- The common assertion needed by the two list algorithms. Uniformity is
important: even calls on words of zero mass are included. -/
structure EstimateBound {D Ω : Type} (run : PrefixRun D Ω) (U : ℕ) : Prop where
  cost : ∀ s x, (run s x).cost ≤ U
  fits : ∀ s x o, Fits ((run s x).val o) U

def cexact (L E : ι → D → ℚ) (θ : ι → ℚ) (β : K → ι → ℚ) (τ : K → ℚ)
    (μ : D → Bool → ℚ) : PrefixRun D (K → Bool) := fun s x =>
  ctotal 0 fun o => do
    tick 1
    csumFin (fun y : D → Bool => do
      let z ← canswer L E θ β τ y
      -- Generate each word by a binary traversal, write its bits, then visit its cell.
      tick (3 * Fintype.card D + 3 + Fintype.card K * (2 * Fintype.card K + 3))
      if z = o then cprodFin (fun j : D => do
        tick (3 * Fintype.card D + 4)
        pure (GuardList.fixed μ s x j (y j))) univ
      else pure 0) univ

lemma cexact_val (s : Finset D) (x : D → Bool) :
    (cexact L E θ β τ μ s x).val = exactLaw (GuardList.answer L E θ β τ) μ s x := by
  funext o
  simp only [cexact, ctotal_val, csumFin_val, bind_val, canswer_val, exactLaw, GuardList.atom]
  refine sum_congr rfl fun y _ => ?_
  split <;> simp only [pure_val, cprodFin_val, bind_val, wordMass]

private lemma enum_poly {U v k m l : ℕ} (hu : 2 ≤ U) (ht : T ≤ U) (hv : v ≤ U)
    (hk : k ≤ U) (hm : m ≤ U) (hl : l ≤ U) :
    m * (1 + sumB l (T^80 + (3*v + 3 + k * (2*k+3) + v * ((3*v+4) + opB (T + T*v)))) (T*v) + 1) ≤ U^200 := by
  have : Fact (2 ≤ U) := ⟨hu⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le ht
  have := pw_of_le hv
  have := pw_of_le hk
  have := pw_of_le hm
  have := pw_of_le hl
  exact Pw.bound1 U _ hu (by decide)

lemma cexact_bound (h : Budget L E θ β τ μ ε T) (hv : Fintype.card D ≤ 2^d) :
    EstimateBound (cexact L E θ β τ μ) ((T^(2^d))^200) := by
  let U := T^(2^d)
  have htu : T ≤ U := Nat.le_self_pow (by positivity) _
  have hu := h.two.trans htu
  have hy : Fintype.card (D → Bool) ≤ U := by
    rw [Fintype.card_fun, Fintype.card_bool]
    exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hv).trans (Nat.pow_le_pow_left h.two _)
  have : Fact (2 ≤ U) := ⟨hu⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le htu
  have := pw_of_le (h.cols.trans htu)
  have := pw_of_le hy
  have hw (s : Finset D) (x y : D → Bool) (j : D) : Fits (GuardList.fixed μ s x j (y j)) T :=
    Fits.ofBits (pin_scalar h.two h.weights s _ _ _)
  have hm (s : Finset D) (x y : D → Bool) :
      Fits (wordMass (A := fun _ : D => Bool) (GuardList.fixed μ s x) y) (T * Fintype.card D) := by
    have hp := cprodFin_fits (fun j : D => pure (GuardList.fixed μ s x j (y j))) univ
      (fun j _ => hw s x y j) (le_of_eq card_univ)
    rw [cprodFin_val] at hp; exact hp
  constructor
  · intro s x
    let v := Fintype.card D
    let c := T^80 + (3*v + 3 + Fintype.card K * (2*Fintype.card K+3) + v * ((3*v+4) + opB (T + T*v)))
    unfold cexact
    refine (ctotal_cost _ _ (c := 1 + sumB (Fintype.card (D → Bool)) c (T*v)) fun o => ?_).trans ?_
    · refine bind_add_le _ _ le_rfl ?_
      refine csumFin_cost _ _ (fun y _ => ?_) (fun y _ => ?_) (le_of_eq card_univ)
      · refine bind_add_le _ _ (canswer_cost h y) ?_
        refine bind_add_le _ _ le_rfl ?_
        split
        · exact cprodFin_cost _ _ (fun _ _ => by simp [v]) (fun j _ => hw s x y j)
            (Nat.le_add_right _ _) (Nat.le_add_left _ _) (le_of_eq card_univ)
        · exact Nat.zero_le _
      · simp only [bind_val]
        split
        · rw [cprodFin_val]; exact hm s x y
        · exact Fits.zero
    · exact enum_poly hu htu (h.cols.trans htu) (h.tests.trans htu) (h.labels.trans htu) hy
  · intro s x o
    rw [cexact_val]
    unfold exactLaw GuardList.atom
    refine (Fits.sum _ _ (n := T * Fintype.card D) fun y => ?_).mono ?_
    · split; exact hm s x y; exact Fits.zero
    · rw [card_univ]; exact Pw.bound1 U _ hu (by decide)

end
end ThresholdCounting.Gcost
