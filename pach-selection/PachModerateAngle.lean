module

public import PachStarIntegral
public import PachTriangleDerivative
public import PachAngleMinimum
public import PachGaussianDirection

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Real Finset FacetWeights
variable {ι : Type} [DecidableEq ι] {i j k l : ι}

/-- Add the triangle to the pure star, keeping the covariance positive
throughout the comparison segment. -/
theorem adverse_deficit (hP : Plackett ι) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hl : l ∉ ({i,j,k} : Finset ι)) {m a b c d : ℝ} (hm : 0.051 ≤ m) (hm' : m ≤ 0.275)
    (ha : 0 ≤ a) (ha' : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m) (hs : b+c+d = 0) :
    0.0433 < deficit (probability {i,j,k,l} (adverse i j k l m a b c d)) := by
  let I : Finset ι := {i,j,k,l}
  let A := adverse i j k l 0 0 b c d
  let B := adverse i j k l m a b c d
  have hA : Positive I A := adverse_positive hij hki hkj hl hm' (by linarith) le_rfl le_rfl hb hc hd hs
  have hB : Positive I B := adverse_positive hij hki hkj hl hm' le_rfl ha ha' hb hc hd hs
  have ha₁ (p q : ι) : A p q = A q p := adverse_symm _ _ _ _ _ _ _ _ _ p q
  have hb₁ (p q : ι) : B p q = B q p := adverse_symm _ _ _ _ _ _ _ _ _ p q
  have hd₁ (p : ι) : A p p = B p p := by simp [A,B,adverse]
  obtain ⟨hli,hlj,hlk⟩ := (show l ≠ i ∧ l ≠ j ∧ l ≠ k by
    simpa only [mem_insert,mem_singleton,not_or] using hl)
  have hcard : I.card = 4 := by simp [I,hij,hki.symm,hkj.symm,hli.symm,hlj.symm,hlk.symm]
  rw [← dropAt_eq hcard]
  refine moderate_integral hP hA hB (fun p _ => hd₁ p) hm hm'
    (star_integral hP hij hki hkj hl rfl hm' hb hc hd hs) ?_
  intro t ht
  let C := segment A B t
  have hC : Positive I C := positive_segment_closed hA hB ht
  have hsym (p q : ι) : C p q = C q p := by unfold C segment; rw [ha₁ p q,hb₁ p q]
  have hdg (p : ι) : C p p = 1 := by simp [C,segment,A,B,adverse]
  have start : A i j = -0 ∧ A i k = -0 ∧ A j k = 0 ∧ A i l = -b ∧ A j l = -c ∧ A k l = -d :=
    adverse_entries hij hki hkj hl 0 0 b c d
  have finish : B i j = -m ∧ B i k = -a ∧ B j k = a ∧ B i l = -b ∧ B j l = -c ∧ B k l = -d :=
    adverse_entries hij hki hkj hl m a b c d
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆⟩ := start
  obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆⟩ := finish
  have h₁ : C i j = -(t*m) := by rw [show C = segment A B t from rfl,segment,a₁,b₁]; ring
  have h₂ : C i k = -(t*a) := by rw [show C = segment A B t from rfl,segment,a₂,b₂]; ring
  have h₃ : C j k = t*a := by rw [show C = segment A B t from rfl,segment,a₃,b₃]; ring
  have h₄ : C i l = -b := by rw [show C = segment A B t from rfl,segment,a₄,b₄]; ring
  have h₅ : C j l = -c := by rw [show C = segment A B t from rfl,segment,a₅,b₅]; ring
  have h₆ : C k l = -d := by rw [show C = segment A B t from rfl,segment,a₆,b₆]; ring
  have h := triangle_derivative hP hC hcard (i := i) (j := j) (k := k) (l := l)
    (by simp [I]) (by simp [I]) (by simp [I]) (by simp [I]) hij hki.symm hli.symm hkj.symm
    hlj.symm hlk.symm (by linarith : 0 < m) hm' ha ha' hb hc hd hs ht hsym hdg h₁ h₂ h₃ h₄ h₅ h₆
  rw [edgeSum_four hij hki hkj hl rfl ha₁ hb₁ hsym hd₁,a₁,a₂,a₃,a₄,a₅,a₆,b₁,b₂,b₃,b₄,b₅,b₆]
  exact h.trans_eq (by ring)

end PachSelection.Orthant

namespace PachSelection.FacetSimplex
open Real Orthant FacetWeights
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

/-- Theorem 13 at `q=4`, moderate maximizing pair. -/
theorem four_moderate (hP : Plackett ι) (hN : 140 ≤ n+2) (hm : 0.051 ≤ T.weights.M)
    (hm' : T.weights.M ≤ 0.275) :
    ∃ J : Finset ι, J.card = 4 ∧ 0.0001 < 8*π*(regularAngle J - T.directionAngle J) := by
  obtain ⟨i,j,k,l,a,b,c,d,hij,hki,hkj,hl,ha,ha',hb,hc,hd,hs,hcmp⟩ :=
    T.moderate_reduction hP (by omega) hm'
  have h := adverse_deficit hP hij hki hkj hl hm hm' ha ha' hb hc hd hs
  obtain ⟨hli,hlj,hlk⟩ := (show l ≠ i ∧ l ≠ j ∧ l ≠ k by
    simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using hl)
  have hcard : ({i,j,k,l} : Finset ι).card = 4 := by
    simp [hij,hki.symm,hkj.symm,hli.symm,hlj.symm,hlk.symm]
  refine ⟨_,hcard,?_⟩
  rw [T.directionAngle_eq _ (by omega),T.internalAngle_eq]
  have hr := regular_deficit hP hN hcard
  unfold deficit at h hr
  linarith only [hr,h,mul_le_mul_of_nonneg_left hcmp pi_pos.le]

theorem minimum_four_moderate (hP : Plackett ι) (hN : 140 ≤ n+2) (hm : 0.051 ≤ T.weights.M)
    (hm' : T.weights.M ≤ 0.275) :
    T.minimumAngle (q := 4) (by omega) < benchmark (q := 4) (n := n) (by omega) := by
  obtain ⟨I,hc,he⟩ := T.four_moderate hP hN hm hm'
  rw [T.directionAngle_eq _ (by omega)] at he
  rw [benchmark_eq _ hc]
  apply (T.minimum_le _ hc).trans_lt
  exact sub_pos.mp (pos_of_mul_pos_right (lt_trans (by norm_num) he) (by positivity))

end PachSelection.FacetSimplex
