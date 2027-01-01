module

public import PachRefineResample
public import PachRefineChoose
public import PachRefinePayment
public import PachLightPayment

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Finset MeasureTheory WithLp Real
variable {d : ℕ} {Ω : Fin d → Type*} [∀ i, Fintype (Ω i)] {I : Type*} [Fintype I]
  {i : Fin d} {p : Ω i → ℝ} {v : ∀ l, Ω l → Fin d → ℝ}
  {a b α B H C U : ℝ} {Q : Set (ShiftSpace i)}
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [∀ i, Fintype (Ω i)] in
def matrix (v : ∀ l, Ω l → Fin d → ℝ) (J : (∀ l, Ω l)) := Matrix.of fun l => v l (J l)

lemma cofactor_charge (J : (∀ l, Ω l)) {ν : Ω i → ℝ} {X : Ω i → Fin d → ℝ} (m : LocalMask ν X C)
    (s : ℝ) (scale : ∀ j, v i j = s⁻¹ • X j) (j : Ω i) :
    m.w j*discr v (Function.update J i j) ≤
      √(C*∑ k, ν k*m.w k*(discr v (Function.update J i k))^2) := by
  let u := s⁻¹ • frameCofactor v i J
  have e (k : Ω i) : u ⬝ᵥ X k = (matrix v (Function.update J i k)).det := by
    unfold u matrix
    rw [dotProduct_comm,dotProduct_smul,← smul_dotProduct,← scale,dotProduct_frameCofactor_index]
  have h := m.linear j u
  simp only [discr,sq_abs]
  simp only [localEnergy,e,matrix] at h
  exact h

lemma original_fiber (J : (∀ l, Ω l)) (hp : ∀ j, 0 ≤ p j) (hα : 0 < α)
    (det : ∀ K, (matrix v K).det ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (box : ∀ z ∈ Q, lightBox i a b (lightPad i z)) (hq : IsCompact Q)
    {A : Set E} (compact : IsCompact A) (convex : Convex ℝ A) (zero : 0 ∈ A) :
    ∑ j, p j*(discr v (Function.update J i j)*preCost (matrix v (Function.update J i j))
      i (v i) p Q a b α A) ≤ (d:ℝ)*(α*volume.real A) := by
  have ne (j) : ((matrix v J).updateRow i (v i j)).det ≠ 0 := by
    rw [matrix,← light_matrix_update]; exact det _
  have h := light_fiber_bound (matrix v J) ne hp hα ha hb box hq.measurableSet compact convex zero 0
  simp only [discr,matrix,preCost,light_matrix_update]
  simpa only [Nat.add_zero,Nat.zero_add,pow_zero,pow_one,setIntegral_const,smul_eq_mul,mul_one,matrix] using h

lemma masked_fiber (J : (∀ l, Ω l)) {ρ : I → ℝ} {ν : I → Ω i → ℝ} {X : Ω i → Fin d → ℝ}
    (m : ∀ l, LocalMask (ν l) X C) (s : ℝ) (scale : ∀ j, v i j = s⁻¹ • X j)
    (pn : ∀ l, 0 ≤ ρ l) (total : ∑ l, ρ l = 1) (nn : ∀ l j, 0 ≤ ν l j)
    (hp : ∀ j, 0 ≤ p j) (hα : 0 < α) (det : ∀ K, (matrix v K).det ≠ 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (box : ∀ z ∈ Q, lightBox i a b (lightPad i z)) (hq : IsCompact Q)
    {A : I → Set E} (compact : ∀ l, IsCompact (A l)) (convex : ∀ l, Convex ℝ (A l)) (zero : ∀ l, 0 ∈ A l)
    (cn : 0 ≤ C) (bn : 0 ≤ B) (hn : 0 ≤ H) (density : ∀ l j, ν l j ≤ B*p j)
    (F : (∀ l, Ω l) → ℝ) (nf : ∀ K, 0 ≤ F K)
    (charge : ∀ K : (∀ l, Ω l), ∀ l, 0 < ν l (K i) → F K ≤ H*preCost (matrix v K) i (v i) p Q a b α (A l))
    (cost : ∀ l, 2*d*√C*B*H*((d:ℝ)*(α*volume.real (A l))) ≤ U) :
    let q := rowMix ρ ν (fun l => (m l).w)
    4*d*(∑ j, q j*(discr v (Function.update J i j)^2*F (Function.update J i j))) ≤
      U^2 + ∑ j, q j*discr v (Function.update J i j)^2 := by
  apply mix_payment pn total
  intro l
  refine local_payment hn bn (Nat.cast_nonneg _) cn hp (fun j => ((m l).box j).1) (nn l)
    (fun _ => abs_nonneg _) (fun _ => nf _) (fun _ => measureReal_nonneg)
    (original_fiber J hp hα det ha hb box hq (compact l) (convex l) (zero l)) (density l)
    ?_ (cofactor_charge J (m l) s scale) (cost l)
  intro j pos
  exact charge _ l (by rw [Function.update_self]; exact pos)

end PachSelection.Refine
