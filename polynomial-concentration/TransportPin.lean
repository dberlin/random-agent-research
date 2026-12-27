module

public import SpectralThinning
public import SignedPairing

@[expose] public section
noncomputable section
namespace TransportPin
open Finset JumpCharge SignedPairing SpectralThinning
open scoped BigOperators RealInnerProductSpace

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {P : Cube I → E} {d : ℕ}

/-- A coefficient always uses the full uniform cube, even if some signs are ignored. -/
def coeff (P : Cube I → E) (S : Finset I) : E :=
  (Fintype.card (Cube I) : ℝ)⁻¹ • ∑ z, walsh S z • P z

def spectrum (P : Cube I → E) (x : State I) := coeff (fun z => P (fill x z))

def test (P : Cube I → E) (k : ℕ → ℝ) (x : State I) :=
  raw univ (SpectralThinning.energy (spectrum P x)) k / SignedPairing.mass P x

def smoothed (P : Cube I → E) (v : ℝ) (x : State I) := smooth (test P (gen v) x)

/-- Keep earlier pins, and impose `z` on the still live sites in `B`. -/
def pin (x : State I) (B : Finset I) (z : Cube I) : State I :=
  fun i => if x i = none ∧ i ∈ B then some (z i) else x i

theorem coeff_inner (P : Cube I → E) (S : Finset I) (a : E) :
    ⟪coeff P S, a⟫ = 𝔼 z, walsh S z * ⟪P z, a⟫ := by
  rw [expect_eq_sum_div_card, card_univ, div_eq_inv_mul]
  simp only [coeff, real_inner_smul_left, sum_inner]

theorem coeff_term (T S : Finset I) (a : E) :
    coeff (fun z => walsh T z • a) S = if S = T then a else 0 := by
  simp only [coeff, smul_smul, ← sum_smul]
  have h := walsh_pair S T
  rw [expect_eq_sum_div_card, card_univ, div_eq_inv_mul] at h
  rw [h]
  split <;> simp

theorem coeff_add (P Q : Cube I → E) (S : Finset I) :
    coeff (fun z => P z + Q z) S = coeff P S + coeff Q S := by
  simp only [coeff, smul_add, sum_add_distrib]

theorem expansion (hp : Poly univ d P) (z : Cube I) :
    (∑ S, walsh S z • coeff P S) = P z := by
  induction hp with
  | term T _ _ a => simp [coeff_term, smul_ite]
  | add _ _ ih jh => simp only [coeff_add, smul_add, sum_add_distrib, ih, jh]

theorem coeff_degree (hp : Poly univ d P) (S : Finset I) (hS : d < S.card) : coeff P S = 0 := by
  induction hp with
  | term T _ ht a => rw [coeff_term, ite_eq_right (by rintro rfl; omega)]
  | add _ _ ih jh => rw [coeff_add, ih, jh, add_zero]

theorem parseval (hp : Poly univ d P) :
    SpectralThinning.mass univ (SpectralThinning.energy (coeff P)) = 𝔼 z, ‖P z‖ ^ 2 := by
  simp only [SpectralThinning.mass, powerset_univ, SpectralThinning.energy,
    ← real_inner_self_eq_norm_sq, coeff_inner P, ← expect_sum_comm]
  apply expect_congr rfl
  intro z _
  conv_rhs => rhs; rw [← expansion hp z]
  simp only [inner_sum, real_inner_smul_right]

theorem spectrum_mass (hp : Poly univ d P) (x : State I) :
    SpectralThinning.mass univ (SpectralThinning.energy (spectrum P x)) = SignedPairing.mass P x :=
  parseval (poly_fill hp x)

theorem test_score (hp : Poly univ d P) (k : ℕ → ℝ) (x : State I) :
    test P k x = score univ (SpectralThinning.energy (spectrum P x)) k := by
  rw [score, spectrum_mass hp, test]

omit [Fintype I] in
theorem pin_fill (x : State I) (B : Finset I) (z w : Cube I) :
    fill (pin x B z) w = fill x (overwrite w B z) := by
  funext i
  cases hx : x i <;> by_cases hi : i ∈ B <;> simp [pin, fill, overwrite, hx, hi]

omit [Fintype I] in
theorem pin_single (x : State I) (i : I) (z : Cube I) :
    pin x {i} z = if x i = none then Function.update x i (some (z i)) else x := by
  funext j
  by_cases hj : j = i <;> by_cases hx : x i = none <;> simp [pin, hj, hx]

omit [Fintype I] in
private theorem walsh_overwrite (R B : Finset I) (w z : Cube I) :
    walsh R (overwrite w B z) = walsh (R \ B) w * walsh (R ∩ B) z := by
  unfold walsh
  conv_lhs => rw [← sdiff_union_inter R B, prod_union (by
    exact disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp hi).2 (mem_inter.mp hi').2)]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [overwrite, (mem_sdiff.mp hi).2]
  · exact prod_congr rfl fun i hi => by simp [overwrite, (mem_inter.mp hi).2]

private theorem coeff_sum (f : Finset I → Cube I → E) (S : Finset I) :
    coeff (fun w => ∑ R, f R w) S = ∑ R, coeff (f R) S := by
  unfold coeff
  simp only [smul_sum]
  rw [sum_comm]

/-- Restricting the polynomial and then taking a coefficient gives exactly the
fiber sum over the old coefficients, without a nonzero-mass assumption. -/
theorem coeff_overwrite (hp : Poly univ d P) (B : Finset I) (z : Cube I) (S : Finset I) :
    coeff (fun w => P (overwrite w B z)) S = SpectralThinning.coeff univ (coeff P) B z S := by
  have he (w : Cube I) : P (overwrite w B z) =
      ∑ R, walsh (R \ B) w • (walsh (R ∩ B) z • coeff P R) := by
    simpa only [walsh_overwrite, mul_smul] using (expansion hp (overwrite w B z)).symm
  simp only [he, SpectralThinning.coeff, powerset_univ, sum_filter]
  rw [coeff_sum (fun R w => walsh (R \ B) w • (walsh (R ∩ B) z • coeff P R))]
  apply sum_congr rfl
  intro R _
  simp only [coeff_term, eq_comm]

/-- Successive pins compose for the actual conditional Walsh transform. -/
theorem spectrum_pin (hp : Poly univ d P) (x : State I) (B : Finset I) (z : Cube I) :
    spectrum P (pin x B z) = SpectralThinning.coeff univ (spectrum P x) B z := by
  funext S
  simp only [spectrum, pin_fill]
  exact coeff_overwrite (poly_fill hp x) B z S

theorem test_pin (hp : Poly univ d P) (k : ℕ → ℝ) (x : State I) (B : Finset I) (z : Cube I) :
    test P k (pin x B z) = live univ (spectrum P x) k B z := by
  rw [test_score hp, spectrum_pin hp, live]

theorem density_pin (hp : Poly univ d P) (x : State I) (B : Finset I) (z : Cube I) :
    density univ (spectrum P x) B z = if SignedPairing.mass P x = 0 then 1
      else SignedPairing.mass P (pin x B z) / SignedPairing.mass P x := by
  rw [density, ← spectrum_pin hp, spectrum_mass hp, spectrum_mass hp]

end TransportPin

#print axioms TransportPin.spectrum_pin
#print axioms TransportPin.spectrum_mass
