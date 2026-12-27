module

public import TransportPin
public import TransportLaw

@[expose] public section
noncomputable section
namespace TransportPin
open Finset JumpCharge SignedPairing SpectralThinning TransportLaw Function
open scoped BigOperators

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {P : Cube I → E} {d : ℕ}

private theorem fair_sign (i : I) (g : Bool → ℝ) :
    (𝔼 z : Cube I, g (z i)) = (g true + g false) / 2 := by
  have e := expect_toggle i (fun z => g (z i))
  have h (z : Cube I) : g (toggle i z i) + g (z i) = g true + g false := by
    cases hz : z i <;> simp [toggle, hz, add_comm]
  have he := expect_congr (s := univ) rfl (fun z _ => h z)
  rw [expect_add_distrib, e, expect_const univ_nonempty] at he
  linarith

def tilted (P : Cube I → E) (f : Test I) (i : I) (x : State I) :=
  𝔼 z, density univ (spectrum P x) {i} z * f (pin x {i} z)

def correction (P : Cube I → E) (f : Test I) (x : State I) :=
  ∑ i, bias P i x * contrast i f x

/-- The signed correction uses the mass contrast of the original polynomial,
not that of an auxiliary score. A zero parent mass selects fair pins. -/
theorem tilted_live (hp : Poly univ d P) (f : Test I) (i : I) (x : State I) (hi : x i = none) :
    tilted P f i x = fair f i x + bias P i x * contrast i f x := by
  let w (s : Bool) := if SignedPairing.mass P x = 0 then (1 : ℝ) else
    SignedPairing.mass P (update x i (some s)) / SignedPairing.mass P x
  have hw (z : Cube I) : density univ (spectrum P x) {i} z = w (z i) := by
    rw [density_pin hp, pin_single, ite_eq_left hi]
  have hn : (w true + w false) / 2 = 1 := by
    rw [← fair_sign i, ← density_mean univ (spectrum P x) {i}]
    exact expect_congr rfl fun z _ => (hw z).symm
  have hb : bias P i x = (w true - w false) / 2 := by
    unfold bias contrast w
    by_cases hz : SignedPairing.mass P x = 0
    · simp [hi, hz]
    simp only [ite_eq_left hi, ite_eq_right hz]
    ring
  unfold tilted
  simp only [hw, pin_single, ite_eq_left hi]
  rw [fair_sign i (fun s => w s * f (update x i (some s))), hb, contrast]
  have he := congrArg (· * fair f i x) hn
  unfold fair at he ⊢
  linarith only [he]

theorem tilted_sum (hp : Poly univ d P) (f : Test I) (x : State I) :
    (∑ i, (f x - tilted P f i x)) = generator f x - correction P f x := by
  unfold generator correction sites
  rw [sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : x i = none
  · rw [ite_eq_left hi, tilted_live hp f i x hi, sub_add_eq_sub_sub]
  · simp only [tilted, pin_single, ite_eq_right hi, ← expect_mul, density_mean,
      one_mul, bias, zero_mul, sub_self]

theorem first_generator (hp : Poly univ d P) (x : State I) :
    test P (first d) x = generator (test P (first d)) x - correction P (test P (first d)) x := by
  rw [← tilted_sum hp]
  simp only [tilted, test_pin hp, test_score hp]
  exact (singleton_J univ (spectrum P x) d).symm

theorem smooth_generator (hp : Poly univ d P) {v : ℝ} (hv : 0 ≤ v) (x : State I) :
    v * deriv (fun t => smoothed P t x) v ≤
      generator (smoothed P v) x - correction P (smoothed P v) x := by
  rw [← tilted_sum hp]
  simp only [tilted, smoothed, test_pin hp, test_score hp]
  exact singleton_transport univ (spectrum P x) hv

def J (P : Cube I → E) (d : ℕ) (a : ℝ) := mean a (test P (first d))

def U (P : Cube I → E) (a v : ℝ) := mean a (smoothed P v)

theorem first_rate (hp : Poly univ d P) (a : ℝ) :
    a * deriv (J P d) a = J P d a + mean a (correction P (test P (first d))) := by
  unfold J
  rw [generator_eq]
  have he : generator (test P (first d)) = fun x =>
      test P (first d) x + correction P (test P (first d)) x := by
    funext x
    exact (eq_sub_iff_add_eq.mp (first_generator hp x)).symm
  rw [he]
  simp only [mean, mul_add, sum_add_distrib]

theorem smooth_rate (hp : Poly univ d P) {a v : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hv : 0 ≤ v) :
    mean a (fun x => v * deriv (fun t => smoothed P t x) v) + mean a (correction P (smoothed P v)) ≤
      a * deriv (fun t => U P t v) a := by
  have h := TransportLaw.mono ha ha' (fun x => smooth_generator hp hv x)
  unfold U
  rw [generator_eq]
  simp only [mean, mul_sub, sum_sub_distrib] at h ⊢
  exact le_sub_iff_add_le.mp h

end TransportPin

#print axioms TransportPin.first_rate
#print axioms TransportPin.smooth_rate
