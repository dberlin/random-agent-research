module

public import LegalScale

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded
open LegalProduct Spectral Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

private lemma trade {a b D : ℕ} (fallback : a ≤ D)
    (large : ∀ n : ℕ, 0 < n → 3^12*(16384*n-1) < b → a ≤ 3^4*(D/n)) :
    a*b ≤ (3^4*32768*3^12)*D := by
  by_cases hb : b = 0
  · simp [hb]
  let r := (b-1)/3^12+1
  have bound : b ≤ 3^12*r := by unfold r; norm_num; omega
  have stage : a*r ≤ (3^4*32768)*D := by
    by_cases h : 16384 ≤ r
    · let n := r/16384
      have hn : 0 < n := by unfold n; omega
      have hsmall : 3^12*(16384*n-1) < b := by unfold n r; norm_num; omega
      calc
        _ ≤ 3^4*(D/n)*(32768*n) := Nat.mul_le_mul (large n hn hsmall) (by unfold n; omega)
        _ = (3^4*32768)*(D/n*n) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self D n)
    · rw [mul_comm _ D]
      exact Nat.mul_le_mul fallback (by norm_num; omega)
  calc
    _ ≤ a*(3^12*r) := Nat.mul_le_mul_left _ bound
    _ = a*r*3^12 := by ring
    _ ≤ _ := by rw [Nat.mul_right_comm (3^4*32768) (3^12)]; exact Nat.mul_le_mul_right _ stage

/-- Hard direction of Proposition 14(3). This also allows a constant
    outer function, and requires no global boundedness on illegal blocks. -/
theorem total_outer_lower {f : Promise (Cube I)} (total : ∀ z, ∃ w, f z = some w)
    {g : Promise (Cube J)} (ng : Nonconstant g) :
    udeg (ordinary I) f (1/3) * udeg (ordinary J) g (1/3) ≤
      (3^4*(3^4*32768*3^12)) * udeg (blocks fun _ : I => J) (composition f fun _ => g) (1/3) := by
  have h := trade (b:=degree (code g) (symbol g)) (outer_lower f g ng (by norm_num : (0:ℝ) ≤ 1/3))
    (fun n hn hr => by
      obtain ⟨P⟩ := pair (code g) (symbol g) (show 0 < 16384*n by omega) hr
      obtain ⟨p,hp⟩ := udeg_spec (blocks fun _ : I => J) (composition f fun _ => g)
        (show (0:ℝ) ≤ 1/3 by norm_num)
      exact at_scale total P hp hn le_rfl)
  refine (Nat.mul_le_mul_left _ (alphabet_bound g)).trans ?_
  rw [← mul_assoc, mul_comm _ (3^4),mul_assoc, mul_assoc]
  exact Nat.mul_le_mul_left _ h

/-- A single pair of absolute constants works across both arities,
    all total outer maps and every nonconstant partial inner map. -/
theorem total_outer_product : ∃ L U : ℕ, 0 < L ∧ 0 < U ∧
    ∀ (I J : Type) [Fintype I] [Fintype J] (f : Promise (Cube I)) (g : Promise (Cube J)),
      (∀ z, ∃ w, f z = some w) → Nonconstant g →
      let A := udeg (ordinary I) f (1/3) * udeg (ordinary J) g (1/3)
      let D := udeg (blocks fun _ : I => J) (composition f fun _ => g) (1/3)
      A ≤ L * D ∧ D ≤ U * A := by
  obtain ⟨U,hu,h⟩ := unbounded_upper
  refine ⟨3^4*(3^4*32768*3^12),U,by positivity,hu,?_⟩
  intro I J i j f g total ng A D
  refine ⟨total_outer_lower total ng,?_⟩
  have e := h I (fun _ => J) f (fun _ => g)
  unfold A
  rw [← mul_assoc U]
  exact e.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (total_bound total))
    (Finset.sup_le_iff.mpr fun _ _ => le_rfl))

end PartialComposition.Unbounded
