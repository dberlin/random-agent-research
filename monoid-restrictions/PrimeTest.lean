module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

@[expose] public section
namespace MonoidRestrictions

/-- A nonconstant test on a finite simple group detects a right translation of
any prescribed prime order dividing the group order. -/
theorem primeTest {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card G) (f : G → Bool)
    (hf : ∃ x y, f x ≠ f y) : ∃ g z, orderOf z = p ∧ f g ≠ f (g * z) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hd
  by_contra h
  let periods : Subgroup G := {
    carrier := {a | ∀ g, f g = f (g * a)}
    one_mem' := fun g => by rw [mul_one]
    mul_mem' := fun {a b} ha hb g => by rw [← mul_assoc, ← hb (g * a), ← ha g]
    inv_mem' := fun {a} ha g => by simpa using (ha (g * a⁻¹)).symm }
  -- All conjugates of z have order p, so z lies in the normal core of the periods.
  have hz' : z ∈ periods.normalCore := by
    intro b g
    by_contra ne
    exact h ⟨g, b * z * b⁻¹, ((MulAut.conj b).orderOf_eq z).trans hz, ne⟩
  rcases Subgroup.Normal.eq_bot_or_eq_top periods.normalCore with bot | top
  · rw [bot, Subgroup.mem_bot] at hz'
    exact hp.ne_one (hz.symm.trans (hz' ▸ orderOf_one))
  · obtain ⟨x, y, hxy⟩ := hf
    have hmem : x⁻¹ * y ∈ periods := periods.normalCore_le (by rw [top]; exact Subgroup.mem_top _)
    exact hxy (by simpa using hmem x)

/-- The order-five test for the alternating group on five letters. -/
theorem primeTestA5 (f : alternatingGroup (Fin 5) → Bool) (hf : ∃ x y, f x ≠ f y) :
    ∃ g z, orderOf z = 5 ∧ f g ≠ f (g * z) := by
  let : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  apply primeTest (by decide) _ f hf
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

end MonoidRestrictions
