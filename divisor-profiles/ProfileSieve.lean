module
public import LiftedTrace
public import TwoWindowsSieve
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace DivisorProfiles
open GrowingBudget GrowingBudget.FreqModel Finset
open scoped ComplexConjugate

def wave (A : Finset ℕ) (s : ℕ) (x : ℚ) :=
  ∑ a ∈ A, phase (a * (2^s * (x:ℝ)))

theorem grid (p : ℕ) (hp : 0 < p) (a b : ℕ) :
    (∑ j ∈ range p, phase (a * ((j:ℝ)/p)) * star (phase (b * ((j:ℝ)/p)))) =
      if a % p = b % p then (p : ℂ) else 0 := by
  have hle : b ≤ a + b*p := by nlinarith
  have eq (j : ℕ) : phase (a * ((j:ℝ)/p)) * star (phase (b * ((j:ℝ)/p))) =
      phase (((a+b*p-b : ℕ) : ℝ) * ((j:ℝ)/p)) := by
    rw [← phase_sub, Nat.cast_sub hle]
    push_cast
    rw [show ((a:ℝ)+b*p-b)*(j/p) = (a*((j:ℝ)/p)-b*((j:ℝ)/p)) +
      ((b*j:ℕ):ℝ) by push_cast; field_simp; ring, phase_add, phase_nat, mul_one]
  have hiff : p ∣ a+b*p-b ↔ a % p = b % p := by
    rw [← Nat.modEq_iff_dvd' hle]
    change b % p = (a+b*p) % p ↔ _
    rw [Nat.add_mul_mod_self_right, eq_comm]
  simp only [eq, ortho hp, hiff]

private theorem grid_mass (p : ℕ) (hp : 0 < p) (T : Finset ℕ) (ht : T ⊆ range p) :
    (∑ k ∈ range p, ‖wave T 0 (k/(p:ℚ))‖^2) = (T.card:ℝ) * p := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj',wave,map_sum,
    Rat.cast_div,Rat.cast_natCast,pow_zero,one_mul,Finset.sum_mul_sum]
  rw [sum_comm]
  have one (a : ℕ) (ha : a ∈ T) : (∑ k ∈ range p, ∑ b ∈ T,
      phase (a * ((k:ℝ)/p)) * conj (phase (b * ((k:ℝ)/p)))) = (p:ℂ) := by
    rw [sum_comm]
    simp only [show ∀ z : ℂ, conj z = star z from fun _ => rfl,grid p hp]
    rw [sum_eq_single_of_mem a ha,ite_eq_left rfl]
    intro b hb ne
    rw [Nat.mod_eq_of_lt (mem_range.mp (ht ha)),Nat.mod_eq_of_lt (mem_range.mp (ht hb)),
      ite_eq_right (Ne.symm ne)]
  rw [sum_congr rfl one]; simp

/-- The nonzero frequencies alone must cancel the whole zero frequency
when a row and a collection of base residues avoid the same prime. -/
private theorem cross (p j : ℕ) (hp : 0 < p) (T A : Finset ℕ)
    (avoid : ∀ b ∈ T, ∀ a ∈ A, ¬p ∣ b + 2^j*a) :
    (∑ k ∈ Ico 1 p, wave T 0 (k/(p:ℚ)) * wave A j (k/(p:ℚ))) =
      -((T.card:ℂ) * A.card) := by
  have hz : (∑ k ∈ range p, wave T 0 (k/(p:ℚ)) * wave A j (k/(p:ℚ))) = 0 := by
    simp only [wave,Finset.sum_mul_sum,Rat.cast_div,Rat.cast_natCast,pow_zero,one_mul]
    rw [sum_comm]
    apply sum_eq_zero; intro b hb
    rw [sum_comm]
    apply sum_eq_zero; intro a ha
    have e (k : ℕ) : phase (b*((k:ℝ)/p)) * phase (a*(2^j*((k:ℝ)/p))) =
        phase (((b+2^j*a:ℕ):ℝ)*(k/p)) := by rw [← phase_add]; push_cast; congr 1; ring
    simp only [e,ortho hp,ite_eq_right (avoid b hb a ha)]
  rw [← sum_range_add_sum_Ico _ hp,sum_range_one] at hz
  rw [eq_neg_iff_add_eq_zero,add_comm]
  simpa [wave] using hz

private theorem missing_bound (p j : ℕ) (hp : 0 < p) (T A : Finset ℕ) (ht : T ⊆ range p)
    (avoid : ∀ b ∈ T, ∀ a ∈ A, ¬p ∣ b + 2^j*a) :
    (T.card:ℝ) * (A.card:ℝ)^2 ≤ (p:ℝ) * ∑ k ∈ Ico 1 p, ‖wave A j (k/(p:ℚ))‖^2 := by
  rcases Nat.eq_zero_or_pos T.card with h0|h0
  · rw [h0,Nat.cast_zero,zero_mul]; positivity
  let u (k : ℕ) := wave T 0 (k/(p:ℚ))
  let v (k : ℕ) := wave A j (k/(p:ℚ))
  have cs := sum_mul_sq_le_sq_mul_sq (Ico 1 p) (fun k => ‖u k‖) (fun k => ‖v k‖)
  have h := norm_sum_le (Ico 1 p) (fun k => wave T 0 (k/(p:ℚ)) * wave A j (k/(p:ℚ)))
  rw [cross p j hp T A avoid,norm_neg,norm_mul,Complex.norm_natCast,Complex.norm_natCast] at h
  simp only [norm_mul] at h
  have up : ∑ k ∈ Ico 1 p, ‖u k‖^2 ≤ (T.card:ℝ) * p := by
    rw [← grid_mass p hp T ht]
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
      (fun _ _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < (T.card:ℝ) by positivity)
  rw [← mul_assoc,← sq,← mul_pow,← mul_assoc]
  exact (pow_le_pow_left₀ (by positivity) h 2).trans
    (cs.trans (mul_le_mul_of_nonneg_right up (by positivity)))

private def fractions (p : ℕ) := (Ico 1 p).image (fun k : ℕ => k / (p:ℚ))

private theorem reduced {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : x ∈ fractions p) :
    0 ≤ x ∧ x < 1 ∧ x.den = p := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  have h := hp.pos
  have copr := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hl hu)).symm
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast hu),?_⟩
  simpa using Rat.den_div_eq_of_coprime (a := k) (b := p) (by omega) (by simpa using copr)

def residues (C : Finset ℕ) (p : ℕ) := C.image (· % p)

theorem profile_sieve {d j : ℕ} {A C P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p ∧ p ≤ 2^d) (hA : A ⊆ range (2^(2*d)))
    (avoid : ∀ p ∈ P, ∀ c ∈ C, ∀ a ∈ A, ¬p ∣ c + 2^j*a) :
    (∑ p ∈ P, (residues C p).card) * A.card ≤ 16 * 2^d * 2^(2*d) := by
  rcases Nat.eq_zero_or_pos A.card with hz|ha
  · simp [hz]
  have hs : ∀ x ∈ P.biUnion fractions, 0 ≤ x ∧ x < 1 ∧ Odd x.den ∧ x.den ≤ 2^d := by
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hl,hu,he⟩ := reduced (hP p hp).1 hx
    rw [he]; exact ⟨hl,hu,(hP p hp).2⟩
  have dis : Set.PairwiseDisjoint (↑P) fractions := by
    intro p hp q hq ne
    exact disjoint_left.mpr fun _ hx hy => ne
      ((reduced (hP p hp).1 hx).2.2.symm.trans (reduced (hP q hq).1 hy).2.2)
  have bound : ((∑ p ∈ P, ((residues C p).card:ℝ)) * (A.card:ℝ)^2) ≤
      2^d * (16 * (2:ℝ)^(2*d) * A.card) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Windows.large_sieve hs j A hA) (by positivity))
    rw [sum_biUnion dis,mul_sum,sum_mul]
    apply sum_le_sum; intro p hp
    have pos := (hP p hp).1.pos
    have ht : residues C p ⊆ range p := by
      intro b hb; obtain ⟨c,_,rfl⟩ := mem_image.mp hb; exact mem_range.mpr (Nat.mod_lt c pos)
    have av (b) (hb : b ∈ residues C p) (a) (ha : a ∈ A) : ¬p ∣ b + 2^j*a := by
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
      simpa [Nat.dvd_iff_mod_eq_zero,Nat.add_mod] using avoid p hp c hc a ha
    have inj : Function.Injective (fun k : ℕ => k/(p:ℚ)) := by
      intro a b h
      exact_mod_cast (div_left_inj' (by positivity : (p:ℚ) ≠ 0)).mp h
    rw [fractions,sum_image inj.injOn]
    exact (missing_bound p j pos _ A ht av).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (hP p hp).2.2) (by positivity))
  have done : (∑ p ∈ P, ((residues C p).card:ℝ)) * A.card ≤ 16 * (2:ℝ)^d * 2^(2*d) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (A.card:ℝ))
    linarith only [bound]
  exact_mod_cast done

#print axioms profile_sieve
end DivisorProfiles
