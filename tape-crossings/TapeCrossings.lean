import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Finite part of the one-tape bound. A transcript supplies two local lists;
which list accounts for a product need not be determined by the transcript. -/
namespace TapeCrossings
open Finset

variable {p q q' R B U X H K L : ℕ}

/-- The same high word and the same low-word bucket identify the product. -/
theorem high_unique (hB : 0 < B) (hp : B ≤ p)
    (hx : p*q / R = p*q' / R) (hy : p*q % R / B = p*q' % R / B) : q = q' := by
  have h₁ := Nat.div_add_mod (p*q) R
  have h₂ := Nat.div_add_mod (p*q') R
  have h₃ := Nat.div_add_mod (p*q % R) B
  have h₄ := Nat.div_add_mod (p*q' % R) B
  rw [hx] at h₁
  rw [hy] at h₃
  have := Nat.mod_lt (p*q % R) hB
  have := Nat.mod_lt (p*q' % R) hB
  rcases lt_trichotomy q q' with lt | eq | gt
  · have gap := Nat.mul_le_mul_left p (show q + 1 ≤ q' from lt)
    rw [Nat.mul_add, Nat.mul_one] at gap
    omega
  · exact eq
  · have gap := Nat.mul_le_mul_left p (show q' + 1 ≤ q from gt)
    rw [Nat.mul_add, Nat.mul_one] at gap
    omega

/-- The low word fixes the cofactor modulo R; the bucket fixes the quotient. -/
theorem low_unique (hp : Nat.Coprime p R)
    (hy : p*q % R = p*q' % R) (hb : q / R = q' / R) : q = q' := by
  have hr : q % R = q' % R := Nat.ModEq.cancel_left_of_coprime hp.symm.gcd_eq_one
    (show p*q ≡ p*q' [MOD R] from hy)
  have h := Nat.div_add_mod q R
  rw [hr, hb, Nat.div_add_mod] at h
  exact h.symm

def high (R U x p : ℕ) := ((range U).filter fun q => p*q / R = x).image (p * ·)
def low (R U y p : ℕ) := ((range U).filter fun q => p*q % R = y).image (p * ·)

theorem high_count (hB : 0 < B) (hp : B ≤ p) (hr : 0 < R) (hH : R ≤ H * B)
    (x : ℕ) : (high R U x p).card ≤ H := by
  refine card_image_le.trans ?_
  let s := (range U).filter fun q => p*q / R = x
  suffices s.card ≤ (range H).card by simpa using this
  apply card_le_card_of_injOn (fun q => p*q % R / B)
  · intro q _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hB).mpr ((Nat.mod_lt _ hr).trans_le hH))
  · intro q hq q' hq' hb
    exact high_unique hB hp (((mem_filter.mp hq).2).trans (mem_filter.mp hq').2.symm) hb

theorem low_count (hp : Nat.Coprime p R) (hr : 0 < R) (hK : U ≤ K * R)
    (y : ℕ) : (low R U y p).card ≤ K := by
  refine card_image_le.trans ?_
  let s := (range U).filter fun q => p*q % R = y
  suffices s.card ≤ (range K).card by simpa using this
  apply card_le_card_of_injOn (fun q => q / R)
  · intro q hq
    have hqU := mem_range.mp (mem_filter.mp hq).1
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hr).mpr (hqU.trans_le hK))
  · intro q hq q' hq' hb
    exact low_unique hp (((mem_filter.mp hq).2).trans (mem_filter.mp hq').2.symm) hb

private theorem union_bound {ι : Type} (s : Finset ι) (f : ι → Finset ℕ) (a : ℕ)
    (hf : ∀ i ∈ s, (f i).card ≤ a) : (s.biUnion f).card ≤ s.card * a := by
  refine card_biUnion_le.trans ?_
  simpa using sum_le_card_nsmul s (fun i => (f i).card) a hf

/-- Lemma 2, with X high words, R low words, and integer upper bounds H,K
for the two bucket counts. No consistency between the two lists is required. -/
theorem two_lists {ι : Type} (T : Finset ι) (S : Finset ℕ)
    (A D : ι → ℕ → Finset ℕ) (hB : 0 < B) (hr : 0 < R)
    (hH : R ≤ H * B) (hK : U ≤ K * R)
    (ha : ∀ t ∈ T, ∀ x < X, (A t x).card ≤ L ∧ ∀ p ∈ A t x, B ≤ p)
    (hd : ∀ t ∈ T, ∀ y < R, (D t y).card ≤ L ∧ ∀ p ∈ D t y, Nat.Coprime p R)
    (cover : ∀ N ∈ S, ∃ t ∈ T, ∃ p q : ℕ, N = p*q ∧ q < U ∧
      ((N / R < X ∧ p ∈ A t (N / R)) ∨ p ∈ D t (N % R))) :
    S.card ≤ T.card * L * (X * H + R * K) := by
  let highSide := fun t => (range X).biUnion fun x => (A t x).biUnion (high R U x)
  let lowSide := fun t => (range R).biUnion fun y => (D t y).biUnion (low R U y)
  have sub : S ⊆ T.biUnion (fun t => highSide t ∪ lowSide t) := by
    intro N hN
    obtain ⟨t, ht, p, q, rfl, hq, h⟩ := cover N hN
    refine mem_biUnion.mpr ⟨t, ht, mem_union.mpr ?_⟩
    rcases h with ⟨hx, hp⟩ | hp
    · exact Or.inl (mem_biUnion.mpr ⟨_, mem_range.mpr hx, mem_biUnion.mpr ⟨p, hp,
        mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_range.mpr hq, rfl⟩, rfl⟩⟩⟩)
    · exact Or.inr (mem_biUnion.mpr ⟨_, mem_range.mpr (Nat.mod_lt (p*q) hr),
        mem_biUnion.mpr ⟨p, hp, mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_range.mpr hq, rfl⟩, rfl⟩⟩⟩)
  refine (card_le_card sub).trans ?_
  rw [show T.card * L * (X * H + R * K) = T.card * (X * (L * H) + R * (L * K)) by ring]
  apply union_bound
  intro t ht
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · unfold highSide
    conv_rhs => lhs; rw [← card_range X]
    apply union_bound
    intro x hx
    obtain ⟨sz, valid⟩ := ha t ht x (mem_range.mp hx)
    exact (union_bound _ _ H (fun p hp => high_count hB (valid p hp) hr hH x)).trans
      (Nat.mul_le_mul_right H sz)
  · unfold lowSide
    conv_rhs => lhs; rw [← card_range R]
    apply union_bound
    intro y hy
    obtain ⟨sz, valid⟩ := hd t ht y (mem_range.mp hy)
    exact (union_bound _ _ K (fun p hp => low_count (valid p hp) hr hK y)).trans
      (Nat.mul_le_mul_right K sz)

/-- Outside the short-crossing exceptions, travel costs at least the sum
of the per-cut minima. The exceptions need not be disjoint. -/
theorem fast_count (cuts success : Finset ℕ) (visits : ℕ → ℕ → ℕ) (time : ℕ → ℕ)
    (k E : ℕ) (travel : ∀ N ∈ success, ∑ i ∈ cuts, visits N i ≤ time N)
    (rare : ∀ i ∈ cuts, (success.filter fun N => visits N i < k).card ≤ E) :
    (success.filter fun N => time N < cuts.card * k).card ≤ cuts.card * E := by
  refine (card_le_card ?_).trans
    (union_bound cuts (fun i => success.filter fun N => visits N i < k) E rare)
  intro N hN
  obtain ⟨hs, ht⟩ := mem_filter.mp hN
  by_contra h
  have lo : ∀ i ∈ cuts, k ≤ visits N i := by
    intro i hi
    exact le_of_not_gt (fun lt => h (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hs, lt⟩⟩))
  have hsum : ∑ _i ∈ cuts, k ≤ ∑ i ∈ cuts, visits N i := sum_le_sum lo
  exact (not_le_of_gt ht) (by simpa using hsum.trans (travel N hs))

#print axioms two_lists
#print axioms fast_count
end TapeCrossings
