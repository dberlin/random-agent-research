import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite packing estimates for short intervals of products.  Orient the
pair by product size, not by prime size.  The larger product need only be
known to have the indicated prime divisor. -/
namespace ProductPacking
open Finset

structure Encounter where
  p : ℕ
  q : ℕ
  r : ℕ
  gap : ℕ
  deriving DecidableEq

def Encounter.left (x : Encounter) := x.p * x.q
def Encounter.right (x : Encounter) := x.left + x.gap

def diff (b p r : ℕ) := (range b).filter fun i => p.testBit i ≠ r.testBit i

structure Eligible (B b L k : ℕ) (x : Encounter) : Prop where
  prime : x.p.Prime
  other : x.r.Prime
  pLower : B ≤ x.p
  pUpper : x.p < 2 ^ b
  rLower : B ≤ x.r
  rUpper : x.r < 2 ^ b
  qLower : B ≤ x.q
  qUpper : x.q < 2 * B
  positive : 0 < x.gap
  short : x.gap < L
  divides : x.r ∣ x.right
  close : (diff b x.p x.r).card ≤ k

variable {B b L k : ℕ} {x y : Encounter}

theorem distinct_primes (hL : L ≤ B) (h : Eligible B b L k x) : x.p ≠ x.r := by
  intro he
  have hd : x.r ∣ x.left := by rw [Encounter.left, he]; exact Nat.dvd_mul_right _ _
  have hgap : x.r ∣ x.gap := (Nat.dvd_add_iff_right hd).mpr h.divides
  exact (not_le_of_gt (lt_of_lt_of_le h.short (hL.trans h.rLower)))
    (Nat.le_of_dvd h.positive hgap)

/-- The forced congruence determines the cofactor uniquely on [B,2B). -/
theorem completion_unique (hL : L ≤ B) (h : Eligible B b L k x) (g : Eligible B b L k y)
    (hp : x.p = y.p) (hr : x.r = y.r) (hd : x.gap = y.gap) : x.q = y.q := by
  have a : x.p * x.q + x.gap ≡ 0 [MOD x.r] := Nat.modEq_zero_iff_dvd.mpr h.divides
  have c : y.p * y.q + y.gap ≡ 0 [MOD y.r] := Nat.modEq_zero_iff_dvd.mpr g.divides
  rw [← hp, ← hr, ← hd] at c
  have hg := (Nat.coprime_primes h.prime h.other).mpr (distinct_primes hL h)
  have he := Nat.ModEq.cancel_left_of_coprime hg.symm.gcd_eq_one
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl x.gap) (a.trans c.symm))
  have hx := h.qLower
  have hy := g.qLower
  have sub : x.q - B ≡ y.q - B [MOD x.r] := by
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl B)
    simpa only [Nat.sub_add_cancel hx, Nat.sub_add_cancel hy] using he
  have hu := h.qUpper
  have hv := g.qUpper
  have hr' := h.rLower
  have := sub.eq_of_lt_of_lt (by omega) (by omega)
  omega

theorem recover_bits {p r t : ℕ} (hr : r < 2 ^ b) (ht : t < 2 ^ b)
    (he : diff b p r = diff b p t) : r = t := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < b
  · have hg : i ∈ diff b p r ↔ i ∈ diff b p t := by rw [he]
    simp only [diff, mem_filter, mem_range, hi, true_and] at hg
    cases h₁ : p.testBit i <;> cases h₂ : r.testBit i <;> cases h₃ : t.testBit i <;>
      simp_all
  · have hbi : 2 ^ b ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hr.trans_le hbi), Nat.testBit_lt_two_pow (ht.trans_le hbi)]

def code (b : ℕ) (x : Encounter) := (x.p, diff b x.p x.r, x.gap)

theorem code_injective (hL : L ≤ B) (h : Eligible B b L k x) (g : Eligible B b L k y)
    (he : code b x = code b y) : x = y := by
  simp only [code, Prod.mk.injEq] at he
  obtain ⟨hp, hs, hd⟩ := he
  rw [← hp] at hs
  have hr := recover_bits h.rUpper g.rUpper hs
  have hq := completion_unique hL h g hp hr hd
  cases x; cases y; simp_all

def masks (b k : ℕ) := (range b).powerset.filter fun s => s.card ≤ k

theorem encounter_count (hL : L ≤ B) (E : Finset Encounter)
    (h : ∀ x ∈ E, Eligible B b L k x) : E.card ≤ 2 ^ b * ((masks b k).card * L) := by
  let T := range (2 ^ b) ×ˢ (masks b k ×ˢ range L)
  have hc : E.card ≤ T.card := by
    apply card_le_card_of_injOn (code b)
    · intro x hx
      have g := h x hx
      exact mem_product.mpr ⟨mem_range.mpr g.pUpper, mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), g.close⟩, mem_range.mpr g.short⟩⟩
    · exact fun x hx y hy => code_injective hL (h x hx) (h y hy)
  simpa only [T, card_product, card_range] using hc

theorem deletion_count (hL : L ≤ B) (E : Finset Encounter)
    (h : ∀ x ∈ E, Eligible B b L k x) :
    (E.image Encounter.left ∪ E.image Encounter.right).card ≤
      2 * (2 ^ b * ((masks b k).card * L)) := by
  have hc := encounter_count hL E h
  refine (card_union_le _ _).trans ?_
  rw [two_mul]
  exact Nat.add_le_add (card_image_le.trans hc) (card_image_le.trans hc)

noncomputable section

def mismatch (x y : Bool) : ℝ := if x = y then 0 else 1

def distance (b : ℕ) (u v : ℕ → Bool) : ℝ := ∑ i ∈ range b, mismatch (u i) (v i)

theorem bit_distance (b p r : ℕ) : distance b p.testBit r.testBit = (diff b p r).card := by
  unfold distance diff
  simp [mismatch, ← Finset.sum_boole, ite_not]

private theorem column {α : Type} (S : Finset α) (v : α → Bool) (c : Bool) :
    (∑ i ∈ S, ∑ j ∈ S, mismatch (v i) (v j)) =
      2 * (∑ i ∈ S, mismatch (v i) c) * (S.card - ∑ i ∈ S, mismatch (v i) c) := by
  have h (x y : Bool) : mismatch x y =
      mismatch x c + mismatch y c - 2 * mismatch x c * mismatch y c := by
    cases x <;> cases y <;> cases c <;> simp [mismatch] <;> ring
  simp only [h (v _) (v _), sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_mul]
  ring

/-- Binary Johnson bound, with real (not necessarily integral) radius and
minimum distance. The index set can consist of products rather than words. -/
theorem johnson {α : Type} (S : Finset α) (v : α → ℕ → Bool) (c : ℕ → Bool)
    {ρ D : ℝ} (hb : 0 < b) (half : ρ ≤ 1/2) (hd : 0 ≤ D)
    (radius : ∀ i ∈ S, distance b (v i) c ≤ ρ * b)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D * b ≤ distance b (v i) (v j)) :
    (S.card : ℝ) * (D - 2 * ρ * (1-ρ)) ≤ D := by
  classical
  obtain hS | hS := S.eq_empty_or_nonempty
  · subst S
    simpa only [card_empty, Nat.cast_zero, zero_mul] using hd
  let n : ℝ := S.card
  let a (k : ℕ) := ∑ i ∈ S, mismatch (v i k) (c k)
  have hn : 0 < n := Nat.cast_pos.mpr (card_pos.mpr hS)
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have ha : (∑ k ∈ range b, a k) ≤ n * (ρ * b) := by
    unfold a
    rw [sum_comm]
    simpa only [distance, sum_const, nsmul_eq_mul, n] using sum_le_sum radius
  have up (k : ℕ) (_ : k ∈ range b) : 2 * a k * (n - a k) ≤
      2 * (ρ*n)^2 + 2*n*(1-2*ρ)*a k := by nlinarith [sq_nonneg (a k - ρ*n)]
  have hu := sum_le_sum up
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hu
  have ht := mul_le_mul_of_nonneg_left ha
    (show 0 ≤ 2*n*(1-2*ρ) from mul_nonneg (by positivity) (by linarith))
  have bound : (∑ i ∈ S, ∑ j ∈ S, distance b (v i) (v j)) ≤
      2 * ρ * (1-ρ) * b * n^2 := by
    unfold distance
    simp_rw [Finset.sum_comm (s := S) (t := range b)]
    have hcol (k : ℕ) : (∑ i ∈ S, ∑ j ∈ S, mismatch (v i k) (v j k)) =
        2 * a k * (n - a k) := column S (fun i => v i k) (c k)
    simp_rw [hcol]
    linarith
  have low (i : α) (hi : i ∈ S) : n * (D*b) - D*b ≤ ∑ j ∈ S, distance b (v i) (v j) := by
    have aux (j : α) (hj : j ∈ S) : D*b - (if i = j then D*b else 0) ≤
        distance b (v i) (v j) := by
      by_cases e : i = j
      · subst j; simp [distance, mismatch]
      · simpa only [ite_eq_right e, sub_zero] using sep i hi j hj e
    simpa only [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_ite_eq, ite_eq_left hi, n]
      using sum_le_sum aux
  have lo := (sum_le_sum low).trans bound
  rw [sum_const, nsmul_eq_mul] at lo
  change n * (n * (D*b) - D*b) ≤ _ at lo
  change n * (D - 2*ρ*(1-ρ)) ≤ D
  apply le_of_mul_le_mul_left _ (mul_pos hn hb')
  linarith

end

noncomputable section
open scoped Classical

/-- Finite set of *all* short collisions, even those crossing a cell boundary. -/
def collisions (B b L k : ℕ) : Finset Encounter :=
  let box := range (2^b) ×ˢ (range (2*B) ×ˢ (range (2^b) ×ˢ range L))
  (box.image (fun z => (⟨z.1, z.2.1, z.2.2.1, z.2.2.2⟩ : Encounter))).filter (Eligible B b L k)

theorem mem_collisions : x ∈ collisions B b L k ↔ Eligible B b L k x := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  exact mem_image.mpr ⟨(x.p, x.q, x.r, x.gap), mem_product.mpr ⟨mem_range.mpr h.pUpper,
    mem_product.mpr ⟨mem_range.mpr h.qUpper, mem_product.mpr
      ⟨mem_range.mpr h.rUpper, mem_range.mpr h.short⟩⟩⟩, rfl⟩

def deleted (B b L k : ℕ) :=
  (collisions B b L k).image Encounter.left ∪ (collisions B b L k).image Encounter.right

theorem deleted_bound (hL : L ≤ B) (b k : ℕ) :
    (deleted B b L k).card ≤ 2 * (2 ^ b * ((masks b k).card * L)) :=
  deletion_count hL _ fun _ h => mem_collisions.mp h

/-- The selected factors need not be ordered or different from their cofactors. -/
theorem product_list (S : Finset ℕ) (p q : ℕ → ℕ) (c : ℕ → Bool)
    (prod_eq : ∀ i ∈ S, p i * q i = i)
    (hp : ∀ i ∈ S, (p i).Prime ∧ B ≤ p i ∧ p i < 2 ^ b)
    (hq : ∀ i ∈ S, B ≤ q i ∧ q i < 2*B)
    (short : ∀ i ∈ S, ∀ j ∈ S, i < j → j - i < L)
    (clean : ∀ i ∈ S, i ∉ deleted B b L k)
    {ρ D : ℝ} (hb : 0 < b) (half : ρ ≤ 1/2) (hd : 0 ≤ D)
    (rounding : D * b ≤ (k : ℝ) + 1)
    (radius : ∀ i ∈ S, distance b (p i).testBit c ≤ ρ * b) :
    (S.card : ℝ) * (D - 2 * ρ * (1-ρ)) ≤ D := by
  have ltCase (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) (lt : i < j) :
      D * b ≤ distance b (p i).testBit (p j).testBit := by
    rw [bit_distance]
    apply rounding.trans
    have enough : k + 1 ≤ (diff b (p i) (p j)).card := by
      by_contra! he
      let x : Encounter := ⟨p i, q i, p j, j - i⟩
      have left : x.left = i := prod_eq i hi
      have right : x.right = j := by rw [Encounter.right, left]; change i + (j-i) = j; omega
      have hx : Eligible B b L k x := by
        obtain ⟨ip, il, iu⟩ := hp i hi
        obtain ⟨jp, jl, ju⟩ := hp j hj
        exact ⟨ip, jp, il, iu, jl, ju, (hq i hi).1, (hq i hi).2, Nat.sub_pos_of_lt lt,
          short i hi j hj lt, by rw [right]; exact ⟨q j, (prod_eq j hj).symm⟩,
          Nat.le_of_lt_succ he⟩
      exact clean i hi (mem_union_left _ (mem_image.mpr ⟨x, mem_collisions.mpr hx, left⟩))
    exact_mod_cast enough
  apply johnson S (fun i => (p i).testBit) c hb half hd radius
  intro i hi j hj hne
  rcases lt_or_gt_of_ne hne with lt | gt
  · exact ltCase i hi j hj lt
  · have symm (a b : Bool) : mismatch a b = mismatch b a := by simp [mismatch, eq_comm]
    simpa only [distance, symm] using ltCase j hj i hi gt

end

#print axioms deleted_bound
#print axioms product_list
#print axioms completion_unique
#print axioms code_injective
#print axioms deletion_count
#print axioms bit_distance
#print axioms johnson
end ProductPacking
