module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.FinRange
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section
noncomputable section
namespace LeakyCovers.FieldEnumeration
open Polynomial

/-! Theorem 8: enumerate binary polynomials in coefficient order. The counter
charges one test per monic remainder computed, not the bit cost of division.
The abstract extension field is used only to prove that the search succeeds. -/

/-- Decode the low `d` binary digits and append the leading term `X^d`. -/
def decode (d : ℕ) : Fin (2 ^ d) ≃ {p : (ZMod 2)[X] // p.Monic ∧ p.natDegree = d} :=
  finFunctionFinEquiv.symm.trans <|
    (Equiv.arrowCongr (Equiv.refl (Fin d)) (ZMod.finEquiv 2).toEquiv).trans <|
    (degreeLTEquiv (ZMod 2) d).symm.toEquiv.trans (monicEquivDegreeLT d).symm

def monics (d : ℕ) : List (ZMod 2)[X] :=
  List.ofFn fun i => (decode d i).val

theorem mem_monics {d : ℕ} {p : (ZMod 2)[X]} :
    p ∈ monics d ↔ p.Monic ∧ p.natDegree = d := by
  rw [monics, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact (decode d i).property
  · intro hp
    obtain ⟨i, hi⟩ := (decode d).surjective ⟨p, hp⟩
    exact ⟨i, congrArg Subtype.val hi⟩

theorem nodup_monics (d : ℕ) : (monics d).Nodup :=
  List.nodup_ofFn_ofInjective fun _ _ e => (decode d).injective (Subtype.ext e)

theorem length_monics (d : ℕ) : (monics d).length = 2 ^ d := List.length_ofFn

/-- Possible divisors of degrees `1` through `m` inclusive. -/
def divisors : ℕ → List (ZMod 2)[X]
  | 0 => []
  | m + 1 => divisors m ++ monics (m + 1)

theorem mem_divisors {m : ℕ} {q : (ZMod 2)[X]} :
    q ∈ divisors m ↔ q.Monic ∧ q.natDegree ∈ Finset.Ioc 0 m := by
  induction m with
  | zero => simp [divisors]
  | succ m ih =>
    rw [divisors, List.mem_append, ih, mem_monics, Finset.mem_Ioc, Finset.mem_Ioc]
    by_cases h : q.Monic <;> simp [h]
    omega

theorem nodup_divisors (m : ℕ) : (divisors m).Nodup := by
  induction m with
  | zero => simp [divisors]
  | succ m ih =>
    refine List.nodup_append'.mpr ⟨ih, nodup_monics _, ?_⟩
    intro q hq hq'
    have he := (mem_monics.mp hq').2
    have hle := (Finset.mem_Ioc.mp (mem_divisors.mp hq).2).2
    omega

theorem length_divisors (m : ℕ) : (divisors m).length + 2 = 2 ^ (m + 1) := by
  induction m with
  | zero => simp [divisors]
  | succ m ih =>
    rw [divisors, List.length_append, length_monics, pow_succ 2 (m + 1)]
    omega

/-- Stop at the first zero remainder. The second coordinate counts tested pairs. -/
def trial (p : (ZMod 2)[X]) : List (ZMod 2)[X] → Bool × ℕ
  | [] => (true, 0)
  | q :: qs =>
    if p %ₘ q = 0 then (false, 1)
    else let r := trial p qs; (r.1, r.2 + 1)

theorem trial_spec (p : (ZMod 2)[X]) (qs : List (ZMod 2)[X]) :
    ((trial p qs).1 = true ↔ ∀ q ∈ qs, p %ₘ q ≠ 0) ∧ (trial p qs).2 ≤ qs.length := by
  induction qs with
  | nil => simp [trial]
  | cons q qs ih =>
    by_cases h : p %ₘ q = 0
    · simp [trial, h]
    · simp [trial, h, ih.1, ih.2]

theorem trial_iff {d : ℕ} (hd : 0 < d) {p : (ZMod 2)[X]} (hp : p ∈ monics d) :
    (trial p (divisors (d / 2))).1 = true ↔ Irreducible p := by
  obtain ⟨hm, he⟩ := mem_monics.mp hp
  have h1 : p ≠ 1 := by rintro rfl; simp at he; omega
  rw [(trial_spec _ _).1, hm.irreducible_iff_lt_natDegree_lt h1, he]
  constructor
  · intro h q hq hdeg
    rw [← modByMonic_eq_zero_iff_dvd hq]
    exact h q (mem_divisors.mpr ⟨hq, hdeg⟩)
  · intro h q hq
    obtain ⟨hmq, hdeg⟩ := mem_divisors.mp hq
    rw [Ne, modByMonic_eq_zero_iff_dvd hmq]
    exact h q hmq hdeg

/-- A power basis in the finite extension supplies a witness, not a search input. -/
theorem exists_irreducible {d : ℕ} (hd : 0 < d) :
    ∃ p ∈ monics d, Irreducible p := by
  let b := Field.powerBasisOfFiniteOfSeparable (ZMod 2) (GaloisField 2 d)
  refine ⟨minpoly (ZMod 2) b.gen, mem_monics.mpr ⟨minpoly.monic b.isIntegral_gen, ?_⟩,
    minpoly.irreducible b.isIntegral_gen⟩
  rw [b.natDegree_minpoly, ← b.finrank, GaloisField.finrank 2 hd.ne']

/-- Stop at the first passing candidate, carrying forward the costs of failures. -/
def scan (qs : List (ZMod 2)[X]) : List (ZMod 2)[X] → Option (ZMod 2)[X] × ℕ
  | [] => (none, 0)
  | p :: ps =>
    let t := trial p qs
    if t.1 then (some p, t.2)
    else let r := scan qs ps; (r.1, t.2 + r.2)

theorem scan_spec (qs ps : List (ZMod 2)[X]) :
    (scan qs ps).2 ≤ ps.length * qs.length ∧
    ((∃ p ∈ ps, (trial p qs).1 = true) →
      ∃ p ∈ ps, (scan qs ps).1 = some p ∧ (trial p qs).1 = true) := by
  induction ps with
  | nil => simp [scan]
  | cons p ps ih =>
    have ht := (trial_spec p qs).2
    rw [scan, List.length_cons, Nat.succ_mul]
    by_cases h : (trial p qs).1 = true
    · simp only [ite_eq_left h]
      exact ⟨by omega, fun _ => ⟨p, List.mem_cons_self, rfl, h⟩⟩
    · simp only [ite_eq_right h]
      refine ⟨by omega, ?_⟩
      rintro ⟨q, hq, hs⟩
      have hmem := (List.mem_cons.mp hq).resolve_left (by rintro rfl; contradiction)
      obtain ⟨r, hr, he, ht'⟩ := ih.2 ⟨q, hmem, hs⟩
      exact ⟨r, List.mem_cons_of_mem _ hr, he, ht'⟩

def search (d : ℕ) : Option (ZMod 2)[X] × ℕ :=
  scan (divisors (d / 2)) (monics d)

/-- For `Q = 2^d`, at most `Q²` monic remainder tests suffice, including
all rejected candidates. For degree one the divisor list is empty. -/
theorem search_spec {d : ℕ} (hd : 0 < d) :
    (∃ p : (ZMod 2)[X], (search d).1 = some p ∧ p.Monic ∧ p.natDegree = d ∧ Irreducible p) ∧
    (search d).2 ≤ 2 ^ d * (2 ^ (d / 2 + 1) - 2) ∧
    (search d).2 ≤ (2 ^ d) ^ 2 := by
  obtain ⟨hc, hs⟩ := scan_spec (divisors (d / 2)) (monics d)
  obtain ⟨p, hp, hi⟩ := exists_irreducible hd
  obtain ⟨r, hr, he, ht⟩ := hs ⟨p, hp, (trial_iff hd hp).mpr hi⟩
  obtain ⟨hm, hdeg⟩ := mem_monics.mp hr
  refine ⟨⟨r, he, hm, hdeg, (trial_iff hd hr).mp ht⟩, ?_⟩
  rw [length_monics, show (divisors (d / 2)).length = 2 ^ (d / 2 + 1) - 2 by
    have := length_divisors (d / 2); omega] at hc
  refine ⟨hc, hc.trans ?_⟩
  rw [sq]
  exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega)))

end LeakyCovers.FieldEnumeration
