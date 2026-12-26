module

public import FieldEnumeration

@[expose] public section
namespace LeakyCovers.BinaryRemainder
open Polynomial FieldEnumeration

/-! Binary long division for `FieldEnumeration.trial`. Bits run from high to low;
the dividend may have leading zeros and the divisor omits its leading one.
The second coordinate counts one per Boolean XOR or inspection of a data bit.
It does not count list bookkeeping, lengths, natural-number arithmetic, or
encoding polynomials. No polynomial operations occur in the bit routines. -/

/-- XOR the divisor tail into the front of the remaining dividend. -/
def xorFront : List Bool → List Bool → List Bool × ℕ
  | [], xs => (xs, 0)
  | _ :: _, [] => ([], 0)
  | b :: bs, x :: xs =>
    let r := xorFront bs xs
    ((x ^^ b) :: r.1, r.2 + 1)

/-- Discard one pivot bit per round. A one pivot triggers the XORs. -/
def cancel (bs : List Bool) : ℕ → List Bool → List Bool × ℕ
  | 0, xs => (xs, 0)
  | _ + 1, [] => ([], 0)
  | k + 1, false :: xs =>
    let r := cancel bs k xs
    (r.1, r.2 + 1)
  | k + 1, true :: xs =>
    let t := xorFront bs xs
    let r := cancel bs k t.1
    (r.1, r.2 + t.2 + 1)

def remainder (xs bs : List Bool) : List Bool × ℕ :=
  cancel bs (xs.length - bs.length) xs

def allZero : List Bool → Bool × ℕ
  | [] => (true, 0)
  | true :: _ => (false, 1)
  | false :: xs =>
    let r := allZero xs
    (r.1, r.2 + 1)

def zeroRemainder (xs bs : List Bool) : Bool × ℕ :=
  let r := remainder xs bs
  let z := allZero r.1
  (z.1, r.2 + z.2)

/-- Stop on a zero remainder, as in `FieldEnumeration.trial`. The counter
totals the XORs and data-bit tests performed by the individual divisions. -/
def bitTrial (xs : List Bool) : List (List Bool) → Bool × ℕ
  | [] => (true, 0)
  | bs :: rest =>
    let z := zeroRemainder xs bs
    if z.1 then (false, z.2)
    else let r := bitTrial xs rest; (r.1, r.2 + z.2)

/-- Search in the same order as `FieldEnumeration`, but neither the input
nor the result of this loop contains a polynomial. -/
def bitScan (qs : List (List Bool)) : List (List Bool) → Option (List Bool) × ℕ
  | [] => (none, 0)
  | x :: xs =>
    let t := bitTrial x qs
    if t.1 then (some x, t.2)
    else let r := bitScan qs xs; (r.1, t.2 + r.2)

def lowBits (r : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => decide (r / 2^n % 2 ≠ 0) :: lowBits r n

def tails (d : ℕ) := List.ofFn fun i : Fin (2^d) => lowBits i.val d

def smallTails : ℕ → List (List Bool)
  | 0 => []
  | m+1 => smallTails m ++ tails (m+1)

def findBits (d : ℕ) := bitScan (smallTails (d/2)) ((tails d).map (true :: ·))

example : findBits 1 = (some [true, false], 0) := by decide
example : (findBits 2).1 = some [true, true, true] := by decide

example : zeroRemainder [true, false, false, true] [true, true] = (true, 8) := by decide
example : zeroRemainder [true, false, false] [true] = (false, 5) := by decide
example : zeroRemainder [] [false] = (true, 0) := by decide
example : zeroRemainder [true] [] = (true, 1) := by decide
example : zeroRemainder [true] [false, false] = (false, 1) := by decide

noncomputable section

def bit (x : ZMod 2) : Bool := decide (x ≠ 0)

def digits (p : (ZMod 2)[X]) : ℕ → List Bool
  | 0 => []
  | n + 1 => bit (p.coeff n) :: digits p n

def tailBits (q : (ZMod 2)[X]) : List Bool := digits q q.natDegree

theorem length_digits (p : (ZMod 2)[X]) (n : ℕ) : (digits p n).length = n := by
  induction n <;> simp_all [digits]

private theorem bit_sub : ∀ x y : ZMod 2, (bit x ^^ bit y) = bit (x - y) := by decide

private theorem bit_one : ∀ x : ZMod 2, bit x = true → x = 1 := by decide

private theorem low_digits (p q : (ZMod 2)[X]) (k n : ℕ) (hn : n ≤ k) :
    digits (p - q * X ^ k) n = digits p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digits, digits, coeff_sub, coeff_mul_X_pow', ite_eq_right (by omega), sub_zero, ih (by omega)]

/-- The loop really performs `m` separate bit XORs on a one pivot, leaving
the last `k` unaligned bits untouched. -/
theorem xorFront_digits (p q : (ZMod 2)[X]) (m k : ℕ) :
    xorFront (digits q m) (digits p (m + k)) =
      (digits (p - q * X ^ k) (m + k), m) := by
  induction m with
  | zero => rw [Nat.zero_add, digits, xorFront, low_digits p q k k le_rfl]
  | succ m ih =>
    rw [Nat.succ_add, digits, digits, xorFront, ih, digits, coeff_sub, coeff_mul_X_pow, bit_sub]

private theorem shorten {p : (ZMod 2)[X]} {n : ℕ}
    (hp : p.degree < ↑(n + 1 : ℕ)) (h : p.coeff n = 0) : p.degree < ↑n := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  rcases hi.eq_or_lt with rfl | hi
  · exact h
  · exact (degree_lt_iff_coeff_zero _ _).mp hp i hi

private theorem cancel_spec {q : (ZMod 2)[X]} (hq : q.Monic) (k : ℕ)
    {p : (ZMod 2)[X]} (hp : p.degree < ↑(q.natDegree + k)) :
    (cancel (tailBits q) k (digits p (q.natDegree + k))).1 =
      digits (p %ₘ q) q.natDegree ∧
    (cancel (tailBits q) k (digits p (q.natDegree + k))).2 ≤ k * (q.natDegree + 1) := by
  induction k generalizing p with
  | zero =>
    have he : p %ₘ q = p := (modByMonic_eq_self_iff hq).mpr (by
      rw [degree_eq_natDegree hq.ne_zero]
      exact hp)
    simp [cancel, he]
  | succ k ih =>
    have hds : digits p (q.natDegree + (k + 1)) =
        bit (p.coeff (q.natDegree + k)) :: digits p (q.natDegree + k) := rfl
    rw [hds, Nat.succ_mul]
    cases hb : bit (p.coeff (q.natDegree + k)) with
    | false =>
      have hz : p.coeff (q.natDegree + k) = 0 := by simpa [bit] using hb
      obtain ⟨he, hc⟩ := ih (shorten hp hz)
      simp only [cancel]
      exact ⟨he, by omega⟩
    | true =>
      have hsub : (p - q * X ^ k).degree < ↑(q.natDegree + k) := by
        apply shorten
        · apply (degree_lt_iff_coeff_zero _ _).mpr
          intro i hi
          rw [coeff_sub, (degree_lt_iff_coeff_zero _ _).mp hp i hi,
            coeff_mul_X_pow', ite_eq_left (by omega), coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
        · rw [coeff_sub, coeff_mul_X_pow, hq.coeff_natDegree, bit_one _ hb, sub_self]
      have hmod : p %ₘ q = (p - q * X ^ k) %ₘ q := by
        apply modByMonic_eq_of_dvd_sub hq
        rw [sub_sub_cancel]
        exact dvd_mul_right _ _
      obtain ⟨he, hc⟩ := ih hsub
      simp only [cancel, tailBits, xorFront_digits, hmod]
      exact ⟨he, by unfold tailBits at hc; omega⟩

/-- Even the unpadded case `n < deg q` needs no special input convention:
the algorithm returns the original `n` bits. Degree-zero monic divisors
consume all bits, yielding the empty remainder. -/
theorem remainder_spec {p q : (ZMod 2)[X]} {n : ℕ}
    (hp : p.degree < ↑n) (hq : q.Monic) :
    (remainder (digits p n) (tailBits q)).1 = digits (p %ₘ q) (min n q.natDegree) ∧
    (remainder (digits p n) (tailBits q)).2 ≤ (n - q.natDegree) * (q.natDegree + 1) ∧
    (p %ₘ q).degree < ↑(min n q.natDegree) := by
  have hl : (tailBits q).length = q.natDegree := length_digits _ _
  unfold remainder
  rw [length_digits, hl]
  rcases le_total n q.natDegree with hn | hn
  · have he : p %ₘ q = p := (modByMonic_eq_self_iff hq).mpr (by
      rw [degree_eq_natDegree hq.ne_zero]
      exact hp.trans_le (WithBot.coe_le_coe.mpr hn))
    rw [min_eq_left hn, Nat.sub_eq_zero_of_le hn, he]
    exact ⟨rfl, Nat.zero_le _, hp⟩
  · rw [min_eq_right hn]
    have hk := Nat.add_sub_of_le hn
    have hs := cancel_spec hq (n - q.natDegree) (p := p) (by rw [hk]; exact hp)
    rw [hk] at hs
    exact ⟨hs.1, hs.2, by rw [← degree_eq_natDegree hq.ne_zero]; exact degree_modByMonic_lt _ hq⟩

private theorem allZero_spec {p : (ZMod 2)[X]} {n : ℕ} (hp : p.degree < ↑n) :
    ((allZero (digits p n)).1 = true ↔ p = 0) ∧ (allZero (digits p n)).2 ≤ n := by
  induction n with
  | zero =>
    have he : p = 0 := by
      ext i
      rw [coeff_zero, (degree_lt_iff_coeff_zero _ _).mp hp i (Nat.zero_le _)]
    simp [digits, allZero, he]
  | succ n ih =>
    rw [digits]
    by_cases h : p.coeff n = 0
    · obtain ⟨he, hc⟩ := ih (shorten hp h)
      rw [show bit (p.coeff n) = false by simp [bit, h], allZero]
      exact ⟨he, Nat.succ_le_succ hc⟩
    · have hne : p ≠ 0 := by rintro rfl; simp at h
      simp [bit, h, allZero, hne]

/-- Including the final short-circuit zero scan: at most `n` bit tests and
`(n - deg q) * deg q` XORs in total (truncated subtraction). -/
theorem zeroRemainder_spec {p q : (ZMod 2)[X]} {n : ℕ}
    (hp : p.degree < ↑n) (hq : q.Monic) :
    ((zeroRemainder (digits p n) (tailBits q)).1 = true ↔ p %ₘ q = 0) ∧
    (zeroRemainder (digits p n) (tailBits q)).2 ≤ n + (n - q.natDegree) * q.natDegree := by
  obtain ⟨he, hc, hd⟩ := remainder_spec hp hq
  obtain ⟨hz, ht⟩ := allZero_spec hd
  unfold zeroRemainder
  simp only [he]
  rw [Nat.mul_add, Nat.mul_one] at hc
  exact ⟨hz, by omega⟩

/-- Transfer the bit bound through the exact early-stopping count, even for
an empty divisor list or a degree-zero divisor. -/
theorem bitTrial_spec {p : (ZMod 2)[X]} {n m : ℕ} (hp : p.degree < ↑n)
    {qs : List (ZMod 2)[X]} (hq : ∀ q ∈ qs, q.Monic ∧ q.natDegree ≤ m) :
    (bitTrial (digits p n) (qs.map tailBits)).1 = (trial p qs).1 ∧
    (bitTrial (digits p n) (qs.map tailBits)).2 ≤ (trial p qs).2 * (n + n * m) := by
  induction qs with
  | nil => simp [bitTrial, trial]
  | cons q qs ih =>
    obtain ⟨hm, hd⟩ := hq q List.mem_cons_self
    obtain ⟨hz, hc⟩ := zeroRemainder_spec hp hm
    have hcost := hc.trans (Nat.add_le_add_left (Nat.mul_le_mul (Nat.sub_le _ _) hd) n)
    rw [List.map_cons, bitTrial, trial]
    by_cases h : p %ₘ q = 0
    · simp only [ite_eq_left h, ite_eq_left (hz.mpr h), one_mul]
      exact ⟨trivial, hcost⟩
    · obtain ⟨he, ht⟩ := ih fun r hr => hq r (List.mem_cons_of_mem _ hr)
      simp only [ite_eq_right h, ite_eq_right (mt hz.mp h), Nat.succ_mul]
      exact ⟨he, Nat.add_le_add ht hcost⟩

/-- The divisor phase of one enumerated candidate of positive degree.
For `d = 1` there are no tests. Irreducibility is not inferred at `d = 0`. -/
theorem candidate_spec {d : ℕ} (hd : 0 < d) {p : (ZMod 2)[X]} (hp : p ∈ monics d) :
    ((bitTrial (digits p (d + 1)) ((divisors (d / 2)).map tailBits)).1 = true ↔
      Irreducible p) ∧
    (bitTrial (digits p (d + 1)) ((divisors (d / 2)).map tailBits)).2 ≤
      (trial p (divisors (d / 2))).2 * ((d + 1) + (d + 1) * (d / 2)) := by
  obtain ⟨hm, he⟩ := mem_monics.mp hp
  have hdeg : p.degree < ↑(d + 1 : ℕ) := by
    rw [degree_eq_natDegree hm.ne_zero, he]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
  obtain ⟨ht, hc⟩ := bitTrial_spec hdeg (m := d / 2) (qs := divisors (d / 2)) (by
    intro q hq
    obtain ⟨hq', hi⟩ := mem_divisors.mp hq
    exact ⟨hq', (Finset.mem_Ioc.mp hi).2⟩)
  rw [ht]
  exact ⟨trial_iff hd hp, hc⟩

private theorem decode_low (d : ℕ) (i : Fin (2^d)) (n : ℕ) (hn : n ≤ d) :
    digits (decode d i).val n = lowBits i.val n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digits, lowBits, ih (by omega)]
    congr 1
    let f : Fin d → ZMod 2 := fun j => ZMod.finEquiv 2 (finFunctionFinEquiv.symm i j)
    let p := (degreeLTEquiv (ZMod 2) d).symm f
    have hc : p.val.coeff n = f ⟨n, hn⟩ :=
      congrFun ((degreeLTEquiv (ZMod 2) d).apply_symm_apply f) ⟨n, hn⟩
    change bit ((X ^ d + p.val).coeff n) = _
    rw [coeff_add, coeff_X_pow, ite_eq_right (by omega : n ≠ d), zero_add, hc]
    have he : ∀ z : Fin 2, bit (ZMod.finEquiv 2 z) = decide (z.val ≠ 0) := by decide
    exact he (finFunctionFinEquiv.symm i ⟨n,hn⟩)

theorem tails_spec (d : ℕ) : tails d = (monics d).map tailBits := by
  rw [tails, monics, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  change _ = digits (decode d i).val (decode d i).val.natDegree
  rw [(decode d i).property.2, decode_low d i d le_rfl]

theorem smallTails_spec (m : ℕ) : smallTails m = (divisors m).map tailBits := by
  induction m with
  | zero => rfl
  | succ m ih => rw [smallTails, divisors, List.map_append, ih, tails_spec]

private theorem inputs (d : ℕ) :
    (tails d).map (true :: ·) = (monics d).map (fun p => digits p (d+1)) := by
  rw [tails_spec, List.map_map]
  apply List.map_congr_left
  intro p hp
  obtain ⟨hm, hd⟩ := mem_monics.mp hp
  have hc : p.coeff d = 1 := hd ▸ hm.coeff_natDegree
  simp [Function.comp, tailBits, digits, hd, hc, bit]

theorem bitScan_spec {n m : ℕ} {qs ps : List (ZMod 2)[X]}
    (hq : ∀ q ∈ qs, q.Monic ∧ q.natDegree ≤ m) (hp : ∀ p ∈ ps, p.degree < ↑n) :
    let encode := fun p => digits p n
    let t := bitScan (qs.map tailBits) (ps.map encode)
    t.1 = (scan qs ps).1.map encode ∧ t.2 ≤ (scan qs ps).2 * (n + n*m) := by
  induction ps with
  | nil => simp [scan, bitScan]
  | cons p ps ih =>
    obtain ⟨ok, bill⟩ := bitTrial_spec (hp p List.mem_cons_self) hq
    simp only [List.map_cons, bitScan, scan, ok]
    split
    · exact ⟨rfl, bill⟩
    · obtain ⟨eq, cost⟩ := ih (fun r hr => hp r (List.mem_cons_of_mem _ hr))
      exact ⟨eq, (Nat.add_le_add bill cost).trans_eq (Nat.add_mul ..).symm⟩

/-- For every positive degree, the bit-only loop returns the same first
irreducible as the algebraic search. Only division XORs and bit tests are
charged, including failures of both the inner and outer loops. -/
theorem find_spec {d : ℕ} (hd : 0 < d) :
    (∃ p : (ZMod 2)[X], (search d).1 = some p ∧ (findBits d).1 = some (digits p (d+1)) ∧
      p.Monic ∧ p.natDegree = d ∧ Irreducible p) ∧
    (findBits d).2 ≤ 2 ^ d * (2 ^ (d/2+1) - 2) * ((d+1) + (d+1)*(d/2)) := by
  have hq : ∀ q ∈ divisors (d/2), q.Monic ∧ q.natDegree ≤ d/2 := by
    intro q h
    obtain ⟨hm, hi⟩ := mem_divisors.mp h
    exact ⟨hm, (Finset.mem_Ioc.mp hi).2⟩
  have hp : ∀ p ∈ monics d, p.degree < ↑(d+1 : ℕ) := by
    intro p h
    obtain ⟨hm, he⟩ := mem_monics.mp h
    rw [degree_eq_natDegree hm.ne_zero, he]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
  obtain ⟨⟨p, first, props⟩, count, _⟩ := search_spec hd
  obtain ⟨eq, cost⟩ := bitScan_spec hq hp
  rw [findBits, smallTails_spec, inputs]
  exact ⟨⟨p, first, eq.trans (congrArg (Option.map (fun r => digits r (d+1))) first), props⟩,
    cost.trans (Nat.mul_le_mul_right _ count)⟩

end

end LeakyCovers.BinaryRemainder
