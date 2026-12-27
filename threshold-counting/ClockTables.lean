module

public import ClockCompile
public import ClockSampler
public import Clock2Basic
public import ClockTheorem3
public import RationalQueries

@[expose] public section

/-! The instrumented twin of `ProductPanel.tables` (Theorem 1): definitions, value equality and
the bounds on the individual charges. -/
namespace ThresholdCounting
open Counted Finset


lemma two_pow_mono {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h

lemma half_le_pow {b β : ℕ} (hb : b ≤ β) : half b ≤ 2 ^ (β + 1) := by
  unfold half; rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb)

/-- Cost of one operation on two integers. -/
def iop (x y : ℤ) : ℕ := opCost (x : ℚ) (y : ℚ)

lemma iop_le {x y : ℤ} {V : ℕ} (hx : x.natAbs ≤ 2 ^ V) (hy : y.natAbs ≤ 2 ^ V) :
    iop x y ≤ opB V := opCost_le' (Fits.int hx) (Fits.int hy) le_rfl le_rfl

lemma natAbs_cast_le {n V : ℕ} (h : n ≤ 2 ^ V) : ((n : ℕ) : ℤ).natAbs ≤ 2 ^ V :=
  (Int.natAbs_natCast n).le.trans h

lemma rat_den_le (q : ℚ) : q.den ≤ 2 ^ scalarBits q :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (scalarBits_bound q)

lemma rat_num_le (q : ℚ) : q.num.natAbs ≤ 2 ^ scalarBits q :=
  ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ q.den_pos)).trans (scalarBits_bound q)

namespace ProductPanel

variable {K I : Type} {A : I → Type} {J : K → Type} {d : ℕ} {ε : ℚ}

lemma Order.sum_eq {T M : Type} [Fintype T] [AddCommMonoid M] (o : Order T) (F : T → M) :
    (o.items.map F).sum = ∑ t, F t := by
  classical
  rw [← List.sum_toFinset _ o.unique, o.complete]

variable [Fintype K] [DecidableEq K] [∀ i, Fintype (J i)]
    [DecidableEq I] [∀ i, DecidableEq (A i)] [Fintype I] [∀ i, Fintype (A i)]

/-- The cleared fractions of the literal tables, with the threshold as summand `none`. -/
abbrev frac (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) :
    ∀ i, Option (J i) → LocalFraction A d :=
  withThreshold (J := J) (fun i j => (f i j).fraction) a

/-- The widths computed from the input (the paper's `b i` is this plus two). -/
abbrev widths (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) : K → ℕ := inputBits (frac f a)

omit [(i : I) → DecidableEq (A i)] [Fintype I] in
lemma rows_le_bits (t : RationalTable A d) : Fintype.card (∀ k : t.scope, A k) ≤ t.bits := by
  unfold RationalTable.bits
  rw [← Finset.card_univ, Finset.card_eq_sum_ones]
  exact sum_le_sum fun r _ => by unfold scalarBits; omega

omit [(i : I) → DecidableEq (A i)] [Fintype I] in
lemma entry_bits_le (t : RationalTable A d) (r : ∀ k : t.scope, A k) :
    scalarBits (t.entry r) ≤ t.bits :=
  single_le_sum (f := fun r => scalarBits (t.entry r)) (fun _ _ => Nat.zero_le _) (mem_univ r)

/-- Payload of comparison `i`: its threshold and twice the literal size of its tables. -/
def tableV (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (i : K) : ℕ :=
  scalarBits (a i) + ∑ j, 2 * (f i j).bits

def tableBits (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) : ℕ := ∑ i, tableV f a i

omit [DecidableEq K] [(i : I) → DecidableEq (A i)] [Fintype I] in
lemma tableV_le (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (i : K) :
    tableV f a i ≤ tableBits f a :=
  single_le_sum (f := tableV f a) (fun _ _ => Nat.zero_le _) (mem_univ i)

omit [Fintype K] [DecidableEq K] [(i : I) → DecidableEq (A i)] [Fintype I] in
lemma bits_le_tableV (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (i : K) (j : J i) :
    2 * (f i j).bits ≤ tableV f a i :=
  (single_le_sum (f := fun j => 2 * (f i j).bits) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
    (Nat.le_add_left _ _)

omit [Fintype K] [DecidableEq K] [(i : I) → DecidableEq (A i)] [Fintype I] in
lemma width_le_tableV (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (i : K) :
    widths f a i ≤ tableV f a i := by
  have h : widths f a i + 2 ≤ scalarBits (a i) + 2 * (∑ j, (f i j).bits) + 2 :=
    table_width_le f a i
  unfold tableV; rw [← mul_sum]; omega

omit [DecidableEq K] [(i : I) → DecidableEq (A i)] [Fintype I] in
lemma widths_sum_le (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) :
    ∑ i, widths f a i ≤ tableBits f a := sum_le_sum fun i _ => width_le_tableV f a i

omit [DecidableEq K] [(i : I) → DecidableEq (A i)] [Fintype I] in
lemma commonDen_le (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (i : K) :
    commonDen (frac f a) i ≤ 2 ^ tableBits f a := by
  let cost : Option (J i) → ℕ := fun j => j.elim (scalarBits (a i)) (fun r => 2 * (f i r).bits)
  have h : ∀ o, (frac f a i o).den ≤ 2 ^ cost o := by
    rintro (_ | j)
    · exact rat_den_le (a i)
    · exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (f i j).bits_bound
  calc commonDen (frac f a) i = ∏ o, (frac f a i o).den := rfl
    _ ≤ ∏ o, 2 ^ cost o := prod_le_prod fun o _ => h o
    _ = 2 ^ ∑ o, cost o := prod_pow_eq_pow_sum ..
    _ = 2 ^ tableV f a i := by rw [Fintype.sum_option]; rfl
    _ ≤ _ := two_pow_mono (tableV_le f a i)

/-- Address computation in a literal table: one step per letter of every scope coordinate. -/
def addrCost (letters : ∀ i, Roster (A i)) (io : Order I) (s : Finset I) : ℕ :=
  ((io.items.filter fun i => decide (i ∈ s)).map fun i => (letters i).items.length).sum + 1

omit [(i : I) → DecidableEq (A i)] [(i : I) → Fintype (A i)] in
lemma addrCost_le {letters : ∀ i, Roster (A i)} {alpha : ℕ}
    (ha : ∀ i, (letters i).items.length ≤ alpha) (io : Order I) (s : Finset I) :
    addrCost letters io s ≤ Fintype.card I * alpha + 1 := by
  unfold addrCost
  have h1 := List.sum_map_le_mul (io.items.filter fun i => decide (i ∈ s))
    (fun i => (letters i).items.length) (c := alpha) (fun i _ => ha i)
  have h2 : (io.items.filter fun i => decide (i ∈ s)).length ≤ Fintype.card I :=
    (List.length_filter_le _ _).trans_eq io.length
  have := Nat.mul_le_mul_right alpha h2
  omega

/-- Charged evaluation of one cleared integer summand. For the threshold: one division and one
product. For a table: the address, reading the entry, and four operations (the entry over the
table denominator, then over the common denominator). -/
def cval (letters : ∀ i, Roster (A i)) (io : Order I) (f : ∀ i, J i → RationalTable A d)
    (a : K → ℚ) (r : Σ i, Option (J i)) (x : Word A) : Counted ℤ :=
  match r with
  | ⟨i, none⟩ => ⟨-(a i).num * ((commonDen (frac f a) i / (a i).den : ℕ) : ℤ),
      iop (commonDen (frac f a) i) (a i).den +
        iop (a i).num ((commonDen (frac f a) i / (a i).den : ℕ) : ℤ)⟩
  | ⟨i, some j⟩ =>
      ⟨(f i j).scaled (fun k => x k) * ((commonDen (frac f a) i / (f i j).den : ℕ) : ℤ),
        addrCost letters io (f i j).scope + scalarBits ((f i j).entry fun k => x k) +
          iop (f i j).den ((f i j).entry fun k => x k).den +
          iop ((f i j).entry fun k => x k).num
            (((f i j).den / ((f i j).entry fun k => x k).den : ℕ) : ℤ) +
          iop (commonDen (frac f a) i) (f i j).den +
          iop ((f i j).scaled fun k => x k) ((commonDen (frac f a) i / (f i j).den : ℕ) : ℤ)⟩

omit [Fintype K] [DecidableEq K] [(i : I) → DecidableEq (A i)] [Fintype I] in
lemma cval_val (letters : ∀ i, Roster (A i)) (io : Order I) (f : ∀ i, J i → RationalTable A d)
    (a : K → ℚ) (r : Σ i, Option (J i)) (x : Word A) :
    (cval letters io f a r x).val = (clearFractions (frac f a) r.1 r.2).value x := by
  rcases r with ⟨i, _ | j⟩ <;> rfl

abbrev evB (n alpha V : ℕ) : ℕ := (n * alpha + 1) + V + 4 * opB V

omit [DecidableEq K] [(i : I) → DecidableEq (A i)] in
lemma cval_cost {letters : ∀ i, Roster (A i)} {alpha : ℕ}
    (ha : ∀ i, (letters i).items.length ≤ alpha) (io : Order I)
    (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (r : Σ i, Option (J i)) (x : Word A) :
    (cval letters io f a r x).cost ≤ evB (Fintype.card I) alpha (tableBits f a) := by
  rcases r with ⟨i, _ | j⟩
  · have hc := commonDen_le f a i
    have hsb : scalarBits (a i) ≤ tableBits f a :=
      (Nat.le_add_right _ _).trans (tableV_le f a i)
    have h1 := iop_le (natAbs_cast_le hc)
      (natAbs_cast_le ((rat_den_le (a i)).trans (two_pow_mono hsb)))
    have h2 := iop_le ((rat_num_le (a i)).trans (two_pow_mono hsb))
      (natAbs_cast_le ((Nat.div_le_self _ (a i).den).trans hc))
    simp only [cval]
    unfold evB; omega
  · have hc := commonDen_le f a i
    have hb : 2 * (f i j).bits ≤ tableBits f a := (bits_le_tableV f a i j).trans (tableV_le f a i)
    have hb1 : (f i j).bits ≤ tableBits f a := by omega
    have he := entry_bits_le (f i j) (fun k => x k)
    have hden : (f i j).den ≤ 2 ^ tableBits f a :=
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (f i j).bits_bound).trans
        (two_pow_mono hb)
    have hsc : ((f i j).scaled fun k => x k).natAbs ≤ 2 ^ tableBits f a :=
      ((((f i j).fraction.bound x).trans (Nat.le_succ _)).trans
        ((Nat.le_mul_of_pos_left _ (f i j).den_pos).trans (f i j).bits_bound)).trans
        (two_pow_mono hb)
    have h0 := addrCost_le ha io (f i j).scope
    have h1 := iop_le (natAbs_cast_le hden)
      (natAbs_cast_le ((rat_den_le _).trans (two_pow_mono (he.trans hb1))))
    have h2 := iop_le ((rat_num_le _).trans (two_pow_mono (he.trans hb1)))
      (natAbs_cast_le ((Nat.div_le_self _ ((f i j).entry fun k => x k).den).trans hden))
    have h3 := iop_le (natAbs_cast_le hc) (natAbs_cast_le hden)
    have h4 := iop_le hsc (natAbs_cast_le ((Nat.div_le_self _ (f i j).den).trans hc))
    simp only [cval]
    unfold evB; omega

omit [DecidableEq K] [(i : I) → DecidableEq (A i)] [Fintype I] in
lemma cval_abs (letters : ∀ i, Roster (A i)) (io : Order I) (f : ∀ i, J i → RationalTable A d)
    (a : K → ℚ) (r : Σ i, Option (J i)) (x : Word A) :
    (cval letters io f a r x).val.natAbs ≤ 2 ^ ((∑ i, widths f a i) + 1) := by
  rw [cval_val]
  have h1 : ((clearFractions (frac f a) r.1 r.2).value x).natAbs ≤ scoreBound (frac f a) r.1 := by
    rw [clearFractions, Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_right _ ((frac f a r.1 r.2).bound x)).trans
      (single_le_sum (f := fun j => (frac f a r.1 j).cap *
        (commonDen (frac f a) r.1 / (frac f a r.1 j).den)) (fun _ _ => Nat.zero_le _)
        (mem_univ r.2))
  have h2 : scoreBound (frac f a) r.1 < half (widths f a r.1) :=
    extraBits_half (scoreBound (frac f a) r.1)
  exact h1.trans (h2.le.trans (half_le_pow
    (single_le_sum (f := widths f a) (fun _ _ => Nat.zero_le _) (mem_univ r.1))))

/-- Reading one table entry for the final comparison. -/
def crow (letters : ∀ i, Roster (A i)) (io : Order I) (f : ∀ i, J i → RationalTable A d)
    (i : K) (x : Word A) (j : J i) : Counted ℚ :=
  ⟨(f i j).value x, addrCost letters io (f i j).scope + scalarBits ((f i j).value x)⟩

/-- One original rational comparison `a i ≤ ∑ j, f i j`, evaluated on a word. -/
def ccompare (letters : ∀ i, Roster (A i)) (io : Order I) (js : ∀ i, Order (J i))
    (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (x : Word A) (i : K) : Counted Bool := do
  let s ← csum (crow letters io f i x) (js i).items
  cle (a i) s

omit [Fintype K] [DecidableEq K] [(i : I) → DecidableEq (A i)] [Fintype I] [(i : I) → Fintype (A i)] in
lemma ccompare_val (letters : ∀ i, Roster (A i)) (io : Order I) (js : ∀ i, Order (J i))
    (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (x : Word A) (i : K) :
    (ccompare letters io js f a x i).val = comparisons RationalTable.value f a x i := by
  have h := Order.sum_eq (js i) (fun j => (f i j).value x)
  simp only [ccompare, bind_val, cle_val, csum_val, crow, comparisons, h]

abbrev cmpB (n alpha V lj : ℕ) : ℕ :=
  sumB lj (n * alpha + 1 + V) V + opB (V + (V + 1) * lj)

omit [DecidableEq K] [(i : I) → DecidableEq (A i)] in
lemma ccompare_cost {letters : ∀ i, Roster (A i)} {alpha lj : ℕ}
    (ha : ∀ i, (letters i).items.length ≤ alpha) (io : Order I) (js : ∀ i, Order (J i))
    (hl : ∀ i, (js i).items.length ≤ lj)
    (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (x : Word A) (i : K) :
    (ccompare letters io js f a x i).cost ≤ cmpB (Fintype.card I) alpha (tableBits f a) lj := by
  have hb (j : J i) : scalarBits ((f i j).value x) ≤ tableBits f a := by
    have := entry_bits_le (f i j) (fun k => x k)
    have := (bits_le_tableV f a i j).trans (tableV_le f a i)
    unfold RationalTable.value; omega
  have hc : ∀ j ∈ (js i).items, (crow letters io f i x j).cost ≤
      Fintype.card I * alpha + 1 + tableBits f a := fun j _ => by
    have := addrCost_le ha io (f i j).scope
    have := hb j
    simp only [crow]; omega
  have hs : ∀ j ∈ (js i).items, Fits (crow letters io f i x j).val (tableBits f a) :=
    fun j _ => Fits.ofBits (hb j)
  have c1 := csum_cost' _ _ (hl i) hc hs
  have f1 := csum_fits' _ _ (hl i) hs
  have fa : Fits (a i) (tableBits f a) :=
    Fits.ofBits ((Nat.le_add_right _ _).trans (tableV_le f a i))
  have c2 := opCost_le' fa f1 (G := tableBits f a + (tableBits f a + 1) * lj)
    (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  simp only [ccompare, bind_cost, cle_cost]
  unfold cmpB opB; omega


end ProductPanel
end ThresholdCounting
