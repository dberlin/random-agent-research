module

public import MonoClockSolve
public import Monomials

@[expose] public section

/-!
# The succinct monomial input of Theorem 1

A monomial is read as a `LocalFraction` through `Monomial.fraction`: "a monomial needs just its
support and two possible product values".  Its denominator is the denominator of its
coefficient, its cap the absolute numerator of its coefficient, and its integer numerator on a
word is the coefficient numerator times the product of the letters over its support -- a scan of
the support, never a table with `2^d` rows.  This file packages that as a `CFrac`, defines the
monomial input length `L`, and proves the size hypotheses of `CFrac.cost_le`.
-/

namespace ThresholdCounting
open Counted Finset ProductPanel


/-! ### A counted product of small integers -/

/-- Product of a list of integers, each multiplication charged. -/
def cprodZ : List ℤ → Counted ℤ
  | [] => pure 1
  | z :: l => do
      let r ← cprodZ l
      imulc z r

lemma cprodZ_val : ∀ l : List ℤ, (cprodZ l).val = l.prod
  | [] => rfl
  | z :: l => by simp [cprodZ, cprodZ_val l]

lemma cprodZ_abs : ∀ (l : List ℤ), (∀ z ∈ l, z.natAbs ≤ 1) → (cprodZ l).val.natAbs ≤ 1
  | [], _ => by simp [cprodZ]
  | z :: l, h => by
    have h1 := h z (by simp)
    have h2 := cprodZ_abs l fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [cprodZ, bind_val, imulc_val, Int.natAbs_mul]
    exact (Nat.mul_le_mul h1 h2).trans_eq (by norm_num)

lemma cprodZ_cost : ∀ (l : List ℤ), (∀ z ∈ l, z.natAbs ≤ 1) →
    (cprodZ l).cost ≤ l.length * 25
  | [], _ => by simp [cprodZ]
  | z :: l, h => by
    have h1 := h z (by simp)
    have h2 := cprodZ_cost l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hz : (z : ℤ).natAbs ≤ 2 ^ 0 := by simpa using h1
    have hr : ((cprodZ l).val : ℤ).natAbs ≤ 2 ^ 0 := by
      simpa using cprodZ_abs l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h3 : opCost ((z : ℤ) : ℚ) (((cprodZ l).val : ℤ) : ℚ) ≤ 25 := by
      have := opCost_fits (Fits.int hz) (Fits.int hr)
      simpa [opB] using this
    simp only [cprodZ, bind_cost, imulc_cost, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-! ### Reading one monomial -/

variable {I K : Type} {J : K → Type} {d : ℕ} [DecidableEq I] [Fintype I]

/-- The support of a monomial, listed in the coordinate order. -/
def monoList (c : Cube) (io : Order I) (m : Monomial I) : List I :=
  io.items.filter fun i => decide (i ∈ m.support c)

lemma monoList_nodup (c : Cube) (io : Order I) (m : Monomial I) :
    (monoList c io m).Nodup := io.unique.filter _

lemma monoList_prod (c : Cube) (io : Order I) (m : Monomial I) (x : I → Bool) :
    ((monoList c io m).map fun i => c.letter (x i)).prod = m.reduced c x := by
  rw [← List.prod_toFinset _ (monoList_nodup c io m)]
  refine prod_congr ?_ fun _ _ => rfl
  ext i
  simp [monoList, io.all i]

lemma monoList_length (c : Cube) (io : Order I) (m : Monomial I) :
    (monoList c io m).length ≤ io.items.length := List.length_filter_le _ _

/-- Reading the reduced product of a monomial on a word: the support is recomputed from the
exponent list (one test per coordinate and factor), then the letters on the support are
multiplied. -/
def creduce (c : Cube) (io : Order I) (m : Monomial I) (x : I → Bool) : Counted ℤ := do
  tick (io.items.length * (m.powers.length + 1))
  cprodZ ((monoList c io m).map fun i => c.letter (x i))

lemma creduce_val (c : Cube) (io : Order I) (m : Monomial I) (x : I → Bool) :
    (creduce c io m x).val = m.reduced c x := by
  simp only [creduce, bind_val, cprodZ_val, monoList_prod]

lemma letter_abs (c : Cube) (b : Bool) : (c.letter b).natAbs ≤ 1 := by
  cases c <;> cases b <;> simp [Cube.letter]

lemma creduce_abs (c : Cube) (io : Order I) (m : Monomial I) (x : I → Bool) :
    (creduce c io m x).val.natAbs ≤ 1 := by
  rw [creduce_val]; exact m.reduced_bound c x

lemma creduce_cost (c : Cube) (io : Order I) (m : Monomial I) (x : I → Bool) :
    (creduce c io m x).cost ≤
      io.items.length * (m.powers.length + 1) + io.items.length * 25 := by
  have h := cprodZ_cost ((monoList c io m).map fun i => c.letter (x i)) (fun z hz => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    exact letter_abs c (x i))
  rw [List.length_map] at h
  have h2 : (monoList c io m).length * 25 ≤ io.items.length * 25 :=
    Nat.mul_le_mul_right _ (monoList_length c io m)
  simp only [creduce, bind_cost, tick_cost]
  omega

/-! ### The monomial `CFrac` -/

variable [Fintype K] [DecidableEq K] [∀ i, Fintype (J i)]

/-- The bit budget of a monomial list: all coefficient and threshold lengths. -/
def monoV (f : ∀ i, J i → Monomial I) (a : K → ℚ) (i : K) : ℕ :=
  scalarBits (a i) + ∑ j, scalarBits (f i j).coeff

/-- The total bit budget. -/
def monoBits (f : ∀ i, J i → Monomial I) (a : K → ℚ) : ℕ := ∑ i, monoV f a i

omit [DecidableEq I] [Fintype I] [DecidableEq K] in
lemma monoV_le (f : ∀ i, J i → Monomial I) (a : K → ℚ) (i : K) :
    monoV f a i ≤ monoBits f a :=
  single_le_sum (f := monoV f a) (fun _ _ => Nat.zero_le _) (mem_univ i)

private lemma sum_le_prod_succ'' {T : Type} (s : Finset T) (F : T → ℕ) :
    ∑ i ∈ s, F i ≤ ∏ i ∈ s, (F i + 1) := by
  classical
  suffices (∑ i ∈ s, F i) + 1 ≤ ∏ i ∈ s, (F i + 1) by omega
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    refine le_trans ?_ (Nat.mul_le_mul_left (F i + 1) ih)
    rw [add_mul, one_mul, mul_add, mul_one]
    omega

omit [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] in
/-- The generic bound behind `inputBits_le`: an additive bit budget bounds the whole score. -/
lemma scoreBound_bound {A : I → Type} (g : ∀ i, Option (J i) → LocalFraction A d) (i : K)
    (cost : Option (J i) → ℕ)
    (h : ∀ o, (g i o).den * ((g i o).cap + 1) ≤ 2 ^ cost o) :
    scoreBound g i ≤ 2 ^ ∑ o, cost o := by
  calc scoreBound g i
      ≤ ∑ o, (g i o).cap * commonDen g i :=
        sum_le_sum fun o _ => Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
    _ = (∑ o, (g i o).cap) * commonDen g i := (sum_mul ..).symm
    _ ≤ (∏ o, ((g i o).cap + 1)) * commonDen g i :=
        Nat.mul_le_mul_right _ (sum_le_prod_succ'' _ _)
    _ = ∏ o, (g i o).den * ((g i o).cap + 1) := by rw [mul_comm, commonDen, prod_mul_distrib]
    _ ≤ ∏ o, 2 ^ cost o := prod_le_prod fun o _ => h o
    _ = _ := prod_pow_eq_pow_sum ..

omit [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] in
lemma commonDen_bound {A : I → Type} (g : ∀ i, Option (J i) → LocalFraction A d) (i : K)
    (cost : Option (J i) → ℕ)
    (h : ∀ o, (g i o).den * ((g i o).cap + 1) ≤ 2 ^ cost o) :
    commonDen g i ≤ 2 ^ ∑ o, cost o := by
  calc commonDen g i = ∏ o, (g i o).den := rfl
    _ ≤ ∏ o, 2 ^ cost o :=
        prod_le_prod fun o _ => (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (h o)
    _ = _ := prod_pow_eq_pow_sum ..

section Frac
variable (c : Cube) (f : ∀ i, J i → Monomial I) (hd : ∀ i j, ((f i j).support c).card ≤ d)
  (a : K → ℚ)

omit [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
lemma mono_cost_bound (i : K) (o : Option (J i)) :
    (withThreshold (encodeMonomials c f hd) a i o).den *
      ((withThreshold (encodeMonomials c f hd) a i o).cap + 1) ≤
      2 ^ (o.elim (scalarBits (a i)) fun j => scalarBits (f i j).coeff) := by
  cases o with
  | none => exact scalarBits_bound (a i)
  | some j => exact scalarBits_bound (f i j).coeff

omit [Fintype K] [DecidableEq K] in
lemma mono_cd_le (i : K) :
    commonDen (withThreshold (encodeMonomials c f hd) a) i ≤ 2 ^ monoV f a i := by
  have h := commonDen_bound (withThreshold (encodeMonomials c f hd) a) i
    (fun o => o.elim (scalarBits (a i)) fun j => scalarBits (f i j).coeff)
    (mono_cost_bound c f hd a i)
  rwa [Fintype.sum_option] at h

omit [Fintype K] [DecidableEq K] in
lemma mono_sb_le (i : K) :
    scoreBound (withThreshold (encodeMonomials c f hd) a) i ≤ 2 ^ monoV f a i := by
  have h := scoreBound_bound (withThreshold (encodeMonomials c f hd) a) i
    (fun o => o.elim (scalarBits (a i)) fun j => scalarBits (f i j).coeff)
    (mono_cost_bound c f hd a i)
  rwa [Fintype.sum_option] at h

omit [Fintype K] [DecidableEq K] in
lemma mono_widths_le (i : K) :
    inputBits (withThreshold (encodeMonomials c f hd) a) i ≤ monoV f a i := by
  have h := Nat.log_mono_right (b := 2) (mono_sb_le c f hd a i)
  rw [Nat.log_pow (by decide)] at h
  exact h

omit [DecidableEq K] in
lemma mono_widths_sum_le :
    (∑ i, inputBits (withThreshold (encodeMonomials c f hd) a) i) ≤ monoBits f a :=
  sum_le_sum fun i _ => mono_widths_le c f hd a i

/-- The per-summand charge of the monomial model. -/
def monoCq (L : ℕ) : ℕ := L * (L + 1) + L * 25 + opB (L ^ 2)

lemma monoCq_le (L : ℕ) (h : 2 ≤ L) : monoCq L ≤ L ^ 12 := by
  have : Fact (2 ≤ L) := ⟨h⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw L 1 L 1 0 := ⟨by simp⟩
  have e : monoCq L = L * (L + 1) + L * 25 + (4 * L ^ 2 + 5) ^ 2 := rfl
  rw [e]
  exact Pw.bound1 L _ h (by decide)

/-- **The monomial input as a `CFrac`.** -/
def monoCFrac (io : Order I) (L : ℕ) (hio : io.items.length ≤ L)
    (hpow : ∀ i j, (f i j).powers.length ≤ L)
    (hco : ∀ i j, scalarBits (f i j).coeff ≤ L) :
    CFrac (fun _ : I => Bool) d J a (monoBits f a) (monoCq L) where
  frac := encodeMonomials c f hd
  cden i j := ⟨(f i j).coeff.den, scalarBits (f i j).coeff⟩
  ccap i j := ⟨(f i j).coeff.num.natAbs, scalarBits (f i j).coeff⟩
  cnum i j x := do
    let r ← creduce c io (f i j) x
    imulc (f i j).coeff.num r
  den_val _ _ := rfl
  cap_val _ _ := rfl
  num_val i j x := by
    simp only [bind_val, imulc_val, creduce_val]
    rfl
  den_cost i j := by
    have := hco i j
    have : L ≤ monoCq L := by unfold monoCq; nlinarith
    simp only
    omega
  cap_cost i j := by
    have := hco i j
    have : L ≤ monoCq L := by unfold monoCq; nlinarith
    simp only
    omega
  num_cost i j x := by
    have h1 := creduce_cost c io (f i j) x
    have h2 : io.items.length * ((f i j).powers.length + 1) ≤ L * (L + 1) :=
      Nat.mul_le_mul hio (Nat.add_le_add_right (hpow i j) 1)
    have h3 : io.items.length * 25 ≤ L * 25 := Nat.mul_le_mul_right _ hio
    have h4 : opCost (((f i j).coeff.num : ℤ) : ℚ) (((creduce c io (f i j) x).val : ℤ) : ℚ) ≤
        opB (L ^ 2) := by
      refine opCost_fits (Fits.int ?_) (Fits.int ?_)
      · exact (rat_num_le _).trans (two_pow_mono ((hco i j).trans (Nat.le_self_pow (by decide) L)))
      · exact (creduce_abs c io (f i j) x).trans Nat.one_le_two_pow
    simp only [bind_cost, imulc_cost]
    unfold monoCq
    omega
  thrBits i := by
    have h := monoV_le f a i
    unfold monoV at h
    omega
  cd_le i := (mono_cd_le c f hd a i).trans (two_pow_mono (monoV_le f a i))
  sb_le i := (mono_sb_le c f hd a i).trans (two_pow_mono (monoV_le f a i))

omit [DecidableEq K] in
@[simp] lemma monoCFrac_frac (io : Order I) (L : ℕ) (hio : io.items.length ≤ L)
    (hpow : ∀ i j, (f i j).powers.length ≤ L)
    (hco : ∀ i j, scalarBits (f i j).coeff ≤ L) :
    (monoCFrac c f hd a io L hio hpow hco).frac = encodeMonomials c f hd := rfl

end Frac

end ThresholdCounting
