module

public import MonoInput

@[expose] public section

/-!
# Theorem 1 for an explicit monomial list: correctness and bit cost

`monoSolve` is `ProductPanel.solve` on the succinct monomial encoding -- the pure algorithm
behind `monomial_counting`, on either cube (`Cube.signs` or `Cube.bits`).  `cmonoSolve` is its
instrumented twin; `mono_bit_cost` shows that the twin returns exactly the same list together
with all original comparisons on it, and that its charge is at most

  `(L + ⌈1/ε⌉ + B)^(18620 · 2^d)`,

where `L = monoInputSize` is the monomial encoding length (one cell per coordinate, per
comparison with its threshold, and per monomial with its exponent list and its coefficient),
plus the tolerance and `v + 2`, and `B = ∏ b i` is the product of the width bounds of the
integer scores.  For a single comparison `B = O(L)` and the bound becomes
`(L + ⌈1/ε⌉)^(55860 · 2^d)`.
-/

namespace ThresholdCounting
open Counted Finset ProductPanel

set_option maxHeartbeats 1000000

variable {I K : Type} {J : K → Type} {d : ℕ} {ε : ℚ}
variable [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [∀ i, Fintype (J i)]

/-- The two letters of a fair coordinate. -/
def boolRoster : Roster Bool := ⟨false, [true], by simp, fun b => by cases b <;> simp⟩

omit [DecidableEq I] [Fintype I] in
lemma scalarBits_fair (i : I) (x : Bool) : scalarBits (fairLaw i x) = 3 := by
  have h2 : Nat.log 2 2 = 1 := by simpa using Nat.log_pow (b := 2) (by decide) 1
  norm_num [fairLaw, scalarBits, h2]

lemma two_le_scalarBits (q : ℚ) : 2 ≤ scalarBits q := by unfold scalarBits; omega

/-- **The monomial input length.**  One cell per coordinate (`v`), one per comparison with its
threshold, one per monomial with its binary exponent list and the binary length of its coefficient,
the tolerance, and two. -/
def monoInputSize (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
    (f : ∀ i, J i → Monomial I) (a : K → ℚ) (ε : ℚ) : ℕ :=
  io.items.length + ko.items.length +
    (ko.items.map fun i => 1 + scalarBits (a i) +
      ((js i).items.map fun j =>
        1 + (f i j).powerSize + scalarBits (f i j).coeff).sum).sum +
    scalarBits ε + 2

section Size
variable (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
  (f : ∀ i, J i → Monomial I) (a : K → ℚ) (ε : ℚ)

omit [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
lemma mis_two : 2 ≤ monoInputSize io ko js f a ε := by unfold monoInputSize; omega

omit [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
lemma mis_three : 3 ≤ monoInputSize io ko js f a ε := by
  have := two_le_scalarBits ε
  unfold monoInputSize; omega

omit [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
lemma mis_io : Fintype.card I ≤ monoInputSize io ko js f a ε := by
  rw [← io.length]; unfold monoInputSize; omega

omit [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
lemma mis_ko : ko.items.length ≤ monoInputSize io ko js f a ε := by
  unfold monoInputSize; omega

omit [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
lemma mis_eps : scalarBits ε ≤ monoInputSize io ko js f a ε := by unfold monoInputSize; omega

omit [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
lemma mis_js (i : K) : (js i).items.length ≤ monoInputSize io ko js f a ε := by
  have h1 := List.length_le_sum_map (js i).items
    (fun j => (f i j).powerSize + scalarBits (f i j).coeff)
  have h2 := List.mem_le_sum_map ko.items (fun i => 1 + scalarBits (a i) +
    ((js i).items.map fun j =>
      1 + (f i j).powerSize + scalarBits (f i j).coeff).sum) (ko.all i)
  unfold monoInputSize
  have e : ((js i).items.map fun j =>
      1 + ((f i j).powerSize + scalarBits (f i j).coeff)).sum =
      ((js i).items.map fun j =>
      1 + (f i j).powerSize + scalarBits (f i j).coeff).sum := by
    refine congrArg List.sum (List.map_congr_left fun j _ => ?_); omega
  rw [e] at h1
  omega

omit [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
lemma mis_len : (termOrder ko js).items.length ≤ monoInputSize io ko js f a ε := by
  rw [termOrder_length]
  have h := List.sum_map_mono ko.items (fun i => (js i).items.length + 1)
    (fun i => 1 + scalarBits (a i) + ((js i).items.map fun j =>
      1 + (f i j).powerSize + scalarBits (f i j).coeff).sum) (fun i _ => by
      have h1 := List.length_le_sum_map (js i).items
        (fun j => (f i j).powerSize + scalarBits (f i j).coeff)
      have e : ((js i).items.map fun j =>
          1 + ((f i j).powerSize + scalarBits (f i j).coeff)).sum =
          ((js i).items.map fun j =>
          1 + (f i j).powerSize + scalarBits (f i j).coeff).sum := by
        refine congrArg List.sum (List.map_congr_left fun j _ => ?_); omega
      rw [e] at h1
      omega)
  unfold monoInputSize; omega

omit [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
lemma mis_pow (i : K) (j : J i) :
    (f i j).powerSize ≤ monoInputSize io ko js f a ε := by
  have h1 := List.mem_le_sum_map (js i).items
    (fun j => 1 + (f i j).powerSize + scalarBits (f i j).coeff) ((js i).all j)
  have h2 := List.mem_le_sum_map ko.items (fun i => 1 + scalarBits (a i) +
    ((js i).items.map fun j =>
      1 + (f i j).powerSize + scalarBits (f i j).coeff).sum) (ko.all i)
  unfold monoInputSize; omega

omit [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
lemma mis_coeff (i : K) (j : J i) :
    scalarBits (f i j).coeff ≤ monoInputSize io ko js f a ε := by
  have h1 := List.mem_le_sum_map (js i).items
    (fun j => 1 + (f i j).powerSize + scalarBits (f i j).coeff) ((js i).all j)
  have h2 := List.mem_le_sum_map ko.items (fun i => 1 + scalarBits (a i) +
    ((js i).items.map fun j =>
      1 + (f i j).powerSize + scalarBits (f i j).coeff).sum) (ko.all i)
  unfold monoInputSize; omega

omit [DecidableEq I] [Fintype I] [DecidableEq K] in
lemma mis_bits : monoBits f a ≤ monoInputSize io ko js f a ε := by
  have h := List.sum_map_mono ko.items (monoV f a)
    (fun i => 1 + scalarBits (a i) + ((js i).items.map fun j =>
      1 + (f i j).powerSize + scalarBits (f i j).coeff).sum) (fun i _ => by
      have h1 := List.sum_map_mono (js i).items (fun j => scalarBits (f i j).coeff)
        (fun j => 1 + (f i j).powerSize + scalarBits (f i j).coeff) (fun j _ => by omega)
      have h2 := Order.sum_eq (js i) (fun j => scalarBits (f i j).coeff)
      unfold monoV; omega)
  have e : monoBits f a = (ko.items.map (monoV f a)).sum := (Order.sum_eq ko _).symm
  unfold monoInputSize; omega

end Size

section Run

/-- The widths of the monomial instance (the paper's `b i` is this plus two). -/
abbrev mwidths (c : Cube) (f : ∀ i, J i → Monomial I)
    (hd : ∀ i j, ((f i j).support c).card ≤ d) (a : K → ℚ) : K → ℕ :=
  inputBits (withThreshold (encodeMonomials c f hd) a)

/-- **The pure algorithm of Theorem 1 on an explicit monomial list**, on either cube. -/
def monoSolve (c : Cube) (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
    (f : ∀ i, J i → Monomial I) (hd : ∀ i j, ((f i j).support c).card ≤ d) (a : K → ℚ)
    (he : 0 < ε) :=
  ProductPanel.solve (fairLaw (I := I)) (fun _ => boolRoster) io ko js he
    (encodeMonomials c f hd) a

/-- Its certificate: the empirical law of the `k` answers on the returned list is within
`3ε/4 ≤ ε` of the true law, for every event. -/
theorem monoSolve_spec (c : Cube) (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
    (f : ∀ i, J i → Monomial I) (hd : ∀ i j, ((f i j).support c).card ≤ d) (a : K → ℚ)
    (he : 0 < ε) (hr : ε ≤ 1) :
    Accurate (fairLaw (I := I)) (comparisons (Monomial.value c) f a)
      (mwidths c f hd a) d ε (monoSolve c io ko js f hd a he) := by
  have h := solve_spec (fairLaw (I := I)) (fun _ => boolRoster) io ko js he hr
    (encodeMonomials c f hd) a (fun _ _ => by norm_num [fairLaw])
    (fun _ => by norm_num [fairLaw])
  have e : comparisons LocalFraction.value (encodeMonomials c f hd) a =
      comparisons (Monomial.value c) f a := by
    funext x i; simp only [comparisons, encodeMonomials, Monomial.fraction_value]
  rw [e] at h
  exact h

private lemma summand_length {D : Type} [Fintype D] (o : Order D) :
    o.items.length = Fintype.card D := by
  classical
  exact o.length

/-- The `CFrac` of the run, at the input length `L = monoInputSize`. -/
def monoG (c : Cube) (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
    (f : ∀ i, J i → Monomial I) (hd : ∀ i j, ((f i j).support c).card ≤ d) (a : K → ℚ)
    (ε : ℚ) : CFrac (fun _ : I => Bool) d J a (monoBits f a)
    (monoCq (monoInputSize io ko js f a ε)) :=
  monoCFrac c f hd a io (monoInputSize io ko js f a ε)
    (by rw [io.length]; exact mis_io io ko js f a ε)
    (by rw [← summand_length ko]; exact mis_ko io ko js f a ε)
    (fun i => by rw [← summand_length (js i)]; exact mis_js io ko js f a ε i)
    (fun i j => mis_pow io ko js f a ε i j) (fun i j => mis_coeff io ko js f a ε i j)

omit [DecidableEq K] in
lemma monoG_frac (c : Cube) (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
    (f : ∀ i, J i → Monomial I) (hd : ∀ i j, ((f i j).support c).card ≤ d) (a : K → ℚ)
    (ε : ℚ) : (monoG c io ko js f hd a ε).frac = encodeMonomials c f hd := rfl

omit [DecidableEq K] in
lemma monoG_widths (c : Cube) (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
    (f : ∀ i, J i → Monomial I) (hd : ∀ i j, ((f i j).support c).card ≤ d) (a : K → ℚ)
    (ε : ℚ) : (monoG c io ko js f hd a ε).widths = mwidths c f hd a := rfl

/-- **The instrumented twin.** -/
def cmonoSolve (c : Cube) (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
    (f : ∀ i, J i → Monomial I) (hd : ∀ i j, ((f i j).support c).card ≤ d) (a : K → ℚ)
    (he : 0 < ε) :=
  (monoG c io ko js f hd a ε).ctables (fairLaw (I := I)) (fun _ => boolRoster) io ko js he

/-- **Theorem 1, monomial model: correctness and bit cost.**  The instrumented twin returns the
list of `monoSolve` together with all original monomial comparisons evaluated on it, and is
charged at most `(L + ⌈1/ε⌉ + B)^(18620 · 2^d)`. -/
theorem mono_bit_cost (c : Cube) (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
    (f : ∀ i, J i → Monomial I) (hd : ∀ i j, ((f i j).support c).card ≤ d) (a : K → ℚ)
    (he : 0 < ε) :
    ((cmonoSolve c io ko js f hd a he).val.1 = (monoSolve c io ko js f hd a he).1 ∧
      ∀ j i, (cmonoSolve c io ko js f hd a he).val.2 j i =
        comparisons (Monomial.value c) f a ((monoSolve c io ko js f hd a he).1 j) i) ∧
    (cmonoSolve c io ko js f hd a he).cost ≤
      (monoInputSize io ko js f a ε + ⌈1/ε⌉₊ + PanelCost.size (mwidths c f hd a)) ^
        (18620 * 2 ^ d) := by
  have hval := (monoG c io ko js f hd a ε).ctables_val (fairLaw (I := I))
    (fun _ => boolRoster) io ko js he
  have hcomp : ∀ (x : Word fun _ : I => Bool) (i : K),
      comparisons LocalFraction.value (monoG c io ko js f hd a ε).frac a x i =
      comparisons (Monomial.value c) f a x i := by
    intro x i
    simp only [monoG_frac, comparisons, encodeMonomials, Monomial.fraction_value]
  refine ⟨⟨hval.1, fun j i => (hval.2 j i).trans (hcomp _ i)⟩, ?_⟩
  have hL2 : 2 ≤ monoInputSize io ko js f a ε := mis_two io ko js f a ε
  have hcost := (monoG c io ko js f hd a ε).cost_le (fairLaw (I := I)) (fun _ => boolRoster)
    io ko js he (monoInputSize io ko js f a ε) hL2
    (mis_io io ko js f a ε) (mis_ko io ko js f a ε)
    (fun i => by
      have := mis_two io ko js f a ε
      simp only [boolRoster, Roster.items]
      omega)
    (fun i x => by rw [scalarBits_fair]; exact mis_three io ko js f a ε)
    (fun i => mis_js io ko js f a ε i) (mis_len io ko js f a ε) (mis_eps io ko js f a ε)
    ((mis_bits io ko js f a ε).trans (Nat.le_self_pow (by decide) _))
    (mono_widths_sum_le c f hd a) (monoCq_le _ hL2)
  exact hcost

omit [Fintype K] [DecidableEq K] in
/-- The paper's `b i`: the least `b ≥ 2` with `2 U_i < 2^b`, where `U_i` is the score bound. -/
theorem mono_width_minimal (c : Cube) (f : ∀ i, J i → Monomial I)
    (hd : ∀ i j, ((f i j).support c).card ≤ d) (a : K → ℚ) (i : K) :
    2 ≤ mwidths c f hd a i + 2 ∧
    2 * scoreBound (withThreshold (encodeMonomials c f hd) a) i <
      2 ^ (mwidths c f hd a i + 2) ∧
    ∀ b, 2 ≤ b → 2 * scoreBound (withThreshold (encodeMonomials c f hd) a) i < 2 ^ b →
      mwidths c f hd a i + 2 ≤ b := by
  refine ⟨by omega, ((extraBits_minimal _ _).mp (le_refl _)).2, fun b h2 hb => ?_⟩
  exact (extraBits_minimal _ b).mpr ⟨h2, hb⟩

omit [DecidableEq K] in
/-- The product `B = ∏ b i` of the paper. -/
lemma mono_B_eq (c : Cube) (f : ∀ i, J i → Monomial I)
    (hd : ∀ i j, ((f i j).support c).card ≤ d) (a : K → ℚ) : PanelCost.size (mwidths c f hd a) = ∏ i, (mwidths c f hd a i + 2) := rfl

end Run

/-! ### A single comparison -/

section Single
variable [Unique K]

/-- **Theorem 1 as stated in the paper.**  For a single explicit monomial comparison
`P(X) ≥ a` of degree at most `d` on `v` independent uniform signs (or bits), the instrumented
algorithm returns a list of supported words on which the frequency of the answer estimates
`Prob[P(X) ≥ a]` to additive error `ε`, in `(L + ⌈1/ε⌉)^(55860 · 2^d)` bit operations. -/
theorem monomial_bit_cost (c : Cube) (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
    (f : ∀ i, J i → Monomial I) (hd : ∀ i j, ((f i j).support c).card ≤ d) (a : K → ℚ)
    (he : 0 < ε) (hr : ε ≤ 1) :
    ((cmonoSolve c io ko js f hd a he).val.1 = (monoSolve c io ko js f hd a he).1 ∧
      ∀ j i, (cmonoSolve c io ko js f hd a he).val.2 j i =
        comparisons (Monomial.value c) f a ((monoSolve c io ko js f hd a he).1 j) i) ∧
    (∀ j, 0 < wordMass (fairLaw (I := I)) ((monoSolve c io ko js f hd a he).1 j)) ∧
    |eventFrequency (monoSolve c io ko js f hd a he).1
        (fun x => decide (a default ≤ ∑ j, (f default j).value c x)) -
      eventMass (fairLaw (I := I))
        (fun x => decide (a default ≤ ∑ j, (f default j).value c x))| ≤ ε ∧
    (cmonoSolve c io ko js f hd a he).cost ≤
      (monoInputSize io ko js f a ε + ⌈1/ε⌉₊) ^ (55860 * 2 ^ d) := by
  obtain ⟨hv, hc⟩ := mono_bit_cost c io ko js f hd a he
  obtain ⟨-, hsupp, hev, -⟩ := monoSolve_spec c io ko js f hd a he hr
  refine ⟨hv, hsupp, ?_, ?_⟩
  · have h := (hev fun b => b default).2
    have e : ((fun b : K → Bool => b default) ∘ comparisons (Monomial.value c) f a) =
        fun x => decide (a default ≤ ∑ j, (f default j).value c x) := rfl
    rw [e] at h
    linarith [h, (by positivity : (0:ℚ) ≤ ε)]
  · set L := monoInputSize io ko js f a ε with hL
    have hL2 : 2 ≤ L := mis_two io ko js f a ε
    have hs : PanelCost.size (mwidths c f hd a) = mwidths c f hd a default + 2 := by
      unfold PanelCost.size; exact Fintype.prod_unique _
    have hw : mwidths c f hd a default ≤ L :=
      (mono_widths_le c f hd a default).trans
        ((monoV_le f a default).trans (mis_bits io ko js f a ε))
    have hE : 1 ≤ ⌈1/ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have hX : L + ⌈1/ε⌉₊ + PanelCost.size (mwidths c f hd a) ≤ (L + ⌈1/ε⌉₊) ^ 3 := by
      have h3 : 3 ≤ L + ⌈1/ε⌉₊ := by omega
      have h9 : 9 * (L + ⌈1/ε⌉₊) ≤ (L + ⌈1/ε⌉₊) ^ 3 := by
        calc 9 * (L + ⌈1/ε⌉₊) = 3 * 3 * (L + ⌈1/ε⌉₊) := by ring
          _ ≤ (L + ⌈1/ε⌉₊) * (L + ⌈1/ε⌉₊) * (L + ⌈1/ε⌉₊) := by gcongr
          _ = _ := by ring
      rw [hs]; omega
    calc (cmonoSolve c io ko js f hd a he).cost ≤ _ := hc
      _ ≤ ((L + ⌈1/ε⌉₊) ^ 3) ^ (18620 * 2 ^ d) := Nat.pow_le_pow_left hX _
      _ = _ := by rw [← pow_mul]; congr 1; ring

end Single

end ThresholdCounting
