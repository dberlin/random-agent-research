module

public import Clock2Tables

@[expose] public section

/-! Theorem 1, running time: the instrumented twin `ctables` of `ProductPanel.tables` returns
the same list (and all original comparisons on it) and is charged at most
`(L + ⌈1/ε⌉ + B) ^ (18620 * 2^d)`. -/
namespace ThresholdCounting
open Counted Finset ProductPanel

set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

lemma Pw.of_le {T E x y a b : ℕ} [inst : Pw T E y a b] (h : x ≤ y) : Pw T E x a b :=
  ⟨h.trans inst.le⟩

lemma le_sq_add3 (r : ℕ) : r ≤ (r + 3)^2 := by nlinarith

lemma List.sum_map_mono {P : Type} (l : List P) (F G : P → ℕ) (h : ∀ p ∈ l, F p ≤ G p) :
    (l.map F).sum ≤ (l.map G).sum := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    have h1 := h q (by simp)
    have h2 := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    simp only [List.map_cons, List.sum_cons]; omega

lemma List.sum_map_le_two {P : Type} (l : List P) (F G : P → ℕ) (h : ∀ p ∈ l, F p ≤ 2 * G p) :
    (l.map F).sum ≤ 2 * (l.map G).sum := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    have h1 := h q (by simp)
    have h2 := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    simp only [List.map_cons, List.sum_cons]; omega

lemma List.length_sigma_sum {P : Type} {Q : P → Type} (l : List P) (g : ∀ p, List (Q p)) :
    (l.sigma g).length = (l.map fun p => (g p).length).sum := by
  induction l with
  | nil => simp
  | cons q qs ih => simp [List.sigma_cons, ih]

/-- All polynomial bounds used in the final theorem, in one place. `X` is the base
`L + ⌈1/ε⌉ + B`; the other variables are the quantities of the run. -/
lemma final_poly (X n L kk len S V E B sε cB p h rc K' Q' lj Dr : ℕ) (hX : 2 ≤ X)
    (hn : n ≤ X) (hL : L ≤ X) (hkk : kk ≤ X) (hlen : len ≤ X) (hlj : lj ≤ X)
    (hS : S ≤ X^2) (hV : V ≤ X^2) (hE : E ≤ X) (hB : B ≤ X) (hsε : sε ≤ X)
    (hcB : cB ≤ B^2) (hp : p ≤ 8*B^2*(len+1)*E+1) (hh : h ≤ Dr) (hrc : rc ≤ 4*B^2*E)
    (hK : K' ≤ 4*(S+1)*(8*B^8*E)) (hQ : Q' ≤ 32*(8*B^8*E)^2)
    (hDr : Dr ≤ B^2 * ((4*(S+1)*(8*B^8*E)) *
      (32*((4*(S+1)*(8*B^8*E))+1)^2 * (32*(8*B^8*E)^2)))) :
    32 * (n+1)^2 * (h+1) * rc ≤ X^133 ∧
    phaseEvalB kk S (evB n L V) (S+1) p + n * repB L L ≤ X^133 ∧
    pinB n + (phaseR S (S+1) p + 3)^2 ≤ X^133 ∧
    sε + (4 + cB) ≤ X^133 ∧
    kk * (compB lj n L V + 1) ≤ X^60 ∧
    paramsB kk len (sε + B^2 + len + S + 3) ≤ X^60 ∧
    rosterB2 kk S B Dr K' Q' (sε + B^2 + S + kk + 1)
      (S + 32 * (K'+1)^2 + Q' + K' + 1) ≤ X^256 ∧
    kk * (cmpB n L V lj + 1) ≤ X^21 := by
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 n 1 0 := ⟨by simpa using hn⟩
  have : Pw X 1 L 1 0 := ⟨by simpa using hL⟩
  have : Pw X 1 kk 1 0 := ⟨by simpa using hkk⟩
  have : Pw X 1 len 1 0 := ⟨by simpa using hlen⟩
  have : Pw X 1 lj 1 0 := ⟨by simpa using hlj⟩
  have : Pw X 1 S 2 0 := ⟨by simpa using hS⟩
  have : Pw X 1 V 2 0 := ⟨by simpa using hV⟩
  have : Pw X 1 E 1 0 := ⟨by simpa using hE⟩
  have : Pw X 1 B 1 0 := ⟨by simpa using hB⟩
  have : Pw X 1 sε 1 0 := ⟨by simpa using hsε⟩
  have ip : Pw X 1 p _ _ := Pw.of_le hp
  have ic : Pw X 1 cB _ _ := Pw.of_le hcB
  have ih : Pw X 1 h _ _ := Pw.of_le (hh.trans hDr)
  have iD : Pw X 1 Dr _ _ := Pw.of_le hDr
  have irc : Pw X 1 rc _ _ := Pw.of_le hrc
  have iK : Pw X 1 K' _ _ := Pw.of_le hK
  have iQ : Pw X 1 Q' _ _ := Pw.of_le hQ
  exact ⟨Pw.bound1 X _ hX (by decide), Pw.bound1 X _ hX (by decide),
    Pw.bound1 X _ hX (by decide), Pw.bound1 X _ hX (by decide), Pw.bound1 X _ hX (by decide),
    Pw.bound1 X _ hX (by decide), Pw.bound1 X _ hX (by decide), Pw.bound1 X _ hX (by decide)⟩

lemma pow_two_mul_le (X a b c : ℕ) (h1 : 1 ≤ X) (h : a * 2 + b ≤ c) :
    (X^a)^2 * X^b ≤ X^c := by
  rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right h1 h

lemma tables_arith (X d : ℕ) (hX : 2 ≤ X) :
    X^60 + (X^60 + (X^256 + ((X^133)^(KK*(2^(d+1)-1)) + (X^133)^2*(X^133+1) + (X^133)^2 * X^21))) ≤
      X^(18620 * 2^d) := by
  have hq : 1 ≤ 2^(d+1) - 1 := by have := Nat.one_le_two_pow (n := d); rw [pow_succ]; omega
  have hq2 : 9310 * (2^(d+1) - 1) + 3 ≤ 18620 * 2^d := by
    have := Nat.one_le_two_pow (n := d); rw [pow_succ]; omega
  generalize 2^(d+1) - 1 = q at hq hq2 ⊢
  have h1 : 1 ≤ X := by omega
  have a1 : X^60 ≤ X^(9310*q) := Nat.pow_le_pow_right h1 (by omega)
  have a2 : X^256 ≤ X^(9310*q) := Nat.pow_le_pow_right h1 (by omega)
  have a3 : (X^133)^(KK*q) = X^(9310*q) := by
    simp only [KK]; rw [← pow_mul]; congr 1; ring
  have a4 : (X^133)^2 * (X^133+1) ≤ X^(9310*q) := by
    have : X^133 + 1 ≤ X^134 := by
      have := Nat.one_le_pow 133 X h1
      calc X^133 + 1 ≤ X^133 * 2 := by omega
        _ ≤ X^133 * X := Nat.mul_le_mul_left _ hX
        _ = X^134 := by rw [← pow_succ]
    exact (Nat.mul_le_mul_left _ this).trans (pow_two_mul_le X 133 134 _ h1 (by omega))
  have a5 : (X^133)^2 * X^21 ≤ X^(9310*q) := by
    exact pow_two_mul_le X 133 21 _ h1 (by omega)
  have a6 : 6 * X^(9310*q) ≤ X^(18620 * 2^d) := by
    calc 6 * X^(9310*q) ≤ X^3 * X^(9310*q) :=
          Nat.mul_le_mul_right _ ((by decide : 6 ≤ 2^3).trans (Nat.pow_le_pow_left hX 3))
      _ = X^(3 + 9310*q) := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right h1 (by omega)
  rw [a3]; omega

namespace ProductPanel

variable {K I : Type} {A : I → Type} {J : K → Type} {d : ℕ} {ε : ℚ}
variable [Fintype K] [DecidableEq K] [∀ i, Fintype (J i)]
    [DecidableEq I] [∀ i, DecidableEq (A i)] [Fintype I] [∀ i, Fintype (A i)]

omit [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
lemma termOrder_length (ko : Order K) (js : ∀ i, Order (J i)) :
    (termOrder ko js).items.length = (ko.items.map fun i => (js i).items.length + 1).sum := by
  simp [termOrder, List.length_sigma_sum]

/-- The input length `L`: one cell per coordinate and per letter with the binary length of its
weight; one cell per comparison with its threshold; for every table one cell, its scope size
and the binary lengths of all its entries (`RationalTable.bits`); the accuracy `ε`; plus two. -/
def tableInputSize (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (js : ∀ i, Order (J i)) (f : ∀ i, J i → RationalTable A d) (a : K → ℚ)
    (ε : ℚ) : ℕ :=
  io.items.length +
    (io.items.map fun i => ((letters i).items.map fun x => 1 + scalarBits (w i x)).sum).sum +
  ko.items.length +
    (ko.items.map fun i => 1 + scalarBits (a i) +
      ((js i).items.map fun j => 1 + ((f i j).scope.card + (f i j).bits)).sum).sum +
  scalarBits ε + 2

section size
variable (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (js : ∀ i, Order (J i)) (f : ∀ i, J i → RationalTable A d) (a : K → ℚ)
    (ε : ℚ)

omit [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] [(i : I) → DecidableEq (A i)] [Fintype I] in
lemma tis_two : 2 ≤ tableInputSize w letters io ko js f a ε := Nat.le_add_left _ _

omit [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] [(i : I) → DecidableEq (A i)] [Fintype I] in
lemma tis_eps : scalarBits ε ≤ tableInputSize w letters io ko js f a ε := by
  unfold tableInputSize; omega

omit [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] [(i : I) → DecidableEq (A i)] in
lemma tis_io : Fintype.card I ≤ tableInputSize w letters io ko js f a ε := by
  rw [← io.length]; unfold tableInputSize; omega

omit [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] [(i : I) → DecidableEq (A i)] [Fintype I] in
lemma tis_ko : ko.items.length ≤ tableInputSize w letters io ko js f a ε := by
  unfold tableInputSize; omega

omit [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] [(i : I) → DecidableEq (A i)] [Fintype I] in
lemma tis_letters (i : I) :
    (letters i).items.length ≤ tableInputSize w letters io ko js f a ε := by
  have h1 := List.length_le_sum_map (letters i).items (fun x => scalarBits (w i x))
  have h2 := List.mem_le_sum_map io.items
    (fun i => ((letters i).items.map fun x => 1 + scalarBits (w i x)).sum) (io.all i)
  unfold tableInputSize; omega

omit [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] [(i : I) → DecidableEq (A i)] [Fintype I] in
lemma tis_weight (i : I) (x : A i) :
    scalarBits (w i x) ≤ tableInputSize w letters io ko js f a ε := by
  have h1 := List.mem_le_sum_map (letters i).items (fun x => 1 + scalarBits (w i x))
    ((letters i).all x)
  have h2 := List.mem_le_sum_map io.items
    (fun i => ((letters i).items.map fun x => 1 + scalarBits (w i x)).sum) (io.all i)
  unfold tableInputSize; omega

omit [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] [(i : I) → DecidableEq (A i)] [Fintype I] in
lemma tis_js (i : K) : (js i).items.length ≤ tableInputSize w letters io ko js f a ε := by
  have h1 := List.length_le_sum_map (js i).items (fun j => (f i j).scope.card + (f i j).bits)
  have h2 := List.mem_le_sum_map ko.items (fun i => 1 + scalarBits (a i) +
      ((js i).items.map fun j => 1 + ((f i j).scope.card + (f i j).bits)).sum) (ko.all i)
  unfold tableInputSize; omega

omit [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
omit [(i : I) → DecidableEq (A i)] [Fintype I] in
lemma tis_len :
    (termOrder ko js).items.length ≤ tableInputSize w letters io ko js f a ε := by
  rw [termOrder_length]
  have h := List.sum_map_mono ko.items (fun i => (js i).items.length + 1)
    (fun i => 1 + scalarBits (a i) +
      ((js i).items.map fun j => 1 + ((f i j).scope.card + (f i j).bits)).sum) (fun i _ => by
      have := List.length_le_sum_map (js i).items
        (fun j => (f i j).scope.card + (f i j).bits)
      omega)
  unfold tableInputSize; omega

omit [DecidableEq K] [(i : I) → DecidableEq (A i)] [Fintype I] in
lemma tis_bits : tableBits f a ≤ 2 * tableInputSize w letters io ko js f a ε := by
  have h := List.sum_map_le_two ko.items (tableV f a) (fun i => 1 + scalarBits (a i) +
      ((js i).items.map fun j => 1 + ((f i j).scope.card + (f i j).bits)).sum) (fun i _ => by
      have h1 := List.sum_map_le_two (js i).items (fun j => 2 * (f i j).bits)
        (fun j => 1 + ((f i j).scope.card + (f i j).bits)) (fun j _ => by omega)
      have h2 := Order.sum_eq (js i) (fun j => 2 * (f i j).bits)
      unfold tableV; omega)
  have e : tableBits f a = (ko.items.map (tableV f a)).sum := (Order.sum_eq ko _).symm
  unfold tableInputSize; omega

end size

lemma ceil_scaled_le {ε : ℚ} {c m M E : ℕ} (hc : c ≤ M) (hE : ε⁻¹ ≤ (E : ℚ)) (he : 0 < ε) :
    ⌈1 / (ε / ((m : ℚ) * c))⌉₊ ≤ m * M * E := by
  rw [Nat.ceil_le, one_div_div, div_eq_mul_inv]
  have h0 : (0:ℚ) ≤ ε⁻¹ := by positivity
  have hc' : (c : ℚ) ≤ M := by exact_mod_cast hc
  push_cast
  gcongr

theorem tables_bit_cost (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (js : ∀ i, Order (J i)) (he : 0 < ε)
    (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) :
    ((ctables w letters io ko js he f a).val.1 = (tables w letters io ko js he f a).1 ∧
      ∀ j i, (ctables w letters io ko js he f a).val.2 j i =
        comparisons RationalTable.value f a ((tables w letters io ko js he f a).1 j) i) ∧
    (ctables w letters io ko js he f a).cost ≤
      (tableInputSize w letters io ko js f a ε + ⌈1/ε⌉₊ + PanelCost.size (widths f a)) ^
        (18620 * 2^d) := by
  refine ⟨ctables_val w letters io ko js he f a, ?_⟩
  rw [one_div]
  set L := tableInputSize w letters io ko js f a ε with hLdef
  set X := L + ⌈ε⁻¹⌉₊ + PanelCost.size (widths f a) with hXdef
  have hL2 : 2 ≤ L := tis_two w letters io ko js f a ε
  have hX : 2 ≤ X := by omega
  have hLX : L ≤ X := by omega
  have hXsq : 2 * L ≤ X^2 := by nlinarith
  have hcB : Fintype.card (Box (widths f a)) ≤ (PanelCost.size (widths f a))^2 := (panel_parameters (widths f a)).2.1
  have hceil : ε⁻¹ ≤ ((⌈ε⁻¹⌉₊ : ℕ) : ℚ) := Nat.le_ceil _
  have hrc : ⌈1 / precision (widths f a) ε⌉₊ ≤ 4 * (PanelCost.size (widths f a))^2 * ⌈ε⁻¹⌉₊ := by
    have := ceil_scaled_le (m := 4) hcB hceil he
    simpa [precision] using this
  have hp : phasePrecision (localAccuracy ε (Fintype.card (Box (widths f a)))
      (termOrder ko js).items.length) ≤
      8 * (PanelCost.size (widths f a))^2 * ((termOrder ko js).items.length + 1) * ⌈ε⁻¹⌉₊ + 1 := by
    unfold phasePrecision
    refine Nat.add_le_add_right ((Nat.log_le_self _ _).trans ?_) 1
    have hc2 : Fintype.card (Box (widths f a)) * ((termOrder ko js).items.length + 1) ≤
        (PanelCost.size (widths f a))^2 * ((termOrder ko js).items.length + 1) :=
      Nat.mul_le_mul_right _ hcB
    have := ceil_scaled_le (m := 8) hc2 hceil he
    have e : localAccuracy ε (Fintype.card (Box (widths f a))) (termOrder ko js).items.length =
        ε / (((8 : ℕ) : ℚ) * ((Fintype.card (Box (widths f a)) * ((termOrder ko js).items.length + 1) : ℕ) : ℚ)) := by
      unfold localAccuracy; push_cast; ring
    rw [e]
    exact this.trans_eq (by ring)
  have hS := widths_sum_le f a
  have hV := tis_bits w letters io ko js f a ε
  obtain ⟨p1, p2, p3, p4, p5, p5', p6, p7⟩ := final_poly X (Fintype.card I) L ko.items.length
    (termOrder ko js).items.length (∑ i, (widths f a) i) (tableBits f a) ⌈ε⁻¹⌉₊ (PanelCost.size (widths f a))
    (scalarBits ε) (Fintype.card (Box (widths f a)))
    (phasePrecision (localAccuracy ε (Fintype.card (Box (widths f a))) (termOrder ko js).items.length))
    (panelRoster ko (widths f a) he).items.length ⌈1 / precision (widths f a) ε⌉₊ (rosterPrimes (widths f a) ε)
    (rosterShifts (widths f a) ε) L (PanelCost.draws (∑ i, (widths f a) i) (PanelCost.size (widths f a)) ⌈ε⁻¹⌉₊) hX
    ((tis_io w letters io ko js f a ε).trans hLX) hLX
    ((tis_ko w letters io ko js f a ε).trans hLX)
    ((tis_len w letters io ko js f a ε).trans hLX) hLX
    ((hS.trans hV).trans hXsq) (hV.trans hXsq) (by omega) (by omega)
    ((tis_eps w letters io ko js f a ε).trans hLX) hcB hp
    (PanelCost.enumeration ko (widths f a) he).2 hrc (rosterPrimes_le (widths f a) he) (rosterShifts_le (widths f a) he) le_rfl
  have hW : ∀ i x, Fits (w i x) L := fun i x =>
    Fits.ofBits (tis_weight w letters io ko js f a ε i x)
  have ha : ∀ i, (letters i).items.length ≤ L := tis_letters w letters io ko js f a ε
  have hXL : L ≤ X^133 := hLX.trans (Nat.le_self_pow (by decide) X)
  have hRle : phaseR (∑ i, (widths f a) i) ((∑ i, (widths f a) i) + 1)
      (phasePrecision (localAccuracy ε (Fintype.card (Box (widths f a))) (termOrder ko js).items.length)) ≤
      X^133 := by
    exact (le_sq_add3 _).trans ((Nat.le_add_left _ _).trans p3)
  have hρ : Fits (precision (widths f a) ε) (scalarBits ε + (4 + Fintype.card (Box (widths f a)))) :=
    (Fits.ofBits le_rfl).div (fits_lit4.mul (Fits.natSelf _))
  have hT : 32 * (Fintype.card I + 1)^2 * ((panelRoster ko (widths f a) he).items.length + 1) *
      ⌈1 / precision (widths f a) ε⌉₊ ≤ X^133 := p1
  have csup := csupported_cost w letters io hW ha d (X^133) (precision (widths f a) ε)
    (precision_pos (widths f a) he) (panelRoster ko (widths f a) he) (ctests letters io ko js ε f a)
    (termOrder ko js).items.length _ _
    (fun u => ccompile_bdd ko (termOrder ko js) ε (clearFractions (frac f a))
      (cval letters io f a) (fun r x => cval_cost ha io f a r x)
      (fun r x => cval_abs letters io f a r x) u)
    hρ hT hXL (((tis_len w letters io ko js f a ε).trans hLX).trans
      (Nat.le_self_pow (by decide) X)) p2 hRle hXL p4 p3
  have hcount : outCount io ko he f a ≤ (X^133)^2 :=
    count_le_T (precision_pos (widths f a) he) io.length.le hT
  have heval : ((List.finRange (outCount io ko he f a)).map fun j =>
      (ko.items.map fun i => (ccompare letters io js f a
        ((csupported w letters io d (precision (widths f a) ε) (precision_pos (widths f a) he)
          (panelRoster ko (widths f a) he) (ctests letters io ko js ε f a)).val j) i).cost + 1).sum).sum ≤
      (X^133)^2 * X^21 := by
    refine (List.sum_map_le_mul _ _ (c := ko.items.length *
      (cmpB (Fintype.card I) L (tableBits f a) L + 1)) fun j _ =>
      List.sum_map_le_mul _ _ fun i _ => Nat.add_le_add_right
        (ccompare_cost ha io js (fun i => tis_js w letters io ko js f a ε i) f a _ i) 1).trans ?_
    rw [List.length_finRange]
    exact Nat.mul_le_mul hcount p7
  -- the setup
  have hsetup : (csetup io.items.length letters io ko js f a).cost ≤ X^60 :=
    (csetup_cost letters io ko js f a (alpha := L) (lj := L) ha
      (fun i => tis_js w letters io ko js f a ε i)).trans (by rw [io.length]; exact p5)
  -- the scalar parameters
  set B := PanelCost.size (widths f a) with hBdef
  set S := ∑ i, (widths f a) i with hSdef
  have hwS : ∀ i, widths f a i ≤ S := fun i =>
    single_le_sum (f := widths f a) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hcB2 : Fintype.card (Box (widths f a)) ≤ 2 ^ (B^2) := hcB.trans (le_two_pow_self _)
  have two_mul_le : ∀ m : ℕ, 2 * (m + 1) ≤ 2 ^ (m + 1) := fun m => by
    have := Nat.lt_two_pow_self (n := m); rw [pow_succ]; omega
  have hparams := (cparams_cost ko js ε (widths f a)
    (G := scalarBits ε + B^2 + (termOrder ko js).items.length + S + 3)
    (fun i => (two_mul_le (widths f a i + 1)).trans (pow_le_pow_of (by have := hwS i; omega)))
    (hcB2.trans (pow_le_pow_of (by omega))) (Fits.ofBits (by omega)) (by omega)
    (by omega)).trans p5'
  -- the roster
  have hroster := (croster_cost ko (widths f a) he (G := scalarBits ε + B^2 + S + ko.items.length + 1)
    (by omega) (by omega) (hcB2.trans (pow_le_pow_of (by omega))) (Fits.ofBits (by omega))).trans p6
  have hfin := tables_arith X d hX
  rw [ctables_cost]
  omega

omit [(i : I) → DecidableEq (A i)] in
/-- The number of output words of `tables` is at most `(L + ⌈1/ε⌉ + B) ^ 266`. -/
theorem outCount_le (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (js : ∀ i, Order (J i)) (he : 0 < ε)
    (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) :
    outCount io ko he f a ≤
      (tableInputSize w letters io ko js f a ε + ⌈1/ε⌉₊ + PanelCost.size (widths f a)) ^ 266 := by
  rw [one_div]
  set L := tableInputSize w letters io ko js f a ε with hLdef
  set X := L + ⌈ε⁻¹⌉₊ + PanelCost.size (widths f a) with hXdef
  have hL2 : 2 ≤ L := tis_two w letters io ko js f a ε
  have hX : 2 ≤ X := by omega
  have hLX : L ≤ X := by omega
  have hXsq : 2 * L ≤ X^2 := by nlinarith
  have hcB : Fintype.card (Box (widths f a)) ≤ (PanelCost.size (widths f a))^2 := (panel_parameters (widths f a)).2.1
  have hceil : ε⁻¹ ≤ ((⌈ε⁻¹⌉₊ : ℕ) : ℚ) := Nat.le_ceil _
  have hrc : ⌈1 / precision (widths f a) ε⌉₊ ≤ 4 * (PanelCost.size (widths f a))^2 * ⌈ε⁻¹⌉₊ := by
    have := ceil_scaled_le (m := 4) hcB hceil he
    simpa [precision] using this
  have hp : phasePrecision (localAccuracy ε (Fintype.card (Box (widths f a)))
      (termOrder ko js).items.length) ≤
      8 * (PanelCost.size (widths f a))^2 * ((termOrder ko js).items.length + 1) * ⌈ε⁻¹⌉₊ + 1 := by
    unfold phasePrecision
    refine Nat.add_le_add_right ((Nat.log_le_self _ _).trans ?_) 1
    have hc2 : Fintype.card (Box (widths f a)) * ((termOrder ko js).items.length + 1) ≤
        (PanelCost.size (widths f a))^2 * ((termOrder ko js).items.length + 1) :=
      Nat.mul_le_mul_right _ hcB
    have := ceil_scaled_le (m := 8) hc2 hceil he
    have e : localAccuracy ε (Fintype.card (Box (widths f a))) (termOrder ko js).items.length =
        ε / (((8 : ℕ) : ℚ) * ((Fintype.card (Box (widths f a)) * ((termOrder ko js).items.length + 1) : ℕ) : ℚ)) := by
      unfold localAccuracy; push_cast; ring
    rw [e]
    exact this.trans_eq (by ring)
  have hS := widths_sum_le f a
  have hV := tis_bits w letters io ko js f a ε
  obtain ⟨p1, p2, p3, p4, p5, p5', p6, p7⟩ := final_poly X (Fintype.card I) L ko.items.length
    (termOrder ko js).items.length (∑ i, (widths f a) i) (tableBits f a) ⌈ε⁻¹⌉₊ (PanelCost.size (widths f a))
    (scalarBits ε) (Fintype.card (Box (widths f a)))
    (phasePrecision (localAccuracy ε (Fintype.card (Box (widths f a))) (termOrder ko js).items.length))
    (panelRoster ko (widths f a) he).items.length ⌈1 / precision (widths f a) ε⌉₊ (rosterPrimes (widths f a) ε)
    (rosterShifts (widths f a) ε) L (PanelCost.draws (∑ i, (widths f a) i) (PanelCost.size (widths f a)) ⌈ε⁻¹⌉₊) hX
    ((tis_io w letters io ko js f a ε).trans hLX) hLX
    ((tis_ko w letters io ko js f a ε).trans hLX)
    ((tis_len w letters io ko js f a ε).trans hLX) hLX
    ((hS.trans hV).trans hXsq) (hV.trans hXsq) (by omega) (by omega)
    ((tis_eps w letters io ko js f a ε).trans hLX) hcB hp
    (PanelCost.enumeration ko (widths f a) he).2 hrc (rosterPrimes_le (widths f a) he) (rosterShifts_le (widths f a) he) le_rfl
  have hT : 32 * (Fintype.card I + 1)^2 * ((panelRoster ko (widths f a) he).items.length + 1) *
      ⌈1 / precision (widths f a) ε⌉₊ ≤ X^133 := p1
  have hcount : outCount io ko he f a ≤ (X^133)^2 :=
    count_le_T (precision_pos (widths f a) he) io.length.le hT
  exact hcount.trans_eq (by rw [← pow_mul])

/-- A single comparison: the product `B` is one width, which is at most twice the input length,
so the charge is `(L + ⌈1/ε⌉) ^ (55860 * 2^d)`. -/
theorem single_comparison_bit_cost [Unique K] (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i))
    (io : Order I) (ko : Order K) (js : ∀ i, Order (J i)) (he : 0 < ε)
    (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) :
    (ctables w letters io ko js he f a).cost ≤
      (tableInputSize w letters io ko js f a ε + ⌈1/ε⌉₊) ^ (55860 * 2^d) := by
  have h := (tables_bit_cost w letters io ko js he f a).2
  have hs : PanelCost.size (widths f a) = widths f a default + 2 := by
    unfold PanelCost.size; exact Fintype.prod_unique _
  have hw := (width_le_tableV f a default).trans
    ((tableV_le f a default).trans (tis_bits w letters io ko js f a ε))
  have hL2 := tis_two w letters io ko js f a ε
  have hE : 1 ≤ ⌈1/ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
  generalize tableInputSize w letters io ko js f a ε = L at h hw hL2 ⊢
  generalize ⌈1/ε⌉₊ = E at h hE ⊢
  have h9 : 9 * (L + E) ≤ (L + E)^3 := by
    have h3 : 3 ≤ L + E := by omega
    calc 9 * (L + E) = 3 * 3 * (L + E) := by ring
      _ ≤ (L + E) * (L + E) * (L + E) := by gcongr
      _ = _ := by ring
  have hX : L + E + PanelCost.size (widths f a) ≤ (L + E)^3 := by rw [hs]; omega
  calc _ ≤ _ := h
    _ ≤ ((L + E)^3) ^ (18620 * 2^d) := Nat.pow_le_pow_left hX _
    _ = _ := by rw [← pow_mul]; congr 1; ring

end ProductPanel
end ThresholdCounting
