module
public import CertifiedMonomialFamilies

@[expose] public section
namespace ThresholdCounting.Certified.Succinct
open Counted Finset ProductPanel Families
variable {I F : Type} [DecidableEq I] [Fintype I] [Fintype F] [DecidableEq F]
  {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] {d : ℕ} {ε : ℚ}
  (c : Cube) (io : Order I) (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k))
  (po : ∀ i, Order (K i → Bool)) (fo : Order F)
  (f : ∀ i k, J i k → Monomial I) (hd : ∀ i k j, ((f i k j).support c).card ≤ d)
  (a : ∀ i, K i → ℚ) (D U : ∀ i, K i → ℕ) (he : 0 < ε)

abbrev maxInput (ε : ℚ) := univ.sup fun i => input io (ko i) (js i) (f i) (a i) (D i) (U i) ε

abbrev maxProduct := univ.sup fun i => PanelCost.size (widths (U i))

abbrev familySize (ε : ℚ) := maxInput io ko js f a D U ε + maxProduct U + ⌈1/ε⌉₊

private abbrev price (d : ℕ) := 10 * (18620 * 2^d + 1)

variable [Nonempty F]

private lemma whole_price {H Y N v m L s d setup main : ℕ}
    (hY : 2 ≤ Y) (pats : N ≤ Y) (coord : v ≤ Y) (len : L ≤ Y) (bits : s ≤ Y)
    (steps : m ≤ (H+1)*Y^30) (prep : setup ≤ (Y+H)^32)
    (loop : main ≤ H * (1 + 2 * m * v * 2) * ((H+1)*Y^(price d)) +
      arithB H N v 2 m ((H+1)*Y^30)
        (opB (gG (gR s (2*(2660*Y+1)) * m) s (2*(2660*Y+1)) N H L))) :
    setup + main ≤ (H+1)^60 * Y^(188210 * 2^d) := by
  obtain ⟨htwo,hy,hh⟩ := Mixed.fam_T (H:=H) hY le_rfl
  obtain ⟨calls,arith⟩ := arith_poly htwo hh (pats.trans hy) (coord.trans hy)
    htwo steps (le_refl _) (bits.trans hy) (Mixed.fam_e_le (H:=H) hY) (len.trans hy)
  have growth : 1 ≤ 2^d := Nat.one_le_two_pow
  refine Mixed.fam_final (H:=H) (Y:=Y) (A:=price d) hY growth (by unfold price; omega)
    (by unfold price; omega) (Nat.add_le_add prep ?_)
  exact (loop.trans (Nat.add_le_add (Nat.mul_le_mul_right _ calls) arith)).trans (Nat.le_add_left _ _)
theorem families_cost (h : ∀ i, Multiples (f i) (a i) (D i))
    (hu : ∀ i, Bounded c (f i) (a i) (D i) (U i)) :
    (families c io ko js fo f hd a D U he).cost ≤
      (Fintype.card F + 1)^60 * familySize io ko js f a D U ε ^ (188210 * 2^d) := by
  obtain ⟨i₀⟩ := ‹Nonempty F›
  let H := Fintype.card F
  let L := maxInput io ko js f a D U ε
  let B := maxProduct U
  let E := ⌈1/ε⌉₊
  let Y := L + B + E
  let T := (H+1)*Y^30
  let ps := (FamilySetup.prepare fo ko io ε).val.po
  let ht := tolerance_pos (I:=I) he
  have data (i : F) : input io (ko i) (js i) (f i) (a i) (D i) (U i) ε ≤ L :=
    le_sup (f:=fun i => input io (ko i) (js i) (f i) (a i) (D i) (U i) ε) (mem_univ i)
  have raw (i : F) : monoInputSize io (ko i) (js i) (f i) (a i) ε ≤ L :=
    (Nat.le_succ _).trans ((raw_le _ _ _ _ _ _ _ _).trans (data i))
  have product (i : F) : PanelCost.size (widths (U i)) ≤ B :=
    le_sup (f:=fun i => PanelCost.size (widths (U i))) (mem_univ i)
  have big := (mis_three io (ko i₀) (js i₀) (f i₀) (a i₀) ε).trans (raw i₀)
  have coord := (mis_io io (ko i₀) (js i₀) (f i₀) (a i₀) ε).trans (raw i₀)
  have tol := (mis_eps io (ko i₀) (js i₀) (f i₀) (a i₀) ε).trans (raw i₀)
  have hL : L ≤ Y := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hE : E ≤ Y := Nat.le_add_left _ _
  have hB : B ≤ Y := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hY : 2 ≤ Y := (show 2 ≤ 3 by decide).trans (big.trans hL)
  have pats : patterns K ≤ B := by
    refine Finset.sup_le fun i _ => ?_
    have fit := (panel_parameters (widths (U i))).1
    rw [Fintype.card_fun,Fintype.card_bool] at fit
    exact fit.trans (product i)
  have sizes (i : F) := pin_budget io (ko i) (js i) (f i) (a i) (D i) (U i) he
    ((data i).trans hL) hE ((product i).trans hB)
  let pay := fun s x i => loaded fo.items.length
    (call c io (ko i) (js i) (ps i) (f i) (hd i) (a i) (D i) (U i) ht s x)
  let evaluate := fun i y => loaded fo.items.length
    (MonoFamilies.cans c io (ko i) (js i) (f i) (hd i) (a i) ε y)
  have bound (s : Finset I) (x : I → Bool) (i : F) := call_cost c io (ko i) (js i) (ps i)
    (f i) (hd i) (a i) (D i) (U i) ht s x (h i) (hu i)
  have growth : 1 ≤ 2^d := Nat.one_le_two_pow
  have large : 4 ≤ price d := by unfold price; omega
  have hc (s : Finset I) (x : I → Bool) (i : F) : (pay s x i).cost ≤ (H+1)*Y^(price d) := by
    simp only [pay,loaded,fo.length]
    refine loaded_bound hY large ?_
    rw [price,pow_mul]
    exact (bound s x i).1.trans (Nat.pow_le_pow_left (sizes i) _)
  have hv (s : Finset I) (x : I → Bool) (i : F) (o : K i → Bool) :
      Fits ((pay s x i).val o) (2*(2660*Y+1)) := by
    have ln := log_words (bound s x i).2.1 (sizes i) (by decide)
    exact ((bound s x i).2.2 o).mono (Nat.mul_le_mul_left 2 (Nat.add_le_add_right ln _))
  have hq (i : F) (x : I → Bool) : (evaluate i x).cost ≤ T := by
    simp only [evaluate,loaded,fo.length]
    exact loaded_bound hY (by decide : 4 ≤ 30) ((MonoFamilies.cans_cost c io (ko i) (js i)
      (f i) (hd i) (a i) ε x).trans (Nat.pow_le_pow_left ((raw i).trans hL) _))
  have hη : Fits (rate ε) (scalarBits ε + 1) :=
    (Fits.ofBits le_rfl).div (Fits.nat (by norm_num : (2 : ℕ) ≤ 2^1))
  have hw : ∀ i : I, ∀ b, Fits (fairLaw i b) L := fun i b =>
    Fits.ofBits ((scalarBits_fair i b).le.trans big)
  have hps (i : F) : (ps i).items.length ≤ patterns K :=
    (ps i).length.le.trans (MonoFamilies.pattern_bound K i)
  have hal : ∀ _ : I, boolRoster.tail.length + 1 ≤ 2 := fun _ => le_rfl
  have clk := clist_cost fo ps fairLaw (fun _ => boolRoster) io (cest:=pay) (cout:=evaluate)
    (η:=rate ε) hη hw hv hc hq hps hal (listLength (patterns K) H ε)
  rw [fo.length,io.length] at clk
  have nz : 1 ≤ E := Nat.ceil_pos.mpr (by positivity)
  have het : scalarBits ε + 1 ≤ Y := Nat.add_le_add (tol.trans (Nat.le_add_right _ _)) nz
  have hm := (Mixed.listLength_le he (patterns K) H).trans (Mixed.fam_m_le hY (pats.trans hB) hE)
  have setup : (FamilySetup.prepare fo ko io ε).cost ≤ (Y+H)^32 :=
    (FamilySetup.prepare_cost fo ko io (L:=L+H) he (by omega) (by omega) (by omega)).trans
      (Nat.pow_le_pow_left (by unfold Y E; omega) _)
  rw [split_run]
  exact whole_price (d:=d) hY (pats.trans hB) (coord.trans hL) hL het hm setup clk

/-- Theorem 5: one simultaneous list from the actual family inputs, with
    the degree-dependent exponent on the two maxima, never on H. -/
theorem certified_families (h : ∀ i, Multiples (f i) (a i) (D i))
    (hu : ∀ i, Bounded c (f i) (a i) (D i) (U i)) :
    let r := families c io ko js fo f hd a D U he
    let xs := words c io ko js f hd a D U he
    let m := listLength (patterns K) (Fintype.card F) ε
    0 < m ∧ r.val.length = m ∧ r.val = (List.ofFn xs).reverse ∧
    (∀ j, 0 < wordMass fairLaw (xs j)) ∧
    (∀ (i : F) (event : (K i → Bool) → Bool),
      |eventFrequency xs (event ∘ comparisons (Monomial.value c) (f i) (a i)) -
        eventMass fairLaw (event ∘ comparisons (Monomial.value c) (f i) (a i))| ≤ ε) ∧
    r.cost ≤ (Fintype.card F + 1)^60 * familySize io ko js f a D U ε ^ (188210 * 2^d) := by
  intro r xs m
  obtain ⟨i⟩ := ‹Nonempty F›
  have pos : 0 < patterns K := lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨fun _ => false⟩)
    (MonoFamilies.pattern_bound K i)
  have val := families_val c io ko js fo f hd a D U he h hu
  obtain ⟨supp,acc⟩ := words_spec c io ko js f hd a D U he h hu
  exact ⟨listLength_pos he pos,(congrArg List.length val).trans (by rw [List.length_reverse,List.length_ofFn]),
    val,supp,acc,families_cost c io ko js fo f hd a D U he h hu⟩

end ThresholdCounting.Certified.Succinct
