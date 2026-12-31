module

public import CertifiedJoint

@[expose] public section
namespace ThresholdCounting.Certified.Panel
open Counted Finset ProductPanel Families

private lemma fetch_price {Y H a r : ℕ} (h : 2 ≤ Y) (ha : 4 ≤ a) (hr : r ≤ Y^a) :
    10*H + r ≤ (H+1)*Y^a := by
  rw [Nat.succ_mul H, Nat.mul_comm 10]
  exact Nat.add_le_add (Nat.mul_le_mul_left H ((show 10 ≤ 2^4 by decide).trans
    ((Nat.pow_le_pow_left h 4).trans (Nat.pow_le_pow_right (by omega) ha)))) hr

/-- Size of the empirical numerator and denominator of a pinned table
call. Take the logarithm before substituting the output exponent. -/
private lemma count_digits {X Y n b : ℕ} (len : n ≤ X^b) (size : X ≤ Y^10) :
    Nat.log 2 n ≤ (10*b)*Y := by
  have h : n ≤ 2^((10*b)*Y) := by
    rw [mul_comm (10*b),pow_mul,pow_mul]
    exact len.trans (Nat.pow_le_pow_left
      (size.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 10)) b)
  exact (Nat.log_mono_right (b:=2) h).trans_eq (Nat.log_pow (by decide : 1 < 2) _)

/-- Direct two-variable bound: setup, all conditional calls (with family
retrieval) and all other list arithmetic. No monomial preprocessing pass. -/
private lemma combined {H Y a M : ℕ} (hY : 2 ≤ Y) (hM : a + 2000 ≤ M) :
    (Y+H)^32 + (((H+1)*Y^30)^6 * ((H+1)*Y^a) + ((H+1)*Y^30)^60) ≤
      (H+1)^60 * Y^M := by
  have hh : 1 ≤ H+1 := Nat.succ_pos _
  have : Fact (2 ≤ Y) := ⟨hY⟩
  have : Fact (1 ≤ H+1) := ⟨hh⟩
  have : Pw Y (H+1) Y 1 0 := ⟨by simp⟩
  have : Pw Y (H+1) H 0 1 := ⟨by simp⟩
  have : Pw Y (H+1) (H+1) 0 1 := ⟨by simp⟩
  rw [mul_comm ((H+1)^60)]
  exact Pw.bound Y (H+1) _ hY hh (by omega) (by simp only [Nat.zero_mul]; decide)

variable {I F : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
    [Fintype I] [∀ i, Fintype (A i)] [Fintype F] [DecidableEq F] [Nonempty F]
    {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] {d : ℕ} {ε : ℚ}
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k)) (fo : Order F)
    (f : ∀ i k, J i k → RationalTable A d) (a : ∀ i, K i → ℚ)
    (D U : ∀ i, K i → ℕ) (he : 0 < ε)

/-- Twice the literal input, including the common product law and precision,
plus the binary encoding of both certificate arrays, maximized per family. -/
abbrev largest (ε : ℚ) := univ.sup fun i =>
  input w letters io (ko i) (js i) (f i) (a i) (D i) (U i) ε

abbrev widest := univ.sup fun i => PanelCost.size (bits (U i))

abbrev familySize (ε : ℚ) := largest w letters io ko js f a D U ε + widest U + ⌈1/ε⌉₊

include he in
omit [DecidableEq F] [Nonempty F] [Fintype F] [∀ i, DecidableEq (K i)]
    [∀ i k, Fintype (J i k)] in
lemma pin_budget {Y : ℕ} (s : Finset I) (x : Word A) (i : F)
    (hL : input w letters io (ko i) (js i) (f i) (a i) (D i) (U i) ε ≤ Y)
    (hB : PanelCost.size (bits (U i)) ≤ Y) (hE : ⌈1/ε⌉₊ ≤ Y) :
    budget (Families.pin w s x) letters io (ko i) (js i) (f i) (a i) (D i) (U i)
      (Families.tolerance I ε) ≤ Y^10 := by
  let v := Fintype.card I
  let L := input w letters io (ko i) (js i) (f i) (a i) (D i) (U i) ε
  have raw : tableInputSize w letters io (ko i) (js i) (f i) (a i) ε ≤ L := by
    unfold L input; omega
  have big := (tis_two w letters io (ko i) (js i) (f i) (a i) ε).trans raw
  have hv : v ≤ L := (tis_io w letters io (ko i) (js i) (f i) (a i) ε).trans raw
  have eps := (tis_eps w letters io (ko i) (js i) (f i) (a i) ε).trans raw
  have den : Fits (16*((v:ℚ)+1)) (16*(v+1)) := by
    have := Fits.natSelf (16*(v+1)); push_cast at this; exact this
  have digits : scalarBits (Families.tolerance I ε) ≤ 2*(scalarBits ε+16*(v+1)+1) :=
    ((Fits.ofBits le_rfl).div den).bits
  have enc : input (Families.pin w s x) letters io (ko i) (js i) (f i) (a i) (D i) (U i)
      (Families.tolerance I ε) ≤ 128 * L := by
    have := Close45.tis_pin w letters io ko js f a ε (Families.tolerance I ε) s x i
    unfold L input at *
    omega
  have count : ⌈1/Families.tolerance I ε⌉₊ ≤ 16*(v+1)*⌈1/ε⌉₊ := by
    rw [show Families.tolerance I ε = ε / (((16 : ℕ) : ℚ) * ((v+1 : ℕ) : ℚ)) by
      unfold Families.tolerance; push_cast; rfl]
    exact ceil_scaled_le (m:=16) (c:=v+1) (M:=v+1) le_rfl (by rw [← one_div]; exact Nat.le_ceil _) he
  exact (Nat.add_le_add_right (Nat.add_le_add_left count _) _).trans
    (Close45.pin_arith (big.trans hL) hL hv hE hB enc)

private abbrev price (d : ℕ) := 10 * (2 * (18620 * 2^d) + 1)

theorem run_cost (hd : ∀ i, Clears (frac (f i) (a i)) (D i))
    (hu : ∀ i y k, (scores (cleared (frac (f i) (a i)) (D i)) y k).natAbs ≤ U i k)
    (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1) :
    (run w letters io ko js fo f a D U he).cost ≤
      (Fintype.card F + 1)^60 * familySize w letters io ko js f a D U ε ^ (374410 * 2^d) := by
  obtain ⟨i₀⟩ := ‹Nonempty F›
  let H := Fintype.card F
  let L := largest w letters io ko js f a D U ε
  let B := widest U
  let E := ⌈1/ε⌉₊
  let Y := L + B + E
  let T := (H+1)*Y^30
  let ps := (FamilySetup.prepare fo ko io ε).val.po
  let ht := tolerance_pos (I:=I) he
  have data (i : F) : input w letters io (ko i) (js i) (f i) (a i) (D i) (U i) ε ≤ L :=
    le_sup (f:=fun j => input w letters io (ko j) (js j) (f j) (a j) (D j) (U j) ε) (mem_univ i)
  have raw (i : F) : tableInputSize w letters io (ko i) (js i) (f i) (a i) ε ≤ L := by
    have hi := data i
    unfold input at hi
    omega
  have prod (i : F) : PanelCost.size (bits (U i)) ≤ B :=
    le_sup (f:=fun j => PanelCost.size (bits (U j))) (mem_univ i)
  have big := (tis_two w letters io (ko i₀) (js i₀) (f i₀) (a i₀) ε).trans (raw i₀)
  have coord := (tis_io w letters io (ko i₀) (js i₀) (f i₀) (a i₀) ε).trans (raw i₀)
  have tol := (tis_eps w letters io (ko i₀) (js i₀) (f i₀) (a i₀) ε).trans (raw i₀)
  have hL : L ≤ Y := by unfold Y; omega
  have hE : E ≤ Y := by unfold Y; omega
  have hB : B ≤ Y := by unfold Y; omega
  have hY := big.trans hL
  have pats : patterns K ≤ B := by
    refine Finset.sup_le fun i _ => ?_
    have fit := (panel_parameters (bits (U i))).1
    rw [Fintype.card_fun, Fintype.card_bool] at fit
    exact fit.trans (prod i)
  have sizes (s : Finset I) (x : Word A) (i : F) := pin_budget w letters io ko js f a D U he s x i
    ((data i).trans hL) ((prod i).trans hB) hE
  let pay := fun s x i => fetch fo.items.length
    (query w letters io s x (ko i) (js i) (ps i) (f i) (a i) (D i) (U i) ht)
  let evaluate := fun i y => fetch fo.items.length (Close45.cans letters io ko js f a i y)
  have bound (s : Finset I) (x : Word A) (i : F) := query_cost w letters io s x
    (ko i) (js i) (ps i) (f i) (a i) (D i) (U i) ht (hd i) (hu i) hw total
  have growth : 1 ≤ 2^d := Nat.one_le_two_pow
  have hc (s : Finset I) (x : Word A) (i : F) : (pay s x i).cost ≤ (H+1)*Y^(price d) := by
    simp only [pay, fetch, fo.length]
    refine fetch_price hY (by unfold price; omega) ?_
    rw [price, pow_mul]
    exact (bound s x i).1.trans (Nat.pow_le_pow_left (sizes s x i) _)
  have hv (s : Finset I) (x : Word A) (i : F) (o : K i → Bool) :
      Fits ((pay s x i).val o) (2*(2660*Y+1)) := by
    have ln := count_digits (bound s x i).2.1 (sizes s x i)
    exact ((bound s x i).2.2 o).mono (Nat.mul_le_mul_left 2 (Nat.add_le_add_right ln _))
  have hal (j : I) : (letters j).items.length ≤ L :=
    (tis_letters w letters io (ko i₀) (js i₀) (f i₀) (a i₀) ε j).trans (raw i₀)
  have hq (i : F) (x : Word A) : (evaluate i x).cost ≤ T := by
    simp only [evaluate, fetch, fo.length]
    refine fetch_price hY (by decide : 4 ≤ 30) ?_
    have ri := (raw i).trans hL
    have hk := (tis_ko w letters io (ko i) (js i) (f i) (a i) ε).trans ri
    have bv := (tis_bits w letters io (ko i) (js i) (f i) (a i) ε).trans (Nat.mul_le_mul_left 2 ri)
    exact (Close45.cans_cost letters io ko js f a (fun j => (hal j).trans hL) i
      (fun k => (tis_js w letters io (ko i) (js i) (f i) (a i) ε k).trans ri) x).trans
      (Close45.ans_arith hY hk (coord.trans hL) bv le_rfl le_rfl)
  have hη : Fits (rate ε) (scalarBits ε + 1) :=
    (Fits.ofBits le_rfl).div (Fits.nat (by norm_num : (2 : ℕ) ≤ 2^1))
  have hwt (i : I) (b : A i) : Fits (w i b) L :=
    Fits.ofBits ((tis_weight w letters io (ko i₀) (js i₀) (f i₀) (a i₀) ε i b).trans (raw i₀))
  have hps (i : F) : (ps i).items.length ≤ patterns K :=
    (ps i).length.le.trans (patternCount K i)
  have alpha (i : I) : (letters i).tail.length + 1 ≤ L := by simpa [Roster.items] using hal i
  have clk := clist_cost fo ps w letters io (cest:=pay) (cout:=evaluate) (η:=rate ε)
    hη hwt hv hc hq hps alpha (listLength (patterns K) H ε)
  rw [fo.length, io.length] at clk
  have nz : 1 ≤ E := Nat.ceil_pos.mpr (by positivity)
  have het : scalarBits ε + 1 ≤ Y := by unfold Y; omega
  obtain ⟨htwo,hy,hh⟩ := Close45.T_bounds (H:=H) hY le_rfl
  have hm := (Close45.listLength_le' he (patterns K) H).trans (Close45.m_le_T hY (pats.trans hB) hE)
  obtain ⟨calls,arith⟩ := arith_poly htwo hh (pats.trans (hB.trans hy)) (coord.trans (hL.trans hy))
    (hL.trans hy) hm (le_refl T) (het.trans hy) (Close45.e_le_T (H:=H) hY) (hL.trans hy)
  have setup : (FamilySetup.prepare fo ko io ε).cost ≤ (Y+H)^32 :=
    (FamilySetup.prepare_cost fo ko io (L:=L+H) he (by omega) (by omega) (by omega)).trans
      (Nat.pow_le_pow_left (by unfold Y; omega) _)
  rw [split_run]
  exact (Nat.add_le_add setup (clk.trans (Nat.add_le_add (Nat.mul_le_mul_right _ calls) arith))).trans
    (combined (H:=H) (Y:=Y) (a:=price d) hY (by unfold price; omega))

/-- Theorem 5 for heterogeneous rational laws and certified score ranges.
The exponent depending on the scope applies to per-family maxima, never H. -/
theorem certified_tables (hd : ∀ i, Clears (frac (f i) (a i)) (D i))
    (hu : ∀ i y k, (scores (cleared (frac (f i) (a i)) (D i)) y k).natAbs ≤ U i k)
    (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1) :
    let r := run w letters io ko js fo f a D U he
    let m := listLength (patterns K) (Fintype.card F) ε
    0 < m ∧ r.val.length = m ∧ (∀ x ∈ r.val, 0 < wordMass w x) ∧
    (∀ (i : F) (event : (K i → Bool) → Bool),
      |eventFrequency r.val.get (event ∘ Families.answers f a i) -
        eventMass w (event ∘ Families.answers f a i)| ≤ ε) ∧
    r.cost ≤ (Fintype.card F + 1)^60 * familySize w letters io ko js f a D U ε ^ (374410 * 2^d) := by
  obtain ⟨i⟩ := ‹Nonempty F›
  have pos : 0 < patterns K := Fintype.card_pos.trans_le (patternCount K i)
  obtain ⟨len,supp,acc⟩ := run_spec w letters io ko js fo f a D U he hd hu hw total
  exact ⟨listLength_pos he pos, len, supp, acc, run_cost w letters io ko js fo f a D U he hd hu hw total⟩

end ThresholdCounting.Certified.Panel
