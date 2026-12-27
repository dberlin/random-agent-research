module

public import MonoFamiliesCall

@[expose] public section

namespace ThresholdCounting.MonoFamilies
open Counted Finset ProductPanel Families

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4000
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 2000000

private lemma pin_bound {Y L v E B : ℕ} (hy : 2 ≤ Y) (hl : L ≤ Y) (hv : v ≤ Y)
    (he : E ≤ Y) (hb : B ≤ Y) : 128 * L + 16 * (v + 1) * E + B ≤ Y ^ 10 := by
  have : Fact (2 ≤ Y) := ⟨hy⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw Y 1 L 1 0 := ⟨by simpa using hl⟩
  have : Pw Y 1 v 1 0 := ⟨by simpa using hv⟩
  have : Pw Y 1 E 1 0 := ⟨by simpa using he⟩
  have : Pw Y 1 B 1 0 := ⟨by simpa using hb⟩
  exact Pw.bound1 Y _ hy (by decide)

private lemma rounds_le {ε : ℚ} (he : 0 < ε) (N H : ℕ) :
    listLength N H ε ≤ 8 * (N + H) * ⌈1 / ε⌉₊ ^ 2 := by
  unfold listLength
  rw [Nat.ceil_le]
  have hclog : ((Nat.clog 2 H : ℕ) : ℚ) ≤ H := by
    exact_mod_cast Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hc : 1 / ε ≤ ((⌈1 / ε⌉₊ : ℕ) : ℚ) := Nat.le_ceil _
  have e : 8 * ((N : ℚ) + (Nat.clog 2 H : ℕ)) / ε ^ 2 =
      8 * ((N : ℚ) + (Nat.clog 2 H : ℕ)) * (1 / ε) ^ 2 := by field_simp
  rw [e]
  push_cast
  have h0 : 0 ≤ 1 / ε := by positivity
  gcongr

/-- The exponent on the number of families is independent of the support bound. -/
abbrev budgetT (Y H : ℕ) := Y ^ 3000 * (H + 1) ^ 1

private lemma budget_le {Y H N E : ℕ} (hy : 2 ≤ Y) (hn : N ≤ Y) (he : E ≤ Y) :
    Y ≤ budgetT Y H ∧ H ≤ budgetT Y H ∧
    8 * (N + H) * E ^ 2 ≤ budgetT Y H ∧ Y ^ 30 ≤ budgetT Y H ∧
    2 * (Y ^ 2660 + 1) ≤ budgetT Y H := by
  have hh : 1 ≤ H + 1 := by omega
  have : Fact (2 ≤ Y) := ⟨hy⟩
  have : Fact (1 ≤ H + 1) := ⟨hh⟩
  have : Pw Y (H + 1) Y 1 0 := ⟨by simp⟩
  have : Pw Y (H + 1) H 0 1 := ⟨by simp⟩
  have : Pw Y (H + 1) N 1 0 := ⟨by simpa using hn⟩
  have : Pw Y (H + 1) E 1 0 := ⟨by simpa using he⟩
  exact ⟨Pw.bound Y _ _ hy hh (by decide) (by decide), Pw.bound Y _ _ hy hh (by decide) (by decide),
    Pw.bound Y _ _ hy hh (by decide) (by decide), Pw.bound Y _ _ hy hh (by decide) (by decide),
    Pw.bound Y _ _ hy hh (by decide) (by decide)⟩

private lemma clock_le {Y H d : ℕ} (hy : 2 ≤ Y) :
    budgetT Y H ^ 6 * Y ^ (10 * (18620 * 2 ^ d + 1)) + budgetT Y H ^ 60 ≤
      (H + 1) ^ 60 * Y ^ (210000 * 2 ^ d) := by
  have hh : 1 ≤ H + 1 := by omega
  have : Fact (2 ≤ Y) := ⟨hy⟩
  have : Fact (1 ≤ H + 1) := ⟨hh⟩
  have : Pw Y (H + 1) Y 1 0 := ⟨by simp⟩
  have : Pw Y (H + 1) (budgetT Y H) 3000 1 := ⟨le_rfl⟩
  rw [mul_comm ((H + 1) ^ 60)]
  refine Pw.bound Y (H + 1) _ hy hh ?_ (by omega)
  have := Nat.one_le_two_pow (n := d)
  omega

section One
variable {I K : Type} [DecidableEq I] [Fintype I] [Fintype K]
    {J : K → Type} [∀ k, Fintype (J k)] {d : ℕ} {ε : ℚ}
    (c : Cube) (io : Order I) (ko : Order K) (js : ∀ k, Order (J k))
    (f : ∀ k, J k → Monomial I) (hd : ∀ k j, ((f k j).support c).card ≤ d) (a : K → ℚ)

lemma pinned_size (he : 0 < ε) {Y : ℕ} (hl : monoInputSize io ko js f a ε ≤ Y)
    (hb : PanelCost.size (mwidths c f hd a) ≤ Y) (hE : ⌈1 / ε⌉₊ ≤ Y) :
    callSize c io ko js f hd a (Families.tolerance I ε) ≤ Y ^ 10 := by
  have h2 := mis_two io ko js f a ε
  have hv := mis_io io ko js f a ε
  have h16 : Fits (16 * ((Fintype.card I : ℚ) + 1)) (16 * (Fintype.card I + 1)) := by
    have := Fits.natSelf (16 * (Fintype.card I + 1))
    push_cast at this
    exact this
  have hsτ : scalarBits (Families.tolerance I ε) ≤
      2 * (scalarBits ε + 16 * (Fintype.card I + 1) + 1) := ((Fits.of_bits ε).div h16).bits
  have hceil : ⌈1 / Families.tolerance I ε⌉₊ ≤ 16 * (Fintype.card I + 1) * ⌈1 / ε⌉₊ := by
    have hc : ε⁻¹ ≤ ((⌈1 / ε⌉₊ : ℕ) : ℚ) := by rw [← one_div]; exact Nat.le_ceil _
    have e : Families.tolerance I ε =
        ε / (((16 : ℕ) : ℚ) * ((Fintype.card I + 1 : ℕ) : ℚ)) := by
      unfold Families.tolerance; push_cast; rfl
    rw [e]
    exact ceil_scaled_le (m := 16) (c := Fintype.card I + 1) (M := Fintype.card I + 1)
      le_rfl hc he
  have hl' : monoInputSize io ko js f a (Families.tolerance I ε) ≤
      128 * monoInputSize io ko js f a ε := by
    unfold monoInputSize at hv ⊢; omega
  exact (Nat.add_le_add_right (Nat.add_le_add hl' hceil) _).trans
    (pin_bound (h2.trans hl) hl (hv.trans hl) hE hb)

end One

variable {I F : Type} [DecidableEq I] [Fintype I]
    {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] {d : ℕ} {ε : ℚ}
    (c : Cube) (io : Order I) (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k))
    (po : ∀ i, Order (K i → Bool)) (fo : Order F)
    (f : ∀ i k, J i k → Monomial I) (hd : ∀ i k j, ((f i k j).support c).card ≤ d)
    (a : ∀ i, K i → ℚ) (he : 0 < ε)

def out (i : F) := comparisons (Monomial.value c) (f i) (a i)

def est : Estimator I (fun _ => Bool) (fun i => K i → Bool) := fun s x i =>
  lawAt c io (ko i) (js i) (f i) (hd i) (a i) (Families.tolerance_pos (I := I) he) s x

theorem est_valid (hr : ε ≤ 1) :
    Valid fairLaw (out c f a) (est c io ko js f hd a he) (Families.tolerance I ε) := by
  intro s x _
  have v (i : F) := lawAt_valid c io (ko i) (js i) (f i) (hd i) (a i)
    (Families.tolerance_pos (I := I) he) s x ((Families.tolerance_le (I := I) he).trans hr)
  exact ⟨fun i => (v i).1, fun i => (v i).2⟩

variable [Fintype F]

/-- Largest product of the intrinsic score widths in a single family. -/
abbrev maxWidth : ℕ :=
  univ.sup fun i : F => PanelCost.size (mwidths c (f i) (hd i) (a i))

/-- Reference simultaneous list indexed in chronological order. -/
def coreList : Fin (listLength (patterns K) (Fintype.card F) ε) → I → Bool :=
  Families.list fairLaw (fun _ => boolRoster) io (out c f a) (est c io ko js f hd a he)
    (rate ε) (listLength (patterns K) (Fintype.card F) ε)

lemma pattern_bound (K : F → Type) [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] (i : F) :
    Fintype.card (K i → Bool) ≤ patterns K := by
  rw [Fintype.card_fun, Fintype.card_bool]
  exact le_sup (f := fun j => 2 ^ Fintype.card (K j)) (mem_univ i)

theorem core_spec (hr : ε ≤ 1) :
    let xs := coreList c io ko js f hd a he
    (∀ j, 0 < wordMass fairLaw (xs j)) ∧
    ∀ (i : F) (event : (K i → Bool) → Bool),
      |eventFrequency xs (event ∘ out c f a i) - eventMass fairLaw (event ∘ out c f a i)| ≤ ε :=
  list_spec (w := fairLaw) (letters := fun _ => boolRoster) (fun _ _ => by norm_num [fairLaw])
    (fun _ => by norm_num [fairLaw]) io he (pattern_bound K) (est_valid c io ko js f hd a he hr)

variable [DecidableEq F]

/-- Inner loop consuming the stored tolerance, rate and round count. -/
def coreWith (eps η : ℚ) (m : ℕ) {τ : ℚ} (hτ : 0 < τ) : Counted (List (I → Bool)) :=
  clist fo po fairLaw (fun _ => boolRoster) io
    (fun s x i => ccall c io (ko i) (js i) (po i) (f i) (hd i) (a i) hτ s x)
    (fun i => cans c io (ko i) (js i) (f i) (hd i) (a i) eps) η m

def core : Counted (List (I → Bool)) :=
  coreWith c io ko js po fo f hd a ε (rate ε) (listLength (patterns K) (Fintype.card F) ε)
    (Families.tolerance_pos (I := I) he)

lemma core_val : (core c io ko js po fo f hd a he).val =
    (List.ofFn (coreList c io ko js f hd a he)).reverse := by
  have h : List.ofFn (coreList c io ko js f hd a he) =
      (List.range (listLength (patterns K) (Fintype.card F) ε)).map
        (word fairLaw (fun _ => boolRoster) io (out c f a) (est c io ko js f hd a he) (rate ε)) := by
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    simp [coreList, Families.list]
  rw [h]
  exact clist_val fo po fairLaw (fun _ => boolRoster) io (est := est c io ko js f hd a he)
    (out := out c f a)
    (fun s x i => ccall_val c io (ko i) (js i) (po i) (f i) (hd i) (a i)
      (Families.tolerance_pos (I := I) he) s x)
    (fun i => cans_val c io (ko i) (js i) (f i) (hd i) (a i) ε) (rate ε) _

variable [Nonempty F]

/-- Clock of the normalized loop. `Y` bounds each individual length and
width product and the reciprocal precision, never their product across families. -/
theorem core_cost {Y : ℕ} (hl : ∀ i, monoInputSize io (ko i) (js i) (f i) (a i) ε ≤ Y)
    (hb : maxWidth c f hd a ≤ Y) (hE : ⌈1 / ε⌉₊ ≤ Y) :
    (core c io ko js po fo f hd a he).cost ≤ (Fintype.card F + 1) ^ 60 * Y ^ (210000 * 2 ^ d) := by
  obtain ⟨i₀⟩ := ‹Nonempty F›
  have hy := (mis_three io (ko i₀) (js i₀) (f i₀) (a i₀) ε).trans (hl i₀)
  have hy2 : 2 ≤ Y := by omega
  have hv := (mis_io io (ko i₀) (js i₀) (f i₀) (a i₀) ε).trans (hl i₀)
  have hw (i : F) : PanelCost.size (mwidths c (f i) (hd i) (a i)) ≤ Y :=
    (le_sup (f := fun i : F => PanelCost.size (mwidths c (f i) (hd i) (a i))) (mem_univ i)).trans hb
  have hn : patterns K ≤ Y := by
    refine Finset.sup_le fun i _ => ?_
    have hp := (panel_parameters (mwidths c (f i) (hd i) (a i))).1
    rw [Fintype.card_fun, Fintype.card_bool] at hp
    exact hp.trans (hw i)
  let T := budgetT Y (Fintype.card F)
  obtain ⟨hYT,hHT,hMT,hqT,heT⟩ := budget_le (H := Fintype.card F) hy2 hn hE
  have hs (i : F) := pinned_size c io (ko i) (js i) (f i) (hd i) (a i) he (hl i) (hw i) hE
  let call := fun s x i => ccall c io (ko i) (js i) (po i) (f i) (hd i) (a i)
    (Families.tolerance_pos (I := I) he) s x
  have hc (s : Finset I) (x : I → Bool) (i : F) :
      (call s x i).cost ≤ Y ^ (10 * (18620 * 2 ^ d + 1)) := by
    rw [pow_mul]
    exact (ccall_cost c io (ko i) (js i) (po i) (f i) (hd i) (a i)
      (Families.tolerance_pos (I := I) he) s x).1.trans (Nat.pow_le_pow_left (hs i) _)
  have hν (s : Finset I) (x : I → Bool) (i : F) (o : K i → Bool) :
      Fits ((call s x i).val o) (2 * (Y ^ 2660 + 1)) := by
    refine ((ccall_cost c io (ko i) (js i) (po i) (f i) (hd i) (a i)
      (Families.tolerance_pos (I := I) he) s x).2 o).mono (Nat.mul_le_mul_left 2 (Nat.add_le_add_right ?_ 1))
    exact (Nat.pow_le_pow_left (hs i) 266).trans_eq (by rw [← pow_mul])
  have hq (i : F) (y : I → Bool) : (cans c io (ko i) (js i) (f i) (hd i) (a i) ε y).cost ≤ Y ^ 30 :=
    (cans_cost c io (ko i) (js i) (f i) (hd i) (a i) ε y).trans (Nat.pow_le_pow_left (hl i) _)
  have hη : Fits (rate ε) Y := by
    have h2 : Fits (2 : ℚ) 1 := by simpa using (Fits.nat (by decide : 2 ≤ 2 ^ 1))
    refine ((Fits.of_bits ε).div h2).mono ?_
    have h := hl i₀
    unfold monoInputSize at h; omega
  have hμ (j : I) (b : Bool) : Fits (fairLaw j b) Y := Fits.ofBits (by rw [scalarBits_fair]; exact hy)
  have hpo (i : F) : (po i).items.length ≤ patterns K := (po i).length.le.trans (pattern_bound K i)
  have hal : ∀ _ : I, boolRoster.tail.length + 1 ≤ 2 := fun _ => le_rfl
  have h := clist_cost fo po fairLaw (fun _ => boolRoster) io (cest := call)
    (cout := fun i => cans c io (ko i) (js i) (f i) (hd i) (a i) ε) (η := rate ε)
    hη hμ hν hc hq hpo hal (listLength (patterns K) (Fintype.card F) ε)
  rw [fo.length, io.length] at h
  have h2T : 2 ≤ T := hy2.trans hYT
  obtain ⟨calls,arith⟩ := arith_poly h2T hHT (hn.trans hYT) (hv.trans hYT) h2T
    ((rounds_le he _ _).trans hMT) hqT hYT heT hYT
  exact (h.trans (Nat.add_le_add (Nat.mul_le_mul_right _ calls) arith)).trans (clock_le hy2)

end ThresholdCounting.MonoFamilies
