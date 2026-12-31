module
public import MixedCertifiedFamilies

@[expose] public section
namespace ThresholdCounting.Mixed.CertifiedFamilies
open Counted Finset ParityScope ProductPanel MixedInput

private lemma log_bound {m x y e : ℕ} (h : m ≤ x^e) (a : x ≤ y) (p : 0 < e) :
    Nat.log 2 m ≤ e*y := by
  by_cases z : m = 0
  · simp [z]
  · refine (Nat.log_lt_of_lt_pow z ?_).le
    rw [mul_comm e, pow_mul]
    exact h.trans_lt (Nat.pow_lt_pow_left (a.trans_lt Nat.lt_two_pow_self) (by omega))

variable {I F : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  {K : F → Type} [∀ f, Fintype (K f)] [∀ f, DecidableEq (K f)]
  {J : ∀ f, K f → Type} [∀ f k, Fintype (J f k)] {d R : ℕ}
  (P : ∀ f, MixedInput I (K f) (J f) d) (O : MeanOracle R) (io : Order I)
  (ko : ∀ f, Order (K f)) (js : ∀ f k, Order (J f k)) (D U : ∀ f, K f → ℕ)
  (fo : Order F) {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (q : ℕ) {ε : ℚ} (he : 0 < ε)

private lemma packed_price {H Y N v m L s data setup main : ℕ}
    (hY : 2 ≤ Y) (pats : N ≤ Y) (coord : v ≤ Y) (len : L+1 ≤ Y) (bits : s ≤ Y)
    (steps : m ≤ (H+1)*Y^30) (headers : data ≤ (Y+H)^32)
    (prep : setup ≤ (H+1)*(Y^256+1))
    (work : main ≤ H*(1+2*m*v*2)*((H+1)*Y^(price O d q)) +
      Families.arithB H N v 2 m (H+cansB L)
        (Families.opB (Families.gG (Families.gR s (2*(2660*Y+1))*m) s (2*(2660*Y+1)) N H (L+1)))) :
    data + (setup + main) ≤ (H+1)^60 * Y^((famExpo O+20)*2^max d q) := by
  obtain ⟨htwo,hy,hh⟩ := fam_T (H:=H) hY le_rfl
  have charges : H+cansB L ≤ (H+1)*Y^30 := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
      (cansB_le hY (by omega))
  obtain ⟨calls,arith⟩ := Families.arith_poly htwo hh (pats.trans hy) (coord.trans hy)
    htwo steps charges (bits.trans hy) (fam_e_le (H:=H) hY) (len.trans hy)
  have a : 1 ≤ price O d q := Nat.mul_pos (by unfold mixedExpo; omega) Nat.one_le_two_pow
  exact fam_final (k:=2^max d q) hY Nat.one_le_two_pow a (by unfold price famExpo; ring_nf; omega)
    (Nat.add_le_add headers (Nat.add_le_add prep (work.trans (Nat.add_le_add
      (Nat.mul_le_mul_right _ calls) arith))))
/-- The dependence on the number of families is outside the exponential
    degree factor. `B` takes the maximum of the separate certified width
    products, never the product across the union. -/
theorem run_cost [Nonempty F] (v : ValidAt P ko D U q R) (hr : ε ≤ 1) :
    let L := univ.sup fun f => (P f).sizeAt (D f) (U f) p ε q
    let B := univ.sup fun f => PanelCost.size (bitsAt (U f))
    (run P O io ko js D U fo hp q he).cost ≤
      (Fintype.card F+1)^60 * (L+B+⌈1/ε⌉₊)^((famExpo O+20) * 2^max d q) := by
  intro L B
  let H := Fintype.card F
  let Y := L+B+⌈1/ε⌉₊
  let A := price O d q
  let po := (FamilySetup.prepare fo ko io ε).val.po
  have ht := Families.tolerance_pos (I:=I) he
  have hl (f : F) : (P f).sizeAt (D f) (U f) p ε q ≤ L :=
    le_sup (f:=fun f => (P f).sizeAt (D f) (U f) p ε q) (mem_univ f)
  have hb (f : F) : PanelCost.size (bitsAt (U f)) ≤ B :=
    le_sup (f:=fun f => PanelCost.size (bitsAt (U f))) (mem_univ f)
  have paid (f : F) : (P f).PaidAt (D f) (U f) q L := (P f).paidAt _ _
    (le_trans (by unfold sourceSize sizeAt mixedSize; omega) (hl f))
  obtain ⟨u⟩ := ‹Nonempty F›
  have two := (P u).nL_two (paid u).raw
  have hi := (P u).nL_card_I (paid u).raw
  have hpL (i : I) : scalarBits (p i) ≤ L := by
    have one := single_le_sum (f:=fun i => scalarBits (p i)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact le_trans (by unfold sizeAt mixedSize; omega) (hl u)
  have eps : scalarBits ε ≤ L := le_trans (by unfold sizeAt mixedSize; omega) (hl u)
  have alph : Families.patterns K ≤ B := by
    refine Finset.sup_le fun f _ => ?_
    have := (panel_parameters (bitsAt (U f))).1
    rw [Fintype.card_fun, Fintype.card_bool] at this
    exact this.trans (hb f)
  have positive : 1 ≤ ⌈1/ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have large : L+1 ≤ Y := by unfold Y; omega
  have hY : 2 ≤ Y := by omega
  have nY : Families.patterns K ≤ Y := by unfold Y; omega
  have ioY : io.items.length ≤ Y := by rw [Order.length]; omega
  have pow (a : ℕ) : H+Y^a ≤ (H+1)*Y^a := by
    rw [Nat.succ_mul]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))) _
  have each (f : F) : (P f).baseAt (D f) (U f) p ε q ≤ Y := by
    have := hl f; have := hb f; unfold baseAt Y; omega
  have item (s x f) := call_cost P O io ko js D U po hp q v he hr s x f
  let est := call P O io ko js D U po hp q ht
  let ans := fun f => (P f).cansFrom (ko f) (js f) ((P f).expectedAt (ko f) (D f) (U f) q)
  have fit (s x f o) : Fits ((est s x f).val o) (2*(2660*Y+1)) := by
    unfold est
    rw [call_val P O io ko js D U po hp q v]
    have le := log_bound (item s x f).2 (each f) (by decide)
    exact (Families.eventFrequency_fits _ _).mono (by omega)
  have law (i : I) (b : Bool) : Fits (bitLaw p i b) (L+1) := by
    cases b
    · simpa [bitLaw] using Fits.one.sub (Fits.ofBits (hpL i))
    · simpa [bitLaw] using Fits.ofBits ((hpL i).trans (Nat.le_succ _))
  have rate : Fits (Families.rate ε) (scalarBits ε+1) :=
    (Fits.ofBits le_rfl).div (Fits.nat (by decide : (2:ℕ) ≤ 2^1))
  have rounds := (listLength_le he (Families.patterns K) H).trans
    (fam_m_le hY nY (by unfold Y; omega))
  have main := Families.clist_cost fo po (bitLaw p) (fun _ => mbools) io
    (cest:=fun s x f => afterRead H (est s x f)) (cout:=fun f y => afterRead H (ans f y))
    (η:=Families.rate ε) rate law fit
    (fun s x f => (Nat.add_le_add_left ((item s x f).1.trans (Nat.pow_le_pow_left (each f) _)) H).trans
      (pow A)) (fun f y => Nat.add_le_add_left ((paid f).answersCost io (ko f) (js f) (v.range f) y) H)
    (N:=Families.patterns K) (fun f => by rw [Order.length]; exact card_le_patterns f)
    (al:=2) (fun _ => by simp [mbools]) (Families.listLength (Families.patterns K) H ε)
  rw [fo.length,io.length] at main
  have prep : (bank P io ko D U fo q).cost ≤ H*(Y^256+1) := by
    change (Families.cfillD (Q := fun f => Option (Prepared I (K f) ((P f).Mk (ko f))))
      (fun f => do let z ← (P f).prepareAt io (ko f) (D f) (U f) q; pure (some z))
      (fun _ => none) fo.items).cost ≤ _
    rw [show H = fo.items.length from fo.length.symm]
    refine Families.cfillD_cost _ _ _ fun f => ?_
    rw [bind_cost,pure_cost,Nat.add_zero]
    exact ((paid f).preparation io (ko f)).trans (root_poly hY ioY (show L ≤ Y by omega) le_rfl le_rfl).1
  have setup : (bank P io ko D U fo q).cost + (prepareLaw io hp).cost ≤ (H+1)*(Y^256+1) := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add prep ((law_price io hp hY ioY (show L ≤ Y by omega) hpL).trans (Nat.le_succ _))
  have data : (FamilySetup.prepare fo ko io ε).cost ≤ (Y+H)^32 :=
    (FamilySetup.prepare_cost fo ko io (L:=L+H) he (by omega) (by omega) (by omega)).trans
      (Nat.pow_le_pow_left (by unfold Y; omega) _)
  rw [split_run]
  simp only [loop,bind_cost,bank_val,prepareLaw_val,law_eq]
  rw [← Nat.add_assoc (bank P io ko D U fo q).cost]
  exact packed_price (d:=d) O q hY nY (show Fintype.card I ≤ Y by omega) large
    (show scalarBits ε+1 ≤ Y by omega) rounds data setup main

end ThresholdCounting.Mixed.CertifiedFamilies
