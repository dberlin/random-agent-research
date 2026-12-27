module
public import Frag
public import Ruler
public import DetTime

/-! Exact ruler verifier as a counter machine (`rulerCM`), with halting,
decidability (`Ruler.Valid w`), and uniform `O(log log |w|)` space bound on
ALL inputs (valid or malformed). -/

@[expose] public section
namespace QuantumSpaceGap
open WorkMachine CappedInstrument

/-! ## Generic `Frag` helpers -/

namespace Frag
variable {α β ι E : Type}

/-- Move the head left by the value in register `r`, using `cnt` as scratch
(which is zeroed). Requires `cnt ≠ r`. -/
def mvLBy [DecidableEq ι] (r cnt : ι) : Frag α ι Unit :=
  (opr cnt (.copy r)).bind fun _ =>
    fix (S := Unit) (fun _ =>
      (tz cnt).bind fun z =>
        if z then ret (.inr ())
        else (opr cnt .dec).bind fun _ => mvL.bind fun _ => ret (.inl ())) ()

theorem run_mvLBy [DecidableEq ι] {r cnt : ι} (_hne : cnt ≠ r) (w : List α) {N : ℕ}
    {c : FConf ι} (b : Bd N c.regs) :
    (mvLBy r cnt : Frag α ι Unit).Run w N c () ⟨c.pos - c.regs r, Function.update c.regs cnt 0⟩ := by
  have hcopy : (opr cnt (.copy r) : Frag α ι Unit).Run w N c ()
      ⟨c.pos, Function.update c.regs cnt (c.regs r)⟩ :=
    run_opr cnt (.copy r) w b (b r)
  refine run_bind hcopy ?_
  have hloop : ∀ (k pos : ℕ) (regs : ι → ℕ), Bd N regs → regs cnt = k →
      (fix (S := Unit) (fun _ =>
        (tz cnt).bind fun z =>
          if z then ret (.inr ())
          else (opr cnt .dec).bind fun _ => mvL.bind fun _ => ret (.inl ())) () : Frag α ι Unit).Run
        w N ⟨pos, regs⟩ () ⟨pos - k, Function.update regs cnt 0⟩ := by
    intro k
    induction k with
    | zero =>
      intro pos regs hb hcnt
      refine run_fix_exit (run_bind (run_tz cnt w hb) ?_)
      simp only [hcnt, decide_true, ↓reduceIte]
      have hupd : Function.update regs cnt 0 = regs := by
        funext i
        by_cases h : i = cnt
        · subst h; simp [hcnt]
        · simp [h]
      rw [hupd]
      exact run_ret (Sum.inr ()) w hb
    | succ k ih =>
      intro pos regs hb hcnt
      have htz : (tz cnt : Frag α ι Bool).Run w N ⟨pos, regs⟩ false ⟨pos, regs⟩ := by
        simpa [hcnt] using run_tz cnt w (c := ⟨pos, regs⟩) hb
      have hdec : (opr cnt .dec : Frag α ι Unit).Run w N ⟨pos, regs⟩ ()
          ⟨pos, Function.update regs cnt k⟩ := by
        have hv : (Op.dec : Op ι).apply regs cnt ≤ N := by
          have := hb cnt
          simp only [Op.apply, hcnt] at this ⊢
          omega
        simpa [Op.apply, hcnt] using run_opr cnt .dec w (c := ⟨pos, regs⟩) hb hv
      have hb' : Bd N (Function.update regs cnt k) := hdec.bd
      have hmv : (mvL : Frag α ι Unit).Run w N ⟨pos, Function.update regs cnt k⟩ ()
          ⟨pos - 1, Function.update regs cnt k⟩ := run_mvL w hb'
      have hstep : ((tz cnt).bind fun z =>
          if z then ret (Sum.inr ())
          else (opr cnt .dec).bind fun _ => mvL.bind fun _ => ret (Sum.inl ())).Run
          w N ⟨pos, regs⟩ (Sum.inl ()) ⟨pos - 1, Function.update regs cnt k⟩ :=
        run_bind htz (by
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact run_bind hdec (run_bind hmv (run_ret (Sum.inl ()) w
            (c := ⟨pos - 1, Function.update regs cnt k⟩) hb')))
      have hrest := ih (pos - 1) (Function.update regs cnt k) hb' (by simp)
      have hpos : pos - 1 - k = pos - (k + 1) := by omega
      have hupd : Function.update (Function.update regs cnt k) cnt 0 = Function.update regs cnt 0 :=
        Function.update_idem _ _ _
      rw [hpos, hupd] at hrest
      exact run_fix_cont hstep hrest
  have hres := hloop (c.regs r) c.pos (Function.update c.regs cnt (c.regs r)) hcopy.bd (by simp)
  rw [Function.update_idem] at hres
  exact hres

/-- Move the head right by the value in register `r`, using `cnt` as scratch
(which is zeroed). Requires `cnt ≠ r` and `c.pos + c.regs r ≤ w.length + 1`. -/
def mvRBy [DecidableEq ι] (r cnt : ι) : Frag α ι Unit :=
  (opr cnt (.copy r)).bind fun _ =>
    fix (S := Unit) (fun _ =>
      (tz cnt).bind fun z =>
        if z then ret (.inr ())
        else (opr cnt .dec).bind fun _ => mvR.bind fun _ => ret (.inl ())) ()

theorem run_mvRBy [DecidableEq ι] {r cnt : ι} (_hne : cnt ≠ r) (w : List α) {N : ℕ}
    {c : FConf ι} (b : Bd N c.regs) (hpos : c.pos + c.regs r ≤ w.length + 1) :
    (mvRBy r cnt : Frag α ι Unit).Run w N c () ⟨c.pos + c.regs r, Function.update c.regs cnt 0⟩ := by
  have hcopy : (opr cnt (.copy r) : Frag α ι Unit).Run w N c ()
      ⟨c.pos, Function.update c.regs cnt (c.regs r)⟩ :=
    run_opr cnt (.copy r) w b (b r)
  refine run_bind hcopy ?_
  have hloop : ∀ (k pos : ℕ) (regs : ι → ℕ), Bd N regs → regs cnt = k →
      pos + k ≤ w.length + 1 →
      (fix (S := Unit) (fun _ =>
        (tz cnt).bind fun z =>
          if z then ret (.inr ())
          else (opr cnt .dec).bind fun _ => mvR.bind fun _ => ret (.inl ())) () : Frag α ι Unit).Run
        w N ⟨pos, regs⟩ () ⟨pos + k, Function.update regs cnt 0⟩ := by
    intro k
    induction k with
    | zero =>
      intro pos regs hb hcnt _
      refine run_fix_exit (run_bind (run_tz cnt w hb) ?_)
      simp only [hcnt, decide_true, ↓reduceIte]
      have hupd : Function.update regs cnt 0 = regs := by
        funext i
        by_cases h : i = cnt
        · subst h; simp [hcnt]
        · simp [h]
      rw [hupd, Nat.add_zero]
      exact run_ret (Sum.inr ()) w hb
    | succ k ih =>
      intro pos regs hb hcnt hp
      have htz : (tz cnt : Frag α ι Bool).Run w N ⟨pos, regs⟩ false ⟨pos, regs⟩ := by
        simpa [hcnt] using run_tz cnt w (c := ⟨pos, regs⟩) hb
      have hdec : (opr cnt .dec : Frag α ι Unit).Run w N ⟨pos, regs⟩ ()
          ⟨pos, Function.update regs cnt k⟩ := by
        have hv : (Op.dec : Op ι).apply regs cnt ≤ N := by
          have := hb cnt
          simp only [Op.apply, hcnt] at this ⊢
          omega
        simpa [Op.apply, hcnt] using run_opr cnt .dec w (c := ⟨pos, regs⟩) hb hv
      have hb' : Bd N (Function.update regs cnt k) := hdec.bd
      have hmv : (mvR : Frag α ι Unit).Run w N ⟨pos, Function.update regs cnt k⟩ ()
          ⟨pos + 1, Function.update regs cnt k⟩ :=
        run_mvR w (c := ⟨pos, Function.update regs cnt k⟩) hb' (by dsimp only; omega)
      have hstep : ((tz cnt).bind fun z =>
          if z then ret (Sum.inr ())
          else (opr cnt .dec).bind fun _ => mvR.bind fun _ => ret (Sum.inl ())).Run
          w N ⟨pos, regs⟩ (Sum.inl ()) ⟨pos + 1, Function.update regs cnt k⟩ :=
        run_bind htz (by
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact run_bind hdec (run_bind hmv (run_ret (Sum.inl ()) w
            (c := ⟨pos + 1, Function.update regs cnt k⟩) hb')))
      have hrest := ih (pos + 1) (Function.update regs cnt k) hb' (by simp) (by omega)
      have hpos' : pos + 1 + k = pos + (k + 1) := by omega
      have hupd : Function.update (Function.update regs cnt k) cnt 0 = Function.update regs cnt 0 :=
        Function.update_idem _ _ _
      rw [hpos', hupd] at hrest
      exact run_fix_cont hstep hrest
  have hres := hloop (c.regs r) c.pos (Function.update c.regs cnt (c.regs r)) hcopy.bd (by simp) hpos
  rw [Function.update_idem] at hres
  exact hres

/-- Test `regs r < regs r'`. -/
def cmpLt (r r' : ι) : Frag α ι Bool := look fun _ t => decide (t.2 r r' = .lt)

theorem run_cmpLt (r r' : ι) (w : List α) {N : ℕ} {c : FConf ι} (b : Bd N c.regs) :
    (cmpLt r r' : Frag α ι Bool).Run w N c (decide (c.regs r < c.regs r')) c := by
  have h := run_look (fun _ (t : Tests ι) => decide (t.2 r r' = .lt)) w b
  have heq : decide ((tests c.regs).2 r r' = .lt) = decide (c.regs r < c.regs r') := by
    simp only [tests, ord]
    by_cases h1 : c.regs r < c.regs r'
    · simp [h1]
    · by_cases h2 : c.regs r = c.regs r' <;> simp [h1, h2]
  rw [heq] at h
  exact h

/-- Test `regs r > regs r'`. -/
def cmpGt (r r' : ι) : Frag α ι Bool := look fun _ t => decide (t.2 r r' = .gt)

theorem run_cmpGt (r r' : ι) (w : List α) {N : ℕ} {c : FConf ι} (b : Bd N c.regs) :
    (cmpGt r r' : Frag α ι Bool).Run w N c (decide (c.regs r' < c.regs r)) c := by
  have h := run_look (fun _ (t : Tests ι) => decide (t.2 r r' = .gt)) w b
  have heq : decide ((tests c.regs).2 r r' = .gt) = decide (c.regs r' < c.regs r) := by
    simp only [tests, ord]
    by_cases h1 : c.regs r < c.regs r'
    · have : ¬ c.regs r' < c.regs r := by omega
      simp [h1, this]
    · by_cases h2 : c.regs r = c.regs r'
      · simp [h2]
      · have : c.regs r' < c.regs r := by omega
        simp [h1, h2]
        omega
  rw [heq] at h
  exact h

/-- Pull a fragment back along a projection on the input alphabet. -/
def mapInput (f : β → α) (F : Frag α ι E) : Frag β ι E where
  P := F.P
  fin := F.fin
  start := F.start
  δ := fun p s t => F.δ p (s.map (Option.map f)) t
  leftMarker := fun p t => F.leftMarker p t
  rightMarker := fun p t => F.rightMarker p t

theorem tape_symbol_map (f : β → α) (w : List β) (pos : ℕ) :
    (Tape.symbol w pos).map (Option.map f) = Tape.symbol (w.map f) pos := by
  cases pos with
  | zero => rfl
  | succ k =>
    simp only [Tape.symbol]
    by_cases h : k < w.length
    · simp [h]
    · simp [h]

theorem exec_mapInput (f : β → α) (F : Frag α ι E) {w : List β} {N : ℕ} {p : F.P}
    {c c' : FConf ι} {e : E} (h : Exec F.δ (w.map f) N p c e c') :
    Exec (F.mapInput f).δ w N p c e c' := by
  induction h with
  | @exit p c e h b =>
    have hpost : post (F.mapInput f).δ w p c = post F.δ (w.map f) p c := by
      simp [post, mapInput, tape_symbol_map]
    rw [← hpost]
    refine Exec.exit (δ := (F.mapInput f).δ) (p := p) ?_ ?_
    · simpa [mapInput, tape_symbol_map] using h
    · rw [hpost]; exact b
  | @step p p' c c' e h b _ ih =>
    have hpost : post (F.mapInput f).δ w p c = post F.δ (w.map f) p c := by
      simp [post, mapInput, tape_symbol_map]
    refine Exec.step (δ := (F.mapInput f).δ) (p := p) (p' := p') ?_ ?_ ?_
    · simpa [mapInput, tape_symbol_map] using h
    · rw [hpost]; exact b
    · rw [hpost]; exact ih

theorem run_mapInput (f : β → α) {F : Frag α ι E} {w : List β} {N : ℕ} {c c' : FConf ι} {e : E}
    (h : F.Run (w.map f) N c e c') : (F.mapInput f).Run w N c e c' :=
  exec_mapInput f F h

end Frag

/-! ## Mathematical lemmas for `Ruler` -/

namespace Ruler

theorem val_testBit (k L : ℕ) : val (fun i => k.testBit i) L = k % 2 ^ L := by
  induction L with
  | zero => simp [val, Nat.mod_one]
  | succ L ih =>
    rw [val, ih, Nat.testBit_eq_decide_div_mod_eq, pow_succ]
    have hmod : k % (2 ^ L * 2) = k % 2 ^ L + 2 ^ L * (k / 2 ^ L % 2) := by
      have h1 := Nat.div_add_mod k (2 ^ L)
      have h2 := Nat.div_add_mod (k / 2 ^ L) 2
      have h4 : k = 2 ^ L * 2 * (k / 2 ^ L / 2) + (2 ^ L * (k / 2 ^ L % 2) + k % 2 ^ L) := by
        calc k = 2 ^ L * (k / 2 ^ L) + k % 2 ^ L := h1.symm
          _ = 2 ^ L * (2 * (k / 2 ^ L / 2) + k / 2 ^ L % 2) + k % 2 ^ L := by rw [h2]
          _ = 2 ^ L * 2 * (k / 2 ^ L / 2) + (2 ^ L * (k / 2 ^ L % 2) + k % 2 ^ L) := by ring
      have h3 : k % (2 ^ L * 2) = (2 ^ L * (k / 2 ^ L % 2) + k % 2 ^ L) % (2 ^ L * 2) := by
        conv_lhs => rw [h4]
        rw [Nat.mul_add_mod]
      rw [h3, Nat.mod_eq_of_lt]
      · omega
      · have : k % 2 ^ L < 2 ^ L := Nat.mod_lt k (Nat.two_pow_pos L)
        have : k / 2 ^ L % 2 < 2 := Nat.mod_lt _ (by decide)
        nlinarith
    by_cases h : k / 2 ^ L % 2 = 1
    · simp only [h, decide_true, Bool.toNat_true, Nat.mul_one] at hmod ⊢
      omega
    · have h0 : k / 2 ^ L % 2 = 0 := by omega
      simp only [h0, Nat.mul_zero, Nat.add_zero] at hmod ⊢
      have hd : decide ((0 : ℕ) = 1) = false := rfl
      rw [hd, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
      exact hmod.symm

theorem val_low_bits (k L : ℕ) (hL : width k ≤ L) : val (low (bits k)) L = k := by
  have heq : val (low (bits k)) L = val (fun i => k.testBit i) L :=
    val_congr fun y _ => low_bits k y
  rw [heq, val_testBit]
  have hk : k < 2 ^ L :=
    lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) hL)
  exact Nat.mod_eq_of_lt hk

theorem testBit_val (d : ℕ → Bool) (L i : ℕ) (hi : i < L) :
    (val d L).testBit i = d i := by
  induction L generalizing i with
  | zero => omega
  | succ L ih =>
    rw [val, Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : i = L
    · subst h
      have hlt : val d i < 2 ^ i := val_lt d i
      have hdiv : (val d i + 2 ^ i * (d i).toNat) / 2 ^ i = (d i).toNat := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [hdiv]
      cases d i <;> decide
    · have hilt : i < L := by omega
      have hpow : 2 ^ i ∣ 2 ^ L := Nat.pow_dvd_pow 2 (Nat.le_of_lt hilt)
      obtain ⟨m, hm⟩ := hpow
      have hm2 : 2 ∣ m := by
        have hpow2 : 2 ^ (i + 1) ∣ 2 ^ L := Nat.pow_dvd_pow 2 hilt
        obtain ⟨q, hq⟩ := hpow2
        rw [pow_succ, mul_assoc] at hq
        have : m = 2 * q := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i) (hm.symm.trans hq)
        exact ⟨q, this⟩
      obtain ⟨q, rfl⟩ := hm2
      have hdiv : (val d L + 2 ^ L * (d L).toNat) / 2 ^ i =
          val d L / 2 ^ i + 2 * (q * (d L).toNat) := by
        rw [hm, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
        ring
      rw [hdiv, Nat.add_mul_mod_self_left, ← Nat.testBit_eq_decide_div_mod_eq]
      exact ih i hilt

theorem list_eq_of_low_eq {a b : List Bool} (hlen : a.length = b.length)
    (hlow : ∀ i < a.length, low a i = low b i) : a = b := by
  rw [← List.reverse_inj]
  refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
  have hi : i < a.length := by simpa using hi1
  have h := hlow i hi
  simp only [low, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
    Option.getD_some] at h
  exact h

/-- Successor characterization of `bits (j + 1)` via ripple-carry addition of 1
from the right. -/
theorem bits_succ_iff (j : ℕ) (B : List Bool) (hhead : B.head? = some true)
    (hlen : width j ≤ B.length ∧ B.length ≤ width j + 1) :
    B = bits (j + 1) ↔
      (∀ i < B.length, low B i = (low (bits j) i != carryAt (low (bits j)) (fun _ => false) true i)) ∧
      carryAt (low (bits j)) (fun _ => false) true B.length = false := by
  set a := low (bits j)
  set c := carryAt a (fun _ => false) true
  set s := sumDigit a (fun _ => false) true
  have hs_eq : ∀ i, s i = (a i != c i) := by
    intro i
    simp [s, sumDigit, xor3, c]
  have hadd : j + 1 = val s B.length + 2 ^ B.length * (c B.length).toNat := by
    have h := adder a (fun _ => false) true B.length
    rw [val_false, Nat.add_zero, Bool.toNat_true, val_low_bits j B.length hlen.1] at h
    exact h
  constructor
  · rintro rfl
    have hlt : j + 1 < 2 ^ width (j + 1) := Nat.lt_log2_self
    rw [bits_length] at hadd ⊢
    have hc_false : c (width (j + 1)) = false := by
      cases hcv : c (width (j + 1)) with
      | false => rfl
      | true =>
        rw [hcv, Bool.toNat_true, Nat.mul_one] at hadd
        omega
    have hadd' : j + 1 = val s (width (j + 1)) := by
      simpa [hc_false] using hadd
    refine ⟨fun i hi => ?_, hc_false⟩
    rw [← hs_eq i, ← testBit_val s (width (j + 1)) i hi, ← hadd', low_bits]
  · rintro ⟨hbits, hc_false⟩
    have hval_B : val (low B) B.length = val s B.length :=
      val_congr fun i hi => (hbits i hi).trans (hs_eq i).symm
    rw [hc_false, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hadd
    have hval_j1 : val (low B) B.length = j + 1 := hval_B.trans hadd.symm
    have hne : B ≠ [] := by
      intro h; simp [h] at hhead
    have hpos : 0 < B.length := List.length_pos_of_ne_nil hne
    have htop : low B (B.length - 1) = true := by
      unfold low
      have hidx : B.length - 1 < B.reverse.length := by simp; omega
      rw [List.getElem?_eq_getElem hidx, Option.getD_some, List.getElem_reverse]
      have : B.length - 1 - (B.length - 1) = 0 := by omega
      simp only [this]
      cases B with
      | nil => exact absurd rfl hne
      | cons hd tl => simpa using hhead
    have hge : 2 ^ (B.length - 1) ≤ j + 1 := by
      rw [← hval_j1]
      have hsplit : B.length = (B.length - 1) + 1 := by omega
      conv_rhs => rw [hsplit]
      rw [val, htop, Bool.toNat_true, Nat.mul_one]
      omega
    have hlt : j + 1 < 2 ^ B.length := by
      rw [← hval_j1]
      exact val_lt (low B) B.length
    have hlog : (j + 1).log2 = B.length - 1 := by
      rw [Nat.log2_eq_iff (Nat.succ_ne_zero j)]
      exact ⟨hge, by rwa [show B.length - 1 + 1 = B.length by omega]⟩
    have hwid : B.length = width (j + 1) := by
      unfold width
      omega
    refine list_eq_of_low_eq (by rw [bits_length, hwid]) fun i hi => ?_
    rw [low_bits, ← hval_j1, testBit_val (low B) B.length i hi]

theorem blocks_length_ge (k : ℕ) : k + 1 ≤ (blocks k).length := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [blocks_step]
    have : 1 ≤ width (k + 1) := Nat.succ_pos _
    omega

theorem width_le_of_blocks_le {k n : ℕ} (h : (blocks k).length ≤ n) :
    width k ≤ Nat.log 2 (n + 4) + 1 := by
  have hk : k < n + 4 := by
    have := blocks_length_ge k
    omega
  unfold width
  rw [Nat.log2_eq_log_two]
  have hmono : Nat.log 2 k ≤ Nat.log 2 (n + 4) := Nat.log_mono_right (Nat.le_of_lt hk)
  omega

theorem ruler_bound_lt (n : ℕ) :
    Nat.log 2 (n + 4) + 2 < 2 ^ (2 * (Nat.log 2 (Nat.log 2 (n + 4)) + 1)) := by
  set x := Nat.log 2 (n + 4)
  have hx : 2 ≤ x := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 2 ≤ n + 4)
  set y := Nat.log 2 x
  have hy : 1 ≤ y := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ x)
  have hxlt : x < 2 ^ (y + 1) := Nat.lt_pow_succ_log_self (by decide) x
  have hpow : y + 2 ≤ 2 * (y + 1) := by omega
  calc x + 2 ≤ 2 * x := by omega
    _ < 2 * 2 ^ (y + 1) := by omega
    _ = 2 ^ (y + 2) := by rw [show y + 2 = (y + 1) + 1 from rfl, pow_succ 2 (y + 1), Nat.mul_comm]
    _ ≤ 2 ^ (2 * (y + 1)) := Nat.pow_le_pow_right (by decide) hpow

/-- Maximal run of `.digit` symbols starting at index `p` in `w`. -/
def digitRunList : List Symbol → List Bool
  | .digit b :: rest => b :: digitRunList rest
  | _ => []

def digitRun (w : List Symbol) (p : ℕ) : List Bool :=
  digitRunList (w.drop p)

theorem digitRun_getElem {w : List Symbol} {p i : ℕ} (hi : i < (digitRun w p).length) :
    ∃ h : p + i < w.length, w[p + i] = .digit ((digitRun w p)[i]) := by
  unfold digitRun at hi ⊢
  generalize hl : w.drop p = l at hi ⊢
  induction l generalizing p i with
  | nil => simp [digitRunList] at hi
  | cons s rest ih =>
    cases s with
    | digit b =>
      have hp : p < w.length := by
        by_contra h
        rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt h)] at hl
        cases hl
      have hwp : w[p] = .digit b := by
        have := congrArg List.head? hl
        rw [List.head?_drop, List.getElem?_eq_getElem hp] at this
        simpa using this
      cases i with
      | zero =>
        refine ⟨by omega, ?_⟩
        simpa [digitRunList] using hwp
      | succ i =>
        have hdrop : w.drop (p + 1) = rest := by
          have : w.drop p = w[p] :: w.drop (p + 1) := List.drop_eq_getElem_cons hp
          rw [this] at hl
          exact (List.cons.inj hl).2
        have hi' : i < (digitRunList rest).length := by simpa [digitRunList] using hi
        obtain ⟨hpi, heq⟩ := ih (p := p + 1) (i := i) hdrop hi'
        refine ⟨by omega, ?_⟩
        simpa [digitRunList, Nat.add_assoc, Nat.add_comm 1 i] using heq
    | sep => simp [digitRunList] at hi
    | pad => simp [digitRunList] at hi

theorem digitRun_end {w : List Symbol} {p : ℕ} :
    ∀ b, Tape.symbol w (p + (digitRun w p).length + 1) ≠ some (some (.digit b)) := by
  unfold digitRun
  generalize hl : w.drop p = l
  induction l generalizing p with
  | nil =>
    intro b
    have hle : w.length ≤ p := List.drop_eq_nil_iff.mp hl
    simp only [digitRunList, List.length_nil, Nat.add_zero, Tape.symbol]
    have : ¬ p < w.length := by omega
    simp [this]
  | cons s rest ih =>
    cases s with
    | digit d =>
      have hp : p < w.length := by
        by_contra h
        rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt h)] at hl
        cases hl
      have hdrop : w.drop (p + 1) = rest := by
        have : w.drop p = w[p] :: w.drop (p + 1) := List.drop_eq_getElem_cons hp
        rw [this] at hl
        exact (List.cons.inj hl).2
      intro b
      simp only [digitRunList, List.length_cons]
      have hidx : p + ((digitRunList rest).length + 1) + 1 =
          (p + 1) + (digitRunList rest).length + 1 := by omega
      rw [hidx]
      exact ih hdrop b
    | sep =>
      intro b
      have hp : p < w.length := by
        by_contra h
        rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt h)] at hl
        cases hl
      have hwp : w[p] = .sep := by
        have := congrArg List.head? hl
        rw [List.head?_drop, List.getElem?_eq_getElem hp] at this
        simpa using this
      simp [digitRunList, Tape.symbol, hp, hwp]
    | pad =>
      intro b
      have hp : p < w.length := by
        by_contra h
        rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt h)] at hl
        cases hl
      have hwp : w[p] = .pad := by
        have := congrArg List.head? hl
        rw [List.head?_drop, List.getElem?_eq_getElem hp] at this
        simpa using this
      simp [digitRunList, Tape.symbol, hp, hwp]

theorem digitRun_le_length {w : List Symbol} {p : ℕ} (hp : p ≤ w.length) :
    p + (digitRun w p).length ≤ w.length := by
  by_cases h : (digitRun w p).length = 0
  · omega
  · obtain ⟨hpi, _⟩ := digitRun_getElem (w := w) (p := p) (i := (digitRun w p).length - 1) (by omega)
    omega

theorem blocks_getElem_rev (j i : ℕ) (hi : i < width j) :
    (blocks j)[(blocks j).length - 1 - i]'(by
      have : width j ≤ (blocks j).length := by
        cases j with
        | zero => decide
        | succ m => rw [blocks_step]; omega
      omega) = .digit (low (bits j) i) := by
  have hlow : low (bits j) i = (bits j)[width j - 1 - i]'(by rw [bits_length]; omega) := by
    unfold low
    have hidx : i < (bits j).reverse.length := by simp [hi]
    rw [List.getElem?_eq_getElem hidx, Option.getD_some, List.getElem_reverse]
    simp [bits_length]
  rw [hlow]
  cases j with
  | zero =>
    simp [blocks, width, bits_zero] at hi ⊢
  | succ m =>
    have hlen : (blocks (m + 1)).length = (blocks m).length + 1 + width (m + 1) := by
      rw [blocks_step]; omega
    simp only [blocks]
    have h1 : blocks m ++ Symbol.sep :: (bits (m + 1)).map Symbol.digit =
        (blocks m ++ [Symbol.sep]) ++ (bits (m + 1)).map Symbol.digit := by simp
    simp only [h1]
    rw [List.getElem_append_right (by simp; omega), List.getElem_map]
    congr 2
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, bits_length]
    omega

theorem take_blocks_succ {w : List Symbol} {j : ℕ}
    (htake : w.take (blocks j).length = blocks j)
    (hsep : Tape.symbol w ((blocks j).length + 1) = some (some .sep))
    (hbits : digitRun w ((blocks j).length + 1) = bits (j + 1)) :
    w.take (blocks (j + 1)).length = blocks (j + 1) := by
  have hp : (blocks j).length < w.length := by
    by_contra h
    simp [Tape.symbol, h] at hsep
  have hwp : w[(blocks j).length] = .sep := by
    simp only [Tape.symbol, Option.some.injEq] at hsep
    rw [List.getElem?_eq_getElem hp] at hsep
    exact Option.some.inj hsep
  have hlen_le : (blocks (j + 1)).length ≤ w.length := by
    have := digitRun_le_length (w := w) (p := (blocks j).length + 1) (by omega)
    rw [hbits, bits_length] at this
    rw [blocks_step]
    omega
  refine List.ext_getElem (by simp [hlen_le]) fun i hi1 hi2 => ?_
  rw [List.getElem_take]
  by_cases h1 : i < (blocks j).length
  · have := congrArg (fun l => l[i]?) htake
    rw [List.getElem?_take_of_lt h1, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem h1] at this
    have hw : w[i] = (blocks j)[i] := Option.some.inj this
    rw [hw]
    simp only [blocks, List.getElem_append_left h1]
  · by_cases h2 : i = (blocks j).length
    · subst h2
      rw [hwp]
      simp [blocks]
    · have h3 : (blocks j).length + 1 ≤ i := by omega
      set r := i - ((blocks j).length + 1)
      have hr : r < (digitRun w ((blocks j).length + 1)).length := by
        rw [hbits, bits_length]
        rw [blocks_step] at hi2
        omega
      obtain ⟨_, heq⟩ := digitRun_getElem hr
      have hidx : (blocks j).length + 1 + r = i := by omega
      simp only [hidx] at heq
      rw [heq]
      simp only [blocks]
      have h4 : blocks j ++ Symbol.sep :: (bits (j + 1)).map Symbol.digit =
          (blocks j ++ [Symbol.sep]) ++ (bits (j + 1)).map Symbol.digit := by simp
      simp only [h4]
      rw [List.getElem_append_right (by simp; omega)]
      have hsub : i - (blocks j ++ [Symbol.sep]).length = r := by
        simp only [List.length_append, List.length_cons, List.length_nil, r]
      simp only [hsub, List.getElem_map]
      congr 1
      have hget := congrArg (fun l => l[r]?) hbits
      rw [List.getElem?_eq_getElem hr, List.getElem?_eq_getElem (by rw [← hbits]; exact hr)] at hget
      exact Option.some.inj hget

theorem digitRun_eq_of_word {k a j : ℕ} (hj : j < k) :
    Tape.symbol (word k a) ((blocks j).length + 1) = some (some .sep) ∧
    digitRun (word k a) ((blocks j).length + 1) = bits (j + 1) := by
  have hprefix : ∃ suf, word k a = blocks (j + 1) ++ suf ∧
      (suf.head? = none ∨ suf.head? = some .sep ∨ suf.head? = some .pad) := by
    induction k generalizing a with
    | zero => omega
    | succ k ih =>
      by_cases heq : j = k
      · subst heq
        refine ⟨List.replicate a .pad, rfl, ?_⟩
        cases a with
        | zero => exact Or.inl rfl
        | succ a => exact Or.inr (Or.inr rfl)
      · obtain ⟨suf, hsuf, hhd⟩ := ih (by omega) (a := 0)
        simp only [word, List.replicate_zero, List.append_nil] at hsuf
        refine ⟨suf ++ Symbol.sep :: (bits (k + 1)).map Symbol.digit ++ List.replicate a .pad, ?_, ?_⟩
        · simp only [word, blocks, hsuf, List.append_assoc]
        · cases suf with
          | nil => exact Or.inr (Or.inl rfl)
          | cons hd tl =>
            simp only [List.cons_append, List.head?_cons] at hhd ⊢
            exact hhd
  obtain ⟨suf, hsuf, hhd⟩ := hprefix
  have hdrop1 : (word k a).drop (blocks j).length =
      Symbol.sep :: (bits (j + 1)).map Symbol.digit ++ suf := by
    rw [hsuf, blocks, List.append_assoc, List.drop_left]
  have hlen_lt : (blocks j).length < (word k a).length := by
    have : (word k a).drop (blocks j).length ≠ [] := by rw [hdrop1]; simp
    exact Nat.lt_of_not_le (mt List.drop_eq_nil_iff.mpr this)
  have hsep : Tape.symbol (word k a) ((blocks j).length + 1) = some (some .sep) := by
    simp only [Tape.symbol, Option.some.injEq]
    have := congrArg List.head? hdrop1
    rw [List.head?_drop] at this
    exact this
  have hdrop2 : (word k a).drop ((blocks j).length + 1) =
      (bits (j + 1)).map Symbol.digit ++ suf := by
    have : (word k a).drop (blocks j).length =
        (word k a)[(blocks j).length] :: (word k a).drop ((blocks j).length + 1) :=
      List.drop_eq_getElem_cons hlen_lt
    rw [this] at hdrop1
    exact (List.cons.inj hdrop1).2
  have hrun : ∀ (l : List Bool), digitRunList (l.map Symbol.digit ++ suf) = l := by
    intro l
    induction l with
    | nil =>
      simp only [List.map_nil, List.nil_append]
      cases suf with
      | nil => rfl
      | cons hd tl =>
        rcases hhd with h | h | h
        · simp at h
        · simp only [List.head?_cons, Option.some.injEq] at h; rw [h]; rfl
        · simp only [List.head?_cons, Option.some.injEq] at h; rw [h]; rfl
    | cons b tl ih =>
      simp only [List.map_cons, List.cons_append, digitRunList, ih]
  exact ⟨hsep, by unfold digitRun; rw [hdrop2]; exact hrun (bits (j + 1))⟩

end Ruler

/-! ## The ruler counter machine -/

/-- The four registers of `rulerCM`. -/
inductive RulerReg where
  | prevLen
  | curLen
  | idx
  | cnt
  deriving DecidableEq

instance : Fintype RulerReg :=
  ⟨{.prevLen, .curLen, .idx, .cnt}, by intro x; cases x <;> simp⟩

namespace RulerVerifier
open Frag Ruler

/-- Classify the symbol under the input head into a finite type. -/
def readDigit : Cell Symbol → Option Bool
  | some (some (.digit b)) => some b
  | _ => none

def isSep : Cell Symbol → Bool
  | some (some .sep) => true
  | _ => false

def isPadOrEnd : Cell Symbol → Option Bool
  | some none => some true
  | some (some .pad) => some false
  | _ => none

/-- Scan a candidate block starting at its first symbol.
Requires `prevLen = L ≥ 1`. Aborts immediately if the block does not start
with `digit true`, exceeds `prevLen + 1`, or is shorter than `prevLen`. -/
def scanBlock : Frag Symbol RulerReg Bool :=
  (rd readDigit).bind fun d =>
    match d with
    | some true =>
      (opr .curLen .zero).bind fun _ =>
      (opr .curLen .inc).bind fun _ =>
      mvR.bind fun _ =>
        fix (S := Unit) (fun _ =>
          (rd readDigit).bind fun d' =>
            match d' with
            | some _ =>
              (cmpGt .curLen .prevLen).bind fun gt =>
                if gt then ret (.inr false)
                else (opr .curLen .inc).bind fun _ => mvR.bind fun _ => ret (.inl ())
            | none =>
              (cmpLt .curLen .prevLen).bind fun lt =>
                ret (.inr (!lt))) ()
    | _ => ret false

theorem run_scanBlock (w : List Symbol) {N p L : ℕ} {regs : RulerReg → ℕ}
    (hb : Bd N regs) (_hp : p ≤ w.length) (hprev : regs .prevLen = L) (hL : 1 ≤ L)
    (hN : L + 1 ≤ N) :
    ∃ (ok : Bool) (c' : FConf RulerReg),
      scanBlock.Run w N ⟨p + 1, regs⟩ ok c' ∧
      (ok = true ↔ (digitRun w p).head? = some true ∧ L ≤ (digitRun w p).length ∧
        (digitRun w p).length ≤ L + 1) ∧
      (ok = true → c' = ⟨p + 1 + (digitRun w p).length,
        Function.update regs .curLen (digitRun w p).length⟩) := by
  set B := digitRun w p
  by_cases hhead : B.head? = some true
  · have hBpos : 0 < B.length := by
      cases hB : B with
      | nil => simp [hB] at hhead
      | cons _ _ => simp
    have hB0 : B[0] = true := by
      have h : B.head? = B[0]? := List.head?_eq_getElem?
      rw [List.getElem?_eq_getElem hBpos] at h
      exact Option.some.inj (h.symm.trans hhead)
    obtain ⟨hp_lt, hw0⟩ := digitRun_getElem (w := w) (p := p) (i := 0) hBpos
    simp only [Nat.add_zero] at hp_lt hw0
    have hw0' : w[p] = .digit true := hw0.trans (congrArg Symbol.digit hB0)
    have hsym0 : Tape.symbol w (p + 1) = some (some (.digit true)) := by
      simp [Tape.symbol, hp_lt, hw0']
    have hr0 : (rd readDigit : Frag Symbol RulerReg (Option Bool)).Run w N
        ⟨p + 1, regs⟩ (some true) ⟨p + 1, regs⟩ := by
      simpa [hsym0, readDigit] using run_rd readDigit w (c := ⟨p + 1, regs⟩) hb
    have hz : (opr RulerReg.curLen .zero : Frag Symbol RulerReg Unit).Run w N
        ⟨p + 1, regs⟩ () ⟨p + 1, Function.update regs .curLen 0⟩ :=
      run_opr RulerReg.curLen .zero w (c := ⟨p + 1, regs⟩) hb (Nat.zero_le N)
    have hinc : (opr .curLen .inc : Frag Symbol RulerReg Unit).Run w N
        ⟨p + 1, Function.update regs .curLen 0⟩ ()
        ⟨p + 1, Function.update regs .curLen 1⟩ := by
      have h := run_opr .curLen .inc w hz.bd (by simp [Op.apply]; omega)
      simpa [Op.apply, Function.update_idem] using h
    have hmv : (mvR : Frag Symbol RulerReg Unit).Run w N
        ⟨p + 1, Function.update regs .curLen 1⟩ ()
        ⟨p + 2, Function.update regs .curLen 1⟩ :=
      run_mvR w (c := ⟨p + 1, Function.update regs .curLen 1⟩) hinc.bd (by dsimp only; omega)
    -- Loop invariant: after scanning `k` digits (`1 ≤ k ≤ min B.length (L + 1)`),
    -- head is at `p + 1 + k`, `curLen = k`.
    have hloop : ∀ (rem k : ℕ), 1 ≤ k → k ≤ B.length → k ≤ L + 1 →
        rem = min B.length (L + 1) - k →
        ∃ (ok : Bool) (c' : FConf RulerReg),
          (fix (S := Unit) (fun _ =>
            (rd readDigit).bind fun d' =>
              match d' with
              | some _ =>
                (cmpGt .curLen .prevLen).bind fun gt =>
                  if gt then ret (.inr false)
                  else (opr .curLen .inc).bind fun _ => mvR.bind fun _ => ret (.inl ())
              | none =>
                (cmpLt .curLen .prevLen).bind fun lt =>
                  ret (.inr (!lt))) () : Frag Symbol RulerReg Bool).Run w N
            ⟨p + 1 + k, Function.update regs .curLen k⟩ ok c' ∧
          (ok = true ↔ L ≤ B.length ∧ B.length ≤ L + 1) ∧
          (ok = true → c' = ⟨p + 1 + B.length, Function.update regs .curLen B.length⟩) := by
      intro rem
      induction rem with
      | zero =>
        intro k hk1 hkB hkL hrem
        have hbd : Bd N (Function.update regs .curLen k) := hb.update .curLen (by omega)
        by_cases hlt : k < B.length
        · have hk_eq : k = L + 1 := by omega
          obtain ⟨hpk, hwk⟩ := digitRun_getElem (w := w) (p := p) (i := k) hlt
          have hsymk : Tape.symbol w (p + 1 + k) = some (some (.digit (B[k]))) := by
            have hidx : p + 1 + k = (p + k) + 1 := by omega
            rw [hidx]
            simp only [Tape.symbol, Option.some.injEq]
            rw [List.getElem?_eq_getElem hpk, hwk]
          have hrk : (rd readDigit : Frag Symbol RulerReg (Option Bool)).Run w N
              ⟨p + 1 + k, Function.update regs .curLen k⟩ (some B[k])
              ⟨p + 1 + k, Function.update regs .curLen k⟩ := by
            simpa [hsymk, readDigit] using run_rd readDigit w
              (c := ⟨p + 1 + k, Function.update regs .curLen k⟩) hbd
          have hgt : (cmpGt RulerReg.curLen RulerReg.prevLen : Frag Symbol RulerReg Bool).Run w N
              ⟨p + 1 + k, Function.update regs .curLen k⟩ true
              ⟨p + 1 + k, Function.update regs .curLen k⟩ := by
            have h := run_cmpGt RulerReg.curLen RulerReg.prevLen w
              (c := ⟨p + 1 + k, Function.update regs .curLen k⟩) hbd
            have hcmp : decide ((Function.update regs .curLen k) .prevLen <
                (Function.update regs .curLen k) .curLen) = true := by
              simp [hprev, hk_eq]
            rwa [hcmp] at h
          refine ⟨false, ⟨p + 1 + k, Function.update regs .curLen k⟩, ?_, by simp; omega, by simp⟩
          refine run_fix_exit (run_bind hrk (run_bind hgt ?_))
          simp only [↓reduceIte]
          exact run_ret (Sum.inr false) w (c := ⟨p + 1 + k, Function.update regs .curLen k⟩) hbd
        · have hk_eq : k = B.length := by omega
          subst hk_eq
          have hnotd : ∀ b, Tape.symbol w (p + 1 + B.length) ≠ some (some (.digit b)) := by
            rw [show p + 1 + B.length = p + B.length + 1 by omega]
            exact digitRun_end
          have hrd : readDigit (Tape.symbol w (p + 1 + B.length)) = none := by
            cases hs : Tape.symbol w (p + 1 + B.length) with
            | none => rfl
            | some o =>
              cases o with
              | none => rfl
              | some s =>
                cases s with
                | digit b => exact absurd hs (hnotd b)
                | sep => rfl
                | pad => rfl
          have hrk : (rd readDigit : Frag Symbol RulerReg (Option Bool)).Run w N
              ⟨p + 1 + B.length, Function.update regs .curLen B.length⟩ none
              ⟨p + 1 + B.length, Function.update regs .curLen B.length⟩ := by
            simpa [hrd] using run_rd readDigit w
              (c := ⟨p + 1 + B.length, Function.update regs .curLen B.length⟩) hbd
          have hlt_cmp := run_cmpLt RulerReg.curLen RulerReg.prevLen w
            (c := ⟨p + 1 + B.length, Function.update regs .curLen B.length⟩) hbd
          dsimp only at hlt_cmp
          have hprev' : (Function.update regs .curLen B.length) .prevLen = L := by simp [hprev]
          have hcur' : (Function.update regs .curLen B.length) .curLen = B.length := by simp
          simp only [hprev', hcur'] at hlt_cmp
          refine ⟨!decide (B.length < L), ⟨p + 1 + B.length, Function.update regs .curLen B.length⟩,
            ?_, ?_, fun _ => rfl⟩
          · exact run_fix_exit (run_bind hrk (run_bind hlt_cmp
              (run_ret (Sum.inr (!decide (B.length < L))) w
                (c := ⟨p + 1 + B.length, Function.update regs .curLen B.length⟩) hbd)))
          · simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
            exact ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩
      | succ rem ih =>
        intro k hk1 hkB hkL hrem
        have hbd : Bd N (Function.update regs .curLen k) := hb.update .curLen (by omega)
        have hlt : k < B.length := by omega
        have hkL_lt : k < L + 1 := by omega
        obtain ⟨hpk, hwk⟩ := digitRun_getElem (w := w) (p := p) (i := k) hlt
        have hsymk : Tape.symbol w (p + 1 + k) = some (some (.digit (B[k]))) := by
          have hidx : p + 1 + k = (p + k) + 1 := by omega
          rw [hidx]
          simp only [Tape.symbol, Option.some.injEq]
          rw [List.getElem?_eq_getElem hpk, hwk]
        have hrk : (rd readDigit : Frag Symbol RulerReg (Option Bool)).Run w N
            ⟨p + 1 + k, Function.update regs .curLen k⟩ (some B[k])
            ⟨p + 1 + k, Function.update regs .curLen k⟩ := by
          simpa [hsymk, readDigit] using run_rd readDigit w
            (c := ⟨p + 1 + k, Function.update regs .curLen k⟩) hbd
        have hgt : (cmpGt RulerReg.curLen RulerReg.prevLen : Frag Symbol RulerReg Bool).Run w N
            ⟨p + 1 + k, Function.update regs .curLen k⟩ false
            ⟨p + 1 + k, Function.update regs .curLen k⟩ := by
          have h := run_cmpGt RulerReg.curLen RulerReg.prevLen w
            (c := ⟨p + 1 + k, Function.update regs .curLen k⟩) hbd
          have hcmp : decide ((Function.update regs .curLen k) .prevLen <
              (Function.update regs .curLen k) .curLen) = false := by
            simp only [Function.update_of_ne (by decide : RulerReg.prevLen ≠ .curLen),
              Function.update_self, hprev, decide_eq_false_iff_not]
            omega
          rwa [hcmp] at h
        have hinc' : (opr RulerReg.curLen .inc : Frag Symbol RulerReg Unit).Run w N
            ⟨p + 1 + k, Function.update regs .curLen k⟩ ()
            ⟨p + 1 + k, Function.update regs .curLen (k + 1)⟩ := by
          have h := run_opr RulerReg.curLen .inc w
            (c := ⟨p + 1 + k, Function.update regs .curLen k⟩) hbd (by simp [Op.apply]; omega)
          simpa [Op.apply, Function.update_idem] using h
        have hmv' : (mvR : Frag Symbol RulerReg Unit).Run w N
            ⟨p + 1 + k, Function.update regs .curLen (k + 1)⟩ ()
            ⟨p + 1 + (k + 1), Function.update regs .curLen (k + 1)⟩ := by
          have h := run_mvR w (c := ⟨p + 1 + k, Function.update regs .curLen (k + 1)⟩) hinc'.bd
            (by dsimp only; omega)
          simpa [Nat.add_assoc] using h
        obtain ⟨ok, c', hrest, hiff, hce⟩ := ih (k + 1) (by omega) (by omega) (by omega) (by omega)
        refine ⟨ok, c', ?_, hiff, hce⟩
        refine run_fix_cont ?_ hrest
        refine run_bind hrk (run_bind hgt ?_)
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact run_bind hinc' (run_bind hmv' (run_ret (Sum.inl ()) w
          (c := ⟨p + 1 + (k + 1), Function.update regs .curLen (k + 1)⟩) hinc'.bd))
    obtain ⟨ok, c', hrest, hiff, hce⟩ :=
      hloop (min B.length (L + 1) - 1) 1 le_rfl hBpos (by omega) rfl
    refine ⟨ok, c', run_bind hr0 (run_bind hz (run_bind hinc (run_bind hmv hrest))), ?_, hce⟩
    simp [hhead, hiff]
  · have hrd_ne : readDigit (Tape.symbol w (p + 1)) ≠ some true := by
      intro heq
      cases hs : Tape.symbol w (p + 1) with
      | none => simp [hs, readDigit] at heq
      | some o =>
        cases o with
        | none => simp [hs, readDigit] at heq
        | some s =>
          cases s with
          | digit b =>
            simp only [hs, readDigit, Option.some.injEq] at heq
            subst heq
            have hp_lt : p < w.length := by
              by_contra h
              simp [Tape.symbol, h] at hs
            have hwp : w[p] = .digit true := by
              simp only [Tape.symbol, Option.some.injEq] at hs
              rw [List.getElem?_eq_getElem hp_lt] at hs
              exact Option.some.inj hs
            have hdrop : w.drop p = .digit true :: w.drop (p + 1) := by
              rw [List.drop_eq_getElem_cons hp_lt, hwp]
            apply hhead
            simp [B, digitRun, hdrop, digitRunList]
          | sep => simp [hs, readDigit] at heq
          | pad => simp [hs, readDigit] at heq
    have hr0 := run_rd readDigit w (c := ⟨p + 1, regs⟩) hb
    refine ⟨false, ⟨p + 1, regs⟩, ?_, by simp [hhead], by simp⟩
    refine run_bind hr0 ?_
    cases hval : readDigit (Tape.symbol w (p + 1)) with
    | none => exact run_ret false w hb
    | some b =>
      cases b with
      | false => exact run_ret false w hb
      | true => exact absurd hval hrd_ne

/-- Check that the block ending at `endPos` is the binary successor of the
block ending at `endPos - curLen - 1`. Leaves `pos = endPos` and `prevLen`,
`curLen` unchanged. -/
def checkSucc : Frag Symbol RulerReg Bool :=
  (opr .idx .zero).bind fun _ =>
    fix (S := Bool) (fun carry =>
      (cmpLt .idx .curLen).bind fun lt =>
        if !lt then ret (.inr (!carry))
        else
          mvL.bind fun _ =>
          (mvLBy .idx .cnt).bind fun _ =>
          (rd readDigit).bind fun dq =>
            match dq with
            | none => ret (.inr false)
            | some q =>
              (cmpLt .idx .prevLen).bind fun ltP =>
                if ltP then
                  mvL.bind fun _ =>
                  (mvLBy .curLen .cnt).bind fun _ =>
                  (rd readDigit).bind fun dp =>
                    match dp with
                    | none => ret (.inr false)
                    | some p =>
                      mvR.bind fun _ =>
                      (mvRBy .curLen .cnt).bind fun _ =>
                      mvR.bind fun _ =>
                      (mvRBy .idx .cnt).bind fun _ =>
                        if q == (p != carry) then
                          (opr .idx .inc).bind fun _ => ret (.inl (p && carry))
                        else
                          ret (.inr false)
                else
                  mvR.bind fun _ =>
                  (mvRBy .idx .cnt).bind fun _ =>
                    if q == carry then
                      (opr .idx .inc).bind fun _ => ret (.inl false)
                    else
                      ret (.inr false)) true

theorem run_checkSucc (w : List Symbol) {N j : ℕ} {regs : RulerReg → ℕ}
    (hb : Bd N regs)
    (htake : w.take (blocks j).length = blocks j)
    (hsep : Tape.symbol w ((blocks j).length + 1) = some (some .sep))
    (hprev : regs .prevLen = width j)
    (hcur : regs .curLen = (digitRun w ((blocks j).length + 1)).length)
    (hhead : (digitRun w ((blocks j).length + 1)).head? = some true)
    (hlen : width j ≤ (digitRun w ((blocks j).length + 1)).length ∧
      (digitRun w ((blocks j).length + 1)).length ≤ width j + 1) :
    ∃ (ok : Bool) (c' : FConf RulerReg),
      checkSucc.Run w N ⟨(blocks j).length + 1 + (digitRun w ((blocks j).length + 1)).length + 1, regs⟩
        ok c' ∧
      (ok = true ↔ digitRun w ((blocks j).length + 1) = bits (j + 1)) ∧
      (ok = true → c'.pos = (blocks j).length + 1 + (digitRun w ((blocks j).length + 1)).length + 1 ∧
        c'.regs .prevLen = width j ∧
        c'.regs .curLen = (digitRun w ((blocks j).length + 1)).length) := by
  set p0 := (blocks j).length
  set B := digitRun w (p0 + 1)
  set endPos := p0 + 1 + B.length + 1
  have hp0_lt : p0 < w.length := by
    by_contra h
    simp [Tape.symbol, h] at hsep
  have hend_le : endPos ≤ w.length + 1 := by
    have := digitRun_le_length (w := w) (p := p0 + 1) (by omega)
    change p0 + 1 + B.length ≤ w.length at this
    omega
  have hcur_le_N : B.length ≤ N := hcur ▸ hb .curLen
  have hprev_le_N : width j ≤ N := hprev ▸ hb .prevLen
  -- Helper: reading `B` from the right at offset `i < B.length`
  have hreadB : ∀ i < B.length,
      Tape.symbol w (endPos - 1 - i) = some (some (.digit (low B i))) := by
    intro i hi
    have hidx_pos : endPos - 1 - i = (p0 + 1 + (B.length - 1 - i)) + 1 := by omega
    have hbi : B.length - 1 - i < (digitRun w (p0 + 1)).length := by
      change B.length - 1 - i < B.length; omega
    obtain ⟨hpi, hwi⟩ := digitRun_getElem (w := w) (p := p0 + 1) (i := B.length - 1 - i) hbi
    rw [hidx_pos]
    simp only [Tape.symbol, Option.some.injEq]
    rw [List.getElem?_eq_getElem hpi, hwi]
    congr 2
    unfold low
    have hr : i < B.reverse.length := by simp [hi]
    rw [List.getElem?_eq_getElem hr, Option.getD_some, List.getElem_reverse]
  -- Helper: reading `bits j` from the right at offset `i < width j`
  have hwid_le : width j ≤ p0 := by
    cases j with
    | zero => decide
    | succ m => rw [show p0 = (blocks (m + 1)).length from rfl, blocks_step]; omega
  have hreadPrev : ∀ i < width j,
      Tape.symbol w (endPos - 1 - i - 1 - B.length) = some (some (.digit (low (bits j) i))) := by
    intro i hi
    have hidx_pos : endPos - 1 - i - 1 - B.length = (p0 - 1 - i) + 1 := by omega
    rw [hidx_pos]
    have hlt : p0 - 1 - i < w.length := by omega
    simp only [Tape.symbol, Option.some.injEq]
    have hltp : p0 - 1 - i < p0 := by omega
    have htake_i := congrArg (fun l => l[p0 - 1 - i]?) htake
    rw [List.getElem?_take_of_lt hltp, List.getElem?_eq_getElem hlt,
      List.getElem?_eq_getElem hltp] at htake_i
    rw [List.getElem?_eq_getElem hlt, Option.some.inj htake_i]
    congr 1
    exact blocks_getElem_rev j i hi
  set c := carryAt (low (bits j)) (fun _ => false) true
  have hc_succ : ∀ i, c (i + 1) = (low (bits j) i && c i) := by
    intro i
    simp [c, carryAt, maj]
  have hzero : (opr RulerReg.idx .zero : Frag Symbol RulerReg Unit).Run w N ⟨endPos, regs⟩ ()
      ⟨endPos, Function.update regs .idx 0⟩ :=
    run_opr RulerReg.idx .zero w (c := ⟨endPos, regs⟩) hb (Nat.zero_le N)
  -- Loop induction on `rem = B.length - i`
  have hloop : ∀ (rem i : ℕ) (r : RulerReg → ℕ),
      i ≤ B.length → rem = B.length - i →
      Bd N r → r .prevLen = width j → r .curLen = B.length → r .idx = i →
      ∃ (ok : Bool) (c' : FConf RulerReg),
        (fix (S := Bool) (fun carry =>
          (cmpLt .idx .curLen).bind fun lt =>
            if !lt then ret (.inr (!carry))
            else
              mvL.bind fun _ =>
              (mvLBy .idx .cnt).bind fun _ =>
              (rd readDigit).bind fun dq =>
                match dq with
                | none => ret (.inr false)
                | some q =>
                  (cmpLt .idx .prevLen).bind fun ltP =>
                    if ltP then
                      mvL.bind fun _ =>
                      (mvLBy .curLen .cnt).bind fun _ =>
                      (rd readDigit).bind fun dp =>
                        match dp with
                        | none => ret (.inr false)
                        | some p =>
                          mvR.bind fun _ =>
                          (mvRBy .curLen .cnt).bind fun _ =>
                          mvR.bind fun _ =>
                          (mvRBy .idx .cnt).bind fun _ =>
                            if q == (p != carry) then
                              (opr .idx .inc).bind fun _ => ret (.inl (p && carry))
                            else
                              ret (.inr false)
                    else
                      mvR.bind fun _ =>
                      (mvRBy .idx .cnt).bind fun _ =>
                        if q == carry then
                          (opr .idx .inc).bind fun _ => ret (.inl false)
                        else
                          ret (.inr false)) (c i) : Frag Symbol RulerReg Bool).Run
          w N ⟨endPos, r⟩ ok c' ∧
        (ok = true ↔
          (∀ t, i ≤ t → t < B.length → low B t = (low (bits j) t != c t)) ∧
          c B.length = false) ∧
        (ok = true → c'.pos = endPos ∧ c'.regs .prevLen = width j ∧ c'.regs .curLen = B.length) := by
    intro rem
    induction rem with
    | zero =>
      intro i r hi hrem hbr hrp hrc hri
      have hi_eq : i = B.length := by omega
      have hcmp : (cmpLt RulerReg.idx RulerReg.curLen : Frag Symbol RulerReg Bool).Run w N
          ⟨endPos, r⟩ false ⟨endPos, r⟩ := by
        simpa [hri, hrc, hi_eq] using run_cmpLt RulerReg.idx RulerReg.curLen w (c := ⟨endPos, r⟩) hbr
      refine ⟨!(c i), ⟨endPos, r⟩, ?_, ?_, fun _ => ⟨rfl, hrp, hrc⟩⟩
      · refine run_fix_exit (run_bind hcmp ?_)
        simp only [Bool.not_false, ↓reduceIte]
        exact run_ret (Sum.inr (!(c i))) w (c := ⟨endPos, r⟩) hbr
      · rw [hi_eq]
        simp only [Bool.not_eq_true']
        exact ⟨fun h => ⟨fun t ht1 ht2 => by omega, h⟩, fun h => h.2⟩
    | succ rem ih =>
      intro i r hi hrem hbr hrp hrc hri
      have hilt : i < B.length := by omega
      have hcmp : (cmpLt RulerReg.idx RulerReg.curLen : Frag Symbol RulerReg Bool).Run w N
          ⟨endPos, r⟩ true ⟨endPos, r⟩ := by
        simpa [hri, hrc, hilt] using run_cmpLt RulerReg.idx RulerReg.curLen w (c := ⟨endPos, r⟩) hbr
      have hmvL1 := run_mvL w (c := ⟨endPos, r⟩) hbr
      dsimp only at hmvL1
      have hmvL2 := run_mvLBy (r := RulerReg.idx) (cnt := RulerReg.cnt) (by decide) w
        (c := ⟨endPos - 1, r⟩) hbr
      dsimp only at hmvL2
      rw [hri] at hmvL2
      set r1 := Function.update r .cnt 0
      have hbr1 : Bd N r1 := hmvL2.bd
      have hrdQ : (rd readDigit : Frag Symbol RulerReg (Option Bool)).Run w N
          ⟨endPos - 1 - i, r1⟩ (some (low B i)) ⟨endPos - 1 - i, r1⟩ := by
        simpa [hreadB i hilt, readDigit] using run_rd readDigit w (c := ⟨endPos - 1 - i, r1⟩) hbr1
      have hcmpP := run_cmpLt RulerReg.idx RulerReg.prevLen w (c := ⟨endPos - 1 - i, r1⟩) hbr1
      dsimp only at hcmpP
      have hr1_idx : r1 .idx = i := by simp [r1, hri]
      have hr1_prev : r1 .prevLen = width j := by simp [r1, hrp]
      have hr1_cur : r1 .curLen = B.length := by simp [r1, hrc]
      simp only [hr1_idx, hr1_prev] at hcmpP
      by_cases hiP : i < width j
      · rw [decide_eq_true hiP] at hcmpP
        have hmvL3 := run_mvL w (c := ⟨endPos - 1 - i, r1⟩) hbr1
        dsimp only at hmvL3
        have hmvL4 := run_mvLBy (r := RulerReg.curLen) (cnt := RulerReg.cnt) (by decide) w
          (c := ⟨endPos - 1 - i - 1, r1⟩) hbr1
        dsimp only at hmvL4
        rw [hr1_cur, Function.update_idem] at hmvL4
        have hrdP : (rd readDigit : Frag Symbol RulerReg (Option Bool)).Run w N
            ⟨endPos - 1 - i - 1 - B.length, r1⟩ (some (low (bits j) i))
            ⟨endPos - 1 - i - 1 - B.length, r1⟩ := by
          simpa [hreadPrev i hiP, readDigit] using run_rd readDigit w
            (c := ⟨endPos - 1 - i - 1 - B.length, r1⟩) hbr1
        have hmvR1 := run_mvR w (c := ⟨endPos - 1 - i - 1 - B.length, r1⟩) hbr1 (by dsimp only; omega)
        dsimp only at hmvR1
        have hmvR2 := run_mvRBy (r := RulerReg.curLen) (cnt := RulerReg.cnt) (by decide) w
          (c := ⟨endPos - 1 - i - 1 - B.length + 1, r1⟩) hbr1 (by dsimp only; rw [hr1_cur]; omega)
        dsimp only at hmvR2
        rw [hr1_cur, Function.update_idem] at hmvR2
        have hmvR3 := run_mvR w (c := ⟨endPos - 1 - i - 1 - B.length + 1 + B.length, r1⟩) hbr1
          (by dsimp only; omega)
        dsimp only at hmvR3
        have hmvR4 := run_mvRBy (r := RulerReg.idx) (cnt := RulerReg.cnt) (by decide) w
          (c := ⟨endPos - 1 - i - 1 - B.length + 1 + B.length + 1, r1⟩) hbr1
          (by dsimp only; rw [hr1_idx]; omega)
        dsimp only at hmvR4
        rw [hr1_idx, Function.update_idem] at hmvR4
        have hback : endPos - 1 - i - 1 - B.length + 1 + B.length + 1 + i = endPos := by omega
        rw [hback] at hmvR4
        by_cases hmatch : low B i = (low (bits j) i != c i)
        · have hbeq : (low B i == (low (bits j) i != c i)) = true := beq_iff_eq.mpr hmatch
          have hinc : (opr RulerReg.idx .inc : Frag Symbol RulerReg Unit).Run w N ⟨endPos, r1⟩ ()
              ⟨endPos, Function.update r1 .idx (i + 1)⟩ := by
            have h := run_opr RulerReg.idx .inc w (c := ⟨endPos, r1⟩) hbr1
              (by simp [Op.apply, hr1_idx]; omega)
            simpa [Op.apply, hr1_idx] using h
          set r2 := Function.update r1 .idx (i + 1)
          obtain ⟨ok, c', hrest, hiff, hce⟩ := ih (i + 1) r2 (by omega) (by omega)
            hinc.bd (by simp [r2, hr1_prev]) (by simp [r2, hr1_cur]) (by simp [r2])
          refine ⟨ok, c', ?_, ?_, hce⟩
          · refine run_fix_cont ?_ hrest
            refine run_bind hcmp ?_
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            refine run_bind hmvL1 (run_bind hmvL2 (run_bind hrdQ (run_bind hcmpP ?_)))
            simp only [↓reduceIte]
            refine run_bind hmvL3 (run_bind hmvL4 (run_bind hrdP
              (run_bind hmvR1 (run_bind hmvR2 (run_bind hmvR3 (run_bind hmvR4 ?_))))))
            simp only [hbeq, ↓reduceIte]
            rw [← hc_succ i]
            exact run_bind hinc (run_ret (Sum.inl (c (i + 1))) w (c := ⟨endPos, r2⟩) hinc.bd)
          · rw [hiff]
            constructor
            · rintro ⟨hall, hcl⟩
              refine ⟨fun t ht1 ht2 => ?_, hcl⟩
              by_cases ht : t = i
              · subst ht; exact hmatch
              · exact hall t (by omega) ht2
            · rintro ⟨hall, hcl⟩
              exact ⟨fun t ht1 ht2 => hall t (by omega) ht2, hcl⟩
        · have hbeq : (low B i == (low (bits j) i != c i)) = false := beq_false_of_ne hmatch
          refine ⟨false, ⟨endPos, r1⟩, ?_, ?_, by simp⟩
          · refine run_fix_exit (run_bind hcmp ?_)
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            refine run_bind hmvL1 (run_bind hmvL2 (run_bind hrdQ (run_bind hcmpP ?_)))
            simp only [↓reduceIte]
            refine run_bind hmvL3 (run_bind hmvL4 (run_bind hrdP
              (run_bind hmvR1 (run_bind hmvR2 (run_bind hmvR3 (run_bind hmvR4 ?_))))))
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            exact run_ret (Sum.inr false) w (c := ⟨endPos, r1⟩) hbr1
          · simp only [Bool.false_eq_true, false_iff, not_and]
            intro hall
            exact absurd (hall i le_rfl hilt) hmatch
      · rw [decide_eq_false hiP] at hcmpP
        have hlow_prev : low (bits j) i = false := by
          rw [low_bits]
          have hge : width j ≤ i := Nat.le_of_not_lt hiP
          exact Nat.testBit_lt_two_pow
            (lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) hge))
        have hmvR1 := run_mvR w (c := ⟨endPos - 1 - i, r1⟩) hbr1 (by dsimp only; omega)
        dsimp only at hmvR1
        have hmvR2 := run_mvRBy (r := RulerReg.idx) (cnt := RulerReg.cnt) (by decide) w
          (c := ⟨endPos - 1 - i + 1, r1⟩) hbr1 (by dsimp only; rw [hr1_idx]; omega)
        dsimp only at hmvR2
        rw [hr1_idx, Function.update_idem] at hmvR2
        have hback : endPos - 1 - i + 1 + i = endPos := by omega
        rw [hback] at hmvR2
        by_cases hmatch : low B i = c i
        · have hbeq : (low B i == c i) = true := beq_iff_eq.mpr hmatch
          have hinc : (opr RulerReg.idx .inc : Frag Symbol RulerReg Unit).Run w N ⟨endPos, r1⟩ ()
              ⟨endPos, Function.update r1 .idx (i + 1)⟩ := by
            have h := run_opr RulerReg.idx .inc w (c := ⟨endPos, r1⟩) hbr1
              (by simp [Op.apply, hr1_idx]; omega)
            simpa [Op.apply, hr1_idx] using h
          set r2 := Function.update r1 .idx (i + 1)
          obtain ⟨ok, c', hrest, hiff, hce⟩ := ih (i + 1) r2 (by omega) (by omega)
            hinc.bd (by simp [r2, hr1_prev]) (by simp [r2, hr1_cur]) (by simp [r2])
          have hc_next : c (i + 1) = false := by rw [hc_succ, hlow_prev]; rfl
          refine ⟨ok, c', ?_, ?_, hce⟩
          · refine run_fix_cont ?_ hrest
            refine run_bind hcmp ?_
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            refine run_bind hmvL1 (run_bind hmvL2 (run_bind hrdQ (run_bind hcmpP ?_)))
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine run_bind hmvR1 (run_bind hmvR2 ?_)
            simp only [hbeq, ↓reduceIte]
            rw [← hc_next]
            exact run_bind hinc (run_ret (Sum.inl (c (i + 1))) w (c := ⟨endPos, r2⟩) hinc.bd)
          · rw [hiff]
            constructor
            · rintro ⟨hall, hcl⟩
              refine ⟨fun t ht1 ht2 => ?_, hcl⟩
              by_cases ht : t = i
              · subst ht; simpa [hlow_prev] using hmatch
              · exact hall t (by omega) ht2
            · rintro ⟨hall, hcl⟩
              exact ⟨fun t ht1 ht2 => hall t (by omega) ht2, hcl⟩
        · have hbeq : (low B i == c i) = false := beq_false_of_ne hmatch
          refine ⟨false, ⟨endPos, r1⟩, ?_, ?_, by simp⟩
          · refine run_fix_exit (run_bind hcmp ?_)
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            refine run_bind hmvL1 (run_bind hmvL2 (run_bind hrdQ (run_bind hcmpP ?_)))
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine run_bind hmvR1 (run_bind hmvR2 ?_)
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            exact run_ret (Sum.inr false) w (c := ⟨endPos, r1⟩) hbr1
          · simp only [Bool.false_eq_true, false_iff, not_and]
            intro hall
            have := hall i le_rfl hilt
            rw [hlow_prev, Bool.false_bne] at this
            exact False.elim (hmatch this)
  obtain ⟨ok, c', hrest, hiff, hce⟩ :=
    hloop B.length 0 (Function.update regs .idx 0) (Nat.zero_le _) (Nat.sub_zero _)
      hzero.bd (by simp [hprev]) (by simp [hcur]) (by simp)
  refine ⟨ok, c', run_bind hzero hrest, ?_, hce⟩
  rw [hiff, bits_succ_iff j B hhead hlen]
  simp only [Nat.zero_le, true_implies]
  rfl

/-- Scan trailing `.pad` symbols up to `curLen + 1`, accepting iff only pads
remain before the right end marker. Leaves `pos = w.length + 1`, `curLen`
unchanged, and `cnt = a` on acceptance. -/
def checkPads : Frag Symbol RulerReg Bool :=
  (opr .cnt .zero).bind fun _ =>
    fix (S := Unit) (fun _ =>
      (rd isPadOrEnd).bind fun s =>
        match s with
        | some true => ret (.inr true)
        | some false =>
          (cmpGt .cnt .curLen).bind fun gt =>
            if gt then ret (.inr false)
            else (opr .cnt .inc).bind fun _ => mvR.bind fun _ => ret (.inl ())
        | none => ret (.inr false)) ()

theorem run_checkPads (w : List Symbol) {N p L : ℕ} {regs : RulerReg → ℕ}
    (hb : Bd N regs) (hp : p ≤ w.length) (hcur : regs .curLen = L) (hN : L + 1 ≤ N) :
    ∃ (ok : Bool) (c' : FConf RulerReg),
      checkPads.Run w N ⟨p + 1, regs⟩ ok c' ∧
      (ok = true ↔ ∃ a ≤ L + 1, w.drop p = List.replicate a .pad) ∧
      (ok = true → c'.pos = w.length + 1 ∧ c'.regs .curLen = L ∧
        w.drop p = List.replicate (c'.regs .cnt) .pad ∧ c'.regs .cnt ≤ L + 1) := by
  have hzero : (opr RulerReg.cnt .zero : Frag Symbol RulerReg Unit).Run w N ⟨p + 1, regs⟩ ()
      ⟨p + 1, Function.update regs .cnt 0⟩ :=
    run_opr RulerReg.cnt .zero w (c := ⟨p + 1, regs⟩) hb (Nat.zero_le N)
  have hloop : ∀ (rem a : ℕ) (hpa : p + a ≤ w.length), a ≤ L + 1 →
      rem = w.length - (p + a) →
      (∀ t (ht : t < a), w[p + t]'(by omega) = .pad) →
      ∃ (ok : Bool) (c' : FConf RulerReg),
        (fix (S := Unit) (fun _ =>
          (rd isPadOrEnd).bind fun s =>
            match s with
            | some true => ret (.inr true)
            | some false =>
              (cmpGt .cnt .curLen).bind fun gt =>
                if gt then ret (.inr false)
                else (opr .cnt .inc).bind fun _ => mvR.bind fun _ => ret (.inl ())
            | none => ret (.inr false)) () : Frag Symbol RulerReg Bool).Run w N
          ⟨p + a + 1, Function.update regs .cnt a⟩ ok c' ∧
        (ok = true ↔ ∃ a' ≤ L + 1, w.drop p = List.replicate a' .pad) ∧
        (ok = true → c'.pos = w.length + 1 ∧ c'.regs .curLen = L ∧
          w.drop p = List.replicate (c'.regs .cnt) .pad ∧ c'.regs .cnt ≤ L + 1) := by
    intro rem
    induction rem with
    | zero =>
      intro a hpa haL hrem hpads
      have heq : p + a = w.length := by omega
      have hbd : Bd N (Function.update regs .cnt a) := hb.update .cnt (by omega)
      have hsym : Tape.symbol w (p + a + 1) = some none := by
        rw [heq]; simp [Tape.symbol]
      have hrd : (rd isPadOrEnd : Frag Symbol RulerReg (Option Bool)).Run w N
          ⟨p + a + 1, Function.update regs .cnt a⟩ (some true)
          ⟨p + a + 1, Function.update regs .cnt a⟩ := by
        simpa [hsym, isPadOrEnd] using run_rd isPadOrEnd w
          (c := ⟨p + a + 1, Function.update regs .cnt a⟩) hbd
      have hdrop : w.drop p = List.replicate a .pad := by
        refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
        rw [List.getElem_drop, List.getElem_replicate]
        exact hpads i (by simpa using hi2)
      refine ⟨true, ⟨p + a + 1, Function.update regs .cnt a⟩,
        run_fix_exit (run_bind hrd (run_ret (Sum.inr true) w
          (c := ⟨p + a + 1, Function.update regs .cnt a⟩) hbd)),
        ⟨fun _ => ⟨a, haL, hdrop⟩, fun _ => rfl⟩,
        fun _ => ⟨by dsimp only; omega, by simp [hcur], by simpa using hdrop, by simpa using haL⟩⟩
    | succ rem ih =>
      intro a hpa haL hrem hpads
      have hlt : p + a < w.length := by omega
      have hbd : Bd N (Function.update regs .cnt a) := hb.update .cnt (by omega)
      cases hw : w[p + a] with
      | pad =>
        have hsym : Tape.symbol w (p + a + 1) = some (some .pad) := by
          simp [Tape.symbol, hlt, hw]
        have hrd : (rd isPadOrEnd : Frag Symbol RulerReg (Option Bool)).Run w N
            ⟨p + a + 1, Function.update regs .cnt a⟩ (some false)
            ⟨p + a + 1, Function.update regs .cnt a⟩ := by
          simpa [hsym, isPadOrEnd] using run_rd isPadOrEnd w
            (c := ⟨p + a + 1, Function.update regs .cnt a⟩) hbd
        have hgt := run_cmpGt RulerReg.cnt RulerReg.curLen w
          (c := ⟨p + a + 1, Function.update regs .cnt a⟩) hbd
        dsimp only at hgt
        have hcur' : (Function.update regs .cnt a) .curLen = L := by simp [hcur]
        have hcnt' : (Function.update regs .cnt a) .cnt = a := by simp
        simp only [hcur', hcnt'] at hgt
        by_cases hgtL : L < a
        · rw [decide_eq_true hgtL] at hgt
          refine ⟨false, ⟨p + a + 1, Function.update regs .cnt a⟩, ?_, ?_, by simp⟩
          · refine run_fix_exit (run_bind hrd (run_bind hgt ?_))
            simp only [↓reduceIte]
            exact run_ret (Sum.inr false) w (c := ⟨p + a + 1, Function.update regs .cnt a⟩) hbd
          · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
            intro a' ha' hdrop
            have hlen := congrArg List.length hdrop
            simp at hlen
            omega
        · rw [decide_eq_false hgtL] at hgt
          have hinc : (opr RulerReg.cnt .inc : Frag Symbol RulerReg Unit).Run w N
              ⟨p + a + 1, Function.update regs .cnt a⟩ ()
              ⟨p + a + 1, Function.update regs .cnt (a + 1)⟩ := by
            have h := run_opr RulerReg.cnt .inc w
              (c := ⟨p + a + 1, Function.update regs .cnt a⟩) hbd (by simp [Op.apply]; omega)
            simpa [Op.apply, Function.update_idem] using h
          have hmv : (mvR : Frag Symbol RulerReg Unit).Run w N
              ⟨p + a + 1, Function.update regs .cnt (a + 1)⟩ ()
              ⟨p + (a + 1) + 1, Function.update regs .cnt (a + 1)⟩ := by
            have h := run_mvR w (c := ⟨p + a + 1, Function.update regs .cnt (a + 1)⟩) hinc.bd
              (by dsimp only; omega)
            simpa [Nat.add_assoc, Nat.add_comm 1] using h
          have hpads' : ∀ t (ht : t < a + 1), w[p + t]'(by omega) = .pad := by
            intro t ht
            by_cases hta : t < a
            · exact hpads t hta
            · have hteq : t = a := by omega
              subst hteq; exact hw
          obtain ⟨ok, c', hrest, hiff, hce⟩ := ih (a + 1) (by omega) (by omega) (by omega) hpads'
          refine ⟨ok, c', ?_, hiff, hce⟩
          refine run_fix_cont ?_ hrest
          refine run_bind hrd (run_bind hgt ?_)
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact run_bind hinc (run_bind hmv (run_ret (Sum.inl ()) w
            (c := ⟨p + (a + 1) + 1, Function.update regs .cnt (a + 1)⟩) hinc.bd))
      | digit b =>
        have hsym : Tape.symbol w (p + a + 1) = some (some (.digit b)) := by
          simp [Tape.symbol, hlt, hw]
        have hrd : (rd isPadOrEnd : Frag Symbol RulerReg (Option Bool)).Run w N
            ⟨p + a + 1, Function.update regs .cnt a⟩ none
            ⟨p + a + 1, Function.update regs .cnt a⟩ := by
          simpa [hsym, isPadOrEnd] using run_rd isPadOrEnd w
            (c := ⟨p + a + 1, Function.update regs .cnt a⟩) hbd
        refine ⟨false, ⟨p + a + 1, Function.update regs .cnt a⟩,
          run_fix_exit (run_bind hrd (run_ret (Sum.inr false) w
            (c := ⟨p + a + 1, Function.update regs .cnt a⟩) hbd)), ?_, by simp⟩
        simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
        intro a' _ hdrop
        have hget := congrArg (fun l => l[a]?) hdrop
        rw [List.getElem?_drop, List.getElem?_eq_getElem hlt, hw] at hget
        by_cases ha' : a < a'
        · simp [ha'] at hget
        · simp [ha'] at hget
      | sep =>
        have hsym : Tape.symbol w (p + a + 1) = some (some .sep) := by
          simp [Tape.symbol, hlt, hw]
        have hrd : (rd isPadOrEnd : Frag Symbol RulerReg (Option Bool)).Run w N
            ⟨p + a + 1, Function.update regs .cnt a⟩ none
            ⟨p + a + 1, Function.update regs .cnt a⟩ := by
          simpa [hsym, isPadOrEnd] using run_rd isPadOrEnd w
            (c := ⟨p + a + 1, Function.update regs .cnt a⟩) hbd
        refine ⟨false, ⟨p + a + 1, Function.update regs .cnt a⟩,
          run_fix_exit (run_bind hrd (run_ret (Sum.inr false) w
            (c := ⟨p + a + 1, Function.update regs .cnt a⟩) hbd)), ?_, by simp⟩
        simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
        intro a' _ hdrop
        have hget := congrArg (fun l => l[a]?) hdrop
        rw [List.getElem?_drop, List.getElem?_eq_getElem hlt, hw] at hget
        by_cases ha' : a < a'
        · simp [ha'] at hget
        · simp [ha'] at hget
  obtain ⟨ok, c', hrest, hiff, hce⟩ :=
    hloop (w.length - p) 0 (by omega) (by omega) (by omega) (fun t ht => by omega)
  simp only [Nat.add_zero] at hrest
  exact ⟨ok, c', run_bind hzero hrest, hiff, hce⟩

/-- The full ruler-verification fragment. -/
def rulerFrag : Frag Symbol RulerReg Bool :=
  mvR.bind fun _ =>
  (rd readDigit).bind fun d0 =>
    match d0 with
    | some false =>
      mvR.bind fun _ =>
      (rd isSep).bind fun s0 =>
        if !s0 then ret false
        else
          (opr .prevLen .inc).bind fun _ =>
            fix (S := Unit) (fun _ =>
              mvR.bind fun _ =>
              scanBlock.bind fun ok1 =>
                if !ok1 then ret (.inr false)
                else
                  checkSucc.bind fun ok2 =>
                    if !ok2 then ret (.inr false)
                    else
                      (rd isSep).bind fun sep =>
                        if sep then
                          (opr .prevLen (.copy .curLen)).bind fun _ => ret (.inl ())
                        else
                          checkPads.bind fun ok3 => ret (.inr ok3)) ()
    | _ => ret false

theorem rulerFrag_run (w : List Symbol) :
    ∃ (e : Bool) (c' : FConf RulerReg),
      rulerFrag.Run w (Nat.log 2 (w.length + 4) + 2) ⟨0, fun _ => 0⟩ e c' ∧
      (e = true ↔ Ruler.Valid w) ∧
      (e = true → ∃ k a, 1 ≤ k ∧ a ≤ width k + 1 ∧ w = word k a ∧
        c'.pos = w.length + 1 ∧ c'.regs .curLen = width k ∧ c'.regs .cnt = a) := by
  set N := Nat.log 2 (w.length + 4) + 2
  have hN2 : 2 ≤ N := by omega
  have hb0 : Bd N (fun _ : RulerReg => 0) := fun _ => Nat.zero_le N
  have hmv1 := run_mvR w (c := ⟨0, fun _ => 0⟩) hb0 (Nat.zero_le _)
  -- Helper: if `w` is valid, its first two symbols are `.digit false` and `.sep`.
  have word_pre0 : ∀ k a, ∃ suf, word k a = blocks 0 ++ suf := by
    intro k
    induction k with
    | zero => intro a; exact ⟨List.replicate a .pad, rfl⟩
    | succ k ih =>
      intro a
      obtain ⟨suf, hsuf⟩ := ih 0
      simp only [word, List.replicate_zero, List.append_nil] at hsuf
      exact ⟨suf ++ Symbol.sep :: (bits (k + 1)).map Symbol.digit ++ List.replicate a .pad,
        by simp only [word, blocks, hsuf, List.append_assoc]⟩
  have valid_head : Ruler.Valid w →
      Tape.symbol w 1 = some (some (.digit false)) ∧
      Tape.symbol w 2 = some (some .sep) := by
    rintro ⟨k, a, hk, _, rfl⟩
    have h0 := digitRun_eq_of_word (k := k) (a := a) (j := 0) (by omega)
    have hlen0 : (blocks 0).length = 1 := rfl
    rw [hlen0] at h0
    obtain ⟨suf, hsuf⟩ := word_pre0 k a
    have hsym1 : Tape.symbol (word k a) 1 = some (some (.digit false)) := by
      simp only [Tape.symbol, Option.some.injEq]
      rw [hsuf]; rfl
    exact ⟨hsym1, h0.1⟩
  -- Check symbol 1
  by_cases h0 : Tape.symbol w 1 = some (some (.digit false))
  · have hlen1 : 1 ≤ w.length := by
      by_contra h
      have hge : w.length ≤ 0 := by omega
      simp only [Tape.symbol, Option.some.injEq] at h0
      rw [List.getElem?_eq_none hge] at h0
      cases h0
    have hrd0 : (rd readDigit : Frag Symbol RulerReg (Option Bool)).Run w N
        ⟨1, fun _ => 0⟩ (some false) ⟨1, fun _ => 0⟩ := by
      simpa [h0, readDigit] using run_rd readDigit w (c := ⟨1, fun _ => 0⟩) hb0
    have hmv2 := run_mvR w (c := ⟨1, fun _ => 0⟩) hb0 hlen1
    by_cases h1 : Tape.symbol w 2 = some (some .sep)
    · have hlen2 : 2 ≤ w.length := by
        by_contra h
        have hge : w.length ≤ 1 := by omega
        simp only [Tape.symbol, Option.some.injEq] at h1
        rw [List.getElem?_eq_none hge] at h1
        cases h1
      have hrd1 : (rd isSep : Frag Symbol RulerReg Bool).Run w N
          ⟨2, fun _ => 0⟩ true ⟨2, fun _ => 0⟩ := by
        simpa [h1, isSep] using run_rd isSep w (c := ⟨2, fun _ => 0⟩) hb0
      have hinc : (opr RulerReg.prevLen .inc : Frag Symbol RulerReg Unit).Run w N
          ⟨2, fun _ => 0⟩ () ⟨2, Function.update (fun _ => 0) .prevLen 1⟩ :=
        run_opr RulerReg.prevLen .inc w (c := ⟨2, fun _ => 0⟩) hb0 (by simp [Op.apply]; omega)
      -- Main block loop induction on `rem = w.length - (blocks j).length`
      have hmain : ∀ (rem j : ℕ) (r : RulerReg → ℕ),
          (blocks j).length < w.length →
          rem = w.length - (blocks j).length →
          Bd N r →
          w.take (blocks j).length = blocks j →
          Tape.symbol w ((blocks j).length + 1) = some (some .sep) →
          r .prevLen = width j →
          ∃ (e : Bool) (c' : FConf RulerReg),
            (fix (S := Unit) (fun _ =>
              mvR.bind fun _ =>
              scanBlock.bind fun ok1 =>
                if !ok1 then ret (.inr false)
                else
                  checkSucc.bind fun ok2 =>
                    if !ok2 then ret (.inr false)
                    else
                      (rd isSep).bind fun sep =>
                        if sep then
                          (opr .prevLen (.copy .curLen)).bind fun _ => ret (.inl ())
                        else
                          checkPads.bind fun ok3 => ret (.inr ok3)) () : Frag Symbol RulerReg Bool).Run
              w N ⟨(blocks j).length + 1, r⟩ e c' ∧
            (e = true ↔ ∃ k a, j + 1 ≤ k ∧ a ≤ width k + 1 ∧ w = word k a) ∧
            (e = true → ∃ k a, j + 1 ≤ k ∧ a ≤ width k + 1 ∧ w = word k a ∧
              c'.pos = w.length + 1 ∧ c'.regs .curLen = width k ∧ c'.regs .cnt = a) := by
        intro rem
        induction rem using Nat.strong_induction_on with
        | _ rem ih =>
          intro j r hlt hrem hbr htake hsep hrp
          have hwid_le : width j + 1 ≤ N := by
            have := width_le_of_blocks_le (Nat.le_of_lt hlt)
            omega
          have hmv := run_mvR w (c := ⟨(blocks j).length + 1, r⟩) hbr (by dsimp only; omega)
          dsimp only at hmv
          obtain ⟨ok1, c1, hscan, hscan_iff, hscan_eq⟩ :=
            run_scanBlock w (p := (blocks j).length + 1) (L := width j) hbr (by omega) hrp
              (Nat.succ_pos _) hwid_le
          cases ok1 with
          | false =>
            have hfail : ¬ ((digitRun w ((blocks j).length + 1)).head? = some true ∧
                width j ≤ (digitRun w ((blocks j).length + 1)).length ∧
                (digitRun w ((blocks j).length + 1)).length ≤ width j + 1) := by
              rw [← hscan_iff]; simp
            refine ⟨false, c1, ?_, ?_, by simp⟩
            · refine run_fix_exit (run_bind hmv (run_bind hscan ?_))
              simp only [Bool.not_false, ↓reduceIte]
              exact run_ret (Sum.inr false) w (c := c1) hscan.bd
            · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
              intro k a hk _ hwk
              subst hwk
              have hdr := (digitRun_eq_of_word (k := k) (a := a) (j := j) (by omega)).2
              apply hfail
              rw [hdr]
              refine ⟨bits_head (Nat.succ_ne_zero j), ?_⟩
              rw [bits_length, width_step]
              split <;> omega
          | true =>
            obtain ⟨hhead, hlen⟩ := hscan_iff.mp rfl
            have hc1 := hscan_eq rfl
            rw [hc1] at hscan
            have hbd1 : Bd N (Function.update r .curLen (digitRun w ((blocks j).length + 1)).length) :=
              hscan.bd
            have hpos1 : (blocks j).length + 1 + 1 + (digitRun w ((blocks j).length + 1)).length =
                (blocks j).length + 1 + (digitRun w ((blocks j).length + 1)).length + 1 := by omega
            obtain ⟨ok2, c2, hsucc, hsucc_iff, hsucc_eq⟩ :=
              run_checkSucc w hbd1 htake hsep (by simp [hrp]) (by simp) hhead hlen
            rw [← hpos1] at hsucc
            cases ok2 with
            | false =>
              have hne : digitRun w ((blocks j).length + 1) ≠ bits (j + 1) :=
                fun h => Bool.false_ne_true (hsucc_iff.mpr h)
              refine ⟨false, c2, ?_, ?_, by simp⟩
              · refine run_fix_exit (run_bind hmv (run_bind hscan ?_))
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                refine run_bind hsucc ?_
                simp only [Bool.not_false, ↓reduceIte]
                exact run_ret (Sum.inr false) w (c := c2) hsucc.bd
              · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
                intro k a hk _ hwk
                subst hwk
                exact hne (digitRun_eq_of_word (k := k) (a := a) (j := j) (by omega)).2
            | true =>
              have hbits : digitRun w ((blocks j).length + 1) = bits (j + 1) := hsucc_iff.mp rfl
              obtain ⟨hc2pos, _, hc2cur⟩ := hsucc_eq rfl
              have htake' : w.take (blocks (j + 1)).length = blocks (j + 1) :=
                take_blocks_succ htake hsep hbits
              have hbl_eq : (blocks j).length + 1 + (digitRun w ((blocks j).length + 1)).length =
                  (blocks (j + 1)).length := by
                rw [hbits, bits_length, blocks_step]; omega
              have hbl_le : (blocks (j + 1)).length ≤ w.length := by
                have := digitRun_le_length (w := w) (p := (blocks j).length + 1) (by omega)
                omega
              rw [hbl_eq] at hc2pos
              rw [hbits, bits_length] at hc2cur
              have hsep2 := run_rd isSep w (c := c2) hsucc.bd
              by_cases hnext_sep : Tape.symbol w ((blocks (j + 1)).length + 1) = some (some .sep)
              · have hlt' : (blocks (j + 1)).length < w.length := by
                  by_contra h
                  simp [Tape.symbol, h] at hnext_sep
                have hsep2' : (rd isSep : Frag Symbol RulerReg Bool).Run w N c2 true c2 := by
                  simpa [hc2pos, hnext_sep, isSep] using hsep2
                have hcopy : (opr RulerReg.prevLen (.copy RulerReg.curLen) :
                    Frag Symbol RulerReg Unit).Run w N c2 ()
                    ⟨c2.pos, Function.update c2.regs .prevLen (width (j + 1))⟩ := by
                  have h := run_opr RulerReg.prevLen (.copy RulerReg.curLen) w (c := c2) hsucc.bd
                    (by simpa [Op.apply] using hsucc.bd .curLen)
                  simpa [Op.apply, hc2cur] using h
                have hrem_lt : w.length - (blocks (j + 1)).length < rem := by
                  rw [hrem, blocks_step]
                  have : 1 ≤ width (j + 1) := Nat.succ_pos _
                  omega
                obtain ⟨e, c', hrest, hiff, hce⟩ :=
                  ih (w.length - (blocks (j + 1)).length) hrem_lt (j + 1)
                    (Function.update c2.regs .prevLen (width (j + 1))) hlt' rfl hcopy.bd
                    htake' hnext_sep (by simp)
                rw [← hc2pos] at hrest
                refine ⟨e, c', ?_, ?_, ?_⟩
                · refine run_fix_cont ?_ hrest
                  refine run_bind hmv (run_bind hscan ?_)
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  refine run_bind hsucc ?_
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  refine run_bind hsep2' ?_
                  simp only [↓reduceIte]
                  exact run_bind hcopy (run_ret (Sum.inl ()) w
                    (c := ⟨c2.pos, Function.update c2.regs .prevLen (width (j + 1))⟩) hcopy.bd)
                · rw [hiff]
                  constructor
                  · rintro ⟨k, a, hk, ha, hwk⟩
                    exact ⟨k, a, by omega, ha, hwk⟩
                  · rintro ⟨k, a, hk, ha, hwk⟩
                    by_cases hkj : k = j + 1
                    · subst hkj
                      exfalso
                      have hdrop : w.drop (blocks (j + 1)).length = List.replicate a .pad := by
                        rw [hwk, word, List.drop_left]
                      have hget : w[(blocks (j + 1)).length] = .sep := by
                        simp only [Tape.symbol, Option.some.injEq] at hnext_sep
                        rw [List.getElem?_eq_getElem hlt'] at hnext_sep
                        exact Option.some.inj hnext_sep
                      have := congrArg List.head? hdrop
                      rw [List.head?_drop, List.getElem?_eq_getElem hlt', hget] at this
                      cases a with
                      | zero => simp at this
                      | succ a => simp [List.replicate_succ] at this
                    · exact ⟨k, a, by omega, ha, hwk⟩
                · intro he
                  obtain ⟨k, a, hk, ha, hwk, hp', hc', ha'⟩ := hce he
                  exact ⟨k, a, by omega, ha, hwk, hp', hc', ha'⟩
              · have hisSep_false : isSep (Tape.symbol w c2.pos) = false := by
                  rw [hc2pos]
                  cases hs : Tape.symbol w ((blocks (j + 1)).length + 1) with
                  | none => rfl
                  | some o =>
                    cases o with
                    | none => rfl
                    | some s =>
                      cases s with
                      | digit _ => rfl
                      | sep => exact absurd hs hnext_sep
                      | pad => rfl
                have hsep2' : (rd isSep : Frag Symbol RulerReg Bool).Run w N c2 false c2 := by
                  simpa [hisSep_false] using hsep2
                have hwid'_le : width (j + 1) + 1 ≤ N := by
                  have := width_le_of_blocks_le hbl_le
                  omega
                obtain ⟨ok3, c3, hpads, hpads_iff, hpads_eq⟩ :=
                  run_checkPads w (p := (blocks (j + 1)).length) (L := width (j + 1))
                    hsucc.bd hbl_le hc2cur hwid'_le
                rw [← hc2pos] at hpads
                refine ⟨ok3, c3, ?_, ?_, ?_⟩
                · refine run_fix_exit (run_bind hmv (run_bind hscan ?_))
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  refine run_bind hsucc ?_
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  refine run_bind hsep2' ?_
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact run_bind hpads (run_ret (Sum.inr ok3) w (c := c3) hpads.bd)
                · rw [hpads_iff]
                  constructor
                  · rintro ⟨a, ha, hdrop⟩
                    refine ⟨j + 1, a, le_rfl, ha, ?_⟩
                    rw [← List.take_append_drop (blocks (j + 1)).length w, htake', hdrop]
                    rfl
                  · rintro ⟨k, a, hk, ha, hwk⟩
                    by_cases hkj : k = j + 1
                    · subst hkj
                      exact ⟨a, ha, by rw [hwk, word, List.drop_left]⟩
                    · exfalso
                      have := (digitRun_eq_of_word (k := k) (a := a) (j := j + 1) (by omega)).1
                      rw [← hwk] at this
                      exact hnext_sep this
                · intro hok3
                  obtain ⟨hpos3, hcur3, hdrop3, ha3⟩ := hpads_eq hok3
                  refine ⟨j + 1, c3.regs .cnt, le_rfl, ha3, ?_, hpos3, hcur3, rfl⟩
                  rw [← List.take_append_drop (blocks (j + 1)).length w, htake', hdrop3]
                  rfl
      have htake0 : w.take (blocks 0).length = blocks 0 := by
        have hlt0 : 0 < w.length := by omega
        have hw0 : w[0] = .digit false := by
          simp only [Tape.symbol, Option.some.injEq] at h0
          rw [List.getElem?_eq_getElem hlt0] at h0
          exact Option.some.inj h0
        refine List.ext_getElem (by simp [blocks, bits_zero]; omega) fun i hi1 hi2 => ?_
        have hi0 : i = 0 := by simp [blocks, bits_zero] at hi2; omega
        subst hi0
        simpa [blocks, bits_zero] using hw0
      have hbl0 : (blocks 0).length = 1 := rfl
      obtain ⟨e, c', hrest, hiff, hce⟩ :=
        hmain (w.length - 1) 0 (Function.update (fun _ => 0) .prevLen 1) (by rw [hbl0]; omega)
          (by rw [hbl0]) hinc.bd htake0 h1 (by simp [width])
      refine ⟨e, c', run_bind hmv1 (run_bind hrd0 (run_bind hmv2 (run_bind hrd1
        (run_bind hinc hrest)))), ?_, hce⟩
      exact hiff
    · have hisSep_false : isSep (Tape.symbol w 2) = false := by
        cases hs : Tape.symbol w 2 with
        | none => rfl
        | some o =>
          cases o with
          | none => rfl
          | some s =>
            cases s with
            | digit _ => rfl
            | sep => exact absurd hs h1
            | pad => rfl
      have hrd1 : (rd isSep : Frag Symbol RulerReg Bool).Run w N ⟨2, fun _ => 0⟩ false
          ⟨2, fun _ => 0⟩ := by
        simpa [hisSep_false] using run_rd isSep w (c := ⟨2, fun _ => 0⟩) hb0
      refine ⟨false, ⟨2, fun _ => 0⟩,
        run_bind hmv1 (run_bind hrd0 (run_bind hmv2 (run_bind hrd1 (run_ret false w hb0)))),
        ?_, by simp⟩
      simp only [Bool.false_eq_true, false_iff]
      intro hv
      exact h1 (valid_head hv).2
  · have hrd0_ne : readDigit (Tape.symbol w 1) ≠ some false := by
      intro heq
      cases hs : Tape.symbol w 1 with
      | none => simp [hs, readDigit] at heq
      | some o =>
        cases o with
        | none => simp [hs, readDigit] at heq
        | some s =>
          cases s with
          | digit b =>
            simp only [hs, readDigit, Option.some.injEq] at heq
            subst heq
            exact h0 hs
          | sep => simp [hs, readDigit] at heq
          | pad => simp [hs, readDigit] at heq
    have hrd0 := run_rd readDigit w (c := ⟨1, fun _ => 0⟩) hb0
    refine ⟨false, ⟨1, fun _ => 0⟩, run_bind hmv1 (run_bind hrd0 ?_), ?_, by simp⟩
    · cases hval : readDigit (Tape.symbol w 1) with
      | none => exact run_ret false w hb0
      | some b =>
        cases b with
        | true => exact run_ret false w hb0
        | false => exact absurd hval hrd0_ne
    · simp only [Bool.false_eq_true, false_iff]
      intro hv
      exact h0 (valid_head hv).1

/-- The exact ruler verifier as a counter machine. -/
abbrev rulerCM : CM Symbol rulerFrag.P RulerReg := rulerFrag.toCM

theorem rulerCM_halts (w : List Symbol) :
    ∃ t, ∀ p, (rulerCM.conf w t).ctl ≠ .run p := by
  obtain ⟨e, c', hrun, _, _⟩ := rulerFrag_run w
  obtain ⟨_, t, ht⟩ := rulerFrag.toCM_spec hrun (ruler_bound_lt w.length)
  refine ⟨t, fun p => ?_⟩
  rw [ht]
  cases e <;> simp [answer, exitCtl]

theorem rulerCM_accept_iff (w : List Symbol) :
    (∃ t, (rulerCM.conf w t).ctl = .accept) ↔ Ruler.Valid w := by
  obtain ⟨e, c', hrun, hiff, _⟩ := rulerFrag_run w
  obtain ⟨_, t, ht⟩ := rulerFrag.toCM_spec hrun (ruler_bound_lt w.length)
  rw [← hiff]
  constructor
  · rintro ⟨t', ht'⟩
    cases e with
    | true => rfl
    | false =>
      have hhalt_t : ∀ p, (rulerCM.conf w t).ctl ≠ .run p := by
        rw [ht]; simp [answer, exitCtl]
      have hhalt_t' : ∀ p, (rulerCM.conf w t').ctl ≠ .run p := by
        rw [ht']; simp
      rcases Nat.le_total t t' with le | le
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
        rw [rulerCM.conf_stable w hhalt_t k, ht] at ht'
        simp [answer, exitCtl] at ht'
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
        rw [rulerCM.conf_stable w hhalt_t' k, ht'] at ht
        simp [answer, exitCtl] at ht
  · rintro rfl
    exact ⟨t, ht⟩

theorem rulerCM_bounded (w : List Symbol) :
    rulerCM.Bounded w (2 * (Nat.log 2 (Nat.log 2 (w.length + 4)) + 1)) := by
  obtain ⟨e, c', hrun, _, _⟩ := rulerFrag_run w
  exact (rulerFrag.toCM_spec hrun (ruler_bound_lt w.length)).1

end RulerVerifier
end QuantumSpaceGap
