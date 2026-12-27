module
public import RulerVerifier
public import Language

/-! Theorem 2 Upper Bound:
1. Virtual `bits(n)` oracle in `CM` (using `Ruler.carry`/`Ruler.emit`/`Ruler.emit_eq`),
   bounded by `O(log n)` register values (`O(log log n)` work cells).
2. `BinaryTransducer s` interface and concrete instantiation `logLogTransducer`
   for `fun n => max 1 (Nat.log 2 (Nat.log 2 n))`.
3. Two-track verifier `twoTrackTM` composing `rulerFrag`, the virtual `bits(n)`
   oracle + `BinaryTransducer`, and an `(ℓ + 1)`-bit palindrome + padding checker.
4. `twoTrack_upper_bound`: exact acceptance, `O(s n)` worst-case space, and
   polynomial expected running time. -/

@[expose] public section
namespace QuantumSpaceGap
open WorkMachine CappedInstrument MeasureTheory

instance : Fintype Ordering :=
  ⟨{.lt, .eq, .gt}, by intro x; cases x <;> simp⟩

/-! ## Lifting fragments into a sum of register types -/

namespace Op
def map {ι₁ ι₂ : Type} (f : ι₁ → ι₂) : Op ι₁ → Op ι₂
  | .keep => .keep
  | .zero => .zero
  | .inc => .inc
  | .dec => .dec
  | .copy j => .copy (f j)
  | .add j => .add (f j)

theorem apply_map_inl {ι₁ ι₂ : Type} (r₁ : ι₁ → ℕ) (r₂ : ι₂ → ℕ) (i : ι₁) (o : Op ι₁) :
    (o.map Sum.inl).apply (Sum.elim r₁ r₂) (.inl i) = o.apply r₁ i := by
  cases o <;> rfl

theorem apply_map_inr {ι₁ ι₂ : Type} (r₁ : ι₁ → ℕ) (r₂ : ι₂ → ℕ) (i : ι₂) (o : Op ι₂) :
    (o.map Sum.inr).apply (Sum.elim r₁ r₂) (.inr i) = o.apply r₂ i := by
  cases o <;> rfl
end Op

namespace Frag
variable {α ι₁ ι₂ E : Type}

/-- Lift a fragment on `ι₁` to `ι₁ ⊕ ι₂`, leaving `ι₂` registers unchanged. -/
def liftLeft (F : Frag α ι₁ E) : Frag α (ι₁ ⊕ ι₂) E where
  P := F.P
  fin := F.fin
  start := F.start
  δ := fun p s t =>
    let t₁ : Tests ι₁ := (fun i => t.1 (.inl i), fun i j => t.2 (.inl i) (.inl j))
    let a := F.δ p s t₁
    ⟨a.next,
      fun
        | .inl i => (a.ops i).map Sum.inl
        | .inr _ => .keep,
      a.input⟩
  leftMarker := fun p t => F.leftMarker p (fun i => t.1 (.inl i), fun i j => t.2 (.inl i) (.inl j))
  rightMarker := fun p t => F.rightMarker p (fun i => t.1 (.inl i), fun i j => t.2 (.inl i) (.inl j))

theorem exec_liftLeft (F : Frag α ι₁ E) {w : List α} {N : ℕ} {p : F.P}
    {pos pos' : ℕ} {r₁ r₁' : ι₁ → ℕ} {r₂ : ι₂ → ℕ} {e : E}
    (h : Exec F.δ w N p ⟨pos, r₁⟩ e ⟨pos', r₁'⟩) (hb₂ : Bd N r₂) :
    Exec (F.liftLeft (ι₂ := ι₂)).δ w N p ⟨pos, Sum.elim r₁ r₂⟩ e ⟨pos', Sum.elim r₁' r₂⟩ := by
  generalize hc : (⟨pos, r₁⟩ : FConf ι₁) = c at h
  generalize hc' : (⟨pos', r₁'⟩ : FConf ι₁) = c' at h
  induction h generalizing pos r₁ pos' r₁' with
  | @exit p c e h b =>
    subst hc
    have hpost : post (F.liftLeft (ι₂ := ι₂)).δ w p ⟨pos, Sum.elim r₁ r₂⟩ =
        ⟨(post F.δ w p ⟨pos, r₁⟩).pos, Sum.elim (post F.δ w p ⟨pos, r₁⟩).regs r₂⟩ := by
      simp only [post, liftLeft, tests, Sum.elim_inl]
      congr 1
      funext x
      cases x with
      | inl i => exact Op.apply_map_inl r₁ r₂ i _
      | inr j => rfl
    have hbd : Bd N (post (F.liftLeft (ι₂ := ι₂)).δ w p ⟨pos, Sum.elim r₁ r₂⟩).regs := by
      rw [hpost]
      intro x
      cases x with
      | inl i => exact b i
      | inr j => exact hb₂ j
    have heq' : ⟨pos', Sum.elim r₁' r₂⟩ = post (F.liftLeft (ι₂ := ι₂)).δ w p ⟨pos, Sum.elim r₁ r₂⟩ := by
      rw [hpost]
      cases hc'
      rfl
    rw [heq']
    exact Exec.exit (δ := (F.liftLeft (ι₂ := ι₂)).δ) (p := p) h hbd
  | @step p p' c c' e h b _ ih =>
    subst hc
    have hpost : post (F.liftLeft (ι₂ := ι₂)).δ w p ⟨pos, Sum.elim r₁ r₂⟩ =
        ⟨(post F.δ w p ⟨pos, r₁⟩).pos, Sum.elim (post F.δ w p ⟨pos, r₁⟩).regs r₂⟩ := by
      simp only [post, liftLeft, tests, Sum.elim_inl]
      congr 1
      funext x
      cases x with
      | inl i => exact Op.apply_map_inl r₁ r₂ i _
      | inr j => rfl
    have hbd : Bd N (post (F.liftLeft (ι₂ := ι₂)).δ w p ⟨pos, Sum.elim r₁ r₂⟩).regs := by
      rw [hpost]
      intro x
      cases x with
      | inl i => exact b i
      | inr j => exact hb₂ j
    refine Exec.step (δ := (F.liftLeft (ι₂ := ι₂)).δ) (p := p) (p' := p') h hbd ?_
    rw [hpost]
    exact ih rfl hc'

theorem run_liftLeft {F : Frag α ι₁ E} {w : List α} {N : ℕ}
    {pos pos' : ℕ} {r₁ r₁' : ι₁ → ℕ} {r₂ : ι₂ → ℕ} {e : E}
    (h : F.Run w N ⟨pos, r₁⟩ e ⟨pos', r₁'⟩) (hb₂ : Bd N r₂) :
    (F.liftLeft (ι₂ := ι₂)).Run w N ⟨pos, Sum.elim r₁ r₂⟩ e ⟨pos', Sum.elim r₁' r₂⟩ :=
  exec_liftLeft F h hb₂

/-- Lift a fragment on `ι₂` to `ι₁ ⊕ ι₂`, leaving `ι₁` registers unchanged. -/
def liftRight (F : Frag α ι₂ E) : Frag α (ι₁ ⊕ ι₂) E where
  P := F.P
  fin := F.fin
  start := F.start
  δ := fun p s t =>
    let t₂ : Tests ι₂ := (fun i => t.1 (.inr i), fun i j => t.2 (.inr i) (.inr j))
    let a := F.δ p s t₂
    ⟨a.next,
      fun
        | .inl _ => .keep
        | .inr i => (a.ops i).map Sum.inr,
      a.input⟩
  leftMarker := fun p t => F.leftMarker p (fun i => t.1 (.inr i), fun i j => t.2 (.inr i) (.inr j))
  rightMarker := fun p t => F.rightMarker p (fun i => t.1 (.inr i), fun i j => t.2 (.inr i) (.inr j))

theorem exec_liftRight (F : Frag α ι₂ E) {w : List α} {N : ℕ} {p : F.P}
    {pos pos' : ℕ} {r₁ : ι₁ → ℕ} {r₂ r₂' : ι₂ → ℕ} {e : E}
    (h : Exec F.δ w N p ⟨pos, r₂⟩ e ⟨pos', r₂'⟩) (hb₁ : Bd N r₁) :
    Exec (F.liftRight (ι₁ := ι₁)).δ w N p ⟨pos, Sum.elim r₁ r₂⟩ e ⟨pos', Sum.elim r₁ r₂'⟩ := by
  generalize hc : (⟨pos, r₂⟩ : FConf ι₂) = c at h
  generalize hc' : (⟨pos', r₂'⟩ : FConf ι₂) = c' at h
  induction h generalizing pos r₂ pos' r₂' with
  | @exit p c e h b =>
    subst hc
    have hpost : post (F.liftRight (ι₁ := ι₁)).δ w p ⟨pos, Sum.elim r₁ r₂⟩ =
        ⟨(post F.δ w p ⟨pos, r₂⟩).pos, Sum.elim r₁ (post F.δ w p ⟨pos, r₂⟩).regs⟩ := by
      simp only [post, liftRight, tests, Sum.elim_inr]
      congr 1
      funext x
      cases x with
      | inl i => rfl
      | inr j => exact Op.apply_map_inr r₁ r₂ j _
    have hbd : Bd N (post (F.liftRight (ι₁ := ι₁)).δ w p ⟨pos, Sum.elim r₁ r₂⟩).regs := by
      rw [hpost]
      intro x
      cases x with
      | inl i => exact hb₁ i
      | inr j => exact b j
    have heq' : ⟨pos', Sum.elim r₁ r₂'⟩ = post (F.liftRight (ι₁ := ι₁)).δ w p ⟨pos, Sum.elim r₁ r₂⟩ := by
      rw [hpost]
      cases hc'
      rfl
    rw [heq']
    exact Exec.exit (δ := (F.liftRight (ι₁ := ι₁)).δ) (p := p) h hbd
  | @step p p' c c' e h b _ ih =>
    subst hc
    have hpost : post (F.liftRight (ι₁ := ι₁)).δ w p ⟨pos, Sum.elim r₁ r₂⟩ =
        ⟨(post F.δ w p ⟨pos, r₂⟩).pos, Sum.elim r₁ (post F.δ w p ⟨pos, r₂⟩).regs⟩ := by
      simp only [post, liftRight, tests, Sum.elim_inr]
      congr 1
      funext x
      cases x with
      | inl i => rfl
      | inr j => exact Op.apply_map_inr r₁ r₂ j _
    have hbd : Bd N (post (F.liftRight (ι₁ := ι₁)).δ w p ⟨pos, Sum.elim r₁ r₂⟩).regs := by
      rw [hpost]
      intro x
      cases x with
      | inl i => exact hb₁ i
      | inr j => exact b j
    refine Exec.step (δ := (F.liftRight (ι₁ := ι₁)).δ) (p := p) (p' := p') h hbd ?_
    rw [hpost]
    exact ih rfl hc'

theorem run_liftRight {F : Frag α ι₂ E} {w : List α} {N : ℕ}
    {pos pos' : ℕ} {r₁ : ι₁ → ℕ} {r₂ r₂' : ι₂ → ℕ} {e : E}
    (h : F.Run w N ⟨pos, r₂⟩ e ⟨pos', r₂'⟩) (hb₁ : Bd N r₁) :
    (F.liftRight (ι₁ := ι₁)).Run w N ⟨pos, Sum.elim r₁ r₂⟩ e ⟨pos', Sum.elim r₁ r₂'⟩ :=
  exec_liftRight F h hb₁

/-- Divide `col` by 2 into `quot` (zeroing `col`), returning `decide (col % 2 = 1)`.
Requires `col ≠ quot`. -/
def div2 [DecidableEq ι] (col quot : ι) : Frag α ι Bool :=
  (opr quot .zero).bind fun _ =>
    fix (S := Bool) (fun par =>
      (tz col).bind fun z =>
        if z then ret (.inr par)
        else
          (opr col .dec).bind fun _ =>
            if par then (opr quot .inc).bind fun _ => ret (.inl false)
            else ret (.inl true)) false

theorem run_div2 [DecidableEq ι] {col quot : ι} (hne : col ≠ quot) (w : List α) {N : ℕ}
    {c : FConf ι} (b : Bd N c.regs) :
    (div2 col quot : Frag α ι Bool).Run w N c (decide (c.regs col % 2 = 1))
      ⟨c.pos, Function.update (Function.update c.regs quot (c.regs col / 2)) col 0⟩ := by
  have hz : (opr quot .zero : Frag α ι Unit).Run w N c () ⟨c.pos, Function.update c.regs quot 0⟩ :=
    run_opr quot .zero w b (Nat.zero_le N)
  refine run_bind hz ?_
  have hloop : ∀ (k : ℕ) (par : Bool) (r : ι → ℕ),
      Bd N r → r col = k → r quot + (k + par.toNat) / 2 ≤ N →
      (fix (S := Bool) (fun par =>
        (tz col).bind fun z =>
          if z then ret (.inr par)
          else
            (opr col .dec).bind fun _ =>
              if par then (opr quot .inc).bind fun _ => ret (.inl false)
              else ret (.inl true)) par : Frag α ι Bool).Run w N ⟨c.pos, r⟩
        (decide ((k + par.toNat) % 2 = 1))
        ⟨c.pos, Function.update (Function.update r quot (r quot + (k + par.toNat) / 2)) col 0⟩ := by
    intro k
    induction k with
    | zero =>
      intro par r hbr hcol _
      have htz : (tz col : Frag α ι Bool).Run w N ⟨c.pos, r⟩ true ⟨c.pos, r⟩ := by
        simpa [hcol] using run_tz col w (c := ⟨c.pos, r⟩) hbr
      have hpar : decide ((0 + par.toNat) % 2 = 1) = par := by cases par <;> rfl
      have hdiv : (0 + par.toNat) / 2 = 0 := by cases par <;> rfl
      have hupd : Function.update (Function.update r quot (r quot + 0)) col 0 = r := by
        funext i
        by_cases h1 : i = col
        · subst h1; simp [hcol]
        · by_cases h2 : i = quot
          · subst h2; simp [h1]
          · simp [h1]
      rw [hpar, hdiv, hupd]
      refine run_fix_exit (run_bind htz ?_)
      simp only [↓reduceIte]
      exact run_ret (Sum.inr par) w (c := ⟨c.pos, r⟩) hbr
    | succ k ih =>
      intro par r hbr hcol hqN
      have htz : (tz col : Frag α ι Bool).Run w N ⟨c.pos, r⟩ false ⟨c.pos, r⟩ := by
        simpa [hcol] using run_tz col w (c := ⟨c.pos, r⟩) hbr
      have hdec : (opr col .dec : Frag α ι Unit).Run w N ⟨c.pos, r⟩ ()
          ⟨c.pos, Function.update r col k⟩ := by
        have hv : (Op.dec : Op ι).apply r col ≤ N := by
          have := hbr col; simp only [Op.apply, hcol] at this ⊢; omega
        simpa [Op.apply, hcol] using run_opr col .dec w (c := ⟨c.pos, r⟩) hbr hv
      cases par with
      | false =>
        have hrest := ih true (Function.update r col k) hdec.bd (by simp) (by
          simp only [Function.update_of_ne hne.symm, Bool.toNat_true, Bool.toNat_false] at hqN ⊢
          omega)
        have hmod : (k + (true : Bool).toNat) % 2 = (k + 1 + (false : Bool).toNat) % 2 := by
          simp
        have hdiv : (k + (true : Bool).toNat) / 2 = (k + 1 + (false : Bool).toNat) / 2 := by
          simp
        rw [hmod, hdiv] at hrest
        have hupd : Function.update (Function.update (Function.update r col k) quot
            ((Function.update r col k) quot + (k + 1 + (false : Bool).toNat) / 2)) col 0 =
            Function.update (Function.update r quot (r quot + (k + 1 + (false : Bool).toNat) / 2))
              col 0 := by
          funext i
          by_cases h1 : i = col
          · subst h1; simp
          · by_cases h2 : i = quot
            · subst h2; simp [Function.update_of_ne hne.symm]
            · simp [h1, h2]
        rw [hupd] at hrest
        refine run_fix_cont ?_ hrest
        refine run_bind htz ?_
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine run_bind hdec ?_
        exact run_ret (Sum.inl true) w (c := ⟨c.pos, Function.update r col k⟩) hdec.bd
      | true =>
        have hinc : (opr quot .inc : Frag α ι Unit).Run w N ⟨c.pos, Function.update r col k⟩ ()
            ⟨c.pos, Function.update (Function.update r col k) quot (r quot + 1)⟩ := by
          have hv : (Op.inc : Op ι).apply (Function.update r col k) quot ≤ N := by
            simp only [Op.apply, Function.update_of_ne hne.symm]
            simp only [Bool.toNat_true] at hqN
            omega
          have h := run_opr quot .inc w (c := ⟨c.pos, Function.update r col k⟩) hdec.bd hv
          simpa [Op.apply, Function.update_of_ne hne.symm] using h
        have hrest := ih false (Function.update (Function.update r col k) quot (r quot + 1)) hinc.bd
          (by simp [hne]) (by
            simp only [Function.update_self, Bool.toNat_false, Bool.toNat_true] at hqN ⊢
            omega)
        have hmod : (k + (false : Bool).toNat) % 2 = (k + 1 + (true : Bool).toNat) % 2 := by
          simp only [Bool.toNat_false, Bool.toNat_true]; omega
        have hdiv : r quot + 1 + (k + (false : Bool).toNat) / 2 =
            r quot + (k + 1 + (true : Bool).toNat) / 2 := by
          simp only [Bool.toNat_false, Bool.toNat_true]; omega
        rw [hmod] at hrest
        have hupd : Function.update (Function.update (Function.update (Function.update r col k) quot
            (r quot + 1)) quot ((Function.update (Function.update r col k) quot (r quot + 1)) quot +
              (k + (false : Bool).toNat) / 2)) col 0 =
            Function.update (Function.update r quot (r quot + (k + 1 + (true : Bool).toNat) / 2))
              col 0 := by
          funext i
          by_cases h1 : i = col
          · subst h1; simp
          · by_cases h2 : i = quot
            · subst h2; simp [Function.update_of_ne h1]; omega
            · simp [h1, h2]
        rw [hupd] at hrest
        refine run_fix_cont ?_ hrest
        refine run_bind htz ?_
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine run_bind hdec ?_
        exact run_bind hinc (run_ret (Sum.inl false) w
          (c := ⟨c.pos, Function.update (Function.update r col k) quot (r quot + 1)⟩) hinc.bd)
  have hres := hloop (c.regs col) false (Function.update c.regs quot 0) hz.bd
    (by simp [hne]) (by
      simp only [Function.update_self, Bool.toNat_false, Nat.add_zero, Nat.zero_add]
      exact (Nat.div_le_self _ 2).trans (b col))
  simpa [Function.update_idem] using hres

/-- Subtract `sub` from `dst` using `cnt` as scratch (zeroing `cnt`).
Requires `cnt ≠ dst`, `cnt ≠ sub`, `sub ≤ dst`. -/
def subBy [DecidableEq ι] (dst sub cnt : ι) : Frag α ι Unit :=
  (opr cnt (.copy sub)).bind fun _ =>
    fix (S := Unit) (fun _ =>
      (tz cnt).bind fun z =>
        if z then ret (.inr ())
        else (opr cnt .dec).bind fun _ => (opr dst .dec).bind fun _ => ret (.inl ())) ()

theorem run_subBy [DecidableEq ι] {dst sub cnt : ι} (h1 : cnt ≠ dst) (_h2 : cnt ≠ sub)
    (w : List α) {N : ℕ} {c : FConf ι} (b : Bd N c.regs) :
    (subBy dst sub cnt : Frag α ι Unit).Run w N c ()
      ⟨c.pos, Function.update (Function.update c.regs dst (c.regs dst - c.regs sub)) cnt 0⟩ := by
  have hcopy := run_opr cnt (.copy sub) w b (b sub)
  refine run_bind hcopy ?_
  have hloop : ∀ (k : ℕ) (r : ι → ℕ), Bd N r → r cnt = k →
      (fix (S := Unit) (fun _ =>
        (tz cnt).bind fun z =>
          if z then ret (.inr ())
          else (opr cnt .dec).bind fun _ => (opr dst .dec).bind fun _ => ret (.inl ())) () :
        Frag α ι Unit).Run w N ⟨c.pos, r⟩ ()
        ⟨c.pos, Function.update (Function.update r dst (r dst - k)) cnt 0⟩ := by
    intro k
    induction k with
    | zero =>
      intro r hbr hcnt
      have htz : (tz cnt : Frag α ι Bool).Run w N ⟨c.pos, r⟩ true ⟨c.pos, r⟩ := by
        simpa [hcnt] using run_tz cnt w (c := ⟨c.pos, r⟩) hbr
      have hupd : Function.update (Function.update r dst (r dst - 0)) cnt 0 = r := by
        funext i
        by_cases hc : i = cnt
        · subst hc; simp [hcnt]
        · by_cases hd : i = dst
          · subst hd; simp [hc]
          · simp [hc]
      rw [hupd]
      refine run_fix_exit (run_bind htz ?_)
      simp only [↓reduceIte]
      exact run_ret (Sum.inr ()) w (c := ⟨c.pos, r⟩) hbr
    | succ k ih =>
      intro r hbr hcnt
      have htz : (tz cnt : Frag α ι Bool).Run w N ⟨c.pos, r⟩ false ⟨c.pos, r⟩ := by
        simpa [hcnt] using run_tz cnt w (c := ⟨c.pos, r⟩) hbr
      have hdec1 : (opr cnt .dec : Frag α ι Unit).Run w N ⟨c.pos, r⟩ ()
          ⟨c.pos, Function.update r cnt k⟩ := by
        have hv : (Op.dec : Op ι).apply r cnt ≤ N := by
          have := hbr cnt; simp only [Op.apply, hcnt] at this ⊢; omega
        simpa [Op.apply, hcnt] using run_opr cnt .dec w (c := ⟨c.pos, r⟩) hbr hv
      have hdec2 : (opr dst .dec : Frag α ι Unit).Run w N ⟨c.pos, Function.update r cnt k⟩ ()
          ⟨c.pos, Function.update (Function.update r cnt k) dst (r dst - 1)⟩ := by
        have hv : (Op.dec : Op ι).apply (Function.update r cnt k) dst ≤ N := by
          have := hbr dst; simp only [Op.apply, Function.update_of_ne h1.symm]; omega
        have h := run_opr dst .dec w (c := ⟨c.pos, Function.update r cnt k⟩) hdec1.bd hv
        simpa [Op.apply, Function.update_of_ne h1.symm] using h
      have hrest := ih (Function.update (Function.update r cnt k) dst (r dst - 1)) hdec2.bd
        (by simp [h1])
      have hupd : Function.update (Function.update (Function.update (Function.update r cnt k) dst
          (r dst - 1)) dst ((Function.update (Function.update r cnt k) dst (r dst - 1)) dst - k))
          cnt 0 =
          Function.update (Function.update r dst (r dst - (k + 1))) cnt 0 := by
        funext i
        by_cases hc : i = cnt
        · subst hc; simp
        · by_cases hd : i = dst
          · subst hd; simp [hc]; omega
          · simp [hc, hd]
      rw [hupd] at hrest
      refine run_fix_cont ?_ hrest
      refine run_bind htz ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact run_bind hdec1 (run_bind hdec2 (run_ret (Sum.inl ()) w
        (c := ⟨c.pos, Function.update (Function.update r cnt k) dst (r dst - 1)⟩) hdec2.bd))
  have hres := hloop (c.regs sub) (Function.update c.regs cnt (c.regs sub)) hcopy.bd (by simp)
  have hupd : Function.update (Function.update (Function.update c.regs cnt (c.regs sub)) dst
      ((Function.update c.regs cnt (c.regs sub)) dst - c.regs sub)) cnt 0 =
      Function.update (Function.update c.regs dst (c.regs dst - c.regs sub)) cnt 0 := by
    funext i
    by_cases hc : i = cnt
    · subst hc; simp
    · by_cases hd : i = dst
      · subst hd; simp [Function.update_of_ne hc]
      · simp [hc, hd]
  rwa [hupd] at hres

/-- Rewind the input head to position 0 (left end marker). -/
def rewind : Frag α ι Unit :=
  fix (S := Unit) (fun _ =>
    (rd fun s => decide (s.isNone)).bind fun atL =>
      if atL then ret (.inr ())
      else mvL.bind fun _ => ret (.inl ())) ()

theorem run_rewind (w : List α) {N : ℕ} {c : FConf ι} (b : Bd N c.regs) :
    (rewind : Frag α ι Unit).Run w N c () ⟨0, c.regs⟩ := by
  obtain ⟨pos, regs⟩ := c
  induction pos with
  | zero =>
    have hrd : (rd fun s : Cell α => decide (s.isNone) : Frag α ι Bool).Run w N
        ⟨0, regs⟩ true ⟨0, regs⟩ := by
      simpa [Tape.symbol] using run_rd (fun s : Cell α => decide (s.isNone)) w (c := ⟨0, regs⟩) b
    refine run_fix_exit (run_bind hrd ?_)
    simp only [↓reduceIte]
    exact run_ret (Sum.inr ()) w (c := ⟨0, regs⟩) b
  | succ pos ih =>
    have hrd : (rd fun s : Cell α => decide (s.isNone) : Frag α ι Bool).Run w N
        ⟨pos + 1, regs⟩ false ⟨pos + 1, regs⟩ := by
      simpa [Tape.symbol] using run_rd (fun s : Cell α => decide (s.isNone)) w
        (c := ⟨pos + 1, regs⟩) b
    have hmv : (mvL : Frag α ι Unit).Run w N ⟨pos + 1, regs⟩ () ⟨pos, regs⟩ :=
      run_mvL w (c := ⟨pos + 1, regs⟩) b
    refine run_fix_cont ?_ (ih b)
    refine run_bind hrd ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact run_bind hmv (run_ret (Sum.inl ()) w (c := ⟨pos, regs⟩) b)

end Frag

/-! ## Virtual `bits(n)` oracle on a valid ruler upper track -/

namespace TwoTrackUpper
open Frag Ruler TwoTrack

/-- Registers for the virtual `bits(n)` oracle. -/
inductive OracleReg where
  | m
  | a
  | bitsLen
  | vpos
  | target
  | idx
  | carry
  | col
  | quot
  | cnt
  deriving DecidableEq

instance : Fintype OracleReg :=
  ⟨{.m, .a, .bitsLen, .vpos, .target, .idx, .carry, .col, .quot, .cnt}, by
    intro x; cases x <;> simp⟩

def readFstDigit : Cell Sym → Bool
  | some (some (.digit b, _)) => b
  | _ => false

/-- Compute `Ruler.emit (Ruler.bits k) a target`, assuming head is at
`(blocks k).length + 1`, `m = width k`, `a = a`, and `w.map Prod.fst = word k a`. -/
def emitBit : Frag Sym OracleReg Bool :=
  (opr .carry (.copy .m)).bind fun _ =>
  (opr .carry .inc).bind fun _ =>
  (opr .carry .inc).bind fun _ =>
  (opr .carry (.add .a)).bind fun _ =>
  (opr .idx .zero).bind fun _ =>
    fix (S := Unit) (fun _ =>
      (opr .col (.copy .carry)).bind fun _ =>
      (cmpLt .idx .m).bind fun ltM =>
        (if ltM then
          mvL.bind fun _ =>
          (mvLBy .idx .cnt).bind fun _ =>
          (rd readFstDigit).bind fun b =>
          mvR.bind fun _ =>
          (mvRBy .idx .cnt).bind fun _ =>
            if b then (opr .col (.add .m)).bind fun _ => opr .col .inc
            else ret ()
        else
          (cmpGt .idx .m).bind fun gtM =>
            if gtM then ret () else opr .col .dec).bind fun _ =>
      (div2 .col .quot).bind fun bit =>
      (cmpLt .idx .target).bind fun ltT =>
        if ltT then
          (opr .carry (.copy .quot)).bind fun _ =>
          (opr .idx .inc).bind fun _ =>
          ret (.inl ())
        else
          ret (.inr bit)) ()

theorem run_emitBit {w : List Sym} {k a N : ℕ} {r : OracleReg → ℕ}
    (hw : w.map Prod.fst = word k a)
    (ha : a ≤ width k + 1)
    (hbr : Bd N r)
    (hm : r .m = width k)
    (ha_r : r .a = a)
    (hN : 3 * width k + 4 ≤ N)
    (ht : r .target ≤ 2 * width k) :
    ∃ r', emitBit.Run w N ⟨(blocks k).length + 1, r⟩ (emit (bits k) a (r .target))
        ⟨(blocks k).length + 1, r'⟩ ∧
      r' .m = width k ∧ r' .a = a ∧ r' .bitsLen = r .bitsLen ∧
      r' .vpos = r .vpos ∧ r' .target = r .target := by
  set p0 := (blocks k).length
  have hp0_le : p0 ≤ w.length := by
    have hlen : w.length = (word k a).length := by rw [← List.length_map Prod.fst, hw]
    rw [hlen, Ruler.word_length]; omega
  have hwid_le : width k ≤ p0 := by
    cases k with
    | zero => decide
    | succ m => rw [show p0 = (blocks (m + 1)).length from rfl, blocks_step]; omega
  have hreadK : ∀ i < width k,
      readFstDigit (Tape.symbol w (p0 - i)) = low (bits k) i := by
    intro i hi
    have hpos : p0 - i = (p0 - 1 - i) + 1 := by omega
    have hlt : p0 - 1 - i < w.length := by omega
    have hltp : p0 - 1 - i < p0 := by omega
    have hfst : (w[p0 - 1 - i]).1 = (blocks k)[p0 - 1 - i] := by
      have h1 := congrArg (fun l => l[p0 - 1 - i]?) hw
      rw [List.getElem?_map, List.getElem?_eq_getElem hlt, word,
        List.getElem?_append_left hltp, List.getElem?_eq_getElem hltp] at h1
      exact Option.some.inj h1
    rw [hpos]
    simp only [Tape.symbol, List.getElem?_eq_getElem hlt]
    have hsym := blocks_getElem_rev k i hi
    have hpair : w[p0 - 1 - i] = ((w[p0 - 1 - i]).1, (w[p0 - 1 - i]).2) := rfl
    rw [hpair, hfst, hsym]
    rfl
  -- Initialization: carry := m + 2 + a, idx := 0
  have h1 := run_opr OracleReg.carry (.copy OracleReg.m) w (c := ⟨p0 + 1, r⟩) hbr
    (by simp [Op.apply, hm]; omega)
  dsimp only at h1
  have h2 := run_opr OracleReg.carry .inc w (c := ⟨p0 + 1, _⟩) h1.bd
    (by simp [Op.apply, hm]; omega)
  dsimp only at h2
  have h3 := run_opr OracleReg.carry .inc w (c := ⟨p0 + 1, _⟩) h2.bd
    (by simp [Op.apply, hm]; omega)
  dsimp only at h3
  have h4 := run_opr OracleReg.carry (.add OracleReg.a) w (c := ⟨p0 + 1, _⟩) h3.bd
    (by simp [Op.apply, hm, ha_r]; omega)
  dsimp only at h4
  have h5 := run_opr OracleReg.idx .zero w (c := ⟨p0 + 1, _⟩) h4.bd (Nat.zero_le N)
  dsimp only at h5
  set r0 := Function.update
    (Function.update (Function.update (Function.update (Function.update r .carry (r .m))
      .carry (r .m + 1)) .carry (r .m + 1 + 1)) .carry (r .m + 1 + 1 + r .a)) .idx 0
  -- Loop invariant: at iteration `i ≤ r .target`, `idx = i`, `carry = carry (bits k) a i`
  have hloop : ∀ (rem i : ℕ) (ri : OracleReg → ℕ),
      i ≤ r .target → rem = r .target - i →
      Bd N ri → ri .m = width k → ri .a = a → ri .bitsLen = r .bitsLen →
      ri .vpos = r .vpos → ri .target = r .target →
      ri .idx = i → ri .carry = carry (bits k) a i →
      ∃ r', (fix (S := Unit) (fun _ =>
        (opr .col (.copy .carry)).bind fun _ =>
        (cmpLt .idx .m).bind fun ltM =>
          (if ltM then
            mvL.bind fun _ =>
            (mvLBy .idx .cnt).bind fun _ =>
            (rd readFstDigit).bind fun b =>
            mvR.bind fun _ =>
            (mvRBy .idx .cnt).bind fun _ =>
              if b then (opr .col (.add .m)).bind fun _ => opr .col .inc
              else ret ()
          else
            (cmpGt .idx .m).bind fun gtM =>
              if gtM then ret () else opr .col .dec).bind fun _ =>
        (div2 .col .quot).bind fun bit =>
        (cmpLt .idx .target).bind fun ltT =>
          if ltT then
            (opr .carry (.copy .quot)).bind fun _ =>
            (opr .idx .inc).bind fun _ =>
            ret (.inl ())
          else
            ret (.inr bit)) () : Frag Sym OracleReg Bool).Run w N ⟨p0 + 1, ri⟩
          (emit (bits k) a (r .target)) ⟨p0 + 1, r'⟩ ∧
        r' .m = width k ∧ r' .a = a ∧ r' .bitsLen = r .bitsLen ∧
        r' .vpos = r .vpos ∧ r' .target = r .target := by
    intro rem
    induction rem with
    | zero =>
      intro i ri hi hrem hbi him hia hibl hiv hit hii hic
      have hi_eq : i = r .target := by omega
      have hcb : carry (bits k) a i ≤ 2 * width k + 3 := by
        simpa [bits_length] using carry_bound (bits k) (by simpa [bits_length] using ha) i
      have hcopy := run_opr OracleReg.col (.copy OracleReg.carry) w (c := ⟨p0 + 1, ri⟩) hbi
        (by simp [Op.apply, hic]; omega)
      dsimp only at hcopy
      set rc := Function.update ri .col (ri .carry)
      have hltM := run_cmpLt OracleReg.idx OracleReg.m w (c := ⟨p0 + 1, rc⟩) hcopy.bd
      dsimp only at hltM
      have hrc_idx : rc .idx = i := by simp [rc, hii]
      have hrc_m : rc .m = width k := by simp [rc, him]
      have hrc_col : rc .col = carry (bits k) a i := by simp [rc, hic]
      simp only [hrc_idx, hrc_m] at hltM
      -- Build the column computation in both branches
      have hcol_run : ∃ rcol,
          (if decide (i < width k) then
            mvL.bind fun _ =>
            (mvLBy .idx .cnt).bind fun _ =>
            (rd readFstDigit).bind fun b =>
            mvR.bind fun _ =>
            (mvRBy .idx .cnt).bind fun _ =>
              if b then (opr .col (.add .m)).bind fun _ => opr .col .inc
              else ret ()
          else
            (cmpGt .idx .m).bind fun gtM =>
              if gtM then ret () else opr .col .dec).Run w N ⟨p0 + 1, rc⟩ () ⟨p0 + 1, rcol⟩ ∧
          rcol .col = column (bits k) i (carry (bits k) a i) ∧
          rcol .m = width k ∧ rcol .a = a ∧ rcol .bitsLen = r .bitsLen ∧
          rcol .vpos = r .vpos ∧ rcol .target = r .target ∧ rcol .idx = i := by
        by_cases hiM : i < width k
        · simp only [decide_eq_true hiM, ↓reduceIte]
          have hmL1 := run_mvL w (c := ⟨p0 + 1, rc⟩) hcopy.bd
          dsimp only at hmL1
          have hmL2 := run_mvLBy (r := OracleReg.idx) (cnt := OracleReg.cnt) (by decide) w
            (c := ⟨p0, rc⟩) hcopy.bd
          dsimp only at hmL2
          rw [hrc_idx] at hmL2
          set rc1 := Function.update rc .cnt 0
          have hrd : (rd readFstDigit : Frag Sym OracleReg Bool).Run w N ⟨p0 - i, rc1⟩
              (low (bits k) i) ⟨p0 - i, rc1⟩ := by
            simpa [hreadK i hiM] using run_rd readFstDigit w (c := ⟨p0 - i, rc1⟩) hmL2.bd
          have hmR1 := run_mvR w (c := ⟨p0 - i, rc1⟩) hmL2.bd (by dsimp only; omega)
          dsimp only at hmR1
          have hmR2 := run_mvRBy (r := OracleReg.idx) (cnt := OracleReg.cnt) (by decide) w
            (c := ⟨p0 - i + 1, rc1⟩) hmL2.bd (by dsimp only; simp [rc1, hrc_idx]; omega)
          dsimp only at hmR2
          have hrc1_idx : rc1 .idx = i := by simp [rc1, hrc_idx]
          rw [hrc1_idx, Function.update_idem] at hmR2
          have hpos_back : p0 - i + 1 + i = p0 + 1 := by omega
          rw [hpos_back] at hmR2
          have hne_m : i ≠ (bits k).length := by rw [bits_length]; omega
          cases hb_val : low (bits k) i with
          | false =>
            rw [hb_val] at hrd
            refine ⟨rc1, ?_, ?_,
              by simp [rc1, hrc_m], by simp [rc1, rc, hia], by simp [rc1, rc, hibl],
              by simp [rc1, rc, hiv], by simp [rc1, rc, hit], hrc1_idx⟩
            · refine run_bind hmL1 (run_bind hmL2 (run_bind hrd (run_bind hmR1 (run_bind hmR2 ?_))))
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact run_ret () w (c := ⟨p0 + 1, rc1⟩) hmL2.bd
            · simp [column, hb_val, Nat.ne_of_lt hiM, rc1, hrc_col]
          | true =>
            rw [hb_val] at hrd
            have hadd := run_opr OracleReg.col (.add OracleReg.m) w (c := ⟨p0 + 1, rc1⟩) hmL2.bd
              (by simp [Op.apply, rc1, hrc_col, hrc_m]; omega)
            dsimp only at hadd
            have hinc := run_opr OracleReg.col .inc w (c := ⟨p0 + 1, _⟩) hadd.bd
              (by simp [Op.apply, rc1, hrc_col, hrc_m]; omega)
            dsimp only at hinc
            refine ⟨Function.update (Function.update rc1 .col
                ((Op.add OracleReg.m).apply rc1 .col)) .col
                (Op.inc.apply (Function.update rc1 .col
                  ((Op.add OracleReg.m).apply rc1 .col)) .col),
              ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · refine run_bind hmL1 (run_bind hmL2 (run_bind hrd (run_bind hmR1 (run_bind hmR2 ?_))))
              simp only [↓reduceIte]
              exact run_bind hadd hinc
            · simp only [Function.update_self, Op.apply, rc1, column, bits_length,
                hb_val, Bool.toNat_true, Nat.mul_one, Nat.ne_of_lt hiM, ↓reduceIte, Nat.sub_zero]
              simp only [Function.update_of_ne (by decide : OracleReg.col ≠ .cnt), hrc_col,
                Function.update_of_ne (by decide : OracleReg.m ≠ .cnt), hrc_m]
              omega
            · simp [rc1, hrc_m]
            · simp [rc1, rc, hia]
            · simp [rc1, rc, hibl]
            · simp [rc1, rc, hiv]
            · simp [rc1, rc, hit]
            · simp [hrc1_idx]
        · simp only [decide_eq_false hiM, Bool.false_eq_true, ↓reduceIte]
          have hgtM := run_cmpGt OracleReg.idx OracleReg.m w (c := ⟨p0 + 1, rc⟩) hcopy.bd
          dsimp only at hgtM
          simp only [hrc_idx, hrc_m] at hgtM
          have hlow0 : low (bits k) i = false := by
            rw [low_bits]
            exact Nat.testBit_lt_two_pow (lt_of_lt_of_le Nat.lt_log2_self
              (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hiM)))
          by_cases hgt : width k < i
          · rw [decide_eq_true hgt] at hgtM
            refine ⟨rc, ?_, ?_,
              hrc_m, by simp [rc, hia], by simp [rc, hibl],
              by simp [rc, hiv], by simp [rc, hit], hrc_idx⟩
            · refine run_bind hgtM ?_
              simp only [↓reduceIte]
              exact run_ret () w (c := ⟨p0 + 1, rc⟩) hcopy.bd
            · simp [column, hlow0, Nat.ne_of_gt hgt, hrc_col]
          · rw [decide_eq_false hgt] at hgtM
            have heq_w : i = width k := by omega
            have hdec := run_opr OracleReg.col .dec w (c := ⟨p0 + 1, rc⟩) hcopy.bd
              (by simp [Op.apply, hrc_col]; omega)
            dsimp only at hdec
            refine ⟨Function.update rc .col (Op.dec.apply rc .col), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · refine run_bind hgtM ?_
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact hdec
            · have htb : k.testBit (width k) = false := Nat.testBit_lt_two_pow Nat.lt_log2_self
              simp [column, heq_w, hrc_col, Op.apply, htb]
            · simp [hrc_m]
            · simp [rc, hia]
            · simp [rc, hibl]
            · simp [rc, hiv]
            · simp [rc, hit]
            · simp [hrc_idx]
      obtain ⟨rcol, hcol_exec, hcol_val, hcm, hca, hcbl, hcv, hct, hci⟩ := hcol_run
      have hdiv := run_div2 (col := OracleReg.col) (quot := OracleReg.quot) (by decide) w
        (c := ⟨p0 + 1, rcol⟩) hcol_exec.bd
      dsimp only at hdiv
      simp only [hcol_val] at hdiv
      set rdiv := Function.update (Function.update rcol .quot
        (column (bits k) i (carry (bits k) a i) / 2)) .col 0
      have hltT := run_cmpLt OracleReg.idx OracleReg.target w (c := ⟨p0 + 1, rdiv⟩) hdiv.bd
      dsimp only at hltT
      have hrdiv_idx : rdiv .idx = i := by simp [rdiv, hci]
      have hrdiv_t : rdiv .target = r .target := by simp [rdiv, hct]
      simp only [hrdiv_idx, hrdiv_t, hi_eq, lt_self_iff_false, decide_false] at hltT
      refine ⟨rdiv, ?_, by simp [rdiv, hcm], by simp [rdiv, hca], by simp [rdiv, hcbl],
        by simp [rdiv, hcv], hrdiv_t⟩
      refine run_fix_exit (run_bind hcopy (run_bind hltM (run_bind hcol_exec (run_bind hdiv
        (run_bind hltT ?_)))))
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hi_eq]
      exact run_ret (Sum.inr (emit (bits k) a i)) w (c := ⟨p0 + 1, rdiv⟩) hdiv.bd
    | succ rem ih =>
      intro i ri hi hrem hbi him hia hibl hiv hit hii hic
      have hilt : i < r .target := by omega
      have hcb : carry (bits k) a i ≤ 2 * width k + 3 := by
        simpa [bits_length] using carry_bound (bits k) (by simpa [bits_length] using ha) i
      have hcopy := run_opr OracleReg.col (.copy OracleReg.carry) w (c := ⟨p0 + 1, ri⟩) hbi
        (by simp [Op.apply, hic]; omega)
      dsimp only at hcopy
      set rc := Function.update ri .col (ri .carry)
      have hltM := run_cmpLt OracleReg.idx OracleReg.m w (c := ⟨p0 + 1, rc⟩) hcopy.bd
      dsimp only at hltM
      have hrc_idx : rc .idx = i := by simp [rc, hii]
      have hrc_m : rc .m = width k := by simp [rc, him]
      have hrc_col : rc .col = carry (bits k) a i := by simp [rc, hic]
      simp only [hrc_idx, hrc_m] at hltM
      have hcol_run : ∃ rcol,
          (if decide (i < width k) then
            mvL.bind fun _ =>
            (mvLBy .idx .cnt).bind fun _ =>
            (rd readFstDigit).bind fun b =>
            mvR.bind fun _ =>
            (mvRBy .idx .cnt).bind fun _ =>
              if b then (opr .col (.add .m)).bind fun _ => opr .col .inc
              else ret ()
          else
            (cmpGt .idx .m).bind fun gtM =>
              if gtM then ret () else opr .col .dec).Run w N ⟨p0 + 1, rc⟩ () ⟨p0 + 1, rcol⟩ ∧
          rcol .col = column (bits k) i (carry (bits k) a i) ∧
          rcol .m = width k ∧ rcol .a = a ∧ rcol .bitsLen = r .bitsLen ∧
          rcol .vpos = r .vpos ∧ rcol .target = r .target ∧ rcol .idx = i := by
        by_cases hiM : i < width k
        · simp only [decide_eq_true hiM, ↓reduceIte]
          have hmL1 := run_mvL w (c := ⟨p0 + 1, rc⟩) hcopy.bd
          dsimp only at hmL1
          have hmL2 := run_mvLBy (r := OracleReg.idx) (cnt := OracleReg.cnt) (by decide) w
            (c := ⟨p0, rc⟩) hcopy.bd
          dsimp only at hmL2
          rw [hrc_idx] at hmL2
          set rc1 := Function.update rc .cnt 0
          have hrd : (rd readFstDigit : Frag Sym OracleReg Bool).Run w N ⟨p0 - i, rc1⟩
              (low (bits k) i) ⟨p0 - i, rc1⟩ := by
            simpa [hreadK i hiM] using run_rd readFstDigit w (c := ⟨p0 - i, rc1⟩) hmL2.bd
          have hmR1 := run_mvR w (c := ⟨p0 - i, rc1⟩) hmL2.bd (by dsimp only; omega)
          dsimp only at hmR1
          have hmR2 := run_mvRBy (r := OracleReg.idx) (cnt := OracleReg.cnt) (by decide) w
            (c := ⟨p0 - i + 1, rc1⟩) hmL2.bd (by dsimp only; simp [rc1, hrc_idx]; omega)
          dsimp only at hmR2
          have hrc1_idx : rc1 .idx = i := by simp [rc1, hrc_idx]
          rw [hrc1_idx, Function.update_idem] at hmR2
          have hpos_back : p0 - i + 1 + i = p0 + 1 := by omega
          rw [hpos_back] at hmR2
          have hne_m : i ≠ (bits k).length := by rw [bits_length]; omega
          cases hb_val : low (bits k) i with
          | false =>
            rw [hb_val] at hrd
            refine ⟨rc1, ?_, ?_,
              by simp [rc1, hrc_m], by simp [rc1, rc, hia], by simp [rc1, rc, hibl],
              by simp [rc1, rc, hiv], by simp [rc1, rc, hit], hrc1_idx⟩
            · refine run_bind hmL1 (run_bind hmL2 (run_bind hrd (run_bind hmR1 (run_bind hmR2 ?_))))
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact run_ret () w (c := ⟨p0 + 1, rc1⟩) hmL2.bd
            · simp [column, hb_val, Nat.ne_of_lt hiM, rc1, hrc_col]
          | true =>
            rw [hb_val] at hrd
            have hadd := run_opr OracleReg.col (.add OracleReg.m) w (c := ⟨p0 + 1, rc1⟩) hmL2.bd
              (by simp [Op.apply, rc1, hrc_col, hrc_m]; omega)
            dsimp only at hadd
            have hinc := run_opr OracleReg.col .inc w (c := ⟨p0 + 1, _⟩) hadd.bd
              (by simp [Op.apply, rc1, hrc_col, hrc_m]; omega)
            dsimp only at hinc
            refine ⟨Function.update (Function.update rc1 .col
                ((Op.add OracleReg.m).apply rc1 .col)) .col
                (Op.inc.apply (Function.update rc1 .col
                  ((Op.add OracleReg.m).apply rc1 .col)) .col),
              ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · refine run_bind hmL1 (run_bind hmL2 (run_bind hrd (run_bind hmR1 (run_bind hmR2 ?_))))
              simp only [↓reduceIte]
              exact run_bind hadd hinc
            · simp only [Function.update_self, Op.apply, rc1, column, bits_length,
                hb_val, Bool.toNat_true, Nat.mul_one, Nat.ne_of_lt hiM, ↓reduceIte, Nat.sub_zero]
              simp only [Function.update_of_ne (by decide : OracleReg.col ≠ .cnt), hrc_col,
                Function.update_of_ne (by decide : OracleReg.m ≠ .cnt), hrc_m]
              omega
            · simp [rc1, hrc_m]
            · simp [rc1, rc, hia]
            · simp [rc1, rc, hibl]
            · simp [rc1, rc, hiv]
            · simp [rc1, rc, hit]
            · simp [hrc1_idx]
        · simp only [decide_eq_false hiM, Bool.false_eq_true, ↓reduceIte]
          have hgtM := run_cmpGt OracleReg.idx OracleReg.m w (c := ⟨p0 + 1, rc⟩) hcopy.bd
          dsimp only at hgtM
          simp only [hrc_idx, hrc_m] at hgtM
          have hlow0 : low (bits k) i = false := by
            rw [low_bits]
            exact Nat.testBit_lt_two_pow (lt_of_lt_of_le Nat.lt_log2_self
              (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hiM)))
          by_cases hgt : width k < i
          · rw [decide_eq_true hgt] at hgtM
            refine ⟨rc, ?_, ?_,
              hrc_m, by simp [rc, hia], by simp [rc, hibl],
              by simp [rc, hiv], by simp [rc, hit], hrc_idx⟩
            · refine run_bind hgtM ?_
              simp only [↓reduceIte]
              exact run_ret () w (c := ⟨p0 + 1, rc⟩) hcopy.bd
            · simp [column, hlow0, Nat.ne_of_gt hgt, hrc_col]
          · rw [decide_eq_false hgt] at hgtM
            have heq_w : i = width k := by omega
            have hdec := run_opr OracleReg.col .dec w (c := ⟨p0 + 1, rc⟩) hcopy.bd
              (by simp [Op.apply, hrc_col]; omega)
            dsimp only at hdec
            refine ⟨Function.update rc .col (Op.dec.apply rc .col), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · refine run_bind hgtM ?_
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact hdec
            · have htb : k.testBit (width k) = false := Nat.testBit_lt_two_pow Nat.lt_log2_self
              simp [column, heq_w, hrc_col, Op.apply, htb]
            · simp [hrc_m]
            · simp [rc, hia]
            · simp [rc, hibl]
            · simp [rc, hiv]
            · simp [rc, hit]
            · simp [hrc_idx]
      obtain ⟨rcol, hcol_exec, hcol_val, hcm, hca, hcbl, hcv, hct, hci⟩ := hcol_run
      have hdiv := run_div2 (col := OracleReg.col) (quot := OracleReg.quot) (by decide) w
        (c := ⟨p0 + 1, rcol⟩) hcol_exec.bd
      dsimp only at hdiv
      simp only [hcol_val] at hdiv
      set rdiv := Function.update (Function.update rcol .quot
        (column (bits k) i (carry (bits k) a i) / 2)) .col 0
      have hltT := run_cmpLt OracleReg.idx OracleReg.target w (c := ⟨p0 + 1, rdiv⟩) hdiv.bd
      dsimp only at hltT
      have hrdiv_idx : rdiv .idx = i := by simp [rdiv, hci]
      have hrdiv_t : rdiv .target = r .target := by simp [rdiv, hct]
      simp only [hrdiv_idx, hrdiv_t, decide_eq_true hilt] at hltT
      have hcp := run_opr OracleReg.carry (.copy OracleReg.quot) w (c := ⟨p0 + 1, rdiv⟩) hdiv.bd
        (by simpa [Op.apply] using hdiv.bd .quot)
      dsimp only at hcp
      have hinc := run_opr OracleReg.idx .inc w (c := ⟨p0 + 1, _⟩) hcp.bd
        (by simp [Op.apply, hrdiv_idx]; omega)
      dsimp only at hinc
      obtain ⟨r', hrest, hr'm, hr'a, hr'bl, hr'v, hr't⟩ := ih (i + 1) _ (by omega) (by omega)
        hinc.bd (by simp [rdiv, hcm]) (by simp [rdiv, hca]) (by simp [rdiv, hcbl])
        (by simp [rdiv, hcv]) (by simp [hrdiv_t]) (by simp [Op.apply, hrdiv_idx])
        (by simp [Op.apply, rdiv, carry])
      refine ⟨r', ?_, hr'm, hr'a, hr'bl, hr'v, hr't⟩
      refine run_fix_cont ?_ hrest
      refine run_bind hcopy (run_bind hltM (run_bind hcol_exec (run_bind hdiv (run_bind hltT ?_))))
      simp only [↓reduceIte]
      exact run_bind hcp (run_bind hinc (run_ret (Sum.inl ()) w (c := ⟨p0 + 1, _⟩) hinc.bd))
  obtain ⟨r', hrest, hr'⟩ := hloop (r .target) 0 r0 (Nat.zero_le _) (Nat.sub_zero _) h5.bd
    (by simp [r0, hm]) (by simp [r0, ha_r]) (by simp [r0]) (by simp [r0]) (by simp [r0])
    (by simp [r0]) (by simp [r0, hm, ha_r, carry, bits_length])
  exact ⟨r', run_bind h1 (run_bind h2 (run_bind h3 (run_bind h4 (run_bind h5 hrest)))), hr'⟩

/-- Helper: largest `i + 1` for `i < t` with `n.testBit i = true`, or `0`. -/
def maxBit (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if n.testBit t then t + 1 else maxBit n t

/-- Compute `bitsLen := Ruler.width w.length` (using `vpos` temporarily for `2 * m`,
then resetting `vpos := 0`). -/
def computeBitsLen : Frag Sym OracleReg Unit :=
  (opr .vpos (.copy .m)).bind fun _ =>
  (opr .vpos (.add .m)).bind fun _ =>
  (opr .bitsLen .zero).bind fun _ =>
  (opr .target .zero).bind fun _ =>
    fix (S := Unit) (fun _ =>
      emitBit.bind fun b =>
        (if b then
          (opr .bitsLen (.copy .target)).bind fun _ => opr .bitsLen .inc
        else ret ()).bind fun _ =>
        (cmpLt .target .vpos).bind fun lt =>
          if lt then (opr .target .inc).bind fun _ => ret (.inl ())
          else (opr .vpos .zero).bind fun _ => ret (.inr ())) ()

theorem run_computeBitsLen {w : List Sym} {k a N : ℕ} {r : OracleReg → ℕ}
    (hw : w.map Prod.fst = word k a) (hk : 1 ≤ k) (ha : a ≤ width k + 1)
    (hbr : Bd N r) (hm : r .m = width k) (ha_r : r .a = a)
    (hN : 3 * width k + 4 ≤ N) :
    ∃ r', computeBitsLen.Run w N ⟨(blocks k).length + 1, r⟩ () ⟨(blocks k).length + 1, r'⟩ ∧
      r' .m = width k ∧ r' .a = a ∧ r' .bitsLen = width w.length ∧ r' .vpos = 0 := by
  have hlen : w.length = (word k a).length := by rw [← List.length_map Prod.fst, hw]
  have hpos_w : 0 < w.length := by
    rw [hlen, Ruler.word_length]
    have := blocks_length_ge k
    omega
  have hscan : w.length < 2 ^ (2 * width k + 1) := by
    rw [hlen]
    simpa [two_mul] using scan_bound k ha
  have hwid_le : width w.length ≤ 2 * width k + 1 := by
    have : w.length.log2 < 2 * width k + 1 := (Nat.log2_lt (by omega)).mpr hscan
    change w.length.log2 + 1 ≤ 2 * width k + 1
    omega
  have h1 := run_opr OracleReg.vpos (.copy OracleReg.m) w (c := ⟨(blocks k).length + 1, r⟩) hbr
    (by simp [Op.apply, hm]; omega)
  dsimp only at h1
  have h2 := run_opr OracleReg.vpos (.add OracleReg.m) w (c := ⟨(blocks k).length + 1, _⟩) h1.bd
    (by simp [Op.apply, hm]; omega)
  dsimp only at h2
  have h3 := run_opr OracleReg.bitsLen .zero w (c := ⟨(blocks k).length + 1, _⟩) h2.bd
    (Nat.zero_le N)
  dsimp only at h3
  have h4 := run_opr OracleReg.target .zero w (c := ⟨(blocks k).length + 1, _⟩) h3.bd
    (Nat.zero_le N)
  dsimp only at h4
  -- Helper: `maxBit w.length t` is the largest `i + 1` for `i < t` with `w.length.testBit i = true`, or 0.
  have hmaxBit_eq : maxBit w.length (2 * width k + 1) = width w.length := by
    have hge : ∀ t, width w.length ≤ t → maxBit w.length t = width w.length := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        have htop : w.length.testBit w.length.log2 = true := Nat.testBit_log2 (by omega)
        simp [maxBit, width, htop]
      | succ t ht ih =>
        have hlt : w.length < 2 ^ t :=
          lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) ht)
        simp [maxBit, Nat.testBit_lt_two_pow hlt, ih]
    exact hge (2 * width k + 1) hwid_le
  have hloop : ∀ (rem t : ℕ) (rt : OracleReg → ℕ),
      t ≤ 2 * width k → rem = 2 * width k - t →
      Bd N rt → rt .m = width k → rt .a = a → rt .vpos = 2 * width k →
      rt .target = t → rt .bitsLen = maxBit w.length t →
      ∃ r', (fix (S := Unit) (fun _ =>
        emitBit.bind fun b =>
          (if b then
            (opr .bitsLen (.copy .target)).bind fun _ => opr .bitsLen .inc
          else ret ()).bind fun _ =>
          (cmpLt .target .vpos).bind fun lt =>
            if lt then (opr .target .inc).bind fun _ => ret (.inl ())
            else (opr .vpos .zero).bind fun _ => ret (.inr ())) () : Frag Sym OracleReg Unit).Run
          w N ⟨(blocks k).length + 1, rt⟩ () ⟨(blocks k).length + 1, r'⟩ ∧
        r' .m = width k ∧ r' .a = a ∧ r' .bitsLen = maxBit w.length (2 * width k + 1) ∧ r' .vpos = 0 := by
    intro rem
    induction rem with
    | zero =>
      intro t rt ht hrem hbt htm hta htv htt htbl
      have ht_eq : t = 2 * width k := by omega
      obtain ⟨r1, hemit, hr1m, hr1a, hr1bl, hr1v, hr1t⟩ :=
        run_emitBit hw ha hbt htm hta hN (by omega)
      rw [htt, emit_eq k a t, ← hlen] at hemit
      have hupd_run : ∃ r2,
          (if w.length.testBit t then
            (opr .bitsLen (.copy .target)).bind fun _ => opr .bitsLen .inc
          else ret ()).Run w N ⟨(blocks k).length + 1, r1⟩ () ⟨(blocks k).length + 1, r2⟩ ∧
          r2 .m = width k ∧ r2 .a = a ∧ r2 .vpos = 2 * width k ∧ r2 .target = t ∧
          r2 .bitsLen = maxBit w.length (t + 1) := by
        cases hb : w.length.testBit t with
        | false =>
          refine ⟨r1, (by
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact run_ret () w (c := ⟨(blocks k).length + 1, r1⟩) hemit.bd),
            hr1m, hr1a, by rw [hr1v, htv], by rw [hr1t, htt], by simp [maxBit, hb, hr1bl, htbl]⟩
        | true =>
          have hcp := run_opr OracleReg.bitsLen (.copy OracleReg.target) w
            (c := ⟨(blocks k).length + 1, r1⟩) hemit.bd (by simp [Op.apply, hr1t, htt]; omega)
          dsimp only at hcp
          have hinc := run_opr OracleReg.bitsLen .inc w (c := ⟨(blocks k).length + 1, _⟩) hcp.bd
            (by simp [Op.apply, hr1t, htt]; omega)
          dsimp only at hinc
          refine ⟨_, by simp only [↓reduceIte]; exact run_bind hcp hinc,
            by simp [hr1m], by simp [hr1a], by simp [hr1v, htv], by simp [hr1t, htt],
            by simp [maxBit, hb, Op.apply, hr1t, htt]⟩
      obtain ⟨r2, hupd, hr2m, hr2a, hr2v, hr2t, hr2bl⟩ := hupd_run
      have hlt := run_cmpLt OracleReg.target OracleReg.vpos w
        (c := ⟨(blocks k).length + 1, r2⟩) hupd.bd
      dsimp only at hlt
      simp only [hr2t, hr2v, ht_eq, lt_self_iff_false, decide_false] at hlt
      have hzv := run_opr OracleReg.vpos .zero w (c := ⟨(blocks k).length + 1, r2⟩) hupd.bd
        (Nat.zero_le N)
      dsimp only at hzv
      refine ⟨Function.update r2 .vpos (Op.zero.apply r2 .vpos), ?_, ?_, ?_, ?_, ?_⟩
      · refine run_fix_exit (run_bind hemit (run_bind hupd (run_bind hlt ?_)))
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact run_bind hzv (run_ret (Sum.inr ()) w (c := ⟨(blocks k).length + 1, _⟩) hzv.bd)
      · simp [hr2m]
      · simp [hr2a]
      · simp [hr2bl, ht_eq]
      · simp [Op.apply]
    | succ rem ih =>
      intro t rt ht hrem hbt htm hta htv htt htbl
      have ht_lt : t < 2 * width k := by omega
      obtain ⟨r1, hemit, hr1m, hr1a, hr1bl, hr1v, hr1t⟩ :=
        run_emitBit hw ha hbt htm hta hN (by omega)
      rw [htt, emit_eq k a t, ← hlen] at hemit
      have hupd_run : ∃ r2,
          (if w.length.testBit t then
            (opr .bitsLen (.copy .target)).bind fun _ => opr .bitsLen .inc
          else ret ()).Run w N ⟨(blocks k).length + 1, r1⟩ () ⟨(blocks k).length + 1, r2⟩ ∧
          r2 .m = width k ∧ r2 .a = a ∧ r2 .vpos = 2 * width k ∧ r2 .target = t ∧
          r2 .bitsLen = maxBit w.length (t + 1) := by
        cases hb : w.length.testBit t with
        | false =>
          refine ⟨r1, (by
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact run_ret () w (c := ⟨(blocks k).length + 1, r1⟩) hemit.bd),
            hr1m, hr1a, by rw [hr1v, htv], by rw [hr1t, htt], by simp [maxBit, hb, hr1bl, htbl]⟩
        | true =>
          have hcp := run_opr OracleReg.bitsLen (.copy OracleReg.target) w
            (c := ⟨(blocks k).length + 1, r1⟩) hemit.bd (by simp [Op.apply, hr1t, htt]; omega)
          dsimp only at hcp
          have hinc := run_opr OracleReg.bitsLen .inc w (c := ⟨(blocks k).length + 1, _⟩) hcp.bd
            (by simp [Op.apply, hr1t, htt]; omega)
          dsimp only at hinc
          refine ⟨_, by simp only [↓reduceIte]; exact run_bind hcp hinc,
            by simp [hr1m], by simp [hr1a], by simp [hr1v, htv], by simp [hr1t, htt],
            by simp [maxBit, hb, Op.apply, hr1t, htt]⟩
      obtain ⟨r2, hupd, hr2m, hr2a, hr2v, hr2t, hr2bl⟩ := hupd_run
      have hlt := run_cmpLt OracleReg.target OracleReg.vpos w
        (c := ⟨(blocks k).length + 1, r2⟩) hupd.bd
      dsimp only at hlt
      simp only [hr2t, hr2v, decide_eq_true ht_lt] at hlt
      have hinct := run_opr OracleReg.target .inc w (c := ⟨(blocks k).length + 1, r2⟩) hupd.bd
        (by simp [Op.apply, hr2t]; omega)
      dsimp only at hinct
      obtain ⟨r', hrest, hr'⟩ := ih (t + 1) _ (by omega) (by omega) hinct.bd
        (by simp [hr2m]) (by simp [hr2a]) (by simp [hr2v])
        (by simp [Op.apply, hr2t]) (by simp [hr2bl])
      refine ⟨r', ?_, hr'⟩
      refine run_fix_cont ?_ hrest
      refine run_bind hemit (run_bind hupd (run_bind hlt ?_))
      simp only [↓reduceIte]
      exact run_bind hinct (run_ret (Sum.inl ()) w (c := ⟨(blocks k).length + 1, _⟩) hinct.bd)
  obtain ⟨r', hrest, hm', ha', hbl', hv'⟩ := hloop (2 * width k) 0 _ (Nat.zero_le _)
    (Nat.sub_zero _) h4.bd (by simp [hm]) (by simp [ha_r]) (by simp [Op.apply, hm]; omega)
    (by simp [Op.apply]) (by simp [Op.apply, maxBit])
  rw [hmaxBit_eq] at hbl'
  exact ⟨r', run_bind h1 (run_bind h2 (run_bind h3 (run_bind h4 hrest))), hm', ha', hbl', hv'⟩

/-- Read `Tape.symbol (Ruler.bits w.length) vpos` using the virtual oracle. -/
def readVirtualSym : Frag Sym OracleReg (Cell Bool) :=
  (tz .vpos).bind fun z =>
    if z then ret none
    else
      (cmpGt .vpos .bitsLen).bind fun gt =>
        if gt then ret (some none)
        else
          (opr .target (.copy .bitsLen)).bind fun _ =>
          (subBy .target .vpos .cnt).bind fun _ =>
          emitBit.bind fun b =>
          ret (some (some b))

theorem run_readVirtualSym {w : List Sym} {k a N : ℕ} {r : OracleReg → ℕ}
    (hw : w.map Prod.fst = word k a) (ha : a ≤ width k + 1)
    (hbr : Bd N r) (hm : r .m = width k) (ha_r : r .a = a)
    (hbl : r .bitsLen = width w.length) (hN : 3 * width k + 4 ≤ N) :
    ∃ r', readVirtualSym.Run w N ⟨(blocks k).length + 1, r⟩
        (Tape.symbol (bits w.length) (r .vpos)) ⟨(blocks k).length + 1, r'⟩ ∧
      r' .m = width k ∧ r' .a = a ∧ r' .bitsLen = width w.length ∧ r' .vpos = r .vpos := by
  have hlen : w.length = (word k a).length := by rw [← List.length_map Prod.fst, hw]
  have hwid_le : width w.length ≤ 2 * width k + 1 := by
    by_cases h0 : w.length = 0
    · rw [h0]; simp [width]
    · have hscan : w.length < 2 ^ (2 * width k + 1) := by
        rw [hlen]; simpa [two_mul] using scan_bound k ha
      have : w.length.log2 < 2 * width k + 1 := (Nat.log2_lt h0).mpr hscan
      change w.length.log2 + 1 ≤ 2 * width k + 1; omega
  have htz := run_tz OracleReg.vpos w (c := ⟨(blocks k).length + 1, r⟩) hbr
  dsimp only at htz
  cases hv : r .vpos with
  | zero =>
    simp only [hv, decide_true] at htz
    refine ⟨r, ?_, hm, ha_r, hbl, hv⟩
    refine run_bind htz ?_
    simp only [↓reduceIte]
    exact run_ret none w (c := ⟨(blocks k).length + 1, r⟩) hbr
  | succ j =>
    simp only [hv, Nat.succ_ne_zero, decide_false] at htz
    have hgt := run_cmpGt OracleReg.vpos OracleReg.bitsLen w (c := ⟨(blocks k).length + 1, r⟩) hbr
    dsimp only at hgt
    simp only [hv, hbl] at hgt
    by_cases hj : width w.length < j + 1
    · rw [decide_eq_true hj] at hgt
      have hsym : Tape.symbol (bits w.length) (j + 1) = some none := by
        simp only [Tape.symbol, Option.some.injEq]
        exact List.getElem?_eq_none (by rw [bits_length]; omega)
      rw [hsym]
      refine ⟨r, ?_, hm, ha_r, hbl, hv⟩
      refine run_bind htz ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine run_bind hgt ?_
      simp only [↓reduceIte]
      exact run_ret (some none) w (c := ⟨(blocks k).length + 1, r⟩) hbr
    · rw [decide_eq_false hj] at hgt
      have hj_lt : j < width w.length := by omega
      have hcp := run_opr OracleReg.target (.copy OracleReg.bitsLen) w
        (c := ⟨(blocks k).length + 1, r⟩) hbr (by simpa [Op.apply] using hbr .bitsLen)
      dsimp only at hcp
      have hcp' : (opr OracleReg.target (.copy OracleReg.bitsLen) : Frag Sym OracleReg Unit).Run w N
          ⟨(blocks k).length + 1, r⟩ () ⟨(blocks k).length + 1, Function.update r .target (r .bitsLen)⟩ :=
        by simpa [Op.apply] using hcp
      have hsub := run_subBy (dst := OracleReg.target) (sub := OracleReg.vpos)
        (cnt := OracleReg.cnt) (by decide) (by decide) w
        (c := ⟨(blocks k).length + 1, Function.update r .target (r .bitsLen)⟩) hcp'.bd
      dsimp only at hsub
      set rsub := Function.update (Function.update (Function.update r .target (r .bitsLen))
          .target ((Function.update r .target (r .bitsLen)) .target -
            (Function.update r .target (r .bitsLen)) .vpos)) .cnt 0
      have hsub' : (subBy OracleReg.target OracleReg.vpos OracleReg.cnt :
          Frag Sym OracleReg Unit).Run w N
          ⟨(blocks k).length + 1, Function.update r .target (r .bitsLen)⟩ ()
          ⟨(blocks k).length + 1, rsub⟩ := hsub
      have hbd_sub : Bd N rsub := hsub'.bd
      have ht_val : rsub .target = width w.length - (j + 1) := by
        simp [rsub, hbl, hv]
      obtain ⟨r', hemit, hr'm, hr'a, hr'bl, hr'v, _⟩ :=
        run_emitBit hw ha hbd_sub (by simp [rsub, hm]) (by simp [rsub, ha_r]) hN (by rw [ht_val]; omega)
      rw [ht_val, emit_eq k a _, ← hlen] at hemit
      have hbit_eq : w.length.testBit (width w.length - (j + 1)) = (bits w.length)[j]'(by
          rw [bits_length]; exact hj_lt) := by
        have hlow := low_bits w.length (width w.length - (j + 1))
        unfold low at hlow
        have hidx : width w.length - (j + 1) < (bits w.length).reverse.length := by
          simp [bits_length]; omega
        rw [List.getElem?_eq_getElem hidx, Option.getD_some, List.getElem_reverse] at hlow
        have hsub' : (bits w.length).length - 1 - (width w.length - (j + 1)) = j := by
          rw [bits_length]; omega
        simp only [hsub'] at hlow
        exact hlow.symm
      have hsym : Tape.symbol (bits w.length) (j + 1) =
          some (some (w.length.testBit (width w.length - (j + 1)))) := by
        simp only [Tape.symbol, Option.some.injEq]
        rw [List.getElem?_eq_getElem (by rw [bits_length]; exact hj_lt), hbit_eq]
      rw [hsym]
      refine ⟨r', ?_, hr'm, hr'a, by simpa [rsub, hbl] using hr'bl, by simpa [rsub, hv] using hr'v⟩
      refine run_bind htz ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine run_bind hgt ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact run_bind hcp' (run_bind hsub' (run_bind hemit (run_ret (some (some _)) w
        (c := ⟨(blocks k).length + 1, r'⟩) hemit.bd)))

/-- Simulate any counter-machine fragment `F : Frag Bool ι_T E` on the virtual
`Ruler.bits w.length` tape. -/
def simVirtual {ι_T E : Type} (F : Frag Bool ι_T E) : Frag Sym (OracleReg ⊕ ι_T) E :=
  fix (S := F.P) (fun p =>
    (readVirtualSym.liftLeft (ι₂ := ι_T)).bind fun sym =>
      prim (fun _ t =>
          let t₂ : Tests ι_T := (fun i => t.1 (.inr i), fun i j => t.2 (.inr i) (.inr j))
          (F.δ p sym t₂).next)
        (fun _ t =>
          let t₂ : Tests ι_T := (fun i => t.1 (.inr i), fun i j => t.2 (.inr i) (.inr j))
          let act := F.δ p sym t₂
          fun
            | .inl .vpos =>
              match act.input with
              | .left => .dec
              | .stay => .keep
              | .right => .inc
            | .inl _ => .keep
            | .inr i => (act.ops i).map Sum.inr)
        (fun _ => .stay) (by simp) (by simp)) F.start

theorem exec_simVirtual {ι_T E : Type} (F : Frag Bool ι_T E) {w : List Sym} {k a N : ℕ}
    (hw : w.map Prod.fst = word k a) (ha : a ≤ width k + 1)
    (hN : 3 * width k + 4 ≤ N)
    {p : F.P} {c c' : FConf ι_T} {e : E}
    (h : Exec F.δ (bits w.length) N p c e c')
    (hc_pos : c.pos ≤ width w.length + 1)
    {rO : OracleReg → ℕ} (hbO : Bd N rO) (hbT : Bd N c.regs)
    (hm : rO .m = width k) (ha_r : rO .a = a)
    (hbl : rO .bitsLen = width w.length) (hv : rO .vpos = c.pos) :
    ∃ rO', Exec (fixδ (fun p =>
        (readVirtualSym.liftLeft (ι₂ := ι_T)).bind fun sym =>
          prim (fun _ t =>
              let t₂ : Tests ι_T := (fun i => t.1 (.inr i), fun i j => t.2 (.inr i) (.inr j))
              (F.δ p sym t₂).next)
            (fun _ t =>
              let t₂ : Tests ι_T := (fun i => t.1 (.inr i), fun i j => t.2 (.inr i) (.inr j))
              let act := F.δ p sym t₂
              fun
                | .inl .vpos =>
                  match act.input with
                  | .left => .dec
                  | .stay => .keep
                  | .right => .inc
                | .inl _ => .keep
                | .inr i => (act.ops i).map Sum.inr)
            (fun _ => .stay) (by simp) (by simp)))
        w N ⟨p, ((readVirtualSym.liftLeft (ι₂ := ι_T)).bind _).start⟩
        ⟨(blocks k).length + 1, Sum.elim rO c.regs⟩ e
        ⟨(blocks k).length + 1, Sum.elim rO' c'.regs⟩ ∧
      rO' .m = width k ∧ rO' .a = a ∧ rO' .bitsLen = width w.length := by
  have hwid_le : width w.length + 1 ≤ N := by
    by_cases h0 : w.length = 0
    · rw [h0]; simp [width]; omega
    · have hlen : w.length = (word k a).length := by rw [← List.length_map Prod.fst, hw]
      have hscan : w.length < 2 ^ (2 * width k + 1) := by
        rw [hlen]; simpa [two_mul] using scan_bound k ha
      have : w.length.log2 < 2 * width k + 1 := (Nat.log2_lt h0).mpr hscan
      unfold width; omega
  have hadv_le : ∀ (pos : ℕ) (p : F.P) (t : Tests ι_T), pos ≤ width w.length + 1 →
      advance pos (F.δ p (Tape.symbol (bits w.length) pos) t).input ≤ width w.length + 1 := by
    intro pos p t hpos
    cases hm' : (F.δ p (Tape.symbol (bits w.length) pos) t).input with
    | left => simp [advance]; omega
    | stay => simp [advance]; exact hpos
    | right =>
      simp only [advance]
      by_cases heq : pos = width w.length + 1
      · exfalso
        have hsym : Tape.symbol (bits w.length) pos = some none := by
          rw [heq]; simp [Tape.symbol, bits_length]
        rw [hsym] at hm'
        exact F.rightMarker p t hm'
      · omega
  have hstep_prim : ∀ (p : F.P) (c : FConf ι_T) (rO : OracleReg → ℕ),
      c.pos ≤ width w.length + 1 → Bd N rO → Bd N c.regs →
      Bd N (post F.δ (bits w.length) p c).regs →
      rO .m = width k → rO .a = a → rO .bitsLen = width w.length → rO .vpos = c.pos →
      ∃ rO1, ((readVirtualSym.liftLeft (ι₂ := ι_T)).bind fun sym =>
        prim (fun _ t =>
            let t₂ : Tests ι_T := (fun i => t.1 (.inr i), fun i j => t.2 (.inr i) (.inr j))
            (F.δ p sym t₂).next)
          (fun _ t =>
            let t₂ : Tests ι_T := (fun i => t.1 (.inr i), fun i j => t.2 (.inr i) (.inr j))
            let act := F.δ p sym t₂
            fun
              | .inl .vpos =>
                match act.input with
                | .left => .dec
                | .stay => .keep
                | .right => .inc
              | .inl _ => .keep
              | .inr i => (act.ops i).map Sum.inr)
          (fun _ => .stay) (by simp) (by simp)).Run w N
          ⟨(blocks k).length + 1, Sum.elim rO c.regs⟩
          (F.δ p (Tape.symbol (bits w.length) c.pos) (tests c.regs)).next
          ⟨(blocks k).length + 1, Sum.elim rO1 (post F.δ (bits w.length) p c).regs⟩ ∧
        Bd N rO1 ∧ rO1 .m = width k ∧ rO1 .a = a ∧ rO1 .bitsLen = width w.length ∧
        rO1 .vpos = (post F.δ (bits w.length) p c).pos := by
    intro p c rO hpos hbO hbT hbpost hm ha_r hbl hv
    obtain ⟨rO', hread, hr'm, hr'a, hr'bl, hr'v⟩ := run_readVirtualSym hw ha hbO hm ha_r hbl hN
    rw [hv] at hread hr'v
    have hreadL := run_liftLeft (ι₂ := ι_T) hread hbT
    set sym := Tape.symbol (bits w.length) c.pos
    set act := F.δ p sym (tests c.regs)
    set rO1 : OracleReg → ℕ := Function.update rO' .vpos (advance c.pos act.input)
    have hbd_rO1 : Bd N rO1 := by
      intro x
      by_cases hx : x = .vpos
      · subst hx
        simp only [rO1, Function.update_self]
        exact (hadv_le c.pos p (tests c.regs) hpos).trans hwid_le
      · simp only [rO1, Function.update_of_ne hx]
        exact hread.bd x
    have hops_eq : (fun x : OracleReg ⊕ ι_T =>
        ((match x with
          | .inl .vpos =>
            match act.input with
            | .left => .dec
            | .stay => .keep
            | .right => .inc
          | .inl _ => .keep
          | .inr i => (act.ops i).map Sum.inr : Op (OracleReg ⊕ ι_T))).apply
          (Sum.elim rO' c.regs) x) =
        Sum.elim rO1 (post F.δ (bits w.length) p c).regs := by
      funext x
      cases x with
      | inl o =>
        cases o with
        | vpos =>
          simp only [rO1, Sum.elim_inl, Function.update_self]
          cases act.input <;> simp [Op.apply, advance, hr'v]
        | m => simp [rO1, Op.apply]
        | a => simp [rO1, Op.apply]
        | bitsLen => simp [rO1, Op.apply]
        | target => simp [rO1, Op.apply]
        | idx => simp [rO1, Op.apply]
        | carry => simp [rO1, Op.apply]
        | col => simp [rO1, Op.apply]
        | quot => simp [rO1, Op.apply]
        | cnt => simp [rO1, Op.apply]
      | inr i =>
        simp only [Sum.elim_inr, post]
        cases act.ops i <;> rfl
    have hbd_comb : Bd N (Sum.elim rO1 (post F.δ (bits w.length) p c).regs) := by
      intro x
      cases x with
      | inl o => exact hbd_rO1 o
      | inr i => exact hbpost i
    have hprim := run_prim
      (fun _ (t : Tests (OracleReg ⊕ ι_T)) =>
        let t₂ : Tests ι_T := (fun i => t.1 (.inr i), fun i j => t.2 (.inr i) (.inr j))
        (F.δ p sym t₂).next)
      (fun _ (t : Tests (OracleReg ⊕ ι_T)) =>
        let t₂ : Tests ι_T := (fun i => t.1 (.inr i), fun i j => t.2 (.inr i) (.inr j))
        let a' := F.δ p sym t₂
        fun
          | .inl .vpos =>
            match a'.input with
            | .left => .dec
            | .stay => .keep
            | .right => .inc
          | .inl _ => .keep
          | .inr i => (a'.ops i).map Sum.inr)
      (fun _ : Cell Sym => Motion.stay) (by simp) (by simp) w N
      ⟨(blocks k).length + 1, Sum.elim rO' c.regs⟩ (by
        have ht2 : (fun i => (tests (Sum.elim rO' c.regs)).1 (.inr i),
            fun i j => (tests (Sum.elim rO' c.regs)).2 (.inr i) (.inr j)) = tests c.regs := rfl
        simpa [ht2, act, hops_eq] using hbd_comb)
    have ht2 : (fun i => (tests (Sum.elim rO' c.regs)).1 (.inr i),
        fun i j => (tests (Sum.elim rO' c.regs)).2 (.inr i) (.inr j)) = tests c.regs := rfl
    simp only [ht2, advance] at hprim
    change (prim _ _ _ _ _).Run w N ⟨(blocks k).length + 1, Sum.elim rO' c.regs⟩ act.next
      ⟨(blocks k).length + 1, _⟩ at hprim
    rw [hops_eq] at hprim
    refine ⟨rO1, run_bind hreadL hprim, hbd_rO1, by simp [rO1, hr'm], by simp [rO1, hr'a],
      by simp [rO1, hr'bl], by simp [rO1, post, act, sym]⟩
  induction h generalizing rO with
  | @exit p c e h b =>
    obtain ⟨rO1, hstep, _, hr1m, hr1a, hr1bl, _⟩ :=
      hstep_prim p c rO hc_pos hbO hbT b hm ha_r hbl hv
    rw [h] at hstep
    exact ⟨rO1, exec_fix_exit _ hstep, hr1m, hr1a, hr1bl⟩
  | @step p p' c c' e h b rest ih =>
    obtain ⟨rO1, hstep, hb1, hr1m, hr1a, hr1bl, hr1v⟩ :=
      hstep_prim p c rO hc_pos hbO hbT b hm ha_r hbl hv
    rw [h] at hstep
    have hpos' : (post F.δ (bits w.length) p c).pos ≤ width w.length + 1 :=
      hadv_le c.pos p (tests c.regs) hc_pos
    obtain ⟨rO', hrest, hr'm, hr'a, hr'bl⟩ := ih hpos' hb1 b hr1m hr1a hr1bl hr1v
    exact ⟨rO', exec_fix_cont _ hstep hrest, hr'm, hr'a, hr'bl⟩

theorem run_simVirtual {ι_T E : Type} {F : Frag Bool ι_T E} {w : List Sym} {k a N : ℕ}
    (hw : w.map Prod.fst = word k a) (ha : a ≤ width k + 1)
    (hN : 3 * width k + 4 ≤ N)
    {c' : FConf ι_T} {e : E}
    (h : F.Run (bits w.length) N ⟨0, fun _ => 0⟩ e c')
    {rO : OracleReg → ℕ} (hbO : Bd N rO)
    (hm : rO .m = width k) (ha_r : rO .a = a)
    (hbl : rO .bitsLen = width w.length) (hv : rO .vpos = 0) :
    ∃ rO', (simVirtual F).Run w N ⟨(blocks k).length + 1, Sum.elim rO (fun _ => 0)⟩ e
        ⟨(blocks k).length + 1, Sum.elim rO' c'.regs⟩ ∧
      rO' .m = width k ∧ rO' .a = a ∧ rO' .bitsLen = width w.length :=
  exec_simVirtual F hw ha hN h (Nat.zero_le _) hbO (fun _ => Nat.zero_le N) hm ha_r hbl hv

/-! ## BinaryTransducer interface and `log log n` instantiation -/

/-- A counter-machine transducer computing `s n` from the binary representation
`Ruler.bits n`, with all registers bounded by `N n < 2 ^ (A * s n + B)`. -/
structure BinaryTransducer (s : ℕ → ℕ) where
  ι : Type
  fin : Fintype ι
  dec : DecidableEq ι
  out : ι
  frag : Frag Bool ι Unit
  A : ℕ
  B : ℕ
  N : ℕ → ℕ
  bound_lt : ∀ n, N n < 2 ^ (A * s n + B)
  run_spec : ∀ n, 3 ≤ n →
    ∃ c', frag.Run (Ruler.bits n) (N n) ⟨0, fun _ => 0⟩ () c' ∧ c'.regs out = s n

attribute [instance] BinaryTransducer.fin BinaryTransducer.dec

/-- Registers for `logLogTransducer`. -/
inductive LogLogReg where
  | len
  | p
  | res
  deriving DecidableEq

instance : Fintype LogLogReg :=
  ⟨{.len, .p, .res}, by intro x; cases x <;> simp⟩

def isRightEndBool : Cell Bool → Bool
  | some none => true
  | _ => false

/-- Transducer computing `max 1 (Nat.log 2 (Nat.log 2 n))` from `Ruler.bits n`. -/
def logLogFrag : Frag Bool LogLogReg Unit :=
  mvR.bind fun _ =>
  fix (S := Unit) (fun _ =>
    (rd isRightEndBool).bind fun atR =>
      if atR then ret (.inr ())
      else (opr .len .inc).bind fun _ => mvR.bind fun _ => ret (.inl ())) () |>.bind fun _ =>
  (opr .p .inc).bind fun _ =>
  fix (S := Unit) (fun _ =>
    (opr .p (.add .p)).bind fun _ =>
    (cmpLt .p .len).bind fun lt =>
      if lt then (opr .res .inc).bind fun _ => ret (.inl ())
      else ret (.inr ())) () |>.bind fun _ =>
  (tz .res).bind fun z =>
    if z then opr .res .inc else ret ()

theorem logLog_bound_lt (n : ℕ) :
    2 * (Nat.log 2 n + 1) + 2 < 2 ^ (2 * max 1 (Nat.log 2 (Nat.log 2 n)) + 4) := by
  set x := Nat.log 2 n
  set y := Nat.log 2 x
  have hx : x < 2 ^ (y + 1) := Nat.lt_pow_succ_log_self (by decide) x
  have h1 : 1 ≤ 2 ^ (y + 1) := Nat.one_le_two_pow
  have hy : y + 3 ≤ 2 * max 1 y + 4 := by omega
  calc 2 * (x + 1) + 2 = 2 * x + 4 := by omega
    _ < 2 * 2 ^ (y + 1) + 4 * 2 ^ (y + 1) := by omega
    _ ≤ 8 * 2 ^ (y + 1) := by omega
    _ = 2 ^ (y + 4) := by rw [show y + 4 = (y + 1) + 3 from rfl, pow_add]; norm_num; ring
    _ ≤ 2 ^ (2 * max 1 y + 4) := Nat.pow_le_pow_right (by decide) (by omega)

theorem logLogFrag_run (n : ℕ) :
    ∃ c', logLogFrag.Run (bits n) (2 * (Nat.log 2 n + 1) + 2) ⟨0, fun _ => 0⟩ () c' ∧
      c'.regs .res = max 1 (Nat.log 2 (Nat.log 2 n)) := by
  set w := bits n
  set L := width n
  have hlen : w.length = L := bits_length n
  have hL : L = Nat.log 2 n + 1 := by unfold L width; rw [Nat.log2_eq_log_two]
  set N := 2 * (Nat.log 2 n + 1) + 2
  have hb0 : Bd N (fun _ : LogLogReg => 0) := fun _ => Nat.zero_le N
  have hmv0 := run_mvR w (c := ⟨0, fun _ => 0⟩) hb0 (Nat.zero_le _)
  dsimp only at hmv0
  -- Phase 1: count length of `bits n` into `.len`
  have hscan : ∀ (rem k : ℕ), k ≤ L → rem = L - k →
      (fix (S := Unit) (fun _ =>
        (rd isRightEndBool).bind fun atR =>
          if atR then ret (.inr ())
          else (opr .len .inc).bind fun _ => mvR.bind fun _ => ret (.inl ())) () :
        Frag Bool LogLogReg Unit).Run w N
        ⟨k + 1, Function.update (fun _ => 0) .len k⟩ ()
        ⟨L + 1, Function.update (fun _ => 0) .len L⟩ := by
    intro rem
    induction rem with
    | zero =>
      intro k hk hrem
      have hk_eq : k = L := by omega
      subst hk_eq
      have hbd : Bd N (Function.update (fun _ => 0) LogLogReg.len L) := hb0.update .len (by omega)
      have hsym : Tape.symbol w (L + 1) = some none := by simp [Tape.symbol, hlen]
      have hrd : (rd isRightEndBool : Frag Bool LogLogReg Bool).Run w N
          ⟨L + 1, Function.update (fun _ => 0) LogLogReg.len L⟩ true
          ⟨L + 1, Function.update (fun _ => 0) LogLogReg.len L⟩ := by
        simpa [hsym, isRightEndBool] using run_rd isRightEndBool w
          (c := ⟨L + 1, Function.update (fun _ => 0) LogLogReg.len L⟩) hbd
      refine run_fix_exit (run_bind hrd ?_)
      simp only [↓reduceIte]
      exact run_ret (Sum.inr ()) w (c := ⟨L + 1, Function.update (fun _ => 0) LogLogReg.len L⟩) hbd
    | succ rem ih =>
      intro k hk hrem
      have hlt : k < L := by omega
      have hbd : Bd N (Function.update (fun _ => 0) LogLogReg.len k) := hb0.update .len (by omega)
      have hsym : isRightEndBool (Tape.symbol w (k + 1)) = false := by
        simp only [Tape.symbol, List.getElem?_eq_getElem (by rw [hlen]; exact hlt)]
        rfl
      have hrd : (rd isRightEndBool : Frag Bool LogLogReg Bool).Run w N
          ⟨k + 1, Function.update (fun _ => 0) LogLogReg.len k⟩ false
          ⟨k + 1, Function.update (fun _ => 0) LogLogReg.len k⟩ := by
        simpa [hsym] using run_rd isRightEndBool w
          (c := ⟨k + 1, Function.update (fun _ => 0) LogLogReg.len k⟩) hbd
      have hinc : (opr LogLogReg.len .inc : Frag Bool LogLogReg Unit).Run w N
          ⟨k + 1, Function.update (fun _ => 0) LogLogReg.len k⟩ ()
          ⟨k + 1, Function.update (fun _ => 0) LogLogReg.len (k + 1)⟩ := by
        have h := run_opr LogLogReg.len .inc w
          (c := ⟨k + 1, Function.update (fun _ => 0) LogLogReg.len k⟩) hbd (by simp [Op.apply]; omega)
        simpa [Op.apply, Function.update_idem] using h
      have hmv : (mvR : Frag Bool LogLogReg Unit).Run w N
          ⟨k + 1, Function.update (fun _ => 0) LogLogReg.len (k + 1)⟩ ()
          ⟨k + 1 + 1, Function.update (fun _ => 0) LogLogReg.len (k + 1)⟩ :=
        run_mvR w (c := ⟨k + 1, Function.update (fun _ => 0) LogLogReg.len (k + 1)⟩) hinc.bd
          (by dsimp only; omega)
      refine run_fix_cont ?_ (ih (k + 1) (by omega) (by omega))
      refine run_bind hrd ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact run_bind hinc (run_bind hmv (run_ret (Sum.inl ()) w
        (c := ⟨k + 1 + 1, Function.update (fun _ => 0) LogLogReg.len (k + 1)⟩) hinc.bd))
  have hscan0 := hscan L 0 (Nat.zero_le L) (Nat.sub_zero L)
  have hupd0 : Function.update (fun _ : LogLogReg => 0) LogLogReg.len 0 = fun _ => 0 := by
    funext x; cases x <;> rfl
  rw [hupd0] at hscan0
  -- Phase 2: p := 1, double p while p < L, incrementing res
  set r1 := Function.update (fun _ : LogLogReg => 0) LogLogReg.len L
  have hp1 := run_opr LogLogReg.p .inc w (c := ⟨L + 1, r1⟩) hscan0.bd (by simp [Op.apply, r1]; omega)
  dsimp only at hp1
  set r2 := Function.update r1 LogLogReg.p 1
  have hr2_eq : Function.update r1 LogLogReg.p ((Op.inc : Op LogLogReg).apply r1 .p) = r2 := by
    simp [Op.apply, r1, r2]
  rw [hr2_eq] at hp1
  set target := Nat.log 2 (Nat.log 2 n)
  have ht_le : target ≤ Nat.log 2 n := Nat.log_le_self 2 _
  have hpow_le : 2 ^ target ≤ Nat.log 2 n ∨ Nat.log 2 n = 0 := by
    by_cases h0 : Nat.log 2 n = 0
    · exact Or.inr h0
    · exact Or.inl (Nat.pow_log_le_self 2 h0)
  have hpow_gt : Nat.log 2 n < 2 ^ (target + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hdoub : ∀ (rem d : ℕ) (rd_r : LogLogReg → ℕ),
      d ≤ target → rem = target - d →
      Bd N rd_r → rd_r .len = L → rd_r .p = 2 ^ d → rd_r .res = d →
      ∃ r3, (fix (S := Unit) (fun _ =>
        (opr .p (.add .p)).bind fun _ =>
        (cmpLt .p .len).bind fun lt =>
          if lt then (opr .res .inc).bind fun _ => ret (.inl ())
          else ret (.inr ())) () : Frag Bool LogLogReg Unit).Run w N ⟨L + 1, rd_r⟩ () ⟨L + 1, r3⟩ ∧
        r3 .res = target := by
    intro rem
    induction rem with
    | zero =>
      intro d rd_r hd hrem hbd hlen_r hp_r hres_r
      have hd_eq : d = target := by omega
      have h2p : 2 ^ d + 2 ^ d ≤ N := by
        rcases hpow_le with hle | h0
        · rw [hd_eq]; omega
        · have ht0 : target = 0 := by simp [target, h0]
          rw [hd_eq, ht0]; omega
      have hadd := run_opr LogLogReg.p (.add LogLogReg.p) w (c := ⟨L + 1, rd_r⟩) hbd
        (by simp [Op.apply, hp_r]; exact h2p)
      dsimp only at hadd
      have hadd' : (opr LogLogReg.p (.add LogLogReg.p) : Frag Bool LogLogReg Unit).Run w N
          ⟨L + 1, rd_r⟩ () ⟨L + 1, Function.update rd_r .p (2 ^ d + 2 ^ d)⟩ := by
        simpa [Op.apply, hp_r] using hadd
      have hlt := run_cmpLt LogLogReg.p LogLogReg.len w (c := ⟨L + 1, _⟩) hadd'.bd
      dsimp only at hlt
      have hnotlt : ¬ (2 ^ d + 2 ^ d < L) := by
        have hpow2 : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by rw [pow_succ]; omega
        rw [hpow2, hd_eq, hL]; omega
      simp only [Function.update_self, Function.update_of_ne
        (by decide : LogLogReg.len ≠ .p), hlen_r, decide_eq_false hnotlt] at hlt
      refine ⟨Function.update rd_r .p (2 ^ d + 2 ^ d), ?_, by simp [hres_r, hd_eq]⟩
      refine run_fix_exit (run_bind hadd' (run_bind hlt ?_))
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact run_ret (Sum.inr ()) w (c := ⟨L + 1, _⟩) hadd'.bd
    | succ rem ih =>
      intro d rd_r hd hrem hbd hlen_r hp_r hres_r
      have hd_lt : d < target := by omega
      have hle_t : 2 ^ (d + 1) ≤ 2 ^ target := Nat.pow_le_pow_right (by decide) hd_lt
      have hlog_pos : 0 < Nat.log 2 n := by
        by_contra h0
        have : Nat.log 2 n = 0 := by omega
        have : target = 0 := by simp [target, this]
        omega
      have hpow_le' : 2 ^ target ≤ Nat.log 2 n := Nat.pow_log_le_self 2 (by omega)
      have hpow2 : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by rw [pow_succ]; omega
      have h2p : 2 ^ d + 2 ^ d ≤ N := by omega
      have hadd := run_opr LogLogReg.p (.add LogLogReg.p) w (c := ⟨L + 1, rd_r⟩) hbd
        (by simp [Op.apply, hp_r]; exact h2p)
      dsimp only at hadd
      have hadd' : (opr LogLogReg.p (.add LogLogReg.p) : Frag Bool LogLogReg Unit).Run w N
          ⟨L + 1, rd_r⟩ () ⟨L + 1, Function.update rd_r .p (2 ^ d + 2 ^ d)⟩ := by
        simpa [Op.apply, hp_r] using hadd
      have hlt := run_cmpLt LogLogReg.p LogLogReg.len w (c := ⟨L + 1, _⟩) hadd'.bd
      dsimp only at hlt
      have hislt : 2 ^ d + 2 ^ d < L := by omega
      simp only [Function.update_self, Function.update_of_ne
        (by decide : LogLogReg.len ≠ .p), hlen_r, decide_eq_true hislt] at hlt
      have hinc := run_opr LogLogReg.res .inc w (c := ⟨L + 1, _⟩) hadd'.bd
        (by simp [Op.apply, hres_r]; omega)
      dsimp only at hinc
      obtain ⟨r3, hrest, hr3⟩ := ih (d + 1) _ (by omega) (by omega) hinc.bd
        (by simp [hlen_r])
        (by dsimp only; rw [Function.update_of_ne (by decide), Function.update_self, hpow2])
        (by simp [Op.apply, hres_r])
      refine ⟨r3, ?_, hr3⟩
      refine run_fix_cont ?_ hrest
      refine run_bind hadd' (run_bind hlt ?_)
      simp only [↓reduceIte]
      exact run_bind hinc (run_ret (Sum.inl ()) w (c := ⟨L + 1, _⟩) hinc.bd)
  obtain ⟨r3, hdoub_run, hr3⟩ := hdoub target 0 r2 (Nat.zero_le _) (Nat.sub_zero _) hp1.bd
    (by simp [r2, r1]) (by simp [r2]) (by simp [r2, r1])
  -- Phase 3: max 1 res
  have htz := run_tz LogLogReg.res w (c := ⟨L + 1, r3⟩) hdoub_run.bd
  dsimp only at htz
  by_cases h0 : target = 0
  · simp only [hr3, h0, decide_true] at htz
    have hinc := run_opr LogLogReg.res .inc w (c := ⟨L + 1, r3⟩) hdoub_run.bd
      (by simp [Op.apply, hr3, h0]; omega)
    dsimp only at hinc
    refine ⟨_, run_bind hmv0 (run_bind hscan0 (run_bind hp1 (run_bind hdoub_run
      (run_bind htz (by simp only [↓reduceIte]; exact hinc))))), ?_⟩
    simp [Op.apply, hr3, h0]
  · simp only [hr3, h0, decide_false] at htz
    refine ⟨⟨L + 1, r3⟩, run_bind hmv0 (run_bind hscan0 (run_bind hp1 (run_bind hdoub_run
      (run_bind htz (by
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact run_ret () w (c := ⟨L + 1, r3⟩) hdoub_run.bd))))), ?_⟩
    change r3 .res = max 1 target
    rw [hr3]; omega

/-- Concrete `BinaryTransducer` for `fun n => max 1 (Nat.log 2 (Nat.log 2 n))`. -/
def logLogTransducer : BinaryTransducer (fun n => max 1 (Nat.log 2 (Nat.log 2 n))) where
  ι := LogLogReg
  fin := inferInstance
  dec := inferInstance
  out := .res
  frag := logLogFrag
  A := 2
  B := 4
  N := fun n => 2 * (Nat.log 2 n + 1) + 2
  bound_lt := logLog_bound_lt
  run_spec := fun n _ => logLogFrag_run n

/-! ## Palindrome and padding checker on `Prod.snd` -/

/-- Registers for computing `ℓ`, `2 ^ ℓ`, and checking the lower-track palindrome
and trailing padding. -/
inductive PalReg where
  | logN
  | sVal
  | cs
  | ell
  | palLen
  | leftIdx
  | rightIdx
  | cnt
  deriving DecidableEq

instance : Fintype PalReg :=
  ⟨{.logN, .sVal, .cs, .ell, .palLen, .leftIdx, .rightIdx, .cnt}, by
    intro x; cases x <;> simp⟩

/-- Add `src` into `dst` exactly `c` times. -/
def addConstMul [DecidableEq ι] (dst src : ι) : ℕ → Frag α ι Unit
  | 0 => ret ()
  | c + 1 => (opr dst (.add src)).bind fun _ => addConstMul dst src c

theorem run_addConstMul [DecidableEq ι] {dst src : ι} (hne : dst ≠ src) (c : ℕ) (w : List α)
    {N : ℕ} {cf : FConf ι} (b : Bd N cf.regs) (hN : cf.regs dst + c * cf.regs src ≤ N) :
    (addConstMul dst src c : Frag α ι Unit).Run w N cf ()
      ⟨cf.pos, Function.update cf.regs dst (cf.regs dst + c * cf.regs src)⟩ := by
  induction c generalizing cf with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero]
    have hupd : Function.update cf.regs dst (cf.regs dst) = cf.regs := Function.update_eq_self _ _
    rw [hupd]
    exact run_ret () w b
  | succ c ih =>
    have hadd := run_opr dst (.add src) w b (by simp [Op.apply]; nlinarith)
    have hrest := ih (cf := ⟨cf.pos, Function.update cf.regs dst (cf.regs dst + cf.regs src)⟩)
      hadd.bd (by simp [Function.update_of_ne hne.symm]; nlinarith)
    have hupd : Function.update (Function.update cf.regs dst (cf.regs dst + cf.regs src)) dst
        ((Function.update cf.regs dst (cf.regs dst + cf.regs src)) dst +
          c * (Function.update cf.regs dst (cf.regs dst + cf.regs src)) src) =
        Function.update cf.regs dst (cf.regs dst + (c + 1) * cf.regs src) := by
      funext i
      by_cases hi : i = dst
      · subst hi; simp [Function.update_of_ne hne.symm]; ring
      · simp [hi]
    rw [hupd] at hrest
    exact run_bind hadd hrest

def readSnd : Cell Sym → Option (Option Bool)
  | some (some (_, b)) => some b
  | _ => none

def isEndOrSndNone : Cell Sym → Option Bool
  | some none => some true
  | some (some (_, none)) => some false
  | _ => none

/-- Given `logN = Nat.log 2 w.length` and `sVal = s w.length`, compute
`palLen = 2 ^ ell s C w.length`, rewind to `pos = 0`, verify that the first
`palLen` symbols on `Prod.snd` form a binary palindrome, and verify that all
remaining symbols on `Prod.snd` are `none`. -/
def checkPalAndPad (C : ℕ) : Frag Sym PalReg Bool :=
  (opr .cs .zero).bind fun _ =>
  (addConstMul .cs .sVal C).bind fun _ =>
  (cmpLt .logN .cs).bind fun lt =>
    (if lt then opr .ell (.copy .logN) else opr .ell (.copy .cs)).bind fun _ =>
  (opr .palLen .zero).bind fun _ =>
  (opr .palLen .inc).bind fun _ =>
  (opr .cnt (.copy .ell)).bind fun _ =>
  fix (S := Unit) (fun _ =>
    (tz .cnt).bind fun z =>
      if z then ret (.inr ())
      else (opr .palLen (.add .palLen)).bind fun _ =>
           (opr .cnt .dec).bind fun _ => ret (.inl ())) () |>.bind fun _ =>
  rewind.bind fun _ =>
  (opr .leftIdx .zero).bind fun _ =>
  (opr .rightIdx (.copy .palLen)).bind fun _ =>
  (opr .rightIdx .dec).bind fun _ =>
  fix (S := Unit) (fun _ =>
    (cmpLt .leftIdx .palLen).bind fun lt =>
      if !lt then ret (.inr true)
      else
        mvR.bind fun _ =>
        (mvRBy .leftIdx .cnt).bind fun _ =>
        (rd readSnd).bind fun b1 =>
          match b1 with
          | some (some x1) =>
            mvL.bind fun _ =>
            (mvLBy .leftIdx .cnt).bind fun _ =>
            mvR.bind fun _ =>
            (mvRBy .rightIdx .cnt).bind fun _ =>
            (rd readSnd).bind fun b2 =>
              match b2 with
              | some (some x2) =>
                mvL.bind fun _ =>
                (mvLBy .rightIdx .cnt).bind fun _ =>
                  if x1 == x2 then
                    (opr .leftIdx .inc).bind fun _ =>
                    (opr .rightIdx .dec).bind fun _ =>
                    ret (.inl ())
                  else ret (.inr false)
              | _ => ret (.inr false)
          | _ => ret (.inr false)) () |>.bind fun okPal =>
    if !okPal then ret false
    else
      mvR.bind fun _ =>
      (mvRBy .palLen .cnt).bind fun _ =>
      fix (S := Unit) (fun _ =>
        (rd isEndOrSndNone).bind fun s =>
          match s with
          | some true => ret (.inr true)
          | some false => mvR.bind fun _ => ret (.inl ())
          | none => ret (.inr false)) ()

theorem pal_pad_iff (w : List Sym) {P : ℕ} (hP : P ≤ w.length) :
    (∃ x : List Bool, x.length = P ∧ x.reverse = x ∧
      w.map Prod.snd = x.map some ++ List.replicate (w.length - x.length) none) ↔
    (∀ i (hi : i < P), ∃ b : Bool, (w[i]'(by omega)).2 = some b ∧
      (w[i]'(by omega)).2 = (w[P - 1 - i]'(by omega)).2) ∧
    (∀ i (_ : P ≤ i) (hlt : i < w.length), (w[i]'hlt).2 = none) := by
  constructor
  · rintro ⟨x, hlen, hrev, hmap⟩
    constructor
    · intro i hi
      have hget1 : (w[i]'(by omega)).2 = some (x[i]'(by omega)) := by
        have h := congrArg (fun l => l[i]?) hmap
        rw [List.getElem?_map, List.getElem?_eq_getElem (by omega),
          List.getElem?_append_left (by simp [hlen]; exact hi),
          List.getElem?_map, List.getElem?_eq_getElem (by omega)] at h
        exact Option.some.inj h
      have hget2 : (w[P - 1 - i]'(by omega)).2 = some (x[P - 1 - i]'(by omega)) := by
        have h := congrArg (fun l => l[P - 1 - i]?) hmap
        rw [List.getElem?_map, List.getElem?_eq_getElem (by omega),
          List.getElem?_append_left (by simp [hlen]; omega),
          List.getElem?_map, List.getElem?_eq_getElem (by omega)] at h
        exact Option.some.inj h
      have hsym : x[P - 1 - i]'(by omega) = x[i]'(by omega) := by
        have hr := congrArg (fun l => l[i]?) hrev
        rw [List.getElem?_eq_getElem (by simp [hlen]; exact hi),
          List.getElem?_eq_getElem (by omega), List.getElem_reverse] at hr
        have hsub : x.length - 1 - i = P - 1 - i := by omega
        simpa [hsub] using Option.some.inj hr
      exact ⟨x[i]'(by omega), hget1, by rw [hget1, hget2, hsym]⟩
    · intro i hi hlt
      have h := congrArg (fun l => l[i]?) hmap
      rw [List.getElem?_map, List.getElem?_eq_getElem hlt,
        List.getElem?_append_right (by simp [hlen]; exact hi)] at h
      simp only [List.length_map, hlen] at h
      have hsub : i - P < w.length - P := by omega
      simp [hsub] at h
      exact h
  · rintro ⟨hpal, hpad⟩
    let x : List Bool := List.ofFn fun i : Fin P => (w[i.val]'(by omega)).2.getD false
    have hxlen : x.length = P := by simp [x]
    have hxget : ∀ i (hi : i < P), some (x[i]'(by omega)) = (w[i]'(by omega)).2 := by
      intro i hi
      obtain ⟨b, hb, _⟩ := hpal i hi
      simp [x, hb]
    have hxrev : x.reverse = x := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      have hi : i < P := by simpa [hxlen] using hi2
      rw [List.getElem_reverse]
      have h1 := hxget (P - 1 - i) (by omega)
      have h2 := hxget i hi
      obtain ⟨_, _, heq⟩ := hpal i hi
      have hsub : x.length - 1 - i = P - 1 - i := by omega
      simp only [hsub]
      exact Option.some.inj (h1.trans (heq.symm.trans h2.symm))
    refine ⟨x, hxlen, hxrev, ?_⟩
    refine List.ext_getElem (by simp [hxlen]; omega) fun i hi1 hi2 => ?_
    have hilt : i < w.length := by simpa using hi1
    rw [List.getElem_map]
    by_cases hiP : i < P
    · rw [List.getElem_append_left (by simp [hxlen]; exact hiP), List.getElem_map]
      exact (hxget i hiP).symm
    · rw [List.getElem_append_right (by simp [hxlen]; omega), List.getElem_replicate]
      exact hpad i (by omega) hilt

theorem run_checkPalAndPad (C : ℕ) (w : List Sym) {N pos sVal : ℕ} {r : PalReg → ℕ}
    (hwpos : 1 ≤ w.length) (hbr : Bd N r)
    (hlog : r .logN = Nat.log 2 w.length) (hs : r .sVal = sVal)
    (hN1 : C * sVal ≤ N) (hN2 : 2 ^ min (Nat.log 2 w.length) (C * sVal) ≤ N) :
    ∃ (ok : Bool) (c' : FConf PalReg),
      (checkPalAndPad C).Run w N ⟨pos, r⟩ ok c' ∧
      (ok = true ↔ ∃ x : List Bool, x.length = 2 ^ min (Nat.log 2 w.length) (C * sVal) ∧
        x.reverse = x ∧ w.map Prod.snd = x.map some ++ List.replicate (w.length - x.length) none) := by
  set L := min (Nat.log 2 w.length) (C * sVal)
  set P := 2 ^ L
  have hPpos : 1 ≤ P := Nat.one_le_two_pow
  have hPle : P ≤ w.length := by
    have h1 : P ≤ 2 ^ Nat.log 2 w.length := Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _)
    exact h1.trans (Nat.pow_log_le_self 2 (by omega))
  -- Step 1: cs := C * sVal
  have hcs0 := run_opr PalReg.cs .zero w (c := ⟨pos, r⟩) hbr (Nat.zero_le N)
  dsimp only at hcs0
  have hcs := run_addConstMul (dst := PalReg.cs) (src := PalReg.sVal) (by decide) C w
    (cf := ⟨pos, _⟩) hcs0.bd (by simp [Op.apply, hs]; exact hN1)
  dsimp only at hcs
  set r1 := Function.update (Function.update r .cs 0) .cs (0 + C * r .sVal)
  have hcs' : (addConstMul PalReg.cs PalReg.sVal C).Run w N
      ⟨pos, Function.update r .cs 0⟩ () ⟨pos, r1⟩ := by
    simpa [Op.apply, r1] using hcs
  have hr1_cs : r1 .cs = C * sVal := by simp [r1, hs]
  have hr1_log : r1 .logN = Nat.log 2 w.length := by simp [r1, hlog]
  -- Step 2: ell := min logN cs
  have hlt := run_cmpLt PalReg.logN PalReg.cs w (c := ⟨pos, r1⟩) hcs'.bd
  dsimp only at hlt
  simp only [hr1_log, hr1_cs] at hlt
  have hell_run : ∃ r2,
      (if decide (Nat.log 2 w.length < C * sVal) then
        opr PalReg.ell (.copy .logN) else opr PalReg.ell (.copy .cs)).Run w N ⟨pos, r1⟩ ()
        ⟨pos, r2⟩ ∧ r2 .ell = L := by
    by_cases h : Nat.log 2 w.length < C * sVal
    · simp only [decide_eq_true h, ↓reduceIte]
      have hcp := run_opr PalReg.ell (.copy PalReg.logN) w (c := ⟨pos, r1⟩) hcs'.bd
        (by simpa [Op.apply] using hcs'.bd .logN)
      dsimp only at hcp
      exact ⟨_, hcp, by simp [Op.apply, hr1_log, L]; omega⟩
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      have hcp := run_opr PalReg.ell (.copy PalReg.cs) w (c := ⟨pos, r1⟩) hcs'.bd
        (by simpa [Op.apply] using hcs'.bd .cs)
      dsimp only at hcp
      exact ⟨_, hcp, by simp [Op.apply, hr1_cs, L]; omega⟩
  obtain ⟨r2, hell, hr2_ell⟩ := hell_run
  -- Step 3: palLen := 2 ^ ell
  have hp0 := run_opr PalReg.palLen .zero w (c := ⟨pos, r2⟩) hell.bd (Nat.zero_le N)
  dsimp only at hp0
  have hp1 := run_opr PalReg.palLen .inc w (c := ⟨pos, _⟩) hp0.bd (by simp [Op.apply]; omega)
  dsimp only at hp1
  have hcnt := run_opr PalReg.cnt (.copy PalReg.ell) w (c := ⟨pos, _⟩) hp1.bd
    (by simpa [Op.apply] using hp1.bd .ell)
  dsimp only at hcnt
  have hpow_loop : ∀ (k d : ℕ) (rk : PalReg → ℕ),
      k + d = L → Bd N rk → rk .palLen = 2 ^ d → rk .cnt = k →
      ∃ r3, (fix (S := Unit) (fun _ =>
        (tz .cnt).bind fun z =>
          if z then ret (.inr ())
          else (opr .palLen (.add .palLen)).bind fun _ =>
               (opr .cnt .dec).bind fun _ => ret (.inl ())) () : Frag Sym PalReg Unit).Run
          w N ⟨pos, rk⟩ () ⟨pos, r3⟩ ∧ r3 .palLen = P := by
    intro k
    induction k with
    | zero =>
      intro d rk hd hbk hpl hck
      have hd_eq : d = L := by omega
      have htz : (tz PalReg.cnt : Frag Sym PalReg Bool).Run w N ⟨pos, rk⟩ true ⟨pos, rk⟩ := by
        simpa [hck] using run_tz PalReg.cnt w (c := ⟨pos, rk⟩) hbk
      refine ⟨rk, ?_, by rw [hpl, hd_eq]⟩
      refine run_fix_exit (run_bind htz ?_)
      simp only [↓reduceIte]
      exact run_ret (Sum.inr ()) w (c := ⟨pos, rk⟩) hbk
    | succ k ih =>
      intro d rk hd hbk hpl hck
      have htz : (tz PalReg.cnt : Frag Sym PalReg Bool).Run w N ⟨pos, rk⟩ false ⟨pos, rk⟩ := by
        simpa [hck] using run_tz PalReg.cnt w (c := ⟨pos, rk⟩) hbk
      have h2d : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by rw [pow_succ]; omega
      have h2le : 2 ^ (d + 1) ≤ P := Nat.pow_le_pow_right (by decide) (by omega)
      have hadd := run_opr PalReg.palLen (.add PalReg.palLen) w (c := ⟨pos, rk⟩) hbk
        (by simp [Op.apply, hpl]; omega)
      dsimp only at hadd
      have hdec := run_opr PalReg.cnt .dec w (c := ⟨pos, _⟩) hadd.bd
        (by simp [Op.apply, hck]; omega)
      dsimp only at hdec
      obtain ⟨r3, hrest, hr3⟩ := ih (d + 1) _ (by omega) hdec.bd
        (by simp [Op.apply, hpl, h2d]) (by simp [Op.apply, hck])
      refine ⟨r3, ?_, hr3⟩
      refine run_fix_cont ?_ hrest
      refine run_bind htz ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact run_bind hadd (run_bind hdec (run_ret (Sum.inl ()) w (c := ⟨pos, _⟩) hdec.bd))
  obtain ⟨r3, hpow, hr3_pal⟩ := hpow_loop L 0 _ (Nat.add_zero L) hcnt.bd (by simp [Op.apply])
    (by simp [Op.apply, hr2_ell])
  -- Step 4: rewind, init leftIdx = 0, rightIdx = P - 1
  have hrew := run_rewind w (c := ⟨pos, r3⟩) hpow.bd
  dsimp only at hrew
  have hl0 := run_opr PalReg.leftIdx .zero w (c := ⟨0, r3⟩) hrew.bd (Nat.zero_le N)
  dsimp only at hl0
  have hr0 := run_opr PalReg.rightIdx (.copy PalReg.palLen) w (c := ⟨0, _⟩) hl0.bd
    (by simpa [Op.apply] using hl0.bd .palLen)
  dsimp only at hr0
  have hrd := run_opr PalReg.rightIdx .dec w (c := ⟨0, _⟩) hr0.bd
    (by simp [Op.apply, hr3_pal]; omega)
  dsimp only at hrd
  -- Step 5: palindrome loop
  have hpal_loop : ∀ (rem i : ℕ) (ri : PalReg → ℕ),
      i ≤ P → rem = P - i → Bd N ri →
      ri .palLen = P → ri .leftIdx = i → (i < P → ri .rightIdx = P - 1 - i) →
      ∃ (ok : Bool) (c1 : FConf PalReg),
        (fix (S := Unit) (fun _ =>
          (cmpLt .leftIdx .palLen).bind fun lt =>
            if !lt then ret (.inr true)
            else
              mvR.bind fun _ =>
              (mvRBy .leftIdx .cnt).bind fun _ =>
              (rd readSnd).bind fun b1 =>
                match b1 with
                | some (some x1) =>
                  mvL.bind fun _ =>
                  (mvLBy .leftIdx .cnt).bind fun _ =>
                  mvR.bind fun _ =>
                  (mvRBy .rightIdx .cnt).bind fun _ =>
                  (rd readSnd).bind fun b2 =>
                    match b2 with
                    | some (some x2) =>
                      mvL.bind fun _ =>
                      (mvLBy .rightIdx .cnt).bind fun _ =>
                        if x1 == x2 then
                          (opr .leftIdx .inc).bind fun _ =>
                          (opr .rightIdx .dec).bind fun _ =>
                          ret (.inl ())
                        else ret (.inr false)
                    | _ => ret (.inr false)
                | _ => ret (.inr false)) () : Frag Sym PalReg Bool).Run w N ⟨0, ri⟩ ok c1 ∧
        (ok = true ↔ ∀ t (ht1 : i ≤ t) (ht2 : t < P), ∃ b : Bool,
          (w[t]'(by omega)).2 = some b ∧ (w[t]'(by omega)).2 = (w[P - 1 - t]'(by omega)).2) ∧
        (ok = true → c1.pos = 0 ∧ c1.regs .palLen = P) := by
    intro rem
    induction rem with
    | zero =>
      intro i ri hi hrem hbi hpl hli _
      have hi_eq : i = P := by omega
      have hcmp : (cmpLt PalReg.leftIdx PalReg.palLen : Frag Sym PalReg Bool).Run w N ⟨0, ri⟩
          false ⟨0, ri⟩ := by
        simpa [hli, hpl, hi_eq] using run_cmpLt PalReg.leftIdx PalReg.palLen w (c := ⟨0, ri⟩) hbi
      refine ⟨true, ⟨0, ri⟩, ?_, ?_, fun _ => ⟨rfl, hpl⟩⟩
      · refine run_fix_exit (run_bind hcmp ?_)
        simp only [Bool.not_false, ↓reduceIte]
        exact run_ret (Sum.inr true) w (c := ⟨0, ri⟩) hbi
      · simp only [true_iff]
        intro t ht1 ht2; omega
    | succ rem ih =>
      intro i ri hi hrem hbi hpl hli hri
      have hilt : i < P := by omega
      have hri_eq : ri .rightIdx = P - 1 - i := hri hilt
      have hcmp : (cmpLt PalReg.leftIdx PalReg.palLen : Frag Sym PalReg Bool).Run w N ⟨0, ri⟩
          true ⟨0, ri⟩ := by
        simpa [hli, hpl, hilt] using run_cmpLt PalReg.leftIdx PalReg.palLen w (c := ⟨0, ri⟩) hbi
      have hmR1 := run_mvR w (c := ⟨0, ri⟩) hbi (Nat.zero_le _)
      dsimp only at hmR1
      have hmR2 := run_mvRBy (r := PalReg.leftIdx) (cnt := PalReg.cnt) (by decide) w
        (c := ⟨1, ri⟩) hbi (by dsimp only; rw [hli]; omega)
      dsimp only at hmR2
      rw [hli] at hmR2
      set ra := Function.update ri .cnt 0
      have hsym1 : readSnd (Tape.symbol w (1 + i)) = some (w[i]'(by omega)).2 := by
        have hpos1 : 1 + i = i + 1 := by omega
        rw [hpos1]
        simp only [Tape.symbol, List.getElem?_eq_getElem (by omega : i < w.length)]
        rfl
      have hrd1 : (rd readSnd : Frag Sym PalReg (Option (Option Bool))).Run w N ⟨1 + i, ra⟩
          (some (w[i]'(by omega)).2) ⟨1 + i, ra⟩ := by
        simpa [hsym1] using run_rd readSnd w (c := ⟨1 + i, ra⟩) hmR2.bd
      cases hb1 : (w[i]'(by omega)).2 with
      | none =>
        rw [hb1] at hrd1
        refine ⟨false, ⟨1 + i, ra⟩, ?_, ?_, by simp⟩
        · refine run_fix_exit (run_bind hcmp ?_)
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact run_bind hmR1 (run_bind hmR2 (run_bind hrd1 (run_ret (Sum.inr false) w
            (c := ⟨1 + i, ra⟩) hmR2.bd)))
        · simp only [Bool.false_eq_true, false_iff, not_forall]
          exact ⟨i, le_rfl, hilt, fun ⟨b, hb, _⟩ => by rw [hb1] at hb; cases hb⟩
      | some x1 =>
        rw [hb1] at hrd1
        have hmL1 := run_mvL w (c := ⟨1 + i, ra⟩) hmR2.bd
        dsimp only at hmL1
        have hmL2 := run_mvLBy (r := PalReg.leftIdx) (cnt := PalReg.cnt) (by decide) w
          (c := ⟨1 + i - 1, ra⟩) hmR2.bd
        dsimp only at hmL2
        have hra_li : ra .leftIdx = i := by simp [ra, hli]
        have hra_ri : ra .rightIdx = P - 1 - i := by simp [ra, hri_eq]
        rw [hra_li, Function.update_idem, show 1 + i - 1 - i = 0 by omega] at hmL2
        have hmR3 := run_mvR w (c := ⟨0, ra⟩) hmR2.bd (Nat.zero_le _)
        dsimp only at hmR3
        have hmR4 := run_mvRBy (r := PalReg.rightIdx) (cnt := PalReg.cnt) (by decide) w
          (c := ⟨1, ra⟩) hmR2.bd (by dsimp only; rw [hra_ri]; omega)
        dsimp only at hmR4
        rw [hra_ri, Function.update_idem] at hmR4
        have hsym2 : readSnd (Tape.symbol w (1 + (P - 1 - i))) =
            some (w[P - 1 - i]'(by omega)).2 := by
          have hpos2 : 1 + (P - 1 - i) = (P - 1 - i) + 1 := by omega
          rw [hpos2]
          simp only [Tape.symbol, List.getElem?_eq_getElem (by omega : P - 1 - i < w.length)]
          rfl
        have hrd2 : (rd readSnd : Frag Sym PalReg (Option (Option Bool))).Run w N
            ⟨1 + (P - 1 - i), ra⟩ (some (w[P - 1 - i]'(by omega)).2) ⟨1 + (P - 1 - i), ra⟩ := by
          simpa [hsym2] using run_rd readSnd w (c := ⟨1 + (P - 1 - i), ra⟩) hmR2.bd
        cases hb2 : (w[P - 1 - i]'(by omega)).2 with
        | none =>
          rw [hb2] at hrd2
          refine ⟨false, ⟨1 + (P - 1 - i), ra⟩, ?_, ?_, by simp⟩
          · refine run_fix_exit (run_bind hcmp ?_)
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact run_bind hmR1 (run_bind hmR2 (run_bind hrd1 (run_bind hmL1 (run_bind hmL2
              (run_bind hmR3 (run_bind hmR4 (run_bind hrd2 (run_ret (Sum.inr false) w
                (c := ⟨1 + (P - 1 - i), ra⟩) hmR2.bd))))))))
          · simp only [Bool.false_eq_true, false_iff, not_forall]
            exact ⟨i, le_rfl, hilt, fun ⟨b, _, heq⟩ => by rw [hb1, hb2] at heq; cases heq⟩
        | some x2 =>
          rw [hb2] at hrd2
          have hmL3 := run_mvL w (c := ⟨1 + (P - 1 - i), ra⟩) hmR2.bd
          dsimp only at hmL3
          have hmL4 := run_mvLBy (r := PalReg.rightIdx) (cnt := PalReg.cnt) (by decide) w
            (c := ⟨1 + (P - 1 - i) - 1, ra⟩) hmR2.bd
          dsimp only at hmL4
          rw [hra_ri, Function.update_idem, show 1 + (P - 1 - i) - 1 - (P - 1 - i) = 0 by omega] at hmL4
          by_cases hx : x1 = x2
          · have hbeq : (x1 == x2) = true := beq_iff_eq.mpr hx
            have hincL := run_opr PalReg.leftIdx .inc w (c := ⟨0, ra⟩) hmR2.bd
              (by simp [Op.apply, hra_li]; omega)
            dsimp only at hincL
            have hdecR := run_opr PalReg.rightIdx .dec w (c := ⟨0, _⟩) hincL.bd
              (by simp [Op.apply, hra_ri]; omega)
            dsimp only at hdecR
            obtain ⟨ok, c1, hrest, hiff, hc1⟩ := ih (i + 1) _ (by omega) (by omega) hdecR.bd
              (by simp [ra, hpl]) (by simp [Op.apply, hra_li])
              (fun _ => by simp [Op.apply, hra_ri]; omega)
            refine ⟨ok, c1, ?_, ?_, hc1⟩
            · refine run_fix_cont ?_ hrest
              refine run_bind hcmp ?_
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              refine run_bind hmR1 (run_bind hmR2 (run_bind hrd1 (run_bind hmL1 (run_bind hmL2
                (run_bind hmR3 (run_bind hmR4 (run_bind hrd2 (run_bind hmL3 (run_bind hmL4 ?_)))))))))
              simp only [hbeq, ↓reduceIte]
              exact run_bind hincL (run_bind hdecR (run_ret (Sum.inl ()) w (c := ⟨0, _⟩) hdecR.bd))
            · rw [hiff]
              constructor
              · intro hall t ht1 ht2
                by_cases ht : t = i
                · subst ht; exact ⟨x1, hb1, by rw [hb1, hb2, hx]⟩
                · exact hall t (by omega) ht2
              · intro hall t ht1 ht2
                exact hall t (by omega) ht2
          · have hbeq : (x1 == x2) = false := beq_false_of_ne hx
            refine ⟨false, ⟨0, ra⟩, ?_, ?_, by simp⟩
            · refine run_fix_exit (run_bind hcmp ?_)
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              refine run_bind hmR1 (run_bind hmR2 (run_bind hrd1 (run_bind hmL1 (run_bind hmL2
                (run_bind hmR3 (run_bind hmR4 (run_bind hrd2 (run_bind hmL3 (run_bind hmL4 ?_)))))))))
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
              exact run_ret (Sum.inr false) w (c := ⟨0, ra⟩) hmR2.bd
            · simp only [Bool.false_eq_true, false_iff, not_forall]
              exact ⟨i, le_rfl, hilt, fun ⟨_, _, heq⟩ => by
                rw [hb1, hb2] at heq; exact hx (Option.some.inj heq)⟩
  obtain ⟨okPal, c1, hpal_run, hpal_iff, hc1_eq⟩ := hpal_loop P 0 _ (Nat.zero_le P) (Nat.sub_zero P)
    hrd.bd (by simp [hr3_pal]) (by simp [Op.apply]) (fun _ => by simp [Op.apply, hr3_pal])
  -- Prefix run up through palindrome check
  have hcs0' : (opr PalReg.cs .zero : Frag Sym PalReg Unit).Run w N ⟨pos, r⟩ ()
      ⟨pos, Function.update r .cs 0⟩ := by simpa [Op.apply] using hcs0
  cases okPal with
  | false =>
    refine ⟨false, c1, ?_, ?_⟩
    · refine run_bind hcs0' (run_bind hcs' (run_bind hlt ?_))
      refine run_bind hell (run_bind hp0 (run_bind hp1 (run_bind hcnt (run_bind hpow
        (run_bind hrew (run_bind hl0 (run_bind hr0 (run_bind hrd (run_bind hpal_run ?_)))))))))
      simp only [Bool.not_false, ↓reduceIte]
      exact run_ret false w (c := c1) hpal_run.bd
    · rw [pal_pad_iff w hPle]
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro hpal _
      have : true = false := (hpal_iff.mpr fun t _ ht2 => hpal t ht2).symm
      cases this
  | true =>
    obtain ⟨hc1_pos, hc1_pal⟩ := hc1_eq rfl
    have hpal_ok : ∀ t (ht : t < P), ∃ b : Bool,
        (w[t]'(by omega)).2 = some b ∧ (w[t]'(by omega)).2 = (w[P - 1 - t]'(by omega)).2 :=
      fun t ht => hpal_iff.mp rfl t (Nat.zero_le t) ht
    have hmR1 := run_mvR w (c := c1) hpal_run.bd (by rw [hc1_pos]; exact Nat.zero_le _)
    rw [hc1_pos] at hmR1
    have hmR2 := run_mvRBy (r := PalReg.palLen) (cnt := PalReg.cnt) (by decide) w
      (c := ⟨1, c1.regs⟩) hpal_run.bd (by dsimp only; rw [hc1_pal]; omega)
    dsimp only at hmR2
    rw [hc1_pal] at hmR2
    set rp := Function.update c1.regs .cnt 0
    -- Step 6: trailing padding loop on indices `P .. w.length - 1`
    have hpad_loop : ∀ (rem i : ℕ), P ≤ i → i ≤ w.length → rem = w.length - i →
        ∃ (ok : Bool) (c2 : FConf PalReg),
          (fix (S := Unit) (fun _ =>
            (rd isEndOrSndNone).bind fun s =>
              match s with
              | some true => ret (.inr true)
              | some false => mvR.bind fun _ => ret (.inl ())
              | none => ret (.inr false)) () : Frag Sym PalReg Bool).Run w N ⟨i + 1, rp⟩ ok c2 ∧
          (ok = true ↔ ∀ t (ht1 : i ≤ t) (ht2 : t < w.length), (w[t]'ht2).2 = none) := by
      intro rem
      induction rem with
      | zero =>
        intro i hi1 hi2 hrem
        have hi_eq : i = w.length := by omega
        have hsym : Tape.symbol w (i + 1) = some none := by rw [hi_eq]; simp [Tape.symbol]
        have hrd : (rd isEndOrSndNone : Frag Sym PalReg (Option Bool)).Run w N ⟨i + 1, rp⟩
            (some true) ⟨i + 1, rp⟩ := by
          simpa [hsym, isEndOrSndNone] using run_rd isEndOrSndNone w (c := ⟨i + 1, rp⟩) hmR2.bd
        refine ⟨true, ⟨i + 1, rp⟩, run_fix_exit (run_bind hrd (run_ret (Sum.inr true) w
          (c := ⟨i + 1, rp⟩) hmR2.bd)), ?_⟩
        simp only [true_iff]
        intro t ht1 ht2; omega
      | succ rem ih =>
        intro i hi1 hi2 hrem
        have hilt : i < w.length := by omega
        cases hsnd : (w[i]'hilt).2 with
        | none =>
          have hsym : isEndOrSndNone (Tape.symbol w (i + 1)) = some false := by
            simp only [Tape.symbol, List.getElem?_eq_getElem hilt]
            have hp : w[i] = ((w[i]).1, (w[i]).2) := rfl
            rw [hp, hsnd]; rfl
          have hrd : (rd isEndOrSndNone : Frag Sym PalReg (Option Bool)).Run w N ⟨i + 1, rp⟩
              (some false) ⟨i + 1, rp⟩ := by
            simpa [hsym] using run_rd isEndOrSndNone w (c := ⟨i + 1, rp⟩) hmR2.bd
          have hmv := run_mvR w (c := ⟨i + 1, rp⟩) hmR2.bd (by dsimp only; omega)
          dsimp only at hmv
          obtain ⟨ok, c2, hrest, hiff⟩ := ih (i + 1) (by omega) (by omega) (by omega)
          refine ⟨ok, c2, run_fix_cont (run_bind hrd (run_bind hmv (run_ret (Sum.inl ()) w
            (c := ⟨i + 1 + 1, rp⟩) hmR2.bd))) hrest, ?_⟩
          rw [hiff]
          constructor
          · intro hall t ht1 ht2
            by_cases ht : t = i
            · subst ht; exact hsnd
            · exact hall t (by omega) ht2
          · intro hall t ht1 ht2
            exact hall t (by omega) ht2
        | some b =>
          have hsym : isEndOrSndNone (Tape.symbol w (i + 1)) = none := by
            simp only [Tape.symbol, List.getElem?_eq_getElem hilt]
            have hp : w[i] = ((w[i]).1, (w[i]).2) := rfl
            rw [hp, hsnd]; rfl
          have hrd : (rd isEndOrSndNone : Frag Sym PalReg (Option Bool)).Run w N ⟨i + 1, rp⟩
              none ⟨i + 1, rp⟩ := by
            simpa [hsym] using run_rd isEndOrSndNone w (c := ⟨i + 1, rp⟩) hmR2.bd
          refine ⟨false, ⟨i + 1, rp⟩, run_fix_exit (run_bind hrd (run_ret (Sum.inr false) w
            (c := ⟨i + 1, rp⟩) hmR2.bd)), ?_⟩
          simp only [Bool.false_eq_true, false_iff, not_forall]
          exact ⟨i, le_rfl, hilt, by rw [hsnd]; simp⟩
    obtain ⟨ok, c2, hpad_run, hpad_iff⟩ := hpad_loop (w.length - P) P le_rfl hPle rfl
    rw [show 1 + P = P + 1 by omega] at hmR2
    refine ⟨ok, c2, ?_, ?_⟩
    · refine run_bind hcs0' (run_bind hcs' (run_bind hlt ?_))
      refine run_bind hell (run_bind hp0 (run_bind hp1 (run_bind hcnt (run_bind hpow
        (run_bind hrew (run_bind hl0 (run_bind hr0 (run_bind hrd (run_bind hpal_run ?_)))))))))
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hmR1' : (mvR : Frag Sym PalReg Unit).Run w N c1 () ⟨1, c1.regs⟩ := by
        simpa [hc1_pos] using hmR1
      exact run_bind hmR1' (run_bind hmR2 hpad_run)
    · rw [pal_pad_iff w hPle, hpad_iff]
      exact ⟨fun h => ⟨hpal_ok, h⟩, fun h => h.2⟩

/-! ## Full two-track verifier and Theorem 2 Upper Bound -/

/-- Combined registers of the two-track verifier. -/
abbrev TwoTrackReg (ι_T : Type) := (RulerReg ⊕ (OracleReg ⊕ ι_T)) ⊕ PalReg

/-- Full two-track verifier fragment composing `rulerFrag` on `Prod.fst`,
the virtual `bits(n)` oracle + `BinaryTransducer`, and `checkPalAndPad` on `Prod.snd`. -/
def twoTrackFrag {s : ℕ → ℕ} (T : BinaryTransducer s) (C : ℕ) :
    Frag Sym (TwoTrackReg T.ι) Bool :=
  ((RulerVerifier.rulerFrag.mapInput Prod.fst).liftLeft (ι₂ := OracleReg ⊕ T.ι)).liftLeft
    (ι₂ := PalReg) |>.bind fun okR =>
    if !okR then ret false
    else
      -- Copy m = curLen and a = cnt into OracleReg, then move left a steps to end of bits(k)
      (opr (.inl (.inr (.inl .m))) (.copy (.inl (.inl .curLen)))).bind fun _ =>
      (opr (.inl (.inr (.inl .a))) (.copy (.inl (.inl .cnt)))).bind fun _ =>
      (mvLBy (.inl (.inr (.inl .a))) (.inl (.inr (.inl .cnt)))).bind fun _ =>
      -- Compute bitsLen = width w.length via virtual oracle
      ((computeBitsLen.liftLeft (ι₂ := T.ι)).liftRight (ι₁ := RulerReg)).liftLeft
        (ι₂ := PalReg) |>.bind fun _ =>
      -- Run BinaryTransducer T on virtual bits(n)
      ((simVirtual T.frag).liftRight (ι₁ := RulerReg)).liftLeft (ι₂ := PalReg) |>.bind fun _ =>
      -- Copy logN = bitsLen - 1 and sVal = T.out into PalReg
      (opr (.inr .logN) (.copy (.inl (.inr (.inl .bitsLen))))).bind fun _ =>
      (opr (.inr .logN) .dec).bind fun _ =>
      (opr (.inr .sVal) (.copy (.inl (.inr (.inr T.out))))).bind fun _ =>
      -- Check palindrome of length 2^ell and trailing padding
      (checkPalAndPad C).liftRight (ι₁ := RulerReg ⊕ (OracleReg ⊕ T.ι))

/-- The compiled deterministic TM of the two-track verifier. -/
noncomputable abbrev twoTrackTM {s : ℕ → ℕ} (T : BinaryTransducer s) (C : ℕ) :=
  (twoTrackFrag T C).toCM.compile

theorem twoTrackFrag_run {s : ℕ → ℕ} (T : BinaryTransducer s) (C : ℕ) (w : List Sym) :
    ∃ (e : Bool) (c' : FConf (TwoTrackReg T.ι)),
      (twoTrackFrag T C).Run w
        (max (3 * (Nat.log 2 (w.length + 4) + 1) + 4)
          (max (T.N w.length) (max (C * s w.length) (2 ^ ell s C w.length))))
        ⟨0, fun _ => 0⟩ e c' ∧
      (e = true ↔ w ∈ Lang s C) := by
  set N := max (3 * (Nat.log 2 (w.length + 4) + 1) + 4)
    (max (T.N w.length) (max (C * s w.length) (2 ^ ell s C w.length)))
  have hN_ruler : Nat.log 2 (w.length + 4) + 2 ≤ N :=
    le_trans (by omega) (le_max_left _ _)
  have hN_ora : 3 * (Nat.log 2 (w.length + 4) + 1) + 4 ≤ N := le_max_left _ _
  have hN_T : T.N w.length ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN_Cs : C * s w.length ≤ N :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hN_P : 2 ^ ell s C w.length ≤ N :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨okR, cR, hR, hR_iff, hR_eq⟩ := RulerVerifier.rulerFrag_run (w.map Prod.fst)
  have hR_N := hR.mono (by simpa using hN_ruler)
  have hR_map := run_mapInput Prod.fst hR_N
  have hR_lift : (((RulerVerifier.rulerFrag.mapInput Prod.fst).liftLeft
      (ι₂ := OracleReg ⊕ T.ι)).liftLeft (ι₂ := PalReg)).Run w N
      ⟨0, fun _ => 0⟩ okR ⟨cR.pos, Sum.elim (Sum.elim cR.regs (fun _ => 0)) (fun _ => 0)⟩ := by
    have h0 : (fun _ : TwoTrackReg T.ι => 0) =
        Sum.elim (Sum.elim (fun _ : RulerReg => 0) (fun _ : OracleReg ⊕ T.ι => 0))
          (fun _ : PalReg => 0) := by
      funext x; rcases x with (r | o) | p <;> rfl
    rw [h0]
    exact run_liftLeft (run_liftLeft hR_map (fun _ => Nat.zero_le N)) (fun _ => Nat.zero_le N)
  cases okR with
  | false =>
    have hnotV : ¬ Valid (w.map Prod.fst) := fun hv => Bool.false_ne_true (hR_iff.mpr hv)
    refine ⟨false, ⟨cR.pos, Sum.elim (Sum.elim cR.regs (fun _ => 0)) (fun _ => 0)⟩, ?_, ?_⟩
    · refine run_bind hR_lift ?_
      simp only [Bool.not_false, ↓reduceIte]
      exact run_ret false w (c := _) hR_lift.bd
    · simp only [Bool.false_eq_true, false_iff]
      intro hmem
      exact hnotV hmem.1
  | true =>
    obtain ⟨k, a, hk, ha, hwfst, hposR, hcurR, hcntR⟩ := hR_eq rfl
    have hvalid : Valid (w.map Prod.fst) := hR_iff.mp rfl
    have hlen_w : w.length = (word k a).length := by rw [← List.length_map Prod.fst, hwfst]
    have hbl_le : (blocks k).length ≤ w.length := by rw [hlen_w, Ruler.word_length]; omega
    have hw3 : 3 ≤ w.length := by
      have h1 : 3 ≤ (blocks 1).length := by decide
      have hmono : ∀ j, 1 ≤ j → (blocks 1).length ≤ (blocks j).length := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => exact le_rfl
        | succ j _ ih => rw [blocks_step j]; omega
      exact (h1.trans (hmono k hk)).trans hbl_le
    have hwid_le : width k ≤ Nat.log 2 (w.length + 4) + 1 := width_le_of_blocks_le hbl_le
    have h3w : 3 * width k + 4 ≤ N := by omega
    -- Copy m and a into OracleReg
    have hcpM0 := run_opr (Sum.inl (.inr (.inl .m)) : TwoTrackReg T.ι)
      (.copy (.inl (.inl .curLen))) w (c := ⟨cR.pos, _⟩) hR_lift.bd
      (by simpa [Op.apply] using hR_lift.bd (.inl (.inl .curLen)))
    have hcpM : (opr (Sum.inl (.inr (.inl .m)) : TwoTrackReg T.ι)
        (.copy (.inl (.inl .curLen)))).Run w N
        ⟨cR.pos, Sum.elim (Sum.elim cR.regs (fun _ : OracleReg ⊕ T.ι => 0)) (fun _ : PalReg => 0)⟩ ()
        ⟨cR.pos, Function.update
          (Sum.elim (Sum.elim cR.regs (fun _ : OracleReg ⊕ T.ι => 0)) (fun _ : PalReg => 0))
          (Sum.inl (Sum.inr (Sum.inl OracleReg.m))) (width k)⟩ := by
      have heq : (Op.copy (Sum.inl (Sum.inl RulerReg.curLen) : TwoTrackReg T.ι)).apply
          (Sum.elim (Sum.elim cR.regs (fun _ : OracleReg ⊕ T.ι => 0)) (fun _ : PalReg => 0))
          (Sum.inl (Sum.inr (Sum.inl OracleReg.m))) = width k := hcurR
      rw [← heq]
      exact hcpM0
    have hcpA0 := run_opr (Sum.inl (.inr (.inl .a)) : TwoTrackReg T.ι)
      (.copy (.inl (.inl .cnt))) w (c := ⟨cR.pos, _⟩) hcpM.bd
      (by simpa [Op.apply] using hcpM.bd (.inl (.inl .cnt)))
    have hcpA : (opr (Sum.inl (.inr (.inl .a)) : TwoTrackReg T.ι)
        (.copy (.inl (.inl .cnt)))).Run w N
        ⟨cR.pos, Function.update
          (Sum.elim (Sum.elim cR.regs (fun _ : OracleReg ⊕ T.ι => 0)) (fun _ : PalReg => 0))
          (Sum.inl (Sum.inr (Sum.inl OracleReg.m))) (width k)⟩ ()
        ⟨cR.pos, Function.update (Function.update
          (Sum.elim (Sum.elim cR.regs (fun _ : OracleReg ⊕ T.ι => 0)) (fun _ : PalReg => 0))
          (Sum.inl (Sum.inr (Sum.inl OracleReg.m))) (width k))
          (Sum.inl (Sum.inr (Sum.inl OracleReg.a))) a⟩ := by
      have hne_cm : (Sum.inl (Sum.inl RulerReg.cnt) : TwoTrackReg T.ι) ≠
          Sum.inl (Sum.inr (Sum.inl OracleReg.m)) := by
        intro h; injection h with h; cases h
      have heq : (Op.copy (Sum.inl (Sum.inl RulerReg.cnt) : TwoTrackReg T.ι)).apply
          (Function.update
            (Sum.elim (Sum.elim cR.regs (fun _ : OracleReg ⊕ T.ι => 0)) (fun _ : PalReg => 0))
            (Sum.inl (Sum.inr (Sum.inl OracleReg.m))) (width k))
          (Sum.inl (Sum.inr (Sum.inl OracleReg.a))) = a := by
        simp only [Op.apply, Function.update_of_ne hne_cm, Sum.elim_inl, hcntR]
      rw [← heq]
      exact hcpA0
    have hmvL := run_mvLBy (r := (Sum.inl (.inr (.inl .a)) : TwoTrackReg T.ι))
      (cnt := Sum.inl (.inr (.inl .cnt)))
      (by intro h; injection h with h; injection h with h; injection h with h; cases h)
      w (c := ⟨cR.pos, _⟩) hcpA.bd
    dsimp only at hmvL
    -- Identify the register state as Sum.elim (Sum.elim cR.regs (Sum.elim rO0 (fun _ => 0))) (fun _ => 0)
    let rO0 : OracleReg → ℕ := Function.update (Function.update (fun _ => 0) .m (width k)) .a a
    have hpos_eq : cR.pos - a = (blocks k).length + 1 := by
      rw [hposR, List.length_map, hlen_w, Ruler.word_length]; omega
    have hreg : Function.update (Function.update (Function.update
        (Sum.elim (Sum.elim cR.regs (fun _ : OracleReg ⊕ T.ι => 0)) (fun _ : PalReg => 0))
        (Sum.inl (Sum.inr (Sum.inl OracleReg.m))) (width k))
        (Sum.inl (Sum.inr (Sum.inl OracleReg.a))) a)
        (Sum.inl (Sum.inr (Sum.inl OracleReg.cnt))) 0 =
        Sum.elim (Sum.elim cR.regs (Sum.elim rO0 (fun _ : T.ι => 0))) (fun _ : PalReg => 0) := by
      funext x
      rcases x with (r | (o | t)) | p
      · rw [Function.update_of_ne (by intro h; injection h with h; cases h),
            Function.update_of_ne (by intro h; injection h with h; cases h),
            Function.update_of_ne (by intro h; injection h with h; cases h)]
        rfl
      · cases o with
        | m =>
          rw [Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h),
              Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h),
              Function.update_self]
          rfl
        | a =>
          rw [Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h),
              Function.update_self]
          rfl
        | cnt =>
          rw [Function.update_self]
          rfl
        | bitsLen =>
          rw [Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h),
              Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h),
              Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h)]
          rfl
        | vpos =>
          rw [Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h),
              Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h),
              Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h)]
          rfl
        | target =>
          rw [Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h),
              Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h),
              Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h)]
          rfl
        | idx =>
          rw [Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h),
              Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h),
              Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h)]
          rfl
        | carry =>
          rw [Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h),
              Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h),
              Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h)]
          rfl
        | col =>
          rw [Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h),
              Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h),
              Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h)]
          rfl
        | quot =>
          rw [Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h),
              Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h),
              Function.update_of_ne (by intro h; injection h with h; injection h with h; injection h with h; cases h)]
          rfl
      · rw [Function.update_of_ne (by intro h; injection h with h; injection h with h; cases h),
            Function.update_of_ne (by intro h; injection h with h; injection h with h; cases h),
            Function.update_of_ne (by intro h; injection h with h; injection h with h; cases h)]
        rfl
      · rw [Function.update_of_ne (by intro h; cases h),
            Function.update_of_ne (by intro h; cases h),
            Function.update_of_ne (by intro h; cases h)]
        rfl
    have hpos' : cR.pos - (Function.update (Function.update
        (Sum.elim (Sum.elim cR.regs (fun _ : OracleReg ⊕ T.ι => 0)) (fun _ : PalReg => 0))
        (Sum.inl (Sum.inr (Sum.inl OracleReg.m))) (width k))
        (Sum.inl (Sum.inr (Sum.inl OracleReg.a))) a)
        (Sum.inl (Sum.inr (Sum.inl OracleReg.a))) =
        (blocks k).length + 1 := by
      simp only [Function.update_self]
      exact hpos_eq
    rw [hpos', hreg] at hmvL
    have hbO0 : Bd N rO0 := by
      intro o; cases o <;> simp [rO0] <;> omega
    -- Compute bitsLen
    obtain ⟨rO1, hbl_run, hr1m, hr1a, hr1bl, hr1v⟩ :=
      run_computeBitsLen hwfst hk ha hbO0 (by simp [rO0]) (by simp [rO0]) h3w
    have hbl_lift := run_liftLeft (ι₂ := PalReg)
      (run_liftRight (ι₁ := RulerReg) (run_liftLeft (ι₂ := T.ι) hbl_run (fun _ => Nat.zero_le N))
        hR_N.bd) (fun _ => Nat.zero_le N)
    -- Run BinaryTransducer T via virtual oracle
    obtain ⟨cT, hT_run, hT_out⟩ := T.run_spec w.length hw3
    obtain ⟨rO2, hsim_run, _, _, hr2bl⟩ :=
      run_simVirtual hwfst ha h3w (hT_run.mono hN_T) hbl_run.bd hr1m hr1a hr1bl hr1v
    have hsim_lift := run_liftLeft (ι₂ := PalReg)
      (run_liftRight (ι₁ := RulerReg) hsim_run hR_N.bd) (fun _ => Nat.zero_le N)
    -- Copy logN = bitsLen - 1 and sVal = T.out into PalReg
    have hcpL0 := run_opr (Sum.inr PalReg.logN : TwoTrackReg T.ι)
      (.copy (.inl (.inr (.inl .bitsLen)))) w (c := ⟨(blocks k).length + 1, _⟩) hsim_lift.bd
      (hsim_lift.bd (.inl (.inr (.inl .bitsLen))))
    have hcpL : (opr (Sum.inr PalReg.logN : TwoTrackReg T.ι)
        (.copy (.inl (.inr (.inl .bitsLen))))).Run w N
        ⟨(blocks k).length + 1, Sum.elim (Sum.elim cR.regs (Sum.elim rO2 cT.regs)) (fun _ : PalReg => 0)⟩ ()
        ⟨(blocks k).length + 1, Function.update
          (Sum.elim (Sum.elim cR.regs (Sum.elim rO2 cT.regs)) (fun _ : PalReg => 0))
          (Sum.inr PalReg.logN) (width w.length)⟩ := by
      have heq : (Op.copy (Sum.inl (.inr (.inl .bitsLen)) : TwoTrackReg T.ι)).apply
          (Sum.elim (Sum.elim cR.regs (Sum.elim rO2 cT.regs)) (fun _ : PalReg => 0))
          (Sum.inr PalReg.logN) = width w.length := hr2bl
      rw [← heq]
      exact hcpL0
    have hdecL0 := run_opr (Sum.inr PalReg.logN : TwoTrackReg T.ι) .dec w
      (c := ⟨(blocks k).length + 1, _⟩) hcpL.bd (by
        have hlog_le : w.length.log2 ≤ Nat.log 2 (w.length + 4) := by
          rw [Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
        simp only [Op.apply, Function.update_self, width]
        omega)
    have hdecL : (opr (Sum.inr PalReg.logN : TwoTrackReg T.ι) .dec).Run w N
        ⟨(blocks k).length + 1, Function.update
          (Sum.elim (Sum.elim cR.regs (Sum.elim rO2 cT.regs)) (fun _ : PalReg => 0))
          (Sum.inr PalReg.logN) (width w.length)⟩ ()
        ⟨(blocks k).length + 1, Function.update (Function.update
          (Sum.elim (Sum.elim cR.regs (Sum.elim rO2 cT.regs)) (fun _ : PalReg => 0))
          (Sum.inr PalReg.logN) (width w.length))
          (Sum.inr PalReg.logN) (Nat.log 2 w.length)⟩ := by
      have heq : Op.dec.apply
          (Function.update
            (Sum.elim (Sum.elim cR.regs (Sum.elim rO2 cT.regs)) (fun _ : PalReg => 0))
            (Sum.inr PalReg.logN) (width w.length))
          (Sum.inr PalReg.logN) = Nat.log 2 w.length := by
        simp only [Op.apply, Function.update_self, width, Nat.log2_eq_log_two, Nat.add_sub_cancel]
      rw [← heq]
      exact hdecL0
    have hcpS0 := run_opr (Sum.inr PalReg.sVal : TwoTrackReg T.ι)
      (.copy (.inl (.inr (.inr T.out)))) w (c := ⟨(blocks k).length + 1, _⟩) hdecL.bd
      (hdecL.bd (.inl (.inr (.inr T.out))))
    let rP0 : PalReg → ℕ := Function.update (Function.update (fun _ => 0) .logN (Nat.log 2 w.length))
      .sVal (s w.length)
    have hcpS' : (opr (Sum.inr PalReg.sVal : TwoTrackReg T.ι)
        (.copy (.inl (.inr (.inr T.out))))).Run w N
        ⟨(blocks k).length + 1, Function.update (Function.update
          (Sum.elim (Sum.elim cR.regs (Sum.elim rO2 cT.regs)) (fun _ : PalReg => 0))
          (Sum.inr PalReg.logN) (width w.length))
          (Sum.inr PalReg.logN) (Nat.log 2 w.length)⟩ ()
        ⟨(blocks k).length + 1, Sum.elim (Sum.elim cR.regs (Sum.elim rO2 cT.regs)) rP0⟩ := by
      have heq : (Op.copy (Sum.inl (.inr (.inr T.out)) : TwoTrackReg T.ι)).apply
          (Function.update (Function.update
            (Sum.elim (Sum.elim cR.regs (Sum.elim rO2 cT.regs)) (fun _ : PalReg => 0))
            (Sum.inr PalReg.logN) (width w.length))
            (Sum.inr PalReg.logN) (Nat.log 2 w.length))
          (Sum.inr PalReg.sVal) = s w.length := by
        simp only [Op.apply]
        rw [Function.update_of_ne (by intro h; cases h),
            Function.update_of_ne (by intro h; cases h)]
        exact hT_out
      have hregP : Function.update (Function.update (Function.update
          (Sum.elim (Sum.elim cR.regs (Sum.elim rO2 cT.regs)) (fun _ : PalReg => 0))
          (Sum.inr PalReg.logN) (width w.length))
          (Sum.inr PalReg.logN) (Nat.log 2 w.length))
          (Sum.inr PalReg.sVal) (s w.length) =
          Sum.elim (Sum.elim cR.regs (Sum.elim rO2 cT.regs)) rP0 := by
        funext x
        rcases x with (r | (o | t)) | p
        · rw [Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h)]
          rfl
        · rw [Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h)]
          rfl
        · rw [Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h)]
          rfl
        · cases p with
          | logN =>
            rw [Function.update_of_ne (by intro h; injection h with h; cases h),
                Function.update_self]
            rfl
          | sVal =>
            rw [Function.update_self]
            rfl
          | cs =>
            rw [Function.update_of_ne (by intro h; injection h with h; cases h),
                Function.update_of_ne (by intro h; injection h with h; cases h),
                Function.update_of_ne (by intro h; injection h with h; cases h)]
            rfl
          | ell =>
            rw [Function.update_of_ne (by intro h; injection h with h; cases h),
                Function.update_of_ne (by intro h; injection h with h; cases h),
                Function.update_of_ne (by intro h; injection h with h; cases h)]
            rfl
          | palLen =>
            rw [Function.update_of_ne (by intro h; injection h with h; cases h),
                Function.update_of_ne (by intro h; injection h with h; cases h),
                Function.update_of_ne (by intro h; injection h with h; cases h)]
            rfl
          | leftIdx =>
            rw [Function.update_of_ne (by intro h; injection h with h; cases h),
                Function.update_of_ne (by intro h; injection h with h; cases h),
                Function.update_of_ne (by intro h; injection h with h; cases h)]
            rfl
          | rightIdx =>
            rw [Function.update_of_ne (by intro h; injection h with h; cases h),
                Function.update_of_ne (by intro h; injection h with h; cases h),
                Function.update_of_ne (by intro h; injection h with h; cases h)]
            rfl
          | cnt =>
            rw [Function.update_of_ne (by intro h; injection h with h; cases h),
                Function.update_of_ne (by intro h; injection h with h; cases h),
                Function.update_of_ne (by intro h; injection h with h; cases h)]
            rfl
      rw [← hregP, ← heq]
      exact hcpS0
    have hbP0 : Bd N rP0 := by
      intro p
      cases p
      · simp [rP0]; have : Nat.log 2 w.length ≤ Nat.log 2 (w.length + 4) :=
          Nat.log_mono_right (by omega); omega
      · simp [rP0]; have := (hT_run.mono hN_T).bd T.out; rwa [hT_out] at this
      · simp [rP0]
      · simp [rP0]
      · simp [rP0]
      · simp [rP0]
      · simp [rP0]
      · simp [rP0]
    have hbLeft : Bd N (Sum.elim cR.regs (Sum.elim rO2 cT.regs)) := by
      intro x
      rcases x with r | (o | t)
      · exact hR_N.bd r
      · exact hsim_run.bd (.inl o)
      · exact hsim_run.bd (.inr t)
    -- Run checkPalAndPad
    obtain ⟨okP, cP, hpal_run, hpal_iff⟩ :=
      run_checkPalAndPad C w (pos := (blocks k).length + 1) (sVal := s w.length) (by omega)
        hbP0 (by simp [rP0]) (by simp [rP0]) hN_Cs hN_P
    have hpal_lift := run_liftRight (ι₁ := RulerReg ⊕ (OracleReg ⊕ T.ι)) hpal_run hbLeft
    refine ⟨okP, ⟨cP.pos, Sum.elim (Sum.elim cR.regs (Sum.elim rO2 cT.regs)) cP.regs⟩, ?_, ?_⟩
    · refine run_bind hR_lift ?_
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact run_bind hcpM (run_bind hcpA (run_bind hmvL (run_bind hbl_lift (run_bind hsim_lift
        (run_bind hcpL (run_bind hdecL (run_bind hcpS' hpal_lift)))))))
    · rw [hpal_iff]
      change (∃ x : List Bool, x.length = 2 ^ ell s C w.length ∧ _) ↔
        (Valid (w.map Prod.fst) ∧ ∃ x : List Bool, x.length = 2 ^ ell s C w.length ∧ _)
      exact ⟨fun h => ⟨hvalid, h⟩, fun h => h.2⟩

private theorem log_log_add_four_le (n : ℕ) :
    Nat.log 2 (Nat.log 2 (n + 4)) ≤ Nat.log 2 (Nat.log 2 n) + 1 := by
  by_cases hn : n < 4
  · have h1 : n + 4 < 8 := by omega
    have h2 : Nat.log 2 (n + 4) ≤ 2 := by
      have : Nat.log 2 (n + 4) < 3 := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (by omega)
      omega
    have h3 : Nat.log 2 (Nat.log 2 (n + 4)) ≤ 1 := by
      have : Nat.log 2 (Nat.log 2 (n + 4)) < 2 := by
        by_cases hz : Nat.log 2 (n + 4) = 0
        · simp [hz]
        · exact (Nat.log_lt_iff_lt_pow (by decide) hz).mpr (by omega)
      omega
    omega
  · have hn4 : 4 ≤ n := by omega
    have h1 : n + 4 ≤ 2 * n := by omega
    have h2 : Nat.log 2 (n + 4) ≤ Nat.log 2 n + 1 := by
      have hlt : n + 4 < 2 ^ (Nat.log 2 n + 2) := by
        have hlt0 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
        rw [show Nat.log 2 n + 2 = (Nat.log 2 n + 1) + 1 from rfl, pow_succ]
        omega
      have : Nat.log 2 (n + 4) < Nat.log 2 n + 2 :=
        (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt
      omega
    have hlog2 : 2 ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 2 ≤ n)
    have hlt2 : Nat.log 2 (n + 4) < 2 ^ (Nat.log 2 (Nat.log 2 n) + 2) := by
      have hlt0 : Nat.log 2 n < 2 ^ (Nat.log 2 (Nat.log 2 n) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) _
      rw [show Nat.log 2 (Nat.log 2 n) + 2 = (Nat.log 2 (Nat.log 2 n) + 1) + 1 from rfl, pow_succ]
      omega
    have hlog4 : 2 ≤ Nat.log 2 (n + 4) :=
      Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 2 ≤ n + 4)
    have : Nat.log 2 (Nat.log 2 (n + 4)) < Nat.log 2 (Nat.log 2 n) + 2 :=
      (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt2
    omega

/-- **Theorem 2 (Upper Bound).** For any budget `s` with `Ω(log log n) ≤ s(n) ≤ O(log n)`
admitting a `BinaryTransducer s`, there is a deterministic `WorkMachine` deciding
`TwoTrack.Lang s C` with exact acceptance (`1` on members, `0` on nonmembers),
worst-case space `O(s n)`, and polynomial expected running time. -/
theorem twoTrack_upper_bound {s : ℕ → ℕ} (C : ℕ) (T : BinaryTransducer s)
    (h_lo : ∃ c₁, ∀ n, Nat.log 2 (Nat.log 2 n) ≤ c₁ * s n + c₁)
    (h_hi : ∃ c₂, ∀ n, s n ≤ c₂ * (Nat.log 2 n + 1)) :
    ∃ M : WorkMachine Sym,
      (∀ w, w ∈ Lang s C → M.outcomeLaw w (M.accepted w) = 1) ∧
      (∀ w, w ∉ Lang s C → M.outcomeLaw w (M.accepted w) = 0) ∧
      (∃ A B : ℕ, ∀ n, M.worstCaseSpace n ≤ (A * s n + B : ℕ)) ∧
      (∃ k : ℕ, ∀ w, M.expectedTime w ≤ ENNReal.ofReal ((w.length : ℝ) ^ k + k)) := by
  obtain ⟨c₁, hc₁⟩ := h_lo
  obtain ⟨c₂, hc₂⟩ := h_hi
  have _ : Fintype T.ι := T.fin
  have _ : DecidableEq T.ι := T.dec
  have _ : Fintype (twoTrackFrag T C).P := (twoTrackFrag T C).fin
  have _ : Fintype (TwoTrackReg T.ι) := inferInstance
  have _ : DecidableEq (TwoTrackReg T.ι) := inferInstance
  have _ : Fintype (Tests (TwoTrackReg T.ι)) := inferInstance
  have _ : Fintype (St (twoTrackFrag T C).P (TwoTrackReg T.ι)) := inferInstance
  set M_tm := twoTrackTM T C
  set A := max (2 * c₁) (max T.A C)
  set B := max (2 * c₁ + 7) (max (T.B + C + 1) 2)
  -- Bound on register values: N(n) < 2 ^ (A * s n + B)
  have hN_lt : ∀ n,
      max (3 * (Nat.log 2 (n + 4) + 1) + 4)
        (max (T.N n) (max (C * s n) (2 ^ ell s C n))) < 2 ^ (A * s n + B) := by
    intro n
    have h1 : 3 * (Nat.log 2 (n + 4) + 1) + 4 < 2 ^ (A * s n + B) := by
      set x := Nat.log 2 (n + 4)
      have hx2 : 2 ≤ x := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 2 ≤ n + 4)
      set y := Nat.log 2 x
      have hxlt : x < 2 ^ (y + 1) := Nat.lt_pow_succ_log_self (by decide) x
      have hy_le : y ≤ c₁ * s n + c₁ + 1 :=
        (log_log_add_four_le n).trans (by have := hc₁ n; omega)
      have hexp : y + 4 ≤ A * s n + B := by
        have hA : 2 * c₁ ≤ A := le_max_left _ _
        have hB : 2 * c₁ + 7 ≤ B := le_max_left _ _
        have : c₁ * s n ≤ A * s n := Nat.mul_le_mul_right (s n) (by omega)
        omega
      calc 3 * (x + 1) + 4 = 3 * x + 7 := by omega
        _ ≤ 8 * x := by omega
        _ < 8 * 2 ^ (y + 1) := by omega
        _ = 2 ^ (y + 4) := by rw [show y + 4 = (y + 1) + 3 from rfl, pow_add]; norm_num; ring
        _ ≤ 2 ^ (A * s n + B) := Nat.pow_le_pow_right (by decide) hexp
    have h2 : T.N n < 2 ^ (A * s n + B) := by
      refine lt_of_lt_of_le (T.bound_lt n) (Nat.pow_le_pow_right (by decide) ?_)
      have hA : T.A ≤ A := (le_max_left _ _).trans (le_max_right _ _)
      have hB : T.B ≤ B := by
        have : T.B + C + 1 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
        omega
      have : T.A * s n ≤ A * s n := Nat.mul_le_mul_right (s n) hA
      omega
    have h3 : C * s n < 2 ^ (A * s n + B) := by
      have hA : C ≤ A := (le_max_right _ _).trans (le_max_right _ _)
      have hB : 1 ≤ B := by
        have : 2 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
        omega
      have hcs : C * s n ≤ A * s n := Nat.mul_le_mul_right (s n) hA
      exact lt_of_le_of_lt (by omega : C * s n ≤ A * s n + B) Nat.lt_two_pow_self
    have h4 : 2 ^ ell s C n < 2 ^ (A * s n + B) := by
      refine Nat.pow_lt_pow_right (by decide) ?_
      have hle : ell s C n ≤ C * s n := Nat.min_le_right _ _
      have hA : C ≤ A := (le_max_right _ _).trans (le_max_right _ _)
      have hB : 1 ≤ B := by
        have : 2 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
        omega
      have : C * s n ≤ A * s n := Nat.mul_le_mul_right (s n) hA
      omega
    exact max_lt h1 (max_lt h2 (max_lt h3 h4))
  -- Compile spec on every input `w`
  have hspec : ∀ w : List Sym,
      ∃ n, (∀ q, (M_tm.conf w n).ctl ≠ .run q) ∧
        ((M_tm.conf w n).ctl = .accept ↔ w ∈ Lang s C) ∧
        ∀ m, (M_tm.conf w m).peak ≤ A * s w.length + (B + 2) := by
    intro w
    obtain ⟨e, c', hrun, hiff⟩ := twoTrackFrag_run T C w
    obtain ⟨hbd, t, ht⟩ := (twoTrackFrag T C).toCM_spec hrun (hN_lt w.length)
    have hhalt_cm : ∀ p, ((twoTrackFrag T C).toCM.conf w t).ctl ≠ .run p := by
      intro p; rw [ht]; cases e <;> simp [answer, exitCtl]
    obtain ⟨n, hqn, hacc, hpk⟩ := (twoTrackFrag T C).toCM.compile_spec w hbd hhalt_cm
    refine ⟨n, hqn, ?_, fun m => (hpk m).trans (by omega)⟩
    rw [hacc, ht, ← hiff]
    cases e <;> simp [answer, exitCtl]
  refine ⟨M_tm.machine, ?_, ?_, ?_, ?_⟩
  · -- Exact acceptance on members
    intro w hmem
    obtain ⟨n, _, hacc, _⟩ := hspec w
    exact M_tm.machine_accept w ⟨n, hacc.mpr hmem⟩
  · -- Exact rejection on nonmembers
    intro w hnot
    obtain ⟨n, hqn, hacc, _⟩ := hspec w
    refine M_tm.machine_reject w fun t ht => hnot (hacc.mp ?_)
    have hqt : ∀ q, (M_tm.conf w t).ctl ≠ .run q := by rw [ht]; simp
    rcases Nat.le_total t n with le | le
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
      rw [M_tm.conf_stable w hqt d, ht]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
      rw [M_tm.conf_stable w hqn d] at ht
      exact ht
  · -- Worst-case space O(s n)
    refine ⟨A, B + 2, fun n => ?_⟩
    refine iSup_le fun w => iSup_le fun hlen => ?_
    refine essSup_le_of_ae_le _ (ae_of_all _ fun ω => ?_)
    obtain ⟨_, _, _, hpk⟩ := hspec w
    rw [← hlen]
    exact M_tm.machine_space_le w hpk ω
  · -- Polynomial expected time via DetTime.machine_poly_time_of_log_space
    refine M_tm.machine_poly_time_of_log_space (A * c₂) (B + 2)
      (fun w => by obtain ⟨n, hqn, _, _⟩ := hspec w; exact ⟨n, hqn⟩)
      (fun w t => ?_)
    obtain ⟨_, _, _, hpk⟩ := hspec w
    have h1 := hpk t
    have h2 : A * s w.length ≤ A * (c₂ * (Nat.log 2 w.length + 1)) :=
      Nat.mul_le_mul_left A (hc₂ w.length)
    calc (M_tm.conf w t).peak ≤ A * s w.length + (B + 2) := h1
      _ ≤ A * c₂ * (Nat.log 2 w.length + 1) + (B + 2) := by rw [Nat.mul_assoc]; omega

/-- Corollary: Theorem 2 Upper Bound instantiated at `s(n) = max 1 (log log n)`
(sufficiency half of the dichotomy). -/
theorem twoTrack_upper_bound_loglog (C : ℕ) :
    ∃ M : WorkMachine Sym,
      (∀ w, w ∈ Lang (fun n => max 1 (Nat.log 2 (Nat.log 2 n))) C →
        M.outcomeLaw w (M.accepted w) = 1) ∧
      (∀ w, w ∉ Lang (fun n => max 1 (Nat.log 2 (Nat.log 2 n))) C →
        M.outcomeLaw w (M.accepted w) = 0) ∧
      (∃ A B : ℕ, ∀ n, M.worstCaseSpace n ≤ (A * max 1 (Nat.log 2 (Nat.log 2 n)) + B : ℕ)) ∧
      (∃ k : ℕ, ∀ w, M.expectedTime w ≤ ENNReal.ofReal ((w.length : ℝ) ^ k + k)) :=
  twoTrack_upper_bound C logLogTransducer
    ⟨1, fun n => by omega⟩
    ⟨1, fun n => by
      have : Nat.log 2 (Nat.log 2 n) ≤ Nat.log 2 n := Nat.log_le_self 2 _
      omega⟩

end TwoTrackUpper
end QuantumSpaceGap

