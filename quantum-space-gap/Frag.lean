module
public import Simulate
public import Mathlib.Data.Fintype.Sigma

/-! Program fragments for counter machines: a fragment has finitely many
control states and exits with a value. Fragments are composed by `bind`
and `fix`; their runs are described by a big-step relation that also bounds
every register value met on the way. -/

@[expose] public section
namespace QuantumSpaceGap
open WorkMachine CappedInstrument

structure FAct (P ι E : Type) where
  next : P ⊕ E
  ops : ι → Op ι
  input : Motion

/-- Position of the input head and register contents. -/
structure FConf (ι : Type) where
  pos : ℕ
  regs : ι → ℕ

/-- All registers are at most `N`. -/
def Bd {ι : Type} (N : ℕ) (r : ι → ℕ) : Prop := ∀ i, r i ≤ N

theorem Bd.update {ι : Type} [DecidableEq ι] {N : ℕ} {r : ι → ℕ} (h : Bd N r) (i : ι) {v : ℕ}
    (hv : v ≤ N) : Bd N (Function.update r i v) := by
  intro j
  by_cases e : j = i
  · subst e
    simpa using hv
  · rw [Function.update_of_ne e]
    exact h j

theorem Bd.mono {ι : Type} {N N' : ℕ} {r : ι → ℕ} (h : Bd N r) (le : N ≤ N') : Bd N' r :=
  fun i => (h i).trans le

section Exec
variable {α ι E P : Type}

/-- State after one instruction. -/
def post (δ : P → Cell α → Tests ι → FAct P ι E) (w : List α) (p : P) (c : FConf ι) : FConf ι :=
  ⟨advance c.pos (δ p (Tape.symbol w c.pos) (tests c.regs)).input,
    fun i => ((δ p (Tape.symbol w c.pos) (tests c.regs)).ops i).apply c.regs i⟩

/-- Big-step execution from control state `p` to an exit, with all later
register contents at most `N`. -/
inductive Exec (δ : P → Cell α → Tests ι → FAct P ι E) (w : List α) (N : ℕ) :
    P → FConf ι → E → FConf ι → Prop
  | exit {p : P} {c : FConf ι} {e : E}
      (h : (δ p (Tape.symbol w c.pos) (tests c.regs)).next = .inr e)
      (b : Bd N (post δ w p c).regs) : Exec δ w N p c e (post δ w p c)
  | step {p p' : P} {c c' : FConf ι} {e : E}
      (h : (δ p (Tape.symbol w c.pos) (tests c.regs)).next = .inl p')
      (b : Bd N (post δ w p c).regs) (rest : Exec δ w N p' (post δ w p c) e c') :
      Exec δ w N p c e c'

theorem Exec.bd {δ : P → Cell α → Tests ι → FAct P ι E} {w : List α} {N : ℕ} {p : P}
    {c c' : FConf ι} {e : E} (h : Exec δ w N p c e c') : Bd N c'.regs := by
  induction h with
  | exit _ b => exact b
  | step _ _ _ ih => exact ih

theorem Exec.mono {δ : P → Cell α → Tests ι → FAct P ι E} {w : List α} {N N' : ℕ} {p : P}
    {c c' : FConf ι} {e : E} (h : Exec δ w N p c e c') (le : N ≤ N') : Exec δ w N' p c e c' := by
  induction h with
  | exit h b => exact .exit h (b.mono le)
  | step h b _ ih => exact .step h (b.mono le) ih

end Exec

/-- A program fragment. -/
structure Frag (α ι E : Type) where
  P : Type
  fin : Fintype P
  start : P
  δ : P → Cell α → Tests ι → FAct P ι E
  leftMarker : ∀ p t, (δ p none t).input ≠ .left
  rightMarker : ∀ p t, (δ p (some none) t).input ≠ .right

attribute [instance] Frag.fin

namespace Frag
variable {α ι E E' : Type}

/-- A run of the fragment from its start state. -/
def Run (F : Frag α ι E) (w : List α) (N : ℕ) (c : FConf ι) (e : E) (c' : FConf ι) : Prop :=
  Exec F.δ w N F.start c e c'

theorem Run.bd {F : Frag α ι E} {w : List α} {N : ℕ} {c c' : FConf ι} {e : E}
    (h : F.Run w N c e c') : Bd N c'.regs := Exec.bd h

theorem Run.mono {F : Frag α ι E} {w : List α} {N N' : ℕ} {c c' : FConf ι} {e : E}
    (h : F.Run w N c e c') (le : N ≤ N') : F.Run w N' c e c' := Exec.mono h le

/-! ### One instruction -/

/-- A single instruction. -/
def prim (g : Cell α → Tests ι → E) (ops : Cell α → Tests ι → ι → Op ι)
    (m : Cell α → Motion) (hl : m none ≠ .left) (hr : m (some none) ≠ .right) : Frag α ι E where
  P := Unit
  fin := inferInstance
  start := ()
  δ := fun _ s t => ⟨.inr (g s t), ops s t, m s⟩
  leftMarker := fun _ _ => hl
  rightMarker := fun _ _ => hr

theorem run_prim (g : Cell α → Tests ι → E) (ops : Cell α → Tests ι → ι → Op ι)
    (m : Cell α → Motion) (hl : m none ≠ .left) (hr : m (some none) ≠ .right)
    (w : List α) (N : ℕ) (c : FConf ι)
    (b : Bd N fun i => (ops (Tape.symbol w c.pos) (tests c.regs) i).apply c.regs i) :
    (prim g ops m hl hr).Run w N c (g (Tape.symbol w c.pos) (tests c.regs))
      ⟨advance c.pos (m (Tape.symbol w c.pos)),
        fun i => (ops (Tape.symbol w c.pos) (tests c.regs) i).apply c.regs i⟩ :=
  Exec.exit (δ := (prim g ops m hl hr).δ) (p := ()) rfl b

/-- Exit with a value computed from the scanned symbol and the tests. -/
def look (g : Cell α → Tests ι → E) : Frag α ι E :=
  prim g (fun _ _ _ => .keep) (fun _ => .stay) (by simp) (by simp)

theorem run_look (g : Cell α → Tests ι → E) (w : List α) {N : ℕ} {c : FConf ι}
    (b : Bd N c.regs) : (look g).Run w N c (g (Tape.symbol w c.pos) (tests c.regs)) c :=
  run_prim g _ _ _ _ w N c b

/-- Exit with a constant. -/
def ret (e : E) : Frag α ι E := look fun _ _ => e

theorem run_ret (e : E) (w : List α) {N : ℕ} {c : FConf ι} (b : Bd N c.regs) :
    (ret e : Frag α ι E).Run w N c e c := run_look _ w b

/-- Read the scanned symbol. -/
def rd (f : Cell α → E) : Frag α ι E := look fun s _ => f s

theorem run_rd (f : Cell α → E) (w : List α) {N : ℕ} {c : FConf ι} (b : Bd N c.regs) :
    (rd f : Frag α ι E).Run w N c (f (Tape.symbol w c.pos)) c := run_look _ w b

/-- Is the register zero? -/
def tz (r : ι) : Frag α ι Bool := look fun _ t => t.1 r

theorem run_tz (r : ι) (w : List α) {N : ℕ} {c : FConf ι} (b : Bd N c.regs) :
    (tz r : Frag α ι Bool).Run w N c (decide (c.regs r = 0)) c := run_look _ w b

/-- Compare two registers. -/
def cmp (r r' : ι) : Frag α ι Ordering := look fun _ t => t.2 r r'

theorem run_cmp (r r' : ι) (w : List α) {N : ℕ} {c : FConf ι} (b : Bd N c.regs) :
    (cmp r r' : Frag α ι Ordering).Run w N c (ord (c.regs r) (c.regs r')) c := run_look _ w b

/-- Move the head left; at the left marker stay. -/
def mvL : Frag α ι Unit :=
  prim (fun _ _ => ()) (fun _ _ _ => .keep)
    (fun s => match s with
      | none => .stay
      | some _ => .left) (by simp) (by simp)

theorem run_mvL (w : List α) {N : ℕ} {c : FConf ι} (b : Bd N c.regs) :
    (mvL : Frag α ι Unit).Run w N c () ⟨c.pos - 1, c.regs⟩ := by
  have h := run_prim (fun _ _ => ()) (fun _ _ _ => (.keep : Op ι))
    (fun s : Cell α => match s with
      | none => Motion.stay
      | some _ => Motion.left) (by simp) (by simp) w N c b
  cases hp : c.pos with
  | zero =>
    rw [hp] at h
    exact h
  | succ k =>
    rw [hp] at h
    exact h

/-- Move the head right; at the right marker stay. -/
def mvR : Frag α ι Unit :=
  prim (fun _ _ => ()) (fun _ _ _ => .keep)
    (fun s => match s with
      | some none => .stay
      | _ => .right) (by simp) (by simp)

theorem symbol_ne_right (w : List α) {x : ℕ} (h : x ≤ w.length) :
    Tape.symbol w x ≠ some none := by
  cases x with
  | zero => simp [Tape.symbol]
  | succ k =>
    have : k < w.length := h
    simp [Tape.symbol, this]

theorem run_mvR (w : List α) {N : ℕ} {c : FConf ι} (b : Bd N c.regs) (h : c.pos ≤ w.length) :
    (mvR : Frag α ι Unit).Run w N c () ⟨c.pos + 1, c.regs⟩ := by
  have r := run_prim (fun _ _ => ()) (fun _ _ _ => (.keep : Op ι))
    (fun s : Cell α => match s with
      | some none => Motion.stay
      | _ => Motion.right) (by simp) (by simp) w N c b
  have ne := symbol_ne_right w h
  have : (match Tape.symbol w c.pos with
      | some none => Motion.stay
      | _ => Motion.right) = Motion.right := by
    split
    · next e => exact absurd e ne
    · rfl
  rw [this] at r
  exact r

/-- Apply an operation to one register. -/
def opr [DecidableEq ι] (r : ι) (o : Op ι) : Frag α ι Unit :=
  prim (fun _ _ => ()) (fun _ _ i => if i = r then o else .keep) (fun _ => .stay)
    (by simp) (by simp)

theorem run_opr [DecidableEq ι] (r : ι) (o : Op ι) (w : List α) {N : ℕ} {c : FConf ι}
    (b : Bd N c.regs) (hv : o.apply c.regs r ≤ N) :
    (opr r o : Frag α ι Unit).Run w N c () ⟨c.pos, Function.update c.regs r (o.apply c.regs r)⟩ := by
  have e : (fun i => ((if i = r then o else Op.keep : Op ι)).apply c.regs i) =
      Function.update c.regs r (o.apply c.regs r) := by
    funext i
    by_cases h : i = r
    · subst h
      simp
    · simp [h, Op.apply]
  have h := run_prim (fun _ _ => ()) (fun _ _ i => if i = r then o else (.keep : Op ι))
    (fun _ : Cell α => Motion.stay) (by simp) (by simp) w N c (by rw [e]; exact b.update r hv)
  rw [e] at h
  exact h

/-! ### Sequencing -/

/-- Run `A`, then the fragment chosen by its exit value. -/
def bind [Fintype E] (A : Frag α ι E) (f : E → Frag α ι E') : Frag α ι E' where
  P := A.P ⊕ (Σ e, (f e).P)
  fin := inferInstance
  start := .inl A.start
  δ := fun p s t =>
    match p with
    | .inl p =>
      ⟨match (A.δ p s t).next with
        | .inl p' => .inl (.inl p')
        | .inr e => .inl (.inr ⟨e, (f e).start⟩), (A.δ p s t).ops, (A.δ p s t).input⟩
    | .inr ⟨e, p⟩ =>
      ⟨match ((f e).δ p s t).next with
        | .inl p' => .inl (.inr ⟨e, p'⟩)
        | .inr e' => .inr e', ((f e).δ p s t).ops, ((f e).δ p s t).input⟩
  leftMarker := fun p t => by
    rcases p with p | ⟨e, p⟩
    · exact A.leftMarker p t
    · exact (f e).leftMarker p t
  rightMarker := fun p t => by
    rcases p with p | ⟨e, p⟩
    · exact A.rightMarker p t
    · exact (f e).rightMarker p t

theorem exec_bind_right [Fintype E] (A : Frag α ι E) (f : E → Frag α ι E') {w : List α} {N : ℕ}
    {e : E} {p : (f e).P} {c c' : FConf ι} {e' : E'} (h : Exec (f e).δ w N p c e' c') :
    Exec (A.bind f).δ w N (.inr ⟨e, p⟩) c e' c' := by
  induction h with
  | exit h b =>
    refine Exec.exit (δ := (A.bind f).δ) (p := Sum.inr ⟨e, _⟩) ?_ b
    simp [bind, h]
  | step h b _ ih =>
    refine Exec.step (δ := (A.bind f).δ) (p := Sum.inr ⟨e, _⟩) ?_ b ih
    simp [bind, h]

theorem exec_bind_left [Fintype E] (A : Frag α ι E) (f : E → Frag α ι E') {w : List α} {N : ℕ}
    {p : A.P} {c c1 c2 : FConf ι} {e : E} {e' : E'} (h : Exec A.δ w N p c e c1)
    (h2 : (f e).Run w N c1 e' c2) : Exec (A.bind f).δ w N (.inl p) c e' c2 := by
  induction h with
  | exit h b =>
    refine Exec.step (δ := (A.bind f).δ) (p := Sum.inl _) (p' := Sum.inr ⟨_, (f _).start⟩) ?_ b
      (exec_bind_right A f h2)
    simp [bind, h]
  | step h b _ ih =>
    refine Exec.step (δ := (A.bind f).δ) (p := Sum.inl _) (p' := Sum.inl _) ?_ b (ih h2)
    simp [bind, h]

theorem run_bind [Fintype E] {A : Frag α ι E} {f : E → Frag α ι E'} {w : List α} {N : ℕ}
    {c c1 c2 : FConf ι} {e : E} {e' : E'} (h : A.Run w N c e c1) (h2 : (f e).Run w N c1 e' c2) :
    (A.bind f).Run w N c e' c2 := exec_bind_left A f h h2

/-! ### Iteration -/

/-- Transition function of `fix`. -/
def fixδ {S : Type} (body : S → Frag α ι (S ⊕ E)) :
    (Σ s, (body s).P) → Cell α → Tests ι → FAct (Σ s, (body s).P) ι E :=
  fun p s t =>
    ⟨match ((body p.1).δ p.2 s t).next with
      | .inl p' => .inl ⟨p.1, p'⟩
      | .inr (.inl s') => .inl ⟨s', (body s').start⟩
      | .inr (.inr e) => .inr e, ((body p.1).δ p.2 s t).ops, ((body p.1).δ p.2 s t).input⟩

/-- A state machine whose states are fragments: the fragment `body s` exits
either with the next state or with a final value. -/
def fix {S : Type} [Fintype S] (body : S → Frag α ι (S ⊕ E)) (s : S) : Frag α ι E where
  P := Σ s, (body s).P
  fin := inferInstance
  start := ⟨s, (body s).start⟩
  δ := fixδ body
  leftMarker := fun p t => (body p.1).leftMarker p.2 t
  rightMarker := fun p t => (body p.1).rightMarker p.2 t

theorem exec_fix_exit {S : Type} (body : S → Frag α ι (S ⊕ E)) {w : List α} {N : ℕ} {s : S}
    {p : (body s).P} {c c' : FConf ι} {e : E} (h : Exec (body s).δ w N p c (.inr e) c') :
    Exec (fixδ body) w N ⟨s, p⟩ c e c' := by
  generalize he : (Sum.inr e : S ⊕ E) = x at h
  induction h with
  | exit h b =>
    subst he
    refine Exec.exit (δ := fixδ body) (p := ⟨s, _⟩) ?_ b
    simp [fixδ, h]
  | step h b _ ih =>
    refine Exec.step (δ := fixδ body) (p := ⟨s, _⟩) (p' := ⟨s, _⟩) ?_ b (ih he)
    simp [fixδ, h]

theorem exec_fix_cont {S : Type} (body : S → Frag α ι (S ⊕ E)) {w : List α} {N : ℕ} {s s' : S}
    {p : (body s).P} {c c1 c2 : FConf ι} {e : E} (h : Exec (body s).δ w N p c (.inl s') c1)
    (h2 : Exec (fixδ body) w N ⟨s', (body s').start⟩ c1 e c2) :
    Exec (fixδ body) w N ⟨s, p⟩ c e c2 := by
  generalize he : (Sum.inl s' : S ⊕ E) = x at h
  induction h with
  | exit h b =>
    subst he
    refine Exec.step (δ := fixδ body) (p := ⟨s, _⟩) (p' := ⟨s', (body s').start⟩) ?_ b h2
    simp [fixδ, h]
  | step h b _ ih =>
    refine Exec.step (δ := fixδ body) (p := ⟨s, _⟩) (p' := ⟨s, _⟩) ?_ b (ih h2 he)
    simp [fixδ, h]

theorem run_fix_exit {S : Type} [Fintype S] {body : S → Frag α ι (S ⊕ E)} {w : List α} {N : ℕ}
    {s : S} {c c' : FConf ι} {e : E} (h : (body s).Run w N c (.inr e) c') :
    (fix body s).Run w N c e c' := exec_fix_exit body h

theorem run_fix_cont {S : Type} [Fintype S] {body : S → Frag α ι (S ⊕ E)} {w : List α} {N : ℕ}
    {s s' : S} {c c1 c2 : FConf ι} {e : E} (h : (body s).Run w N c (.inl s') c1)
    (h2 : (fix body s').Run w N c1 e c2) : (fix body s).Run w N c e c2 :=
  exec_fix_cont body h h2

/-! ### The counter machine of a fragment with a yes/no exit -/

def exitCtl {P : Type} : P ⊕ Bool → Ctl P
  | .inl p => .run p
  | .inr true => .accept
  | .inr false => .reject

def answer {P : Type} (e : Bool) : Ctl P := exitCtl (.inr e)

/-- The counter machine of a fragment: exit `true` accepts, `false` rejects. -/
def toCM (F : Frag α ι Bool) : CM α F.P ι where
  start := F.start
  δ := fun p s t => ⟨exitCtl (F.δ p s t).next, (F.δ p s t).ops, (F.δ p s t).input, none⟩
  leftMarker := F.leftMarker
  rightMarker := F.rightMarker

theorem toCM_step (F : Frag α ι Bool) (w : List α) (p : F.P) (c : FConf ι) (o : List Bool) :
    F.toCM.step w ⟨.run p, c.pos, c.regs, o⟩ =
      ⟨exitCtl (F.δ p (Tape.symbol w c.pos) (tests c.regs)).next, (post F.δ w p c).pos,
        (post F.δ w p c).regs, o⟩ := rfl

theorem exec_toCM (F : Frag α ι Bool) {w : List α} {N : ℕ} {p : F.P} {c c' : FConf ι} {e : Bool}
    (h : Exec F.δ w N p c e c') (o : List Bool) (hb : Bd N c.regs) :
    ∃ n, ((F.toCM.step w)^[n] ⟨.run p, c.pos, c.regs, o⟩).ctl = answer e ∧
      ∀ m ≤ n, Bd N ((F.toCM.step w)^[m] ⟨.run p, c.pos, c.regs, o⟩).regs := by
  induction h with
  | @exit p c e h b =>
    refine ⟨1, ?_, fun m hm => ?_⟩
    · rw [Function.iterate_one, toCM_step, h]
      rfl
    · interval_cases m
      · exact hb
      · rw [Function.iterate_one, toCM_step]
        exact b
  | @step p p' c c' e h b _ ih =>
    obtain ⟨n, hn, hm⟩ := ih b
    have st : F.toCM.step w ⟨.run p, c.pos, c.regs, o⟩ =
        ⟨.run p', (post F.δ w p c).pos, (post F.δ w p c).regs, o⟩ := by
      rw [toCM_step, h]
      rfl
    refine ⟨n + 1, ?_, fun m hm' => ?_⟩
    · rw [Function.iterate_succ_apply, st]
      exact hn
    · cases m with
      | zero => exact hb
      | succ k =>
        rw [Function.iterate_succ_apply, st]
        exact hm k (by omega)

/-- A run of the fragment from the initial configuration is a halting
bounded run of its counter machine. -/
theorem toCM_spec (F : Frag α ι Bool) {w : List α} {N B : ℕ} {c' : FConf ι} {e : Bool}
    (h : F.Run w N ⟨0, fun _ => 0⟩ e c') (hN : N < 2 ^ B) :
    F.toCM.Bounded w B ∧ ∃ t, (F.toCM.conf w t).ctl = answer e := by
  obtain ⟨n, hn, hm⟩ := exec_toCM F h [] (fun _ => Nat.zero_le N)
  change (F.toCM.conf w n).ctl = _ at hn
  replace hm : ∀ m ≤ n, Bd N (F.toCM.conf w m).regs := hm
  have halt : ∀ q, (F.toCM.conf w n).ctl ≠ .run q := by
    intro q
    rw [hn]
    cases e <;> simp [answer, exitCtl]
  refine ⟨fun t i => ?_, n, hn⟩
  rcases Nat.le_total t n with le | le
  · exact lt_of_le_of_lt (hm t le i) hN
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [F.toCM.conf_stable w halt]
    exact lt_of_le_of_lt (hm n le_rfl i) hN

end Frag
end QuantumSpaceGap
