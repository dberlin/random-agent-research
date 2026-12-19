module

public import TMTerm

@[expose] public section
namespace Multi.TM
open SignedRepair

namespace Control

/- Each register occupies a vertical track. A block has a finite set of internal
   states and one exit (`none`), so linking does not require a return stack. -/
abbrev Cell (n : ℕ) := Fin n → Option Bool
abbrev Tape (n : ℕ) := Sweep.Row (Cell n)
variable {n : ℕ}

def blank : Cell n := fun _ => none

def read (a : Cell n) (i : ℕ) : Option Bool := if h : i < n then a ⟨i,h⟩ else none

structure Act (n : ℕ) where
  cell : Option (Cell n) → Cell n → Cell n → Cell n
  quiet : cell (some blank) blank blank = blank

def Act.apply (a : Act n) (u : Tape n) : Tape n :=
  fun j => a.cell (if j = 0 then none else some (u (j-1))) (u j) (u (j+1))

def stay : Act n := ⟨fun _ a _ => a,rfl⟩

structure Block (n : ℕ) where
  Q : Type
  finite : Fintype Q
  start : Q
  go : Q → Cell n → Option Q
  act : Q → Act n

attribute [instance] Block.finite

/-- The time index is an upper bound, including at the exit. -/
inductive Path (M : Block n) : Option M.Q → Tape n → ℕ → Option M.Q → Tape n → Prop where
  | refl {q u k} : Path M q u k q u
  | step {q u k r v} : Path M (M.go q (u 0)) ((M.act q).apply u) k r v →
      Path M (some q) u (k+1) r v

abbrev Runs (M : Block n) (u : Tape n) (k : ℕ) (v : Tape n) :=
  Path M (some M.start) u k none v

variable {M N : Block n} {q r s : Option M.Q} {u v w : Tape n} {k l : ℕ}

theorem Path.mono (h : Path M q u k r v) (le : k ≤ l) : Path M q u l r v := by
  induction h generalizing l with
  | refl => exact .refl
  | step _ ih =>
    cases l with
    | zero => omega
    | succ l => exact .step (ih (by omega))

theorem Path.trans (h : Path M q u k r v) (g : Path M r v l s w) : Path M q u (k+l) s w := by
  induction h with
  | refl => exact g.mono (Nat.le_add_left ..)
  | step _ ih => rw [Nat.succ_add]; exact .step (ih g)

theorem Path.link (h : Path M q u k r v) (f : M.Q → N.Q) (exit : Option N.Q)
    (next : ∀ a c, N.go (f a) c = (M.go a c).elim exit (fun b => some (f b)))
    (acts : ∀ a, N.act (f a) = M.act a) :
    Path N (q.elim exit (fun b => some (f b))) u k (r.elim exit (fun b => some (f b))) v := by
  induction h with
  | refl => exact .refl
  | step _ ih => apply Path.step; rw [next,acts]; exact ih

def single (a : Act n) : Block n := ⟨Unit,inferInstance,(),fun _ _ => none,fun _ => a⟩

theorem single_runs (a : Act n) (u : Tape n) : Runs (single a) u 1 (a.apply u) :=
  .step .refl

def seq (M N : Block n) : Block n where
  Q := M.Q ⊕ N.Q
  finite := inferInstance
  start := .inl M.start
  go := Sum.elim (fun a c => (M.go a c).elim (some (.inr N.start)) (fun b => some (.inl b)))
    (fun a c => (N.go a c).elim none (fun b => some (.inr b)))
  act := Sum.elim M.act N.act

theorem Runs.thenRun (h : Runs M u k v) (g : Runs N v l w) : Runs (seq M N) u (k+l) w :=
  (h.link (N := seq M N) Sum.inl (some (.inr N.start)) (fun _ _ => rfl) (fun _ => rfl)).trans
    (g.link (N := seq M N) Sum.inr none (fun _ _ => rfl) (fun _ => rfl))

abbrev branch (p : Cell n → Bool) (M N : Block n) : Block n where
  Q := Option (M.Q ⊕ N.Q)
  finite := inferInstance
  start := none
  go
    | none, c => if p c then some (some (.inl M.start)) else some (some (.inr N.start))
    | some (.inl a), c => (M.go a c).elim none (fun b => some (some (.inl b)))
    | some (.inr a), c => (N.go a c).elim none (fun b => some (some (.inr b)))
  act := fun a => a.elim stay (Sum.elim M.act N.act)

theorem branch_yes {p : Cell n → Bool} (hp : p (u 0) = true) (h : Runs M u k v) :
    Runs (branch p M N) u (k+1) v := by
  apply Path.step
  change Path _ (if p (u 0) then _ else _) u _ _ _
  rw [hp]
  exact h.link (N := branch p M N) (fun a => some (.inl a)) none (fun _ _ => rfl) (fun _ => rfl)

theorem branch_no {p : Cell n → Bool} (hp : p (u 0) = false) (h : Runs N u k v) :
    Runs (branch p M N) u (k+1) v := by
  apply Path.step
  change Path _ (if p (u 0) then _ else _) u _ _ _
  rw [hp]
  exact h.link (N := branch p M N) (fun a => some (.inr a)) none (fun _ _ => rfl) (fun _ => rfl)

abbrev loop (p : Cell n → Bool) (M : Block n) : Block n where
  Q := Option M.Q
  finite := inferInstance
  start := none
  go
    | none, c => if p c then some (some M.start) else none
    | some a, c => (M.go a c).elim (some none) (fun b => some (some b))
  act := fun a => a.elim stay M.act

abbrev Laps (p : Cell n → Bool) (M : Block n) (u : Tape n) (k : ℕ) (v : Tape n) :=
  Path (loop p M) (some none) u k (some none) v

theorem lap {p : Cell n → Bool} (hp : p (u 0) = true) (h : Runs M u k v) :
    Laps p M u (k+1) v := by
  apply Path.step
  change Path _ (if p (u 0) then _ else _) u _ _ _
  rw [hp]
  exact h.link (N := loop p M) some (some none) (fun _ _ => rfl) (fun _ => rfl)

theorem Laps.finish {p : Cell n → Bool} (h : Laps p M u k v) (hp : p (v 0) = false) :
    Runs (loop p M) u (k+1) v := by
  apply h.trans
  apply Path.step
  change Path _ (if p (v 0) then _ else _) v _ _ _
  rw [hp]
  exact .refl

/- Track primitives, each implemented by one sweep. -/
inductive Op where
  | erase
  | copy (i : ℕ)
  | push (i : ℕ) (b : Bool)
  | pop (i : ℕ)

def Op.eval (a : Op) (l : Option (Cell n)) (c r : Cell n) : Option Bool :=
  match a with
  | .erase => none
  | .copy i => read c i
  | .push i b => l.elim (some b) (fun t => read t i)
  | .pop i => read r i

def write (d : ℕ) (a : Op) : Act n where
  cell := fun l c r j => if j.val = d then a.eval l c r else c j
  quiet := by
    funext j
    cases a <;> simp [Op.eval,read,blank]

def Holds (u : Tape n) (i : ℕ) (x : Bits) := ∀ j, read (u j) i = x[j]?

def Keep (d : ℕ) (u v : Tape n) := ∀ i < d, ∀ j, read (v j) i = read (u j) i

variable {d e i : ℕ} {x : Bits}

theorem Keep.weaken (h : Keep d u v) (le : e ≤ d) : Keep e u v :=
  fun _ hi => h _ (hi.trans_le le)

theorem Keep.trans (h : Keep d u v) (g : Keep d v w) : Keep d u w :=
  fun j hj a => (g j hj a).trans (h j hj a)

theorem Holds.keep (h : Holds u i x) (g : Keep d u v) (hi : i < d) : Holds v i x :=
  fun j => (g i hi j).trans (h j)

theorem Holds.head (h : Holds u i x) : read (u 0) i = x.head? :=
  (h 0).trans List.head?_eq_getElem?.symm

theorem write_keep (a : Op) (u : Tape n) (d : ℕ) : Keep d u ((write d a).apply u) := by
  intro i hi j
  simp [read,Act.apply,write,hi.ne]

theorem read_write (hd : d < n) (a : Op) (u : Tape n) (j : ℕ) :
    read ((write d a).apply u j) d =
      a.eval (if j = 0 then none else some (u (j-1))) (u j) (u (j+1)) := by
  simp [read,hd,Act.apply,write]

theorem erased (hd : d < n) (u : Tape n) : Holds ((write d .erase).apply u) d [] := by
  intro j; rw [read_write hd]; simp [Op.eval]

theorem Holds.copy (h : Holds u i x) (hd : d < n) :
    Holds ((write d (.copy i)).apply u) d x := by
  intro j; rw [read_write hd]; exact h j

theorem Holds.push (h : Holds u i x) (hd : d < n) (b : Bool) :
    Holds ((write d (.push i b)).apply u) d (b :: x) := by
  intro j; rw [read_write hd]
  cases j with
  | zero => rfl
  | succ j => exact h j

theorem Holds.pop (h : Holds u i x) (hd : d < n) :
    Holds ((write d (.pop i)).apply u) d x.tail := by
  intro j; rw [read_write hd,List.getElem?_tail]; exact h (j+1)

/-- The environment names tracks below `d`. Absent entries name a blank track. -/
def Env (d : ℕ) (σ : ℕ → ℕ) (u : Tape n) (ρ : Store) :=
  ∀ i, σ i < d ∧ Holds u (σ i) (ρ[i]?.getD [])

variable {σ : ℕ → ℕ} {ρ : Store}

theorem Env.keep (h : Env d σ u ρ) (g : Keep d u v) : Env d σ v ρ :=
  fun j => ⟨(h j).1, (h j).2.keep g (h j).1⟩

theorem Env.skip (h : Env d σ u ρ) : Env d (fun i => σ (i+1)) u ρ.tail := by
  intro j; rw [List.getElem?_tail]; exact h (j+1)

def extend (d : ℕ) (σ : ℕ → ℕ) : ℕ → ℕ
  | 0 => d+1
  | 1 => d
  | 2 => d+2
  | i+3 => σ i

theorem Env.extendFrame {a b c : Bits} (h : Env d σ u ρ)
    (ha : Holds u (d+1) a) (hb : Holds u d b) (hc : Holds u (d+2) c) :
    Env (d+3) (extend d σ) u (a :: b :: c :: ρ) := by
  rintro (_|_|_|j)
  · exact ⟨by simp [extend],ha⟩
  · exact ⟨by simp [extend],hb⟩
  · exact ⟨by simp [extend],hc⟩
  · exact ⟨(h j).1.trans_le (Nat.le_add_right ..),(h j).2⟩

theorem Env.raise (h : Env d σ u ρ) : Env (d+1) σ u ρ :=
  fun j => ⟨Nat.lt_succ_of_lt (h j).1,(h j).2⟩

theorem Holds.other (h : Holds u i x) (a : Op) (ne : i ≠ d) :
    Holds ((write d a).apply u) i x := by
  intro j; rw [← h j]
  simp [read,Act.apply,write,ne]

def Correct (M : Block n) (d : ℕ) (σ : ℕ → ℕ) (t : Term) :=
  ∀ (u : Tape n) (ρ : Store), Env d σ u ρ →
    ∃ v, Runs M u (4 * (t.run ρ).2) v ∧ Keep d u v ∧ Holds v d (t.run ρ).1

/- One loop lap: test the suffix, evaluate the body in the extended environment,
   then move its result to the accumulator, consume one bit and tick the index. -/
def update (d : ℕ) (B : Block n) : Block n :=
  seq (seq (seq B (single (write (d+1) (.copy (d+3)))))
    (single (write d (.pop d)))) (single (write (d+2) (.push (d+2) true)))

def more (d : ℕ) (c : Cell n) := (read c d).isSome

variable {body : Term} {B : Block n}

theorem update_runs (hd : d+3 < n) (hb : Correct B (d+3) (extend d σ) body)
    (h : Env d σ u ρ) {a : Bits} (ha : Holds u (d+1) a)
    (hs : Holds u d x) (hi : Holds u (d+2) (unary i)) :
    let result := body.run (a :: x :: unary i :: ρ)
    ∃ v, Runs (update d B) u (4 * result.2 + 3) v ∧ Keep d u v ∧
      Holds v (d+1) result.1 ∧ Holds v d x.tail ∧ Holds v (d+2) (unary (i+1)) := by
  obtain ⟨v,run,kept,out⟩ := hb u _ (h.extendFrame ha hs hi)
  let move : Act n := write (d+1) (.copy (d+3))
  let pop : Act n := write d (.pop d)
  let tick : Act n := write (d+2) (.push (d+2) true)
  have run' := ((run.thenRun (single_runs move v)).thenRun
    (single_runs pop _)).thenRun (single_runs tick _)
  have k₁ : Keep (d+1) v (move.apply v) := write_keep _ _ _
  have k₂ : Keep d (move.apply v) (pop.apply (move.apply v)) := write_keep _ _ _
  have k₃ : Keep (d+2) (pop.apply (move.apply v)) (tick.apply (pop.apply (move.apply v))) :=
    write_keep _ _ _
  refine ⟨_,run',(((kept.weaken (by omega)).trans (k₁.weaken (by omega))).trans k₂).trans
    (k₃.weaken (by omega)),?_,?_,?_⟩
  · exact ((out.copy (d := d+1) (by omega)).other (.pop d) (d := d) (by omega)).keep k₃ (by omega)
  · exact (((hs.keep kept (by omega)).keep k₁ (by omega)).pop (d := d) (by omega)).keep k₃ (by omega)
  · rw [unary_succ]
    exact (((hi.keep kept (by omega)).other (.copy (d+3)) (d := d+1) (by omega)).other
      (.pop d) (d := d) (by omega)).push (by omega) true

theorem iter_runs (hd : d+3 < n) (hb : Correct B (d+3) (extend d σ) body)
    (h : Env d σ u ρ) {a : Bits} (ha : Holds u (d+1) a)
    (hs : Holds u d x) (hz : Holds u (d+2) (unary 0)) (i : ℕ) (le : i ≤ x.length) :
    ∃ v, Laps (more d) (update d B) u (4 * (iter body.run ρ x a i).2) v ∧ Keep d u v ∧
      Holds v (d+1) (iter body.run ρ x a i).1 ∧ Holds v d (x.drop i) ∧
      Holds v (d+2) (unary i) := by
  induction i with
  | zero => exact ⟨u,.refl,fun _ _ _ => rfl,ha,by simpa using hs,hz⟩
  | succ i ih =>
    obtain ⟨v,run,kept,acc,src,idx⟩ := ih (by omega)
    obtain ⟨w,step,k',acc',src',idx'⟩ := update_runs hd hb (h.keep kept) acc src idx
    have test : more d (v 0) = true := by
      simp [more,src.head]
      exact le
    simp only [iter]
    rw [List.tail_drop] at src'
    refine ⟨w,?_,kept.trans k',acc',src',idx'⟩
    exact (run.trans (lap test step)).mono (by omega)

theorem fold_correct {S Z : Block n} {s z : Term} (hd : d+3 < n)
    (hs : Correct S d σ s) (hz : Correct Z (d+1) σ z)
    (hb : Correct B (d+3) (extend d σ) body) :
    Correct (seq (seq (seq (seq S Z) (single (write (d+2) .erase)))
      (loop (more d) (update d B))) (single (write d (.copy (d+1))))) d σ (.fold s z body) := by
  intro u ρ h
  obtain ⟨v,rs,ks,src⟩ := hs u ρ h
  obtain ⟨w,rz,kz,acc⟩ := hz v ρ (h.keep ks).raise
  let init : Act n := write (d+2) .erase
  have ki : Keep (d+2) w (init.apply w) := write_keep _ _ _
  have pre := (ks.trans (kz.weaken (by omega))).trans (ki.weaken (by omega))
  have src' := (src.keep kz (by omega)).keep ki (by omega)
  obtain ⟨y,rl,kl,out,last,_⟩ := iter_runs hd hb (h.keep pre)
    (acc.keep ki (by omega)) src' (erased (by omega) _) _ le_rfl
  have test : more d (y 0) = false := by simp [more,last.head]
  have run := (((rs.thenRun rz).thenRun (single_runs init w)).thenRun
    (rl.finish test)).thenRun (single_runs (write d (.copy (d+1))) y)
  simp only [Term.run]
  exact ⟨_,run.mono (by omega),(pre.trans kl).trans (write_keep _ _ _),out.copy (by omega)⟩

/-- A syntax-dependent number of scratch tracks suffices, including for nested
    folds. The bound is independent of the words and the number of iterations. -/
theorem compile (t : Term) : ∃ m : ℕ, ∀ {n d : ℕ}, d+m < n → ∀ σ,
    ∃ M : Block n, Correct M d σ t := by
  induction t with
  | pick i =>
    refine ⟨0,fun {_ d} hd σ => ⟨single (write d (.copy (σ i))),?_⟩⟩
    intro u ρ h
    exact ⟨_,(single_runs _ u).mono (by simp [Term.run]),write_keep _ _ _,(h i).2.copy hd⟩
  | nil =>
    refine ⟨0,fun {_ d} hd _ => ⟨single (write d .erase),?_⟩⟩
    intro u ρ _
    exact ⟨_,(single_runs _ u).mono (by simp [Term.run]),write_keep _ _ _,erased hd u⟩
  | cons b t ih =>
    obtain ⟨m,ih⟩ := ih
    refine ⟨m,fun {_ d} hd σ => ?_⟩
    obtain ⟨M,hm⟩ := ih hd σ
    refine ⟨seq M (single (write d (.push d b))),?_⟩
    intro u ρ h
    obtain ⟨v,run,kept,out⟩ := hm u ρ h
    simp only [Term.run]
    exact ⟨_,(run.thenRun (single_runs _ v)).mono (by omega),kept.trans (write_keep _ _ _),
      out.push (by omega) b⟩
  | tail t ih =>
    obtain ⟨m,ih⟩ := ih
    refine ⟨m,fun {_ d} hd σ => ?_⟩
    obtain ⟨M,hm⟩ := ih hd σ
    refine ⟨seq M (single (write d (.pop d))),?_⟩
    intro u ρ h
    obtain ⟨v,run,kept,out⟩ := hm u ρ h
    simp only [Term.run]
    exact ⟨_,(run.thenRun (single_runs _ v)).mono (by omega),kept.trans (write_keep _ _ _),
      out.pop (by omega)⟩
  | skip t ih =>
    obtain ⟨m,ih⟩ := ih
    refine ⟨m,fun {_ d} hd σ => ?_⟩
    obtain ⟨M,hm⟩ := ih hd (fun i => σ (i+1))
    refine ⟨M,?_⟩
    intro u ρ h
    obtain ⟨v,run,kept,out⟩ := hm u _ h.skip
    simp only [Term.run]
    exact ⟨v,run.mono (by omega),kept,out⟩
  | cond t b y z it iy iz =>
    obtain ⟨a,it⟩ := it
    obtain ⟨c,iy⟩ := iy
    obtain ⟨e,iz⟩ := iz
    refine ⟨max a (max c e),fun {n d} hd σ => ?_⟩
    obtain ⟨T,ht⟩ := it (n := n) (d := d) (by omega) σ
    obtain ⟨Y,hy⟩ := iy (n := n) (d := d) (by omega) σ
    obtain ⟨Z,hz⟩ := iz (n := n) (d := d) (by omega) σ
    let p := fun a : Cell n => decide (read a d = b)
    refine ⟨seq T (branch p Y Z),?_⟩
    intro u ρ h
    obtain ⟨v,run,kept,out⟩ := ht u ρ h
    simp only [Term.run]
    split
    · rename_i eq
      obtain ⟨w,ry,ky,oy⟩ := hy v ρ (h.keep kept)
      have hp : p (v 0) = true := by simp [p,out.head,eq]
      exact ⟨w,(run.thenRun (branch_yes (N := Z) hp ry)).mono (by omega),kept.trans ky,oy⟩
    · rename_i ne
      obtain ⟨w,rz,kz,oz⟩ := hz v ρ (h.keep kept)
      have hp : p (v 0) = false := by simp [p,out.head,ne]
      exact ⟨w,(run.thenRun (branch_no (M := Y) hp rz)).mono (by omega),kept.trans kz,oz⟩
  | fold s z body is iz ib =>
    obtain ⟨a,is⟩ := is
    obtain ⟨c,iz⟩ := iz
    obtain ⟨e,ib⟩ := ib
    refine ⟨3 + max a (max c e),fun {n d} hd σ => ?_⟩
    obtain ⟨S,hs⟩ := is (n := n) (d := d) (by omega) σ
    obtain ⟨Z,hz⟩ := iz (n := n) (d := d+1) (by omega) σ
    obtain ⟨B,hb⟩ := ib (n := n) (d := d+3) (by omega) (extend d σ)
    exact ⟨_,fold_correct (by omega) hs hz hb⟩

/- Track 0 is the input, 1 stays blank for missing arguments, 2 holds the
   certificate and 3 is the result. In guessing mode the two extra states
   alternate between the continue/stop choice and the actual bit choice. -/
def layout : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | _+2 => 1

def Loaded (u : Tape n) (x c : Bits) := Holds u 0 x ∧ Holds u 1 [] ∧ Holds u 2 c

variable {c : Bits}

theorem Loaded.one (h : Loaded u x []) : Env 3 layout u [x] := by
  rintro (_|_|i)
  · exact ⟨by decide,h.1⟩
  · exact ⟨by decide,h.2.2⟩
  · exact ⟨by simp [layout],by simpa [layout] using h.2.1⟩

theorem Loaded.two (h : Loaded u x c) : Env 3 layout u [x,c] := by
  rintro (_|_|i)
  · exact ⟨by decide,h.1⟩
  · exact ⟨by decide,h.2.2⟩
  · exact ⟨by simp [layout],by simpa [layout] using h.2.1⟩

theorem Loaded.push (h : Loaded u x c) (hn : 3 < n) (b : Bool) :
    Loaded ((write 2 (.push 2 b)).apply u) x (b :: c) :=
  ⟨h.1.other _ (by decide),h.2.1.other _ (by decide),h.2.2.push (by omega) b⟩

abbrev State (M : Block n) := Bool ⊕ Option M.Q

def action (M : Block n) (guess : Bool) (q : State M) (b : Bool) : Act n :=
  match q with
  | .inl true => write 2 (.push 2 (guess && b))
  | .inr (some s) => M.act s
  | _ => stay

def machine (M : Block n) (guess : Bool) : Sweep (State M) (Cell n) where
  start := if guess then .inl false else .inr (some M.start)
  blank := blank
  bit := fun b j => if j.val = 0 then some b else none
  halt
    | .inr none => true
    | _ => false
  accept := fun _ a => !guess || more 3 a
  output := fun a => read a 3
  next
    | .inl false, _, b => if guess && b then .inl true else .inr (some M.start)
    | .inl true, _, _ => .inl false
    | .inr (some s), a, _ => .inr (M.go s a)
    | .inr none, _, _ => .inr none
  cell := fun q _ b => (action M guess q b).cell

theorem quiet (M : Block n) (g : Bool) : (machine M g).Quiet :=
  fun q _ b => (action M g q b).quiet

theorem deterministic (M : Block n) : (machine M false).Deterministic := by
  constructor
  · rintro (b|s) _ _
    · cases b <;> rfl
    · cases s <;> rfl
  · rintro (b|s) _ _ _ _ _
    · cases b <;> rfl
    · cases s <;> rfl

theorem loaded_initial (M : Block n) (hn : 3 < n) (g : Bool) (x : Bits) :
    Loaded ((machine M g).initial x) x [] := by
  have h₀ : 0 < n := by omega
  have h₁ : 1 < n := by omega
  have h₂ : 2 < n := by omega
  refine ⟨?_,?_,?_⟩ <;> intro j <;> cases eq : x[j]? <;>
    simp [Sweep.initial,eq,machine,read,blank,h₀,h₁,h₂]

variable {g : Bool} {a : State M}

theorem Path.finish (h : Path M q u k r v)
    (f : (machine M g).Finishes (.inr r) v l a w) :
    ∃ j ≤ k+l, (machine M g).Finishes (.inr q) u j a w := by
  induction h with
  | refl => exact ⟨l,Nat.le_add_left ..,f⟩
  | step _ ih =>
    obtain ⟨j,le,f'⟩ := ih f
    exact ⟨j+1,by omega,.more (b := false) rfl f'⟩

theorem Path.invert (h : Path M q u k r v)
    (f : (machine M g).Finishes (.inr q) u l a w) :
    ∃ j, (machine M g).Finishes (.inr r) v j a w := by
  induction h generalizing l with
  | refl => exact ⟨l,f⟩
  | step _ ih =>
    cases f with
    | stop h => cases h
    | more _ f' => exact ih f'

theorem Runs.finish (h : Runs M u k v) (g : Bool) :
    ∃ j ≤ k, (machine M g).Finishes (.inr (some M.start)) u j (.inr none) v :=
  Path.finish (l := 0) h (.stop rfl)

theorem Runs.unique (h : Runs M u k v)
    (f : (machine M g).Finishes (.inr (some M.start)) u l a w) : w = v := by
  obtain ⟨j,f'⟩ := h.invert f
  cases f' with
  | stop => rfl
  | more e => cases e

theorem preload (M : Block n) (hn : 3 < n) (x c : Bits) :
    ∃ v, Loaded v x c ∧ ∀ k a w, (machine M true).Finishes (.inl false) v k a w →
      (machine M true).Finishes (.inl false) ((machine M true).initial x) (k + 2*c.length) a w := by
  induction c with
  | nil => exact ⟨_,loaded_initial M hn true x,fun _ _ _ h => by simpa using h⟩
  | cons b c ih =>
    obtain ⟨v,h,pre⟩ := ih
    refine ⟨_,h.push hn b,?_⟩
    intro k a w f
    rw [show k + 2*(b :: c).length = k+2 + 2*c.length by simp; omega]
    exact pre _ _ _ (.more (b := true) rfl (.more (b := b) rfl f))

theorem preload_inv (hn : 3 < n) (h : Loaded u x c)
    (f : (machine M true).Finishes (.inl false) u k a w) :
    ∃ c v l, Loaded v x c ∧ (machine M true).Finishes (.inr (some M.start)) v l a w := by
  induction k using Nat.strong_induction_on generalizing u c with
  | ind k ih =>
    cases f with
    | stop e => cases e
    | @more _ _ bit j _ _ _ f' =>
      cases bit with
      | false => exact ⟨c,u,j,h,f'⟩
      | true =>
        cases f' with
        | stop e => cases e
        | @more _ _ b i _ _ _ f'' => exact ih i (by omega) (h.push hn b) f''

end Control
open Control

theorem Term.sweep (t : Term) :
    ∃ (Q A : Type) (_ : Finite Q) (_ : Finite A) (S : Sweep Q A) (p : ℕ → ℕ),
      Poly p ∧ S.Quiet ∧ S.Deterministic ∧ ∀ x : Bits,
        ∃ k ≤ p ((t.run [x]).2 + x.length), ∃ q u,
          S.Finishes S.start (S.initial x) k q u ∧ S.accept q (u 0) = true ∧
          ∀ i, S.output (u i) = (t.run [x]).1[i]? := by
  obtain ⟨m,build⟩ := compile t
  obtain ⟨M,correct⟩ := build (d := 3) (n := 3+m+1) (by omega) layout
  refine ⟨State M,Cell (3+m+1),inferInstance,inferInstance,machine M false,_,
    (Poly.const 4).mul .arg,quiet M false,deterministic M,?_⟩
  intro x
  obtain ⟨v,h,_,out⟩ := correct _ _ (loaded_initial M (by omega) false x).one
  obtain ⟨k,le,f⟩ := h.finish false
  exact ⟨k,by omega,_,v,f,rfl,out⟩

theorem Term.guessSweep (t : Term) :
    ∃ (Q A : Type) (_ : Finite Q) (_ : Finite A) (S : Sweep Q A) (p : ℕ → ℕ),
      Poly p ∧ S.Quiet ∧
      (∀ x c : Bits, (t.run [x,c]).1 ≠ [] →
        ∃ k ≤ p ((t.run [x,c]).2 + x.length + c.length), ∃ q u,
          S.Finishes S.start (S.initial x) k q u ∧ S.accept q (u 0) = true) ∧
      ∀ x k q u, S.Finishes S.start (S.initial x) k q u → S.accept q (u 0) = true →
        ∃ c, (t.run [x,c]).1 ≠ [] := by
  obtain ⟨m,build⟩ := compile t
  obtain ⟨M,correct⟩ := build (d := 3) (n := 3+m+1) (by omega) layout
  have hn : 3 < 3+m+1 := by omega
  refine ⟨State M,Cell (3+m+1),inferInstance,inferInstance,machine M true,_,
    ((Poly.const 4).mul .arg).add (.const 1),quiet M true,?_,?_⟩
  · intro x c ne
    obtain ⟨u,h,pre⟩ := preload M hn x c
    obtain ⟨v,run,_,out⟩ := correct _ _ h.two
    obtain ⟨k,le,f⟩ := run.finish true
    have full := pre (k+1) _ _ (.more (b := false) rfl f)
    refine ⟨_,?_,_,v,full,?_⟩
    · omega
    · change (false || more 3 (v 0)) = true
      simp [more,out.head,ne]
  · intro x k q u f acc
    obtain ⟨c,v,l,h,f'⟩ := preload_inv hn (loaded_initial M hn true x) f
    obtain ⟨w,run,_,out⟩ := correct _ _ h.two
    have eq := run.unique f'
    change (false || more 3 (u 0)) = true at acc
    refine ⟨c,fun e => ?_⟩
    simp [eq,more,out.head,e] at acc

end Multi.TM
