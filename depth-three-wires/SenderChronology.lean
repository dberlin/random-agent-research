import SenderOutput

namespace DepthThree.Sender.Chronology
open Finset Nested Pretest Placement First.Frozen Classical
noncomputable section

/-! The chronological transcript of a layered wiring. Both gate layers and
slot identities are computed before any replies. A slot can be answered
using just its sender's view and the bits at strictly earlier layers. -/

variable {n W h b M l B ℓ k : ℕ} {V : Type*} [DecidableEq V]
  {A : V → Type*} [∀ v, CommMonoid (A v)]
  {G₀ : Wiring V W} {site : Fin n ↪ V} {P : First G₀ site A}
  {U : Finset (Fin n)} {w : ℕ → ℕ} {L : List Slot}
  {q : Packed U (fun a => pins G₀.src (site a)) w L}
  {R : Finset (Fin M)} {F : P.Frozen q h b l B R}

/-- Layer numbers here start at zero. The target check prevents the same
vertex being charged twice in different layers. `enc` can be any of the
embeddings supplied by `Layer.encode`. -/
structure Stack (F : P.Frozen q h b l B R) (ℓ : ℕ) where
  stops : ℕ → Finset V
  incoming : ℕ → V → Finset (Fin W)
  bias : ℕ → ∀ v, A v
  pin : ℕ → ∀ v, ∀ e, A (G₀.src e) → A v
  valid : ∀ j v, ∀ e ∈ incoming j v, G₀.dst e = v
  level : V → ℕ
  first : ∀ v, ∀ e ∈ P.wires v, level v = 0
  later : ∀ j v, ∀ e ∈ incoming j v, level v = j+1
  enc : ∀ v, A v ↪ Bits ℓ
  bounded : Bounded h L

inductive Part where
  | win | near | far
  deriving DecidableEq

instance : Fintype Part := ⟨{.win,.near,.far},by intro p; cases p <;> simp⟩

/-- `single 0` is the joint row/program. The other singletons are inner
owners. `joint i` consists of the base label and all owners deeper than i. -/
inductive Voice where
  | single (i : ℕ)
  | joint (i : ℕ)
  deriving DecidableEq

def Voice.sees (x y : Bits b × Data) : Voice → Prop
  | .single i => owns i x y
  | .joint i => suffix owns pairEq (i+1) x y

lemma Voice.refl (s : Voice) (x : Bits b × Data) : s.sees x x := by
  have own (i : ℕ) : owns i x x := by cases i <;> simp [owns,Same]
  cases s with
  | single i => exact own i
  | joint i => exact ⟨rfl,fun j _ => own j⟩

lemma Voice.congr (s : Voice) {x y : Bits b × Data} (eq : s.sees x y)
    (z : Bits b × Data) : s.sees x z ↔ s.sees y z := by
  have one (i : ℕ) (e : owns i x y) : owns i x z ↔ owns i y z := by
    cases i with
    | zero =>
      change x.2.row = y.2.row ∧ x.2.ctl = y.2.ctl at e
      simp [owns,Same,e.1,e.2]
    | succ i =>
      change x.2.inner (i+1) = y.2.inner (i+1) at e
      simp [owns,Same,e]
  cases s with
  | single i => exact one i eq
  | joint i =>
    change suffix owns pairEq (i+1) x y at eq
    exact ⟨fun a => ⟨eq.1.symm.trans a.1,fun j hj => (one j (eq.2 j hj)).mp (a.2 j hj)⟩,
      fun a => ⟨eq.1.trans a.1,fun j hj => (one j (eq.2 j hj)).mpr (a.2 j hj)⟩⟩

structure Packet (V : Type*) (h : ℕ) where
  time : Fin h
  gate : V
  winner : Fin h
  part : Part
  deriving Fintype

def Packet.voice (p : Packet V h) : Voice :=
  match p.part with
  | .win => .single p.winner.val
  | .near => .single (p.winner.val+1)
  | .far => .joint (p.winner.val+1)

private theorem schedule {I : Type*} [Fintype I] (time : I → ℕ) :
    ∃ e : Fin (Fintype.card I) ≃ I, ∀ s t, time (e s) < time (e t) → s < t := by
  let f : I → ℕ ×ₗ Fin (Fintype.card I) := fun i => toLex (time i,Fintype.equivFin I i)
  let : LinearOrder I := LinearOrder.lift' f
    (fun _ _ eq => (Fintype.equivFin I).injective (congrArg (fun z => (ofLex z).2) eq))
  let e := Fintype.orderIsoFinOfCardEq I rfl
  refine ⟨e.toEquiv,fun s t lt => e.lt_iff_lt.mp ?_⟩
  change f (e s) < f (e t)
  exact Prod.Lex.left _ _ lt

namespace Stack
variable (C : Stack F ℓ)

def stop (v : V) (i : ℕ) := decide (v ∈ C.stops i)

def stage : ℕ → Layer V W A (Bits b × Data)
  | 0 => F.installed
  | j+1 => (stage j).wire (h-1-j) C.stop (C.incoming j) G₀.src (C.bias j) (C.pin j)

/-- Independent forward evaluation on the entire physical word, without
reference to the statuses, transcript or simulation. -/
def eval (x : Fin n → G) : ℕ → ∀ v, A v
  | 0,v => P.bias v * ∏ e ∈ P.wires v, P.pin v e (x (P.input e))
  | j+1,v => C.bias j v * ∏ e ∈ C.incoming j v, C.pin j v e (eval x j (G₀.src e))

theorem actual (x : Bits b × Data) (j : ℕ) (v : V) :
    C.eval (q.raw (F.input x)) j v = (C.stage j).eval v x := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    rw [eval,stage]
    exact congrArg (C.bias j v * ·) (prod_congr rfl fun e _ =>
      congrArg (C.pin j v e) (ih _))

theorem hit (j : ℕ) (v : V) (i : ℕ) (top : priority ((C.stage j).owners v) = some i) :
    v ∈ G₀.hit ((q.roots i).map site) (C.stops i) j := by
  induction j generalizing v i with
  | zero => exact (P.priority_contact q C.bounded top).2.2
  | succ j ih =>
    exact (C.stage j).wire_hit (h-1-j) G₀ (fun a => (q.roots a).map site) C.stops j
      (fun u a hu _ => ih u a hu) (C.incoming j) (C.valid j) (C.bias j) (C.pin j) v i top

def charged (j : ℕ) (v : V) (i : ℕ) (a : Part) :=
  priority ((C.stage j).owners v) = some i ∧ i ≤ h-1-j ∧
    match a with
    | .win => C.stop v i = true
    | _ => i < h-1

/-- The first tail omits the frozen contribution. Later tails include the
mixed inputs. Neither lower packet exists at the innermost priority. -/
def state (j : ℕ) (v : V) (i : ℕ) (a : Part) (x : Bits b × Data) : A v :=
  match a with
  | .win => (C.stage j).high v i x
  | .near => (C.stage j).next v i x
  | .far => if j = 0 then (C.stage j).tail v i x else (C.stage j).far v i x

abbrev Entry := {p : Packet V h // C.charged p.time p.gate p.winner p.part} × Fin ℓ

variable [Fintype V]

abbrev length := Fintype.card C.Entry

def order : Fin C.length ≃ C.Entry :=
  (schedule (fun z : C.Entry => z.1.val.time.val)).choose

def packet (s : Fin C.length) := (C.order s).1.val

theorem before (s t : Fin C.length) (lt : (C.packet s).time.val < (C.packet t).time.val) :
    s < t := (schedule (fun z : C.Entry => z.1.val.time.val)).choose_spec s t lt

def record (x : Bits b × Data) : Bits C.length := fun s =>
  let p := C.packet s
  C.enc p.gate (C.state p.time p.gate p.winner p.part x) (C.order s).2

/-- The cylinder before reading layer `j`. The unused suffix of `t` is
irrelevant, including all the other slots within this same layer. -/
def history (t : Bits C.length) (j : ℕ) : Set (Bits b × Data) :=
  {x | x ∈ F.live ∧ ∀ s, (C.packet s).time.val < j → C.record x s = t s}

lemma earlier (t : Bits C.length) {i j : ℕ} (le : i ≤ j) :
    C.history t j ⊆ C.history t i :=
  fun _ hx => ⟨hx.1,fun s hs => hx.2 s (hs.trans_le le)⟩

lemma read_state {t : Bits C.length} {j i : ℕ} {v : V} {a : Part}
    (hj : j < h) (pay : C.charged j v i a)
    {x y : Bits b × Data} (hx : x ∈ C.history t (j+1)) (hy : y ∈ C.history t (j+1)) :
    C.state j v i a x = C.state j v i a y := by
  apply (C.enc v).injective
  funext d
  let p : Packet V h := ⟨⟨j,hj⟩,v,⟨i,by have := pay.2.1; omega⟩,a⟩
  let z : C.Entry := (⟨p,pay⟩,d)
  obtain ⟨s,hs⟩ := C.order.surjective z
  have lt : (C.packet s).time.val < j+1 := by rw [packet,hs]; exact Nat.lt_succ_self _
  have eq := (hx.2 s lt).trans (hy.2 s lt).symm
  unfold record packet at eq
  rw [hs] at eq
  exact eq

theorem sent (t : Bits C.length) (j : ℕ) (hj : j < h)
    (x : Bits b × Data) (hx : x ∈ C.history t (j+1))
    (y : Bits b × Data) (hy : y ∈ C.history t (j+1)) :
    (C.stage j).sent (h-1-j) C.stop x y := by
  have get := fun {v i a} (pay : C.charged j v i a) => C.read_state hj pay hx hy
  cases j with
  | zero =>
    refine F.sent hx.1 hy.1 C.stop C.bounded ?_ ?_
    · intro v i top lt
      exact ⟨get (a := .near) (v := v) (i := i) ⟨top,lt.le,lt⟩,
        get (a := .far) (v := v) (i := i) ⟨top,lt.le,lt⟩⟩
    · intro v i top st
      have := (P.priority_contact q C.bounded top).2.1
      exact get (a := .win) (v := v) (i := i) ⟨top,by omega,st⟩
  | succ j =>
    intro v i top le
    have lt : i < h-1 := by omega
    exact ⟨get (a := .near) (v := v) (i := i) ⟨top,le,lt⟩,
      get (a := .far) (v := v) (i := i) ⟨top,le,lt⟩,
      fun st => get (a := .win) (v := v) (i := i) ⟨top,le,st⟩⟩

theorem locality (t : Bits C.length) (j : ℕ) (hj : j < h) (v : V) :
    (C.stage j).Local owns pairEq v (C.history t j) (h-1-j) := by
  induction j generalizing v with
  | zero =>
    have base : C.history t 0 = F.live := by ext; simp [history]
    rw [base]; exact F.local_first v
  | succ j ih =>
    rw [stage,show h-1-(j+1) = h-1-j-1 by omega]
    exact (C.stage j).propagate (h-1-j) C.stop owns pairEq (by omega) (ih (by omega))
      (C.earlier t (Nat.le_succ j)) (C.sent t j (by omega)) _ _ _ _ v

/-- A bit at a charged gate is a function of the specified view on every
fixed earlier history, not just on a reference input. -/
theorem bit_local (t : Bits C.length) (s : Fin C.length)
    {x y : Bits b × Data} (hx : x ∈ C.history t (C.packet s).time)
    (hy : y ∈ C.history t (C.packet s).time) (eq : (C.packet s).voice.sees x y) :
    C.record x s = C.record y s := by
  let p := C.packet s
  have pay : C.charged p.time p.gate p.winner p.part := (C.order s).1.property
  have loc := C.locality t _ p.time.isLt p.gate
  obtain ⟨near,far,win,_⟩ := (C.stage p.time).transition owns pairEq p.gate loc
    pay.1 pay.2.1 hx hy
  suffices e : C.state p.time p.gate p.winner p.part x =
      C.state p.time p.gate p.winner p.part y from
    congrArg (fun z => C.enc p.gate z (C.order s).2) e
  change p.voice.sees x y at eq
  unfold state
  unfold Packet.voice at eq
  cases a : p.part <;> rw [a] at eq
  · exact win eq
  · exact near eq
  · change suffix owns pairEq (p.winner.val+2) x y at eq
    by_cases zero : p.time.val = 0
    · simpa only [ite_eq_left zero] using
        (C.stage p.time).tail_part p.gate p.winner.val
          (fun i hi => loc.owner i x hx y hy (eq.2 i hi))
    · simpa only [ite_eq_right zero] using far eq

/-- A total reply function, including on impossible supplied histories.
Its existential witness is only a definition of a function of the view;
no witness or auxiliary information is sent. -/
def answer (x : Bits b × Data) : Reply C.length := fun s t =>
  decide (∃ y ∈ C.history t (C.packet s).time, (C.packet s).voice.sees x y ∧ C.record y s = true)

theorem sender {x y : Bits b × Data} (s : Fin C.length) (eq : (C.packet s).voice.sees x y) :
    C.answer x s = C.answer y s := by
  funext t
  simp only [answer,Voice.congr _ eq]

lemma prior (t : Bits C.length) (s : Fin C.length) :
    C.history (past t s) (C.packet s).time = C.history t (C.packet s).time := by
  ext x
  exact and_congr_right fun _ => forall_congr' fun u => forall_congr' fun lt => by
    rw [past,ite_eq_left (C.before u s lt)]

lemma answer_eq {t : Bits C.length} (s : Fin C.length) {x : Bits b × Data}
    (hx : x ∈ C.history t (C.packet s).time) :
    C.answer x s (past t s) = C.record x s := by
  apply Bool.eq_iff_iff.mpr
  rw [answer,decide_eq_true_eq,C.prior]
  exact ⟨fun ⟨y,hy,e,bit⟩ => (C.bit_local t s hx hy e).trans bit,
    fun bit => ⟨x,hx,Voice.refl _ _,bit⟩⟩

/-- The sender-local run is exactly the charged bits of actual gate
evaluations. This is also uniqueness for arbitrary supplied tapes. -/
theorem replay (x : Bits b × Data) (hx : x ∈ F.live) (t : Bits C.length) :
    (∀ s, t s = C.answer x s (past t s)) ↔ t = C.record x := by
  constructor
  · intro run
    have ok (j : ℕ) : x ∈ C.history t j := by
      induction j with
      | zero => exact ⟨hx,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
      | succ j ih =>
        exact ⟨hx,fun s lt => ((run s).trans (C.answer_eq s
          (C.earlier t (Nat.le_of_lt_succ lt) ih))).symm⟩
    exact funext fun s => ((ok h).2 s (C.packet s).time.isLt).symm
  · rintro rfl s
    exact (C.answer_eq s (t := C.record x) ⟨hx,fun _ _ => rfl⟩).symm

theorem final_cut (hp : 0 < h) (t : Bits C.length) :
    (∀ v, (C.stage (h-1)).Local owns pairEq v (C.history t (h-1)) 0) ∧
    C.history t h ⊆ C.history t (h-1) ∧
    ∀ x ∈ C.history t h, ∀ y ∈ C.history t h, (C.stage (h-1)).sent 0 C.stop x y := by
  refine ⟨fun v => by simpa using C.locality t (h-1) (by omega) v,
    C.earlier t (by omega),?_⟩
  simpa only [Nat.sub_self,show h-1+1 = h by omega] using C.sent t (h-1) (by omega)

theorem split (hp : 0 < h) (t : Bits C.length) (v : V) :
    (∀ x ∈ C.history t h, ∀ y ∈ C.history t h, owns 0 x y →
      (C.stage (h-1)).eval v x = (C.stage (h-1)).eval v y) ∨
    (∀ x ∈ C.history t h, ∀ y ∈ C.history t h, suffix owns pairEq 1 x y →
      (C.stage (h-1)).eval v x = (C.stage (h-1)).eval v y) := by
  obtain ⟨loc,sub,hist⟩ := C.final_cut hp t
  exact (C.stage (h-1)).last C.stop owns pairEq loc sub hist v

/-! Charging the actual bit indices to contacts and stops. -/

def slots (a : Voice) := univ.filter fun s => (C.packet s).voice = a

def contacts (i : ℕ) := G₀.reach (h-i) (C.stops i) ((q.roots i).map site)

def payers : Voice → Finset V
  | .single 0 => C.stops 0
  | .single (i+1) => C.contacts i ∪ C.stops (i+1)
  | .joint 0 => ∅
  | .joint (i+1) => C.contacts i

lemma charged_level (s : Fin C.length) :
    C.level (C.packet s).gate = (C.packet s).time.val := by
  let p := C.packet s
  have pay : C.charged p.time p.gate p.winner p.part := (C.order s).1.property
  obtain ⟨e,he,_⟩ := (C.stage p.time).mem_owners.mp ((priority_spec ..).mp pay.1).1
  change C.level p.gate = p.time.val
  cases hj : p.time.val with
  | zero => rw [hj] at he; exact C.first _ e he
  | succ j => rw [hj] at he; exact C.later j _ e he

lemma charged_gate (s : Fin C.length) :
    (C.packet s).gate ∈ C.payers (C.packet s).voice := by
  let p := C.packet s
  have pay : C.charged p.time p.gate p.winner p.part := (C.order s).1.property
  have contact : p.gate ∈ C.contacts p.winner.val := by
    have := pay.2.1
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (by omega : p.time.val < h-p.winner.val),
      C.hit _ _ _ pay.1⟩
  change p.gate ∈ C.payers p.voice
  unfold Packet.voice
  cases a : p.part with
  | near => exact mem_union_left _ contact
  | far => exact contact
  | win =>
    rw [a] at pay
    have st : p.gate ∈ C.stops p.winner.val := of_decide_eq_true pay.2.2
    cases i : p.winner.val with
    | zero => rw [i] at st; exact st
    | succ i => rw [i] at st; exact mem_union_right _ st

omit [DecidableEq V] [Fintype V] in
private lemma packet_eq {p r : Packet V h} (time : p.time = r.time) (gate : p.gate = r.gate)
    (owner : p.winner = r.winner) (who : p.voice = r.voice) : p = r := by
  cases p with
  | mk j v i a =>
    cases r with
    | mk j' v' i' a' =>
      dsimp only at time gate owner
      subst j' v' i'
      cases a <;> cases a' <;> simp_all [Packet.voice]

def bill (a : Voice) : ↥(C.slots a) ↪ ↥(C.payers a) × Fin ℓ where
  toFun s := (⟨(C.packet s).gate,by
    have found := C.charged_gate s
    rw [(mem_filter.mp s.property).2] at found
    exact found⟩,(C.order s).2)
  inj' := by
    intro s t eq
    have gate : (C.packet s).gate = (C.packet t).gate :=
      congrArg (fun z => z.1.val) eq
    have time : (C.packet s).time = (C.packet t).time := Fin.ext
      ((C.charged_level s).symm.trans ((congrArg C.level gate).trans (C.charged_level t)))
    have top (u : Fin C.length) : priority ((C.stage (C.packet u).time).owners
        (C.packet u).gate) = some (C.packet u).winner.val := (C.order u).1.property.1
    have htop := top s
    rw [time,gate,top] at htop
    have ident := packet_eq time gate (Fin.ext (Option.some.inj htop.symm))
      ((mem_filter.mp s.property).2.trans (mem_filter.mp t.property).2.symm)
    have bit := congrArg Prod.snd eq
    exact Subtype.ext (C.order.injective (Prod.ext (Subtype.ext ident) bit))

/-- The exact input needed by `Hierarchy.local_slots`. -/
theorem column_pay (i : ℕ) (a : Voice) (ha : a = .single (i+1) ∨ a = .joint (i+1)) :
    Nonempty (↥(C.slots a) ↪ (↥(C.contacts i) ⊕ ↥(C.stops (i+1))) × Fin ℓ) := by
  apply Function.Embedding.nonempty_of_card_le
  refine (Fintype.card_le_of_injective _ (C.bill a).injective).trans ?_
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_coe]
  apply Nat.mul_le_mul_right
  rcases ha with rfl|rfl
  · exact card_union_le ..
  · exact Nat.le_add_right ..

/-! Assemble the column bank itself. The child labels at depth `i+1`
are never resampled: one fresh vector extends their full witnesses. -/

def under (i : ℕ) : Voice → Prop
  | .single j => i < j
  | .joint j => i ≤ j

lemma mem_slots (s : Fin C.length) (a : Voice) :
    s ∈ C.slots a ↔ (C.packet s).voice = a := by simp [slots]

lemma bottom_slots (s : Fin C.length) :
    s ∈ C.slots (.joint (h-1)) ↔ under (h-1) (C.packet s).voice := by
  let p := C.packet s
  have pay : C.charged p.time p.gate p.winner p.part := (C.order s).1.property
  rw [mem_slots]
  change p.voice = _ ↔ under _ p.voice
  unfold Packet.voice
  have := p.winner.isLt
  cases a : p.part <;> rw [a] at pay <;> simp [under] <;> have := pay.2.2 <;> omega

structure Columns (C : Stack F ℓ) (i d a : ℕ) where
  T : Type
  bank : Bank C.length a T
  col : T → Bits b × Data
  live : ∀ u ∈ bank.raw, col u ∈ F.live
  cover : ∀ s, s ∈ bank.slots ↔ under i (C.packet s).voice
  reply : ∀ u, ∀ s ∈ bank.slots, bank.answer u s = C.answer (col u) s
  observe : ∀ u ∈ bank.raw,
    truncate a (reduced h w (F.input (col u)) d i) = bank.output u

def base : Columns C (h-1) 0 b where
  T := Bits b
  bank := Bank.source F.X (C.slots (.joint (h-1))) (fun x => C.answer (x,First.blank))
  col x := (x,First.blank)
  live _ hx := hx
  cover := C.bottom_slots
  reply _ _ _ := rfl
  observe u hu := F.sound u hu _

variable {a i d : ℕ}

/-- Install only the indicated owner's bits. Out-of-range coordinates
are zero, including on sender views larger than the physical forest. -/
def put (i : ℕ) (u : Bits a) (x : Bits b × Data) : Bits b × Data :=
  let bits := fun j => if hj : j < a then u ⟨j,hj⟩ else false
  (x.1,{x.2 with inner := Function.update x.2.inner i bits})

lemma deeper (i : ℕ) (u : Bits a) (x : Bits b × Data) {r : ℕ} (lt : i < r) :
    owns r x (put i u x) := by
  cases r with
  | zero => omega
  | succ r => simp [owns,Same,put,show r+1 ≠ i by omega]

lemma keep (i : ℕ) (u : Bits a) (x : Bits b × Data) {s : Voice}
    (sub : under i s) : s.sees x (put i u x) := by
  cases s with
  | single j => exact deeper i u x sub
  | joint j =>
    change i ≤ j at sub
    exact ⟨rfl,fun r hr => deeper i u x (by omega)⟩

omit [Fintype V] in
lemma unchanged (i : ℕ) (u : Bits a) (x : Bits b × Data) (d r : ℕ) (le : i ≤ r) :
    reduced h w (F.input (put i u x)) d r = reduced h w (F.input x) d r := by
  induction d generalizing r with
  | zero => rfl
  | succ d ih =>
    have e : (F.input (put i u x)).inner (r+1) = (F.input x).inner (r+1) :=
      Function.update_of_ne (by omega : r+1 ≠ i) ..
    rw [reduced,reduced,e,ih (r+1) (by omega)]

def fresh (i a : ℕ) : Bank C.length a (Bits a) :=
  Bank.source univ (C.slots (.single i))
    (fun u => C.answer (put i u (fun _ => false,First.blank)))

lemma disjoint (Z : Columns C (i+1) d a) :
    Disjoint (C.fresh (i+1) a).slots Z.bank.slots := by
  refine disjoint_left.mpr fun s hs hz => ?_
  have bad := (Z.cover s).mp hz
  rw [(C.mem_slots s _).mp hs] at bad
  exact (lt_irrefl _ bad)

def grow (Z : Columns C (i+1) d (a*fan h w i)) : Columns C i (d+1) a where
  T := Bits (a*fan h w i) × Z.T
  bank := Bank.join (k := a) (q := fan h w i) (C.fresh (i+1) _) Z.bank
    (C.slots (.joint i)) (fun u => C.answer (put (i+1) u.1 (Z.col u.2)))
  col u := put (i+1) u.1 (Z.col u.2)
  live u hu := Z.live u.2 (mem_product.mp hu).2
  cover s := by
    simp only [Bank.join,fresh,Bank.source,mem_union,Z.cover,mem_slots]
    cases (C.packet s).voice <;> simp [under] <;> omega
  reply u s _ := by
    simp only [Bank.join,fresh,Bank.source]
    split
    next slot =>
      apply C.sender
      rw [(C.mem_slots s _).mp slot]
      simp [Voice.sees,owns,Same,put]
    split
    next slot =>
      exact (Z.reply u.2 s slot).trans (C.sender s (keep _ _ _ ((Z.cover s).mp slot)))
    rfl
  observe u hu := by
    have bits : truncate (a*fan h w i) ((F.input (put (i+1) u.1 (Z.col u.2))).inner (i+1))
        = u.1 := by
      funext j
      simp [First.Frozen.input,load,put,truncate]
    rw [reduced,block_label,bits,unchanged _ _ _ _ _ le_rfl,Z.observe _ (mem_product.mp hu).2]
    rfl

def leaves (h : ℕ) (w : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,a => a
  | d+1,i,a => leaves h w d (i+1) (a * fan h w i)

def assemble (i d a : ℕ) (depth : i+d = h-1) (size : leaves h w d i a = b) :
    Columns C i d a := by
  induction d generalizing i a with
  | zero =>
    change a = b at size
    subst a
    rw [show i = h-1 by omega]
    exact C.base
  | succ d ih => exact C.grow (ih (i+1) _ (by omega) size)

open Hierarchy

/-- Freezing happens before computing the actual tape length. A one-node
bank can be reindexed to any tape and any new replies without increasing
its loss if its reserved cost covers the actual leaf cost. -/
private theorem reprice {T : Type} {N m loss : ℕ} {A₀ : Bank M b T}
    (built : Bank.Built M A₀ l m loss) (t : ℕ) (S : Finset (Fin N)) :
    0 < m ∧ (m = 1 → Bank.cost S t ≤ Bank.cost A₀.slots l → ∀ f : T → Reply N,
      ∃ u, Bank.Built N ⟨A₀.raw,S,f,A₀.output⟩ t 1 u ∧ 1 ≤ u ∧ u ≤ loss) := by
  induction built with
  | @input k l U X R f support =>
    refine ⟨by decide,fun _ cost g => ⟨_,Bank.Built.input X S g support,?_,
      Nat.mul_le_mul_left _ cost⟩⟩
    have pos : 0 < U := Nat.pos_of_mul_pos_right
      (lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^k) support)
    unfold Bank.cost
    split <;> exact Nat.mul_pos pos (by positivity)
  | layer _ _ _ _ _ _ left right =>
    have := left.1
    exact ⟨by omega,fun eq => by omega⟩

/-- Finite, per-level bills only. `t` is the accumulated ancestor bill
including deletion slack. Level zero has no joint slot. At the bottom,
`R` is merely a reservation, not a guess of the eventual slot indices. -/
def Funded : ℕ → ℕ → ℕ → ℕ → Prop
  | 0,i,_,t => B = precision i ∧ Bank.cost (C.slots (.joint i)) t ≤ Bank.cost R l
  | d+1,i,a,t =>
    let t' := (C.slots (.joint i)).card + t
    let a' := a * fan h w i
    2*precision i ≤ a ∧ 4*precision i*precision i ≤ fan h w i ∧
    (if i = 0 then t = 2*a else t' ≤ a / precision i) ∧
    (C.slots (.single (i+1))).card + t' ≤ a' / precision (i+1) ∧
    Funded d (i+1) a' t'

lemma no_root : C.slots (.joint 0) = ∅ := by
  ext s
  rw [C.mem_slots]
  unfold Packet.voice
  cases (C.packet s).part <;> simp

private lemma fresh_paid {j t : ℕ}
    (budget : (C.slots (.single j)).card + t ≤ a / precision j) :
    Paid (C.fresh j a) t 1 (precision j) := by
  have full : 2^a ≤ 1 * (univ : Finset (Bits a)).card := by simp [Bits]
  refine ⟨_,Bank.Built.input _ _ _ full,?_,?_⟩
  · rw [one_mul]
    unfold Bank.cost
    split
    · exact le_rfl
    · exact Nat.one_le_pow _ _ (by decide)
  · rw [one_mul]
    unfold Bank.cost
    split
    · exact Nat.one_le_pow _ _ (by decide)
    · exact Nat.pow_le_pow_right (by decide) (by omega)

theorem paid {t : ℕ} (depth : i+d = h-1) (size : leaves h w d i a = b)
    (fund : C.Funded d i a t) :
    Paid (C.assemble i d a depth size).bank t (2*d+1) (precision i) := by
  induction d generalizing i a t with
  | zero =>
    change a = b at size
    subst a
    have hi : i = h-1 := by omega
    subst i
    rw [Funded] at fund
    obtain ⟨loss,built,_,cap⟩ := F.pay (fun _ _ _ => false)
    obtain ⟨u,baseBuilt,pos,le⟩ := (reprice built t (C.slots (.joint (h-1)))).2 rfl fund.2
      (fun x => C.answer (x,First.blank))
    rw [fund.1] at cap
    exact ⟨u,baseBuilt,pos,le.trans cap⟩
  | succ d ih =>
    rw [Funded] at fund
    obtain ⟨sz,wide,bill,child,next⟩ := fund
    let Z := C.assemble (i+1) d (a*fan h w i) (by omega) size
    have left := C.fresh_paid child
    have right : Paid Z.bank ((C.slots (.joint i)).card + t) (2*d+1) (precision (i+1)) :=
      ih (i := i+1) (by omega) size next
    rw [precision_step] at left right
    let f := fun u : Bits (a*fan h w i) × Z.T => C.answer (put (i+1) u.1 (Z.col u.2))
    rw [show 2*(d+1)+1 = 1+(2*d+1)+1 by omega]
    change Paid (Bank.join (k := a) (q := fan h w i) (C.fresh (i+1) _) Z.bank (C.slots (.joint i)) f)
      t (1+(2*d+1)+1) (precision i)
    split at bill
    next eq =>
      subst i t
      rw [C.no_root,card_empty,zero_add (2*a)] at left right
      rw [C.no_root]
      exact paid_root f (C.disjoint Z) sz wide left right
    next =>
      exact paid_layer _ f (C.disjoint Z) ((by decide : 4 ≤ 4096).trans (precision_min _))
        sz wide bill left right

def outer : Bank.Outer C.length k := fun r p =>
  C.answer (fun _ => false,feed r p First.blank)

namespace Columns
variable {C : Stack F ℓ} (Z : Columns C 0 d k)

theorem outer_slots : Z.bank.slotsᶜ = C.slots (.single 0) := by
  ext s
  rw [mem_compl,Z.cover,C.mem_slots]
  cases (C.packet s).voice <;> simp [under]

def outer_pay : ↥(Z.bank.slotsᶜ) ↪ ↥(C.stops 0) × Fin ℓ := by
  rw [Z.outer_slots]
  exact C.bill (.single 0)

theorem protocol (r : Bits k) (p : Bank.Program k) (u : Z.T) :
    Z.bank.protocol C.outer u r p = C.answer (Output.input Z.col r p u) := by
  funext s
  unfold Bank.protocol
  split
  next inside =>
    refine (Z.reply u s inside).trans (C.sender s ?_)
    have sub := (Z.cover s).mp inside
    cases e : (C.packet s).voice with
    | single j =>
      rw [e] at sub
      cases j with
      | zero => exact (lt_irrefl 0 sub).elim
      | succ j => rfl
    | joint j =>
      refine ⟨rfl,?_⟩
      rintro (_|i) hi
      · omega
      · rfl
  next outside =>
    have own := mem_compl.mpr outside
    rw [Z.outer_slots,C.mem_slots] at own
    apply C.sender
    rw [own]
    exact ⟨rfl,rfl⟩

theorem fibre (t : Bits C.length) :
    Output.fibre Z.bank C.outer Z.col t ⊆ C.history t h := by
  rintro _ ⟨r,p,u,hu,run,rfl⟩
  have live : Output.input Z.col r p u ∈ F.live := Z.live u (mem_filter.mp hu).1
  simp only [Z.protocol] at run
  have eq := (C.replay _ live t).mp run
  exact ⟨live,fun s _ => congrFun eq.symm s⟩

/-- The cut required by `Output.released_modular`, with no history or
status hypothesis on the bank or the released witnesses. -/
theorem cut (hp : 0 < h) (t : Bits C.length) :
    ∃ D, (∀ v, (C.stage (h-1)).Local owns pairEq v D 0) ∧
      Output.fibre Z.bank C.outer Z.col t ⊆ D ∧
      ∀ x ∈ Output.fibre Z.bank C.outer Z.col t,
      ∀ y ∈ Output.fibre Z.bank C.outer Z.col t, (C.stage (h-1)).sent 0 C.stop x y := by
  obtain ⟨loc,sub,hist⟩ := C.final_cut hp t
  exact ⟨_,loc,(Z.fibre t).trans sub,fun x hx y hy => hist x (Z.fibre t hx) y (Z.fibre t hy)⟩

end Columns

/-- The split holds through *every* protected layer. The expired mixtures
are column-only; the only possible row dependence is a surviving owner 0. -/
theorem split_all (t : Bits C.length) (j : ℕ) (hj : j < h) (v : V) :
    (∀ x ∈ C.history t h, ∀ y ∈ C.history t h, owns 0 x y →
      C.eval (q.raw (F.input x)) j v = C.eval (q.raw (F.input y)) j v) ∨
    (∀ x ∈ C.history t h, ∀ y ∈ C.history t h, suffix owns pairEq 1 x y →
      C.eval (q.raw (F.input x)) j v = C.eval (q.raw (F.input y)) j v) := by
  simp only [C.actual]
  by_cases last : j = h-1
  · subst j; exact C.split (by omega) t v
  let a := (C.stage j).status (h-1-j) C.stop v
  have ok (x : Bits b × Data) (hx : x ∈ C.history t h)
      (y : Bits b × Data) (hy : y ∈ C.history t h)
      (eq : Layer.needs (h-1-j) owns pairEq x y a) :
      (C.stage j).eval v x = (C.stage j).eval v y :=
    (C.stage j).stable _ C.stop owns pairEq (C.locality t j hj v)
      (C.earlier t hj.le hx) (C.earlier t hj.le hy)
      (C.sent t j hj x (C.earlier t hj hx) y (C.earlier t hj hy)) eq
  by_cases row : a = .sender 0
  · exact .inl fun x hx y hy e => ok x hx y hy (by rw [row]; exact e)
  right
  intro x hx y hy e
  apply ok x hx y hy
  cases eq : a with
  | fixed => trivial
  | first | second => exact suffix_weaken _ _ e (by omega)
  | sender i =>
    have : i ≠ 0 := fun zero => row (by rw [eq,zero])
    exact e.2 i (by omega)

section Release
variable {g : G} {nodes loss : ℕ}
  {pack : Packed U (fun a => pins G₀.src (site a)) w (script g k h w)}
  {frozen : P.Frozen pack h b l B R} {D : Stack frozen ℓ}

/-- One released family, not a new transcript at each address or setting.
Both the product and every intermediate state refer to the very same
physical letters. No correctness assumption is made on the circuit. -/
theorem released (Z : Columns D 0 (h-1) k) (hh : 2 ≤ h)
    (built : Bank.Built D.length Z.bank (2*k) nodes loss)
    (room : nodes * 16^k + 2^Z.bank.slotsᶜ.card * Bank.price k ((k/32+1)/4) loss < 2^k * 16^k)
    (ha : 0 < a) (space : 16*a^2+2 ≤ (k/32+1)/4+1) (c : G) (hc : Five c) :
    ∃ (r : Bits a → Bits k) (p : Bits a → Setting a → Bank.Program k) (col : Bits a → Data),
      let word := fun x y s => pack.raw (feed (r x) (p x s) (col y))
      (∀ x y s, (List.ofFn (word x y s)).prod =
        g * (if Match x y s then (if s.2 then 1 else c) else (if s.2 then c else 1))) ∧
      ∀ j < h, ∀ v,
        (∀ x s y y', D.eval (word x y s) j v = D.eval (word x y' s) j v) ∨
        (∀ y x s x' s', D.eval (word x y s) j v = D.eval (word x' y s') j v) := by
  obtain ⟨t,r,p,u,mu,run,val⟩ := released_readout pack hh Z.bank D.outer
    (fun u => frozen.input (Z.col u)) Z.observe built room ha space c hc
  have live (x y s) : Output.input Z.col (r x) (p x s) (u y) ∈ D.history t h :=
    Z.fibre t ⟨_,_,_,mu y,run x s y,rfl⟩
  refine ⟨r,p,fun y => frozen.input (Z.col (u y)),val,fun j hj v => ?_⟩
  rcases D.split_all t j hj v with row | column
  · exact .inl fun x s y y' => row _ (live x y s) _ (live x y' s) ⟨rfl,rfl⟩
  right
  intro y x s x' s'
  refine column _ (live x y s) _ (live x' y s') ⟨rfl,?_⟩
  rintro (_|i) hi
  · omega
  · rfl

/-- Supply the concrete bank, its recursive construction proof and release
room together. The hypotheses count actual sender slots, not transcript
masses, labels or residues of the final gates. -/
theorem funded_release (D : Stack frozen ℓ) (hh : 2 ≤ h)
    (size : leaves h w (h-1) 0 k = b) (fund : D.Funded (h-1) 0 k (2*k))
    (outer_bill : (D.slots (.single 0)).card ≤ k / 4096)
    (large : 8192 ≤ k) (few : 4*(2*(h-1)+1) ≤ k)
    (ha : 0 < a) (space : 16*a^2+2 ≤ (k/32+1)/4+1) (c : G) (hc : Five c) :
    ∃ (r : Bits a → Bits k) (p : Bits a → Setting a → Bank.Program k) (col : Bits a → Data),
      let word := fun x y s => pack.raw (feed (r x) (p x s) (col y))
      (∀ x y s, (List.ofFn (word x y s)).prod =
        g * (if Match x y s then (if s.2 then 1 else c) else (if s.2 then c else 1))) ∧
      ∀ j < h, ∀ v,
        (∀ x s y y', D.eval (word x y s) j v = D.eval (word x y' s) j v) ∨
        (∀ y x s x' s', D.eval (word x y s) j v = D.eval (word x' y s') j v) := by
  let Z := D.assemble 0 (h-1) k (by omega) size
  have pay : Paid Z.bank (2*k) (2*(h-1)+1) 4096 := D.paid (by omega) size fund
  obtain ⟨_,built,room⟩ := release_room Z.bank pay (by rw [Z.outer_slots]; exact outer_bill) large few
  exact released Z hh built room ha space c hc

end Release

#check paid
#print axioms paid
#check funded_release
#print axioms funded_release
#check released
#print axioms released
#check split_all
#print axioms split_all
#check assemble
#print axioms assemble
#check Columns.outer_pay
#print axioms Columns.outer_pay
#check Columns.protocol
#print axioms Columns.protocol
#check Columns.cut
#print axioms Columns.cut
#check bill
#print axioms bill
#check column_pay
#print axioms column_pay
#check hit
#print axioms hit
#check sent
#print axioms sent
#check locality
#print axioms locality
#check sender
#print axioms sender
#check replay
#print axioms replay
#check final_cut
#print axioms final_cut
#check split
#print axioms split

end Stack

end
end DepthThree.Sender.Chronology
