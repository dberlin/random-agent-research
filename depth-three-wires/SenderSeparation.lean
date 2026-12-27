import SenderConflict
import SenderChronology

/-! At height four the continuing outer cones are disjoint for the first
 two layers. Thus every outer *pin* through layer three has a public side,
 even at a stop receiving both kinds of pins. Only after applying the pin's
 arbitrary unary map do we multiply the contributions on each side. -/
namespace DepthThree.Sender.Chronology.Stack
open Finset Nested Pretest Placement First.Frozen Classical
noncomputable section

variable {n W b M l B ℓ : ℕ} {V : Type*} [DecidableEq V]
  {A : V → Type*} [∀ v, CommMonoid (A v)]
  {G₀ : Wiring V W} {site : Fin n ↪ V} {P : First G₀ site A}
  {U : Finset (Fin n)} {w : ℕ → ℕ} {L : List Slot}
  {q : Packed U (fun a => pins G₀.src (site a)) w L}
  {R : Finset (Fin M)} {F : P.Frozen q 4 b l B R} (C : Stack F ℓ)

private def isRow : Port → Bool
  | .row _ => true
  | _ => false

private def cone (d : Bool) (j : ℕ) :=
  G₀.hit (((q.roots 0).filter fun a => isRow (q.code a).port = d).map site) (C.stops 0) j

/-- `true` for the row, `false` for the controls. Only used on outer pins.
At a later layer classify the source gate, not the receiving gate. -/
private def colour : ℕ → Fin W → Bool
  | 0,e => isRow (q.code (P.input e)).port
  | j+1,e => decide (G₀.src e ∈ C.cone true j)

private lemma colour_eq (sep : Conflict.Separate G₀ site (C.stops 0) q)
    {j : ℕ} (hj : j < 2) {e : Fin W} (cont : G₀.src e ∉ C.stops 0)
    {d : Bool} (hit : G₀.src e ∈ C.cone d j) : C.colour (j+1) e = d := by
  rw [colour]
  cases d with
  | true => exact decide_eq_true hit
  | false =>
    apply decide_eq_false
    intro row
    have dis : Disjoint (C.cone true j \ C.stops 0) (C.cone false j \ C.stops 0) := by
      apply sep.disjoint (filter_subset ..) (filter_subset ..) _ j hj
      exact disjoint_left.mpr fun _ ha hb => Bool.noConfusion
        ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
    exact disjoint_left.mp dis (mem_sdiff.mpr ⟨row,cont⟩) (mem_sdiff.mpr ⟨hit,cont⟩)

private lemma continuing {j : ℕ} {e : Fin W}
    (outer : (C.stage (j+1)).side e = .sender 0) :
    priority ((C.stage j).owners (G₀.src e)) = some 0 ∧ G₀.src e ∉ C.stops 0 := by
  change (C.stage j).status (4-1-j) C.stop (G₀.src e) = .sender 0 at outer
  unfold Layer.status at outer
  cases p : priority ((C.stage j).owners (G₀.src e)) with
  | none => rw [p] at outer; cases outer
  | some i =>
    simp only [p] at outer
    split_ifs at outer
    rename_i _ free
    cases outer
    exact ⟨rfl,fun stop => free (decide_eq_true stop)⟩

private lemma trace_pin (sep : Conflict.Separate G₀ site (C.stops 0) q)
    {j : ℕ} (hj : j < 3) {v : V} {e : Fin W} (he : e ∈ (C.stage j).incoming v)
    (outer : (C.stage j).side e = .sender 0) : v ∈ C.cone (C.colour j e) j := by
  induction j generalizing e v with
  | zero =>
    obtain ⟨src,dst⟩ := P.valid v e he
    change origin q (P.input e) = .sender 0 at outer
    unfold origin at outer
    split at outer
    next mem =>
      have owner : (q.code (P.input e)).port.owner = some 0 := by
        generalize (q.code (P.input e)).port = a at *
        cases a with
        | base j b => cases b <;> cases outer
        | fixed | inner => cases outer
        | _ => rfl
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,mem_map.mpr
        ⟨_,mem_filter.mpr ⟨mem_filter.mpr ⟨mem,owner⟩,rfl⟩,src.symm⟩⟩,dst⟩
    next => cases outer
  | succ j ih =>
    obtain ⟨top,cont⟩ := C.continuing outer
    obtain ⟨f,hf,side⟩ := (C.stage j).mem_owners.mp ((priority_spec ..).mp top).1
    have hit := ih (by omega) hf side
    rw [C.colour_eq sep (by omega : j < 2) cont hit,cone,Wiring.hit]
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨hit,cont⟩⟩,C.valid j v e he⟩

private def agrees (x y : Bits b × Data) (d : Bool) :=
  if d then x.2.row = y.2.row else x.2.ctl = y.2.ctl

variable [Fintype V]

/-- Same-side equality propagates through arbitrary unary pins because the
other parts of the preceding gate were fixed by strictly earlier replies. -/
private lemma pin_local (sep : Conflict.Separate G₀ site (C.stops 0) q)
    (t : Bits C.length) {j : ℕ} (hj : j < 3) {v : V} {e : Fin W}
    (he : e ∈ (C.stage j).incoming v) (outer : (C.stage j).side e = .sender 0)
    {x y : Bits b × Data} (hx : x ∈ C.history t j) (hy : y ∈ C.history t j)
    (eq : agrees x y (C.colour j e)) : (C.stage j).vote v e x = (C.stage j).vote v e y := by
  induction j generalizing e v with
  | zero =>
    change origin q (P.input e) = .sender 0 at outer
    refine congrArg (P.pin v e) (show q.raw (F.input x) (P.input e) = q.raw (F.input y) (P.input e) from ?_)
    unfold origin at outer
    split at outer
    next mem =>
      simp only [Packed.raw,mem,ite_true,Slot.eval]
      apply congrArg (q.code (P.input e)).read
      rw [colour] at eq
      cases a : (q.code (P.input e)).port <;> rw [a] at outer eq
      · cases outer
      · exact congrFun (show x.2.row = y.2.row from eq) _
      · exact congrFun (show x.2.ctl = y.2.ctl from eq) _
      · cases outer
      · rename_i _ bit; cases bit <;> cases outer
    next => cases outer
  | succ j ih =>
    obtain ⟨top,cont⟩ := C.continuing outer
    have prev := C.earlier t (Nat.le_succ j)
    have loc := C.locality t j (by omega) (G₀.src e)
    have lower := C.sent t j (by omega) x hx y hy _ 0 top (Nat.zero_le _)
    have decode := ((C.stage j).transition owns pairEq _ loc top (Nat.zero_le _)
      (prev hx) (prev hy)).2.2.2
    refine congrArg (C.pin j v e) (decode lower.1 lower.2.1 ?_)
    refine (C.stage j).locality (p := (· = Origin.sender 0)) ?_
    intro f hf side
    have hit := C.trace_pin sep (by omega : j < 3) hf side
    exact ih (by omega) hf side (prev hx) (prev hy)
      ((C.colour_eq sep (by omega : j < 2) cont hit) ▸ eq)

/-- Both factors are products of the original wire occurrences, including
parallel pins. The bias, fixed and lower contributions are not part of `win`. -/
def outerPart (j : ℕ) (v : V) (d : Bool) (x : Bits b × Data) : A v :=
  ∏ e ∈ (C.stage j).incoming v with C.colour j e = d,
    if (C.stage j).side e = .sender 0 then (C.stage j).vote v e x else 1

omit [Fintype V] in
theorem outer_product (j : ℕ) (v : V) (x : Bits b × Data) :
    C.state j v 0 .win x = C.outerPart j v true x * C.outerPart j v false x := by
  unfold outerPart
  simp only [← Bool.not_eq_true]
  exact (prod_filter_mul_prod_filter_not _ _ _).symm

private lemma part_local (sep : Conflict.Separate G₀ site (C.stops 0) q)
    (t : Bits C.length) {j : ℕ} (hj : j < 3) (v : V) (d : Bool)
    {x y : Bits b × Data} (hx : x ∈ C.history t j) (hy : y ∈ C.history t j)
    (eq : agrees x y d) : C.outerPart j v d x = C.outerPart j v d y := by
  refine prod_congr rfl fun e he => ?_
  obtain ⟨pin,rfl⟩ := mem_filter.mp he
  split
  next outer => exact C.pin_local sep t hj pin outer hx hy eq
  rfl

/-- Totalize a state on a view, including on impossible histories. -/
private def fromView {X Y Z : Type*} [One Z] (D : Set X) (view : X → Y) (f : X → Z) (a : Y) : Z :=
  if h : ∃ x ∈ D, view x = a then f h.choose else 1

private lemma fromView_eq {X Y Z : Type*} [One Z] {D : Set X} {view : X → Y} {f : X → Z}
    {x : X} (hx : x ∈ D) (loc : ∀ y ∈ D, view y = view x → f y = f x) :
    fromView D view f (view x) = f x := by
  have h : ∃ y ∈ D, view y = view x := ⟨x,hx,rfl⟩
  rw [fromView,dite_eq_left h]
  exact loc _ h.choose_spec.1 h.choose_spec.2

def rowPacket (t : Bits C.length) (j : ℕ) (v : V) : (ℕ → Bool) → A v :=
  fromView (C.history t j) (fun x => x.2.row) (C.outerPart j v true)

def controlPacket (t : Bits C.length) (j : ℕ) (v : V) : (ℕ → Fin 16) → A v :=
  fromView (C.history t j) (fun x => x.2.ctl) (C.outerPart j v false)

theorem outer_factors (sep : Conflict.Separate G₀ site (C.stops 0) q)
    (t : Bits C.length) {j : ℕ} (hj : j < 3) (v : V)
    {x : Bits b × Data} (hx : x ∈ C.history t j) :
    C.rowPacket t j v x.2.row = C.outerPart j v true x ∧
    C.controlPacket t j v x.2.ctl = C.outerPart j v false x :=
  ⟨fromView_eq hx (fun _ hy eq => C.part_local sep t hj v true hy hx eq),
   fromView_eq hx (fun _ hy eq => C.part_local sep t hj v false hy hx eq)⟩

/-- The same two functions work on the whole cylinder before the layer,
without fixing any other reply in the layer. No stop assumption is needed
on the receiving gate. -/
theorem outer_split (sep : Conflict.Separate G₀ site (C.stops 0) q)
    (t : Bits C.length) {j : ℕ} (hj : j < 3) (v : V)
    {x : Bits b × Data} (hx : x ∈ C.history t j) :
    C.state j v 0 .win x = C.rowPacket t j v x.2.row * C.controlPacket t j v x.2.ctl := by
  obtain ⟨row,ctl⟩ := C.outer_factors sep t hj v hx
  rw [C.outer_product,row,ctl]

/-- A terminal winning packet need not be sent: no later layer uses
the stopped status. Retain all column packets, including terminal ones. -/
def needed (s : Fin C.length) : Prop :=
  s ∉ C.slots (.single 0) ∨ (C.packet s).time.val < 3

/-- Each outer bit position gets two copies of that bit index, one in
each encoding. The supplied history is the ordinary tape reconstructed
from strictly earlier layers, not a transcript containing both views. -/
def rowReply (r : ℕ → Bool) : Reply C.length := fun s t =>
  let p := C.packet s
  C.enc p.gate (C.rowPacket t p.time p.gate r) (C.order s).2

def controlReply (u : ℕ → Fin 16) : Reply C.length := fun s t =>
  let p := C.packet s
  C.enc p.gate (C.controlPacket t p.time p.gate u) (C.order s).2

def partBit (x : Bits b × Data) (d : Bool) (s : Fin C.length) :=
  let p := C.packet s
  C.enc p.gate (C.outerPart p.time p.gate d x) (C.order s).2

theorem outer_replies (sep : Conflict.Separate G₀ site (C.stops 0) q)
    (t : Bits C.length) (s : Fin C.length) (outer : s ∈ C.slots (.single 0))
    (use : C.needed s) {x : Bits b × Data} (hx : x ∈ C.history t (C.packet s).time) :
    C.rowReply x.2.row s (past t s) = C.partBit x true s ∧
    C.controlReply x.2.ctl s (past t s) = C.partBit x false s := by
  rw [← C.prior t s] at hx
  obtain ⟨row,ctl⟩ := C.outer_factors sep (past t s) (use.resolve_left (not_not.mpr outer))
    (C.packet s).gate hx
  simp only [rowReply,controlReply,partBit,row,ctl,and_self]

/-- Once both encodings are fixed at a stop, so is the original packet.
The hypothesis is only on copies of this one packet's bit indices. -/
theorem recover_outer {s : Fin C.length} (outer : s ∈ C.slots (.single 0))
    {x y : Bits b × Data}
    (bits : ∀ u, C.packet u = C.packet s → ∀ d, C.partBit x d u = C.partBit y d u) :
    C.record x s = C.record y s := by
  let p := C.packet s
  have pay : C.charged p.time p.gate p.winner p.part := (C.order s).1.property
  have same (d : Bool) : C.outerPart p.time p.gate d x = C.outerPart p.time p.gate d y := by
    apply (C.enc p.gate).injective
    funext i
    obtain ⟨u,hu⟩ := C.order.surjective (⟨p,pay⟩,i)
    have h := bits u (by rw [packet,hu]) d
    unfold partBit packet at h
    rw [hu] at h
    exact h
  have voice : p.voice = .single 0 := (C.mem_slots s _).mp outer
  have win : p.part = .win ∧ p.winner.val = 0 := by
    cases a : p.part <;> simp [Packet.voice,a] at voice ⊢
    exact voice
  change C.enc p.gate (C.state p.time p.gate p.winner p.part x) _ =
    C.enc p.gate (C.state p.time p.gate p.winner p.part y) _
  rw [win.1,win.2,C.outer_product,C.outer_product,same,same]

/-! The first tape holds ordinary column bits and the row copies of outer
slots. The second is accessed only at the control copies of outer slots.
Both tapes may have arbitrary unused entries. -/

def matchesSlot (x : Bits b × Data) (t u : Bits C.length) (s : Fin C.length) :=
  if s ∈ C.slots (.single 0) then C.partBit x true s = t s ∧ C.partBit x false s = u s
  else C.record x s = t s

/-- Reconstruct an ordinary tape packet by packet, with no private input.
On an unrealizable pair of encodings use zero. -/
def restore (t u : Bits C.length) : Bits C.length := fun s =>
  if s ∈ C.slots (.single 0) then
    decide (∃ x, (∀ i, C.packet i = C.packet s → C.matchesSlot x t u i) ∧ C.record x s = true)
  else t s

private lemma restore_eq {t u : Bits C.length} {s : Fin C.length} {x : Bits b × Data}
    (bits : ∀ i, C.packet i = C.packet s → C.matchesSlot x t u i) :
    C.record x s = C.restore t u s := by
  by_cases outer : s ∈ C.slots (.single 0)
  · apply Bool.eq_iff_iff.mpr
    rw [restore,ite_eq_left outer,decide_eq_true_eq]
    refine ⟨fun bit => ⟨x,bits,bit⟩,?_⟩
    rintro ⟨y,hy,bit⟩
    refine (C.recover_outer outer (y := y) ?_).trans bit
    intro i eq d
    have mem : i ∈ C.slots (.single 0) := by rw [mem_slots,eq]; exact (C.mem_slots s _).mp outer
    have a := bits i eq
    have b' := hy i eq
    rw [matchesSlot,ite_eq_left mem] at a b'
    cases d
    · exact a.2.trans b'.2.symm
    · exact a.1.trans b'.1.symm
  simpa only [restore,matchesSlot,ite_eq_right outer] using bits s rfl

/-- The doubled cylinder fixes precisely the transmitted coordinates. -/
def doubled (t u : Bits C.length) : Set (Bits b × Data) :=
  {x | x ∈ F.live ∧ ∀ s, C.needed s → C.matchesSlot x t u s}

/-- The condition at an individual slot uses only the two strict pasts.
Unused copies, including both copies of terminal outer slots, send nothing. -/
def doubleRun (x : Bits b × Data) (t u : Bits C.length) :=
  ∀ s, C.needed s →
    let a := past (C.restore (past t s) (past u s)) s
    if s ∈ C.slots (.single 0) then
      C.rowReply x.2.row s a = t s ∧ C.controlReply x.2.ctl s a = u s
    else C.answer x s a = t s

/-- Even for arbitrary proposed tapes, the doubled protocol describes
exactly the two physical products plus the unchanged inner messages. -/
theorem double_replay (sep : Conflict.Separate G₀ site (C.stops 0) q)
    (x : Bits b × Data) (live : x ∈ F.live) (t u : Bits C.length) :
    C.doubleRun x t u ↔ x ∈ C.doubled t u := by
  have prefix_ok (s : Fin C.length)
      (prev : ∀ i, (C.packet i).time.val < (C.packet s).time.val → C.matchesSlot x t u i) :
      x ∈ C.history (C.restore (past t s) (past u s)) (C.packet s).time := by
    refine ⟨live,fun i lt => C.restore_eq fun k eq => ?_⟩
    have earlier : (C.packet k).time.val < (C.packet s).time.val := by rw [eq]; exact lt
    simpa only [matchesSlot,past,ite_eq_left (C.before k s earlier)] using prev k earlier
  have step (s : Fin C.length) (use : C.needed s)
      (prev : ∀ i, (C.packet i).time.val < (C.packet s).time.val → C.matchesSlot x t u i) :
      (let a := past (C.restore (past t s) (past u s)) s
       if s ∈ C.slots (.single 0) then
         C.rowReply x.2.row s a = t s ∧ C.controlReply x.2.ctl s a = u s
       else C.answer x s a = t s) ↔ C.matchesSlot x t u s := by
    have hx := prefix_ok s prev
    dsimp only [matchesSlot]
    split
    next outer =>
      obtain ⟨row,ctl⟩ := C.outer_replies sep _ s outer use hx
      rw [row,ctl]
    rw [C.answer_eq s hx]
  have early (s i : Fin C.length) (lt : (C.packet i).time.val < (C.packet s).time.val) :
      C.needed i := Or.inr (by have := (C.packet s).time.isLt; omega)
  constructor
  · intro run
    refine ⟨live,?_⟩
    have ok (j : ℕ) : ∀ s, (C.packet s).time.val < j → C.needed s → C.matchesSlot x t u s := by
      induction j with
      | zero => exact fun _ lt => (Nat.not_lt_zero _ lt).elim
      | succ j ih =>
        intro s hs use
        exact (step s use fun i lt => ih i (lt.trans_le (Nat.le_of_lt_succ hs))
          (early s i lt)).mp (run s use)
    exact fun s => ok 4 s (C.packet s).time.isLt
  · intro hx s use
    exact (step s use (fun i lt => hx.2 i (early s i lt))).mpr (hx.2 s use)

/-- Recover the entire history needed to enter layer four. No separation
of layer-three continuations is assumed or needed. -/
theorem doubled_history (t u : Bits C.length) :
    C.doubled t u ⊆ C.history (C.restore t u) 3 := by
  intro x hx
  refine ⟨hx.1,fun s hs => C.restore_eq fun i eq => hx.2 i (Or.inr ?_)⟩
  rw [eq]; exact hs

/-- At the last gate both lower packets are still sent. No use is made
of a winning packet there, even if the chosen stop set includes the gate. -/
theorem doubled_cut (t u : Bits C.length) :
    ∀ x ∈ C.doubled t u, ∀ y ∈ C.doubled t u,
      (C.stage 3).sent 0 (fun _ _ => false) x y := by
  intro x hx y hy v i top le
  have get (a : Part) (pay : C.charged 3 v i a) (lower : a ≠ .win) :
      C.state 3 v i a x = C.state 3 v i a y := by
    apply (C.enc v).injective
    funext d
    let p : Packet V 4 := ⟨⟨3,by decide⟩,v,⟨i,by omega⟩,a⟩
    obtain ⟨s,hs⟩ := C.order.surjective (⟨p,pay⟩,d)
    have inner : s ∉ C.slots (.single 0) := by
      rw [mem_slots,packet,hs]
      change p.voice ≠ _
      cases a <;> simp_all only [p,Packet.voice,ne_eq,not_true_eq_false,
        Nat.succ_ne_zero,Voice.single.injEq,not_false_eq_true,reduceCtorEq]
    have left := hx.2 s (Or.inl inner)
    have right := hy.2 s (Or.inl inner)
    rw [matchesSlot,ite_eq_right inner] at left right
    have eq := left.trans right.symm
    unfold record packet at eq
    rw [hs] at eq
    exact eq
  exact ⟨get .near ⟨top,le,by omega⟩ (by decide),
    get .far ⟨top,le,by omega⟩ (by decide),fun e => by cases e⟩

/-- The final one-sidedness result on the actual physical words of a
doubled cylinder, including when a terminal winning packet was omitted. -/
theorem doubled_split (t u : Bits C.length) (v : V) :
    (∀ x ∈ C.doubled t u, ∀ y ∈ C.doubled t u, owns 0 x y →
      C.eval (q.raw (F.input x)) 3 v = C.eval (q.raw (F.input y)) 3 v) ∨
    (∀ x ∈ C.doubled t u, ∀ y ∈ C.doubled t u, suffix owns pairEq 1 x y →
      C.eval (q.raw (F.input x)) 3 v = C.eval (q.raw (F.input y)) 3 v) := by
  simp only [C.actual]
  exact (C.stage 3).last (fun _ _ => false) owns pairEq
    (C.locality (C.restore t u) 3 (by decide)) (C.doubled_history t u) (C.doubled_cut t u) v

#check double_replay
#print axioms double_replay
#check doubled_history
#print axioms doubled_history
#check doubled_cut
#print axioms doubled_cut
#check doubled_split
#print axioms doubled_split
#check outer_factors
#print axioms outer_factors
#check outer_replies
#print axioms outer_replies
#check recover_outer
#print axioms recover_outer

#check outer_product
#print axioms outer_product
#check outer_split
#print axioms outer_split

end
end DepthThree.Sender.Chronology.Stack
