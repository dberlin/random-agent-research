import SenderObstruction

/-! Normalize an ordinary Boolean DAG by synchronous recomputation. At each tick we
recompute every gate, and keep one Boolean relay per letter occurrence. By tick
`k` (zero based) the gates of depth at most `k+1` are correct. Thus unused work
needs no trimming, and even a pin from a letter directly to the output survives.
The same argument handles the extra pretest of an ordinary output. -/
namespace DepthThree.Sender.Chronology.Funding.Normalization
open Finset Placement Pretest Hierarchy Output Classical
noncomputable section

/-- Ordinary votes are weighted residues, or nonzero witnesses for OR (violations
for AND). The offset includes subtraction of the distinguished residue. For a
symmetric end every replicated pin is a separate occurrence. -/
inductive Top (W m : ℕ) : Bool → Type
  | ordinary (witness negate : Bool) (offset : ZMod m) (vote : Fin W → Bool → ZMod m) :
      Top W m false
  | symmetric (vote : Fin W → Bool → Bool) (accept : ℕ → Bool) : Top W m true

variable {n W m d h : ℕ} {sym : Bool} {X B : Type} {S : B → Type}

def Top.eval (t : Top W m sym) (E : Finset (Fin W)) (x : Fin W → Bool) : Bool :=
  match t with
  | .ordinary witness neg a vote => xor neg (if witness then
      decide (a ≠ 0 ∨ ∃ e ∈ E, vote e (x e) ≠ 0)
      else decide (a + ∑ e ∈ E, vote e (x e) ≠ 0))
  | .symmetric vote accept => accept (∑ e ∈ E, (vote e (x e)).toNat)

/-- `none` as source means a letter predicate (possibly constant), as destination
it means the output. Occurrence IDs, not endpoint pairs, are the counted wires.
The only graph condition is acyclicity; no ranks, levels or evaluation are given. -/
structure Circuit (X : Type) (n W : ℕ) (B : Type) (S : B → Type) where
  src : Fin W → Option B
  dst : Fin W → Option B
  pos : Fin W → Fin n
  pred : Fin W → X → Bool
  bias : ∀ b, S b
  pin : ∀ b, Fin W → Bool → S b
  test : ∀ b, S b → Bool
  dag : WellFounded (fun u v => ∃ e, dst e = some v ∧ src e = some u)

/-- Number of protected layers required by the two readouts. -/
def height (d : ℕ) (sym : Bool) := max 4 (d - if sym then 1 else 2)

namespace Circuit
variable (C : Circuit X n W B S)

def ins (v : Option B) := univ.filter fun e => C.dst e = v

/-- A chain of `k` internal gates feeding the indicated destination. -/
def chain : ℕ → Option B → Prop
  | 0, _ => True
  | k+1, v => ∃ e ∈ C.ins v, ∃ b, C.src e = some b ∧ chain k (some b)

/-- The top counts as one gate. Only paths to that output matter. -/
def DepthLE (d : ℕ) := 0 < d ∧ ¬ C.chain d none

lemma shorten {k l : ℕ} (le : k ≤ l) (v : Option B) (path : C.chain l v) : C.chain k v := by
  induction k generalizing l v with
  | zero => trivial
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      obtain ⟨e,he,b,hb,tail⟩ := path
      exact ⟨e,he,b,hb,ih (by omega : k ≤ l) _ tail⟩

variable [∀ b, CommMonoid (S b)]

def bit (x : Fin n → X) (g : B → Bool) (e : Fin W) : Bool :=
  (C.src e).elim (C.pred e (x (C.pos e))) g

/-- Evaluation by well-founded recursion on the original DAG. -/
def gate (x : Fin n → X) : B → Bool :=
  C.dag.fix (C := fun _ => Bool) fun b rec =>
    C.test b (C.bias b * ∏ e ∈ C.ins (some b), C.pin b e
      (C.bit x (fun u => if p : ∃ j, C.dst j = some b ∧ C.src j = some u then rec u p
        else false) e))

lemma gate_eq (x : Fin n → X) (b : B) :
    C.gate x b = C.test b (C.bias b * ∏ e ∈ C.ins (some b), C.pin b e
      (C.bit x (C.gate x) e)) := by
  unfold gate
  rw [WellFounded.fix_eq]
  refine congrArg (C.test b) (congrArg (C.bias b * ·) (prod_congr rfl ?_))
  intro e he
  unfold bit
  cases hs : C.src e with
  | none => rfl
  | some u =>
    have p : ∃ j, C.dst j = some b ∧ C.src j = some u := ⟨e,(mem_filter.mp he).2,hs⟩
    simp only [Option.elim_some,dite_eq_left p]

def eval (t : Top W m sym) (x : Fin n → X) :=
  t.eval (C.ins none) (C.bit x (C.gate x))

/-! A single tick. The vertices are gates, relay cells, and physical letter
sites. The two disjoint copies of each wire are respectively the original pin
and the input to its relay. No gate with high fan-in is duplicated per use. -/
abbrev Cell (n W : ℕ) (B : Type) := B ⊕ (Fin W ⊕ Fin n)
abbrev Port (W : ℕ) := Fin W ⊕ Fin W

def state (S : B → Type) : Cell n W B → Type
  | .inl b => S b
  | .inr _ => Bool

instance (a : Cell n W B) : CommMonoid (state S a) :=
  match a with
  | .inl b => inferInstanceAs (CommMonoid (S b))
  | .inr _ => inferInstanceAs (CommMonoid Bool)

instance [∀ b, Fintype (S b)] (a : Cell n W B) : Fintype (state S a) :=
  match a with
  | .inl b => inferInstanceAs (Fintype (S b))
  | .inr _ => inferInstanceAs (Fintype Bool)

def relay (e : Fin W) : Cell n W B := .inr (.inl e)
def port : Port W → Fin W := Sum.elim id id

def source : Port W → Cell n W B
  | .inl e => (C.src e).elim (relay e) Sum.inl
  | .inr e => relay e

def target : Port W → Cell n W B
  | .inl e => (C.dst e).elim (relay e) Sum.inl
  | .inr e => relay e

def ports : Cell n W B → Finset (Port W)
  | .inl b => (C.ins (some b)).map Function.Embedding.inl
  | .inr (.inl e) => {.inr e}
  | .inr (.inr _) => ∅

omit [∀ b, CommMonoid (S b)] in
lemma target_eq (a : Cell n W B) (p : Port W) (hp : p ∈ C.ports a) : C.target p = a := by
  rcases a with b | (e | i)
  · obtain ⟨e,he,rfl⟩ := mem_map.mp hp
    change (C.dst e).elim (relay e) Sum.inl = _
    rw [(mem_filter.mp he).2]; rfl
  · have : p = .inr e := mem_singleton.mp hp
    rw [this]; rfl
  · exact (notMem_empty _ hp).elim

def biasAt : ∀ a : Cell n W B, state S a
  | .inl b => C.bias b
  | .inr _ => 1

def pinAt : ∀ a : Cell n W B, Port W → Bool → state S a
  | .inl b, p => C.pin b (port p)
  | .inr _, _ => id

def readAt : ∀ a : Cell n W B, state S a → Bool
  | .inl b => C.test b
  | .inr _ => id

def tick (y : Port W → Bool) (a : Cell n W B) : state S a :=
  C.biasAt a * ∏ p ∈ C.ports a, C.pinAt a p (y p)

lemma tick_relay (y : Port W → Bool) (e : Fin W) :
    C.readAt (relay e) (C.tick y (relay e)) = y (.inr e) := by
  unfold tick
  rw [show C.ports (relay e) = {.inr e} from rfl,prod_singleton]
  change (1 : Bool) * y (.inr e) = _
  exact one_mul _

lemma tick_gate (y : Port W → Bool) (b : B) :
    C.readAt (.inl b) (C.tick y (.inl b)) =
      C.test b (C.bias b * ∏ e ∈ C.ins (some b), C.pin b e (y (.inl e))) := by
  unfold tick
  rw [ports,prod_map]
  rfl

/-- Before tick zero only the letter predicates are available. Bits at gate-fed
pins at this tick are irrelevant to every output path within the depth bound. -/
def raw (x : Fin n → X) (p : Port W) := C.pred (port p) (x (C.pos (port p)))

def dataAt (x : Fin n → X) : ℕ → Port W → Bool
  | 0 => C.raw x
  | k+1 => fun p => C.readAt (C.source p) (C.tick (dataAt x k) (C.source p))

lemma held (x : Fin n → X) (k : ℕ) (e : Fin W) :
    C.dataAt x k (.inr e) = C.pred e (x (C.pos e)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [dataAt,source,tick_relay,ih]

/-- Every read at a destination whose longest incoming chain has at most `k`
gates agrees with the actual DAG. This condition is proved recursively only
on the output cone; dangling gates and arbitrarily short paths are harmless. -/
lemma data_correct (x : Fin n → X) (k : ℕ) (v : Option B) (short : ¬ C.chain (k+1) v)
    (e : Fin W) (he : e ∈ C.ins v) : C.dataAt x k (.inl e) = C.bit x (C.gate x) e := by
  induction k generalizing v e with
  | zero =>
    unfold bit
    cases hs : C.src e with
    | none => rfl
    | some b => exact (short ⟨e,he,b,hs,trivial⟩).elim
  | succ k ih =>
    simp only [dataAt,source,bit]
    cases hs : C.src e with
    | none => exact (C.tick_relay _ e).trans (C.held x k e)
    | some b =>
      simp only [Option.elim_some]
      rw [tick_gate,gate_eq]
      refine congrArg (C.test b) (congrArg (C.bias b * ·) (prod_congr rfl ?_))
      intro j hj
      exact congrArg (C.pin b j) (ih _ (fun long => short ⟨e,he,b,hs,long⟩) j hj)

/-! Physical wiring. `slot k` is an injection of occurrences into a disjoint
block of `2W` wire IDs for tick `k`, including space for the end layers. -/
def cost (h W : ℕ) := (h+2) * (W+W)
abbrev Tag (h : ℕ) := Fin (h+2)
abbrev V (n W h : ℕ) (B : Type) := Tag h × Cell n W B
abbrev A (S : B → Type) (v : V n W h B) := state S v.2

def tag (h k : ℕ) : Tag h := ⟨min k (h+1),by omega⟩

def code (h W : ℕ) : Tag h × Port W ≃ Fin (cost h W) :=
  Fintype.equivFinOfCardEq (by simp [cost,Tag,Port])

def slot (h W k : ℕ) : Port W ↪ Fin (cost h W) where
  toFun p := code h W (tag h k,p)
  inj' := fun _ _ eq => congrArg Prod.snd ((code h W).injective eq)

lemma decode_slot (k : ℕ) (p : Port W) :
    (code h W).symm (slot h W k p) = (tag h k,p) := (code h W).symm_apply_apply _

def site (n W h : ℕ) (B : Type) : Fin n ↪ V n W h B where
  toFun i := (tag h 0,.inr (.inr i))
  inj' := by intro i j eq; simpa using eq

def graph (h : ℕ) : Wiring (V n W h B) (cost h W) where
  src i :=
    let (k,p) := (code h W).symm i
    if k.val = 0 then site n W h B (C.pos (port p)) else (tag h (k.val-1),C.source p)
  dst i :=
    let (k,p) := (code h W).symm i
    (k,C.target p)

omit [∀ b, CommMonoid (S b)] in
lemma graph_succ (k : ℕ) (hk : k ≤ h) (p : Port W) :
    (C.graph h).src (slot h W (k+1) p) = (tag h k,C.source p) := by
  simp [graph,decode_slot,tag,Nat.min_eq_left (Nat.succ_le_succ hk),Nat.min_eq_left (by omega : k ≤ h+1)]

def incoming (k : ℕ) (v : V n W h B) :=
  if v.1.val = k then (C.ports v.2).map (slot h W k) else ∅

omit [∀ b, CommMonoid (S b)] in
lemma incoming_spec (k : ℕ) (v : V n W h B) (i : Fin (cost h W)) (hi : i ∈ C.incoming k v) :
    v.1.val = k ∧ (C.graph h).dst i = v := by
  unfold incoming at hi
  split at hi
  next eq =>
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hi
    refine ⟨eq,?_⟩
    have tagEq : tag h k = v.1 := Fin.ext (by have := v.1.isLt; unfold tag; dsimp; omega)
    simp only [graph,decode_slot,tagEq,C.target_eq _ _ hp]
  next => exact (notMem_empty _ hi).elim

variable (τ : Fin n → G → X)

def first (h : ℕ) : First (C.graph h) (site n W h B) (A S) where
  wires := C.incoming 0
  input i := C.pos (port ((code h W).symm i).2)
  valid v i hi := by
    refine ⟨?_,(C.incoming_spec _ _ _ hi).2⟩
    unfold incoming at hi
    split at hi
    · obtain ⟨p,_,rfl⟩ := mem_map.mp hi
      simp [graph,decode_slot,tag]
    · exact (notMem_empty _ hi).elim
  bias v := C.biasAt v.2
  pin v i x :=
    let p := ((code h W).symm i).2
    C.pinAt v.2 p (C.pred (port p) (τ (C.pos (port p)) x))

def layers (h : ℕ) : Layers (C.first τ h) where
  incoming j := C.incoming (j+1)
  bias _ v := C.biasAt v.2
  pin _ v i s := C.pinAt v.2 ((code h W).symm i).2 (C.readAt ((C.graph h).src i).2 s)
  valid _ _ _ hi := (C.incoming_spec _ _ _ hi).2
  level v := v.1.val
  first _ _ hi := (C.incoming_spec _ _ _ hi).1
  later _ _ _ hi := (C.incoming_spec _ _ _ hi).1

def readWire (z : ∀ v : V n W h B, A S v) (v : V n W h B) := C.readAt v.2 (z v)

/-- One transition, also used to implement the penultimate ordinary layer. -/
def step (k : ℕ) (z : ∀ v : V n W h B, A S v) (v : V n W h B) : A S v :=
  C.biasAt v.2 * ∏ i ∈ C.incoming k v,
    C.pinAt v.2 ((code h W).symm i).2 (C.readWire z ((C.graph h).src i))

lemma step_eq (k : ℕ) (hk : k ≤ h) (z : ∀ v : V n W h B, A S v) (a : Cell n W B) :
    C.step (k+1) z (tag h (k+1),a) = C.tick
      (fun p => C.readAt (C.source p) (z (tag h k,C.source p))) a := by
  have eq : (tag h (k+1)).val = k+1 := Nat.min_eq_left (Nat.succ_le_succ hk)
  unfold step tick incoming
  simp only [eq,ite_true,prod_map,decode_slot,C.graph_succ k hk]
  rfl

lemma layers_eval (x : Fin n → G) (k : ℕ) (hk : k ≤ h) (a : Cell n W B) :
    (C.layers τ h).eval x k (tag h k,a) = C.tick (C.dataAt (fun i => τ i (x i)) k) a := by
  induction k generalizing a with
  | zero =>
    have eq : (tag h 0).val = 0 := rfl
    simp only [Layers.eval,first,incoming,eq,ite_true,prod_map,decode_slot,tick,dataAt,raw]
  | succ k ih =>
    have le : k ≤ h := by omega
    rw [Layers.eval]
    change C.step (k+1) ((C.layers τ h).eval x k) (tag h (k+1),a) = _
    rw [C.step_eq k le]
    simp only [ih le,dataAt]

/-! The two readouts use different final wire blocks. In the ordinary case
block `h` first computes the pretest and `h+1` reads it. The symmetric case
uses block `h` directly. -/
def tap (h W k : ℕ) : Fin W ↪ Fin (cost h W) :=
  Function.Embedding.inl.trans (slot h W k)

def modular (h : ℕ) (neg : Bool) (a : ZMod m) (vote : Fin W → Bool → ZMod m) :
    Modular (V n W h B) (cost h W) m (A S) where
  src := (C.graph h).src
  incoming := C.incoming h
  bias v := C.biasAt v.2
  pin v i s := C.pinAt v.2 ((code h W).symm i).2 (C.readAt ((C.graph h).src i).2 s)
  taps := (C.ins none).map (tap h W (h+1))
  vote i s := vote (port ((code h W).symm i).2) (C.readAt ((C.graph h).src i).2 s)
  offset := a
  negate := neg

def symmetric (h : ℕ) (vote : Fin W → Bool → Bool) (accept : ℕ → Bool) :
    Symmetric (V n W h B) (cost h W) (A S) where
  src := (C.graph h).src
  taps := (C.ins none).map (tap h W h)
  vote i s := vote (port ((code h W).symm i).2) (C.readAt ((C.graph h).src i).2 s)
  accept := accept

def out (h : ℕ) (t : Top W m sym) : (∀ v : V n W h B, A S v) → Bool :=
  match t with
  | .ordinary witness neg a vote =>
    if witness then (C.modular h neg a vote).boolOut else (C.modular h neg a vote).out
  | .symmetric vote accept => (C.symmetric h vote accept).out

lemma end_ok (h : ℕ) (t : Top W m sym) : Layers.End (cost h W) m (C.out h t) := by
  cases t with
  | ordinary witness neg a vote =>
    cases witness
    · exact .inl ⟨C.modular h neg a vote,rfl⟩
    · exact .inr (.inl ⟨C.modular h neg a vote,rfl⟩)
  | symmetric vote accept => exact .inr (.inr ⟨C.symmetric h vote accept,rfl⟩)

def finalBit (k : ℕ) (z : ∀ v : V n W h B, A S v) (e : Fin W) :=
  C.readWire z ((C.graph h).src (tap h W k e))

omit [∀ b, CommMonoid (S b)] in
lemma finalBit_eq (k : ℕ) (hk : k ≤ h) (z : ∀ v : V n W h B, A S v) (e : Fin W) :
    C.finalBit (k+1) z e = C.readAt (C.source (.inl e)) (z (tag h k,C.source (.inl e))) := by
  change C.readWire z ((C.graph h).src (slot h W (k+1) (.inl e))) = _
  rw [C.graph_succ k hk]
  rfl

omit [∀ b, CommMonoid (S b)] in
lemma port_tap (k : ℕ) (e : Fin W) : port ((code h W).symm (tap h W k e)).2 = e := by
  change port ((code h W).symm (slot h W k (.inl e))).2 = e
  rw [decode_slot]
  rfl

lemma ordinary_eq (witness neg : Bool) (a : ZMod m) (vote : Fin W → Bool → ZMod m)
    (z : ∀ v : V n W h B, A S v) :
    C.out h (.ordinary witness neg a vote) z =
      (Top.ordinary witness neg a vote).eval (C.ins none) (C.finalBit (h+1) (C.step h z)) := by
  cases witness
  · have score : (C.modular h neg a vote).score z =
        a + ∑ e ∈ C.ins none, vote e (C.finalBit (h+1) (C.step h z) e) := by
      change a + ∑ i : (C.ins none).map (tap h W (h+1)),
          vote (port ((code h W).symm i.val).2)
            (C.readWire (C.step h z) ((C.graph h).src i.val)) = _
      rw [sum_coe_sort _ (fun i => vote (port ((code h W).symm i).2)
        (C.readWire (C.step h z) ((C.graph h).src i))),sum_map]
      simp only [port_tap,finalBit]
    exact congrArg (fun r : ZMod m => xor neg (decide (r ≠ 0))) score
  · simp only [out,Modular.boolOut,Top.eval,ite_true]
    apply congrArg (xor neg)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    change (a ≠ 0 ∨ ∃ i : (C.ins none).map (tap h W (h+1)),
        vote (port ((code h W).symm i.val).2)
          (C.readWire (C.step h z) ((C.graph h).src i.val)) ≠ 0) ↔ _
    simp [Subtype.exists,mem_map,port_tap,finalBit]

lemma symmetric_eq (vote : Fin W → Bool → Bool) (accept : ℕ → Bool)
    (z : ∀ v : V n W h B, A S v) :
    C.out h (.symmetric (m := m) vote accept) z =
      (Top.symmetric (m := m) vote accept).eval (C.ins none) (C.finalBit h z) := by
  change accept (∑ i ∈ (C.ins none).map (tap h W h),
    (vote (port ((code h W).symm i).2) (C.readWire z ((C.graph h).src i))).toNat) = _
  rw [sum_map]
  simp only [port_tap,Top.eval,finalBit]

lemma top_congr (t : Top W m sym) {E : Finset (Fin W)} {y y' : Fin W → Bool}
    (eq : ∀ e ∈ E, y e = y' e) : t.eval E y = t.eval E y' := by
  cases t with
  | ordinary witness neg a vote =>
    have sum : ∑ e ∈ E, vote e (y e) = ∑ e ∈ E, vote e (y' e) :=
      sum_congr rfl fun e he => congrArg (vote e) (eq e he)
    have ex : (∃ e ∈ E, vote e (y e) ≠ 0) ↔ ∃ e ∈ E, vote e (y' e) ≠ 0 := by
      exact exists_congr fun e => and_congr_right fun he => by rw [eq e he]
    simp only [Top.eval,sum,ex]
  | symmetric vote accept =>
    exact congrArg accept (sum_congr rfl fun e he => congrArg Bool.toNat
      (congrArg (vote e) (eq e he)))

/-- End-to-end simulation for every input, including arbitrary coordinate-wise
letter substitutions. The depth premise is about paths in the original DAG. -/
theorem simulation (t : Top W m sym) (depth : C.DepthLE d) (x : Fin n → G) :
    C.out (height d sym) t ((C.layers τ (height d sym)).eval x (height d sym - 1)) =
      C.eval t (fun i => τ i (x i)) := by
  unfold eval
  cases t with
  | ordinary witness neg a vote =>
    let H := height d false
    have hp : 0 < H := by unfold H height; omega
    have le : d ≤ H+2 := by simp only [H,height,Bool.false_eq_true,ite_false]; omega
    rw [ordinary_eq]
    apply top_congr
    intro e he
    refine Eq.trans ?_ (C.data_correct _ (H+1) none
      (fun path => depth.2 (C.shorten le none path)) e he)
    rw [C.finalBit_eq H le_rfl]
    have pre (b : Cell n W B) :
        C.step H ((C.layers τ H).eval x (H-1)) (tag H H,b) =
          C.tick (C.dataAt (fun i => τ i (x i)) H) b := by
      have sim := C.layers_eval (h := H) τ x H le_rfl b
      have eq : (C.layers τ H).eval x H = C.step H ((C.layers τ H).eval x (H-1)) := by
        generalize H = j at hp ⊢
        cases j with
        | zero => omega
        | succ j => funext v; rw [Layers.eval]; rfl
      rw [eq] at sim
      exact sim
    exact congrArg (C.readAt _) (pre _)
  | symmetric vote accept =>
    let H := height d true
    have hp : 0 < H := by unfold H height; omega
    have le : d ≤ H+1 := by simp only [H,height,ite_true]; omega
    rw [symmetric_eq]
    apply top_congr
    intro e he
    refine Eq.trans ?_ (C.data_correct _ H none
      (fun path => depth.2 (C.shorten le none path)) e he)
    have get := C.finalBit_eq (H-1) (Nat.sub_le H 1) ((C.layers τ H).eval x (H-1)) e
    rw [Nat.sub_add_cancel hp] at get
    refine get.trans ?_
    rw [C.layers_eval τ x _ (Nat.sub_le H 1)]
    have next : C.dataAt (fun i => τ i (x i)) (H-1+1) (.inl e) =
        C.readAt (C.source (.inl e))
          (C.tick (C.dataAt (fun i => τ i (x i)) (H-1)) (C.source (.inl e))) := by
      rw [dataAt]
    rw [Nat.sub_add_cancel hp] at next
    exact next.symm

omit [∀ b, CommMonoid (S b)] in
lemma state_bound [∀ b, Fintype (S b)] (hm : 2 ≤ m) (small : ∀ b, Fintype.card (S b) ≤ m)
    (v : V n W h B) : Fintype.card (A S v) ≤ m := by
  rcases v with ⟨_, b | a⟩
  · exact small b
  · change Fintype.card Bool ≤ m
    rwa [Fintype.card_bool]

theorem cost_eq (h W : ℕ) : cost h W = (2 * (h+2)) * W := by unfold cost; ring

/-- Unlayered obstruction, with the denominator and the normalization factor
exhibited separately. `τ` can specialize to identity or to coset substitution. -/
theorem obstruction (d : ℕ) (sym : Bool) (hm : 2 ≤ m) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {W : ℕ} {X B : Type} [Fintype B] {S : B → Type}
      [∀ b, CommMonoid (S b)] [∀ b, Fintype (S b)] (C : Circuit X n W B S),
      C.DepthLE d → (∀ b, Fintype.card (S b) ≤ m) →
      ∀ (t : Top W m sym) (τ : Fin n → G → X) (f : G → Bool), (∃ x y, f x ≠ f y) →
      (∀ x, C.eval t (fun i => τ i (x i)) = f (List.ofFn x).prod) →
      rate (height d sym) n / divisor (height d sym + 2) (height d sym) * n <
        (2 * (height d sym + 2)) * W := by
  let H := height d sym
  obtain ⟨N,large⟩ := Layers.obstruction.{0,0} (h := H) (le_max_left _ _) hm
  refine ⟨N,?_⟩
  intro n hn W X B _ S _ _ C depth small t τ f nonconst correct
  rw [← cost_eq]
  refine large n hn (C.layers τ H) (state_bound hm small)
    (C.out H t) (C.end_ok H t) f nonconst ?_
  intro x
  exact (C.simulation τ t depth x).trans (correct x)

end Circuit
end
end DepthThree.Sender.Chronology.Funding.Normalization
