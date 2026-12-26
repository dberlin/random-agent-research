import SenderHierarchy
import SenderPlacement

/-! Conditioning before the first priority cut. For a residue sum or a
Boolean pretest, fix the left partial state as a rectangle tag. This avoids
complex characters entirely: there are at most `m^M` disjoint rectangles
inside one atom and their exact masses sum to the mass of that atom. -/
namespace DepthThree.Sender.Pretest
open Finset Nested Hierarchy
noncomputable section

abbrev Rows (k r : ℕ) := Fin k → Bits r
abbrev Sample (k r : ℕ) := Rows k r × Rows k r
def ip {k r : ℕ} (x : Sample k r) := label x.1 x.2

variable {k r m M n ℓ l B W h z : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Test (k r : ℕ) (ι : Type*) where
  left : Rows k r → ι
  right : Rows k r → ι
  merge : ι → ι → ι

namespace Test
variable (F : Test k r ι)

def state (x : Sample k r) := F.merge (F.left x.1) (F.right x.2)
def weight (u : ι) (x : Sample k r) : ℕ := if F.state x = u then 1 else 0
def size (u : ι) := ∑ x, F.weight u x

lemma major : ∃ u, ((2:ℕ)^(k*r))^2 ≤ Fintype.card ι * F.size u := by
  let : Nonempty ι := ⟨F.left (fun _ _ => false)⟩
  obtain ⟨u,_,best⟩ := exists_max_image univ F.size univ_nonempty
  refine ⟨u,?_⟩
  have mass : ∑ v, F.size v = ((2:ℕ)^(k*r))^2 := by
    unfold size
    rw [sum_comm]
    simp [weight,Sample,Rows,Bits,← pow_mul,sq,mul_comm]
  rw [← mass]
  exact (sum_le_sum fun v hv => best v hv).trans_eq (by simp)

def row (i : ι) (x : Rows k r) : ℕ := if F.left x = i then 1 else 0
def col (u i : ι) (y : Rows k r) : ℕ := if F.merge i (F.right y) = u then 1 else 0

def piece (u : ι) (S : Finset (Fin k)) (i : ι) : ℤ :=
  ∑ x, ∑ y, (F.row i x : ℤ) * F.col u i y * chi S (label x y)

lemma tag_sum (u : ι) (g : Sample k r → ℤ) :
    ∑ i, ∑ x, ∑ y, (F.row i x : ℤ) * F.col u i y * g (x,y) =
      ∑ t, (F.weight u t : ℤ) * g t := by
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_eq_single (F.left x)]
  · simp [row,col,weight,state]
    split <;> simp_all
  · intro i _ ne
    simp [row,ne.symm]
  · simp

/-- Conditional squared bias, including odd active-pair counts. The bound
holds for every fibre with mass at least the average. -/
theorem character (u : ι) (big : ((2:ℕ)^(k*r))^2 ≤ Fintype.card ι * F.size u)
    (S : Finset (Fin k)) :
    2^(r*S.card) * |∑ x, (F.weight u x : ℤ) * chi S (ip x)|^2 ≤
      (Fintype.card ι : ℤ)^2 * (↑(F.size u) : ℤ)^2 := by
  let a := (2:ℤ)^(r*S.card)
  let b := ((2:ℤ)^(k*r))^2
  let N := (Fintype.card ι : ℤ)
  have one (i : ι) : a * (F.piece u S i)^2 ≤ b *
      (∑ x, ∑ y, (F.row i x : ℤ) * F.col u i y * 1) := by
    have h := weighted_lindsey (U := 1) (V := 1) S (F.row i) (F.col u i)
      (fun x => by unfold row; split <;> decide) (fun y => by unfold col; split <;> decide)
      rfl rfl
    simp only [mul_one,← Finset.mul_sum,← Finset.sum_mul]
    unfold a b piece
    rw [mul_comm r]
    simpa only [Nat.cast_one,mul_one,Nat.cast_sum,mul_assoc] using h
  have total : ∑ i, a * (F.piece u S i)^2 ≤ b * (F.size u : ℤ) := by
    refine (sum_le_sum (fun i _ => one i)).trans_eq ?_
    rw [← mul_sum,F.tag_sum u (fun _ => 1)]
    simp [size]
  have cs : (∑ i, F.piece u S i)^2 ≤ N * ∑ i, (F.piece u S i)^2 := by
    simpa [N] using sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun _ => (1:ℤ)) (F.piece u S)
  have bound : b ≤ N * (F.size u : ℤ) := by unfold b N; exact_mod_cast big
  have tag : ∑ i, F.piece u S i = ∑ x, (F.weight u x : ℤ) * chi S (ip x) :=
    F.tag_sum u (fun x => chi S (ip x))
  rw [sq_abs,← tag]
  calc
    _ ≤ a * (N * ∑ i, (F.piece u S i)^2) := mul_le_mul_of_nonneg_left cs (by unfold a; positivity)
    _ = N * ∑ i, a * (F.piece u S i)^2 := by rw [← mul_sum,mul_left_comm]
    _ ≤ N * (b * (F.size u : ℤ)) := mul_le_mul_of_nonneg_left total (by unfold N; positivity)
    _ ≤ N * (N * (F.size u : ℤ) * F.size u) := by gcongr
    _ = _ := by unfold N; ring

def support (u : ι) := (univ.filter (fun x => 0 < F.weight u x)).image ip

omit [Fintype ι] in
/-- A single shared choice of all raw bits for every retained bottom label. -/
theorem representatives (u : ι) : ∃ pick : Bits k → Sample k r,
    ∀ v ∈ F.support u, F.state (pick v) = u ∧ ip (pick v) = v := by
  classical
  have exists_pick (v : Bits k) : ∃ x : Sample k r,
      v ∈ F.support u → F.state x = u ∧ ip x = v := by
    by_cases h : v ∈ F.support u
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      refine ⟨x,fun _ => ⟨?_,rfl⟩⟩
      by_contra ne
      simpa [weight,ne] using (mem_filter.mp hx).2
    exact ⟨(fun _ _ => false,fun _ _ => false),fun a => False.elim (h a)⟩
  exact Classical.skolem.mp exists_pick

theorem source (count : Fintype.card ι ≤ m^M) (R : Finset (Fin n))
    (bp : 4 ≤ B) (sz : 2*B ≤ k) (slots : R.card+l ≤ k/B) (wide : 4*B*B ≤ r)
    (states : 2*m ≤ 2^ℓ) (bill : 4*(B*B)*ℓ*M ≤ k*r) :
    ∃ (u : ι) (pick : Bits k → Sample k r),
      (∀ v ∈ F.support u, F.state (pick v) = u ∧ ip (pick v) = v) ∧
      ∀ f : Bits k → Reply n, Paid (Bank.source (F.support u) R f) l 1 B := by
  obtain ⟨u,big⟩ := F.major
  obtain ⟨pick,ok⟩ := F.representatives u
  refine ⟨u,pick,ok,fun f => ?_⟩
  have pos : 0 < F.size u := Nat.pos_of_mul_pos_left ((by positivity : 0 < ((2:ℕ)^(k*r))^2).trans_le big)
  apply paid_base ip (F.weight u) pos R f bp sz slots wide states bill
  intro S
  refine (F.character u big S).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have p : Fintype.card ι ≤ (2*m)^M := count.trans (Nat.pow_le_pow_left (by omega) _)
  have p' : (Fintype.card ι)^2 ≤ (2*m)^(2*M) := by
    rw [mul_comm 2 M,pow_mul]; exact Nat.pow_le_pow_left p _
  exact_mod_cast p'

end Test
/-! A gate pretest accumulates in a finite commutative monoid. For a residue
use `Multiplicative (ZMod m)`. For OR/AND accumulate successes/failures by
Boolean disjunction. Each pin has its own unary map; no simplicity assumption
is made on the graph. -/

section Protocol
variable {V : Type*} {A : V → Type*} [∀ v, CommMonoid (A v)]
  {X : Type*}

inductive Origin where
  | fixed
  | first
  | second
  | sender (i : ℕ)
  deriving DecidableEq

def Origin.active : Origin → Option ℕ
  | .sender i => some i
  | _ => none

/-- The `i`th owner is protected through layer `h-i`. The lowest index
wins among the live ones. The two lower messages are kept separate. -/
def priority (owners : Finset ℕ) : Option ℕ :=
  if h : owners.Nonempty then some (owners.min' h) else none

lemma priority_spec (owners : Finset ℕ) (i : ℕ) :
    priority owners = some i ↔ i ∈ owners ∧ ∀ j ∈ owners, i ≤ j := by
  unfold priority
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ And.intro (min'_mem owners h) (min'_le owners),
      fun h' => le_antisymm (min'_le owners i h'.1) (h'.2 _ (min'_mem owners h))⟩
  next h =>
    exact ⟨fun e => by contradiction,fun a => False.elim (h ⟨_,a.1⟩)⟩

structure Layer (V : Type*) (W : ℕ) (A : V → Type*) (X : Type*) where
  incoming : V → Finset (Fin W)
  side : Fin W → Origin
  offset : ∀ v, A v
  vote : ∀ v, Fin W → X → A v

namespace Layer
variable (F : Layer V W A X)

def eval (v : V) (x : X) := F.offset v * ∏ e ∈ F.incoming v, F.vote v e x

def part (v : V) (p : Origin → Prop) [DecidablePred p] (x : X) :=
  ∏ e ∈ F.incoming v, if p (F.side e) then F.vote v e x else 1

def only (v : V) (s : Origin) := F.part v (· = s)
def base (v : V) (x : X) := F.only v .first x * F.only v .second x

def owners (v : V) := (F.incoming v).biUnion fun e => (F.side e).active.toFinset

omit [∀ v, CommMonoid (A v)] in
lemma mem_owners {v : V} {i : ℕ} :
    i ∈ F.owners v ↔ ∃ e ∈ F.incoming v, F.side e = .sender i := by
  simp only [owners,mem_biUnion]
  apply exists_congr
  intro e
  cases F.side e <;> simp [Origin.active,eq_comm]

def high (v : V) (i : ℕ) := F.only v (.sender i)
def next (v : V) (i : ℕ) := F.only v (.sender (i+1))
def tail (v : V) (i : ℕ) := F.part v fun s => i+1 < s.active.getD 0

/-- The restriction to one message is a genuine function of one sender.
`agree` is only needed on the pins in this part. -/
lemma locality {v : V} {p : Origin → Prop} [DecidablePred p] {x y : X}
    (agree : ∀ e ∈ F.incoming v, p (F.side e) → F.vote v e x = F.vote v e y) :
    F.part v p x = F.part v p y := by
  refine prod_congr rfl fun e he => ?_
  split
  next a => exact agree e he a
  rfl

/-- The fixed pins and offset occur exactly once. For the first layer the
base is frozen; `next` and `tail` are the two messages. At a stop also
record `high`. Without a stop this is a unary function of `high`. -/
theorem decode {v : V} {i : ℕ} (top : priority (F.owners v) = some i) (x : X) :
    F.eval v x = F.offset v * (F.only v .fixed x * F.base v x *
      F.next v i x * F.tail v i x * F.high v i x) := by
  simp only [eval,base,next,tail,high,only,part]
  simp only [← prod_mul_distrib]
  refine congrArg (F.offset v * ·) (prod_congr rfl fun e he => ?_)
  cases eq : F.side e with
  | fixed | first | second => simp [Origin.active]
  | sender j =>
    have le := ((priority_spec ..).mp top).2 j ((F.mem_owners).mpr ⟨_,he,eq⟩)
    rcases eq_or_lt_of_le le with rfl|lt
    · simp [Origin.active]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt lt) with rfl|more
    · simp [Origin.active]
    · simp [Origin.active,more,show j ≠ i by omega,show j ≠ i+1 by omega]

end Layer
end Protocol

open Placement
section Physical
variable {V : Type*} {A : V → Type*} {U : Finset (Fin n)} {w : ℕ → ℕ}
  {d : Fin n → ℕ} {L : List Slot}

/-- Flatten pairs in the same order as `Bank.blocks`. Outside the allocated
range both bits are fixed. -/
def bits (x : Sample k r) (j : ℕ) : Bool × Bool :=
  if hj : j < k*r then
    let t : Fin k × Fin r := finProdFinEquiv.symm ⟨j,hj⟩
    (x.1 t.1 t.2,x.2 t.1 t.2)
  else (false,false)

def load (x : Sample k r) (t : Data) : Data := {t with pair := bits x}

theorem bottom (x : Sample k r) (t : Data) (i : ℕ) (eq : w i = r) :
    truncate k (reduced h w (load x t) 0 i) = ip x := by
  rw [reduced,eq,block_label]
  have a (u : Fin k) (v : Fin r) :
      bits x (finProdFinEquiv (u,v)).val = (x.1 u v,x.2 u v) := by
    unfold bits
    rw [dite_eq_left (finProdFinEquiv (u,v)).isLt]
    simp only [Fin.eta,Equiv.symm_apply_apply]
  unfold Bank.blocks truncate load
  simp only [a]
  rfl

def port : Port → Origin
  | .fixed => .fixed
  | .base _ false => .first
  | .base _ true => .second
  | .row _ | .ctl _ => .sender 0
  | .inner i _ => .sender (i+1)

def origin (q : Packed U d w L) (i : Fin n) :=
  if i ∈ q.chosen then port (q.code i).port else .fixed

/-- Input dependence of the actual physical letters. -/
def Same (t u : Data) : ℕ → Prop
  | 0 => t.row = u.row ∧ t.ctl = u.ctl
  | i+1 => t.inner (i+1) = u.inner (i+1)

def Agree (x y : Sample k r) (t u : Data) : Origin → Prop
  | .fixed => True
  | .first => x.1 = y.1
  | .second => x.2 = y.2
  | .sender i => Same t u i

theorem raw_local (q : Packed U d w L) (i : Fin n) {x y : Sample k r} {t u : Data}
    (eq : Agree x y t u (origin q i)) : q.raw (load x t) i = q.raw (load y u) i := by
  by_cases mem : i ∈ q.chosen
  · rw [origin,ite_eq_left mem] at eq
    simp only [Packed.raw,mem,ite_true,Slot.eval]
    apply congrArg (q.code i).read
    cases e : (q.code i).port with
    | fixed => rfl
    | row j =>
      rw [e] at eq
      exact congrFun (show t.row = u.row ∧ t.ctl = u.ctl from eq).1 j
    | ctl j =>
      rw [e] at eq
      exact congrFun (show t.row = u.row ∧ t.ctl = u.ctl from eq).2 j
    | inner a j =>
      rw [e] at eq
      exact congrFun (show t.inner (a+1) = u.inner (a+1) from eq) j
    | base j b =>
      rw [e] at eq
      cases b
      · change (bits x j).1 = (bits y j).1
        change x.1 = y.1 at eq
        unfold bits; split <;> simp [eq]
      · change (bits x j).2 = (bits y j).2
        change x.2 = y.2 at eq
        unfold bits; split <;> simp [eq]
  · simp [Packed.raw,mem]

/-- A raw pin carries a unary map of its own letter, even if other pins
from the same site are present. The embedding links it to the counted DAG. -/
structure First (G₀ : Wiring V W) (site : Fin n ↪ V) (A : V → Type*) where
  wires : V → Finset (Fin W)
  input : Fin W → Fin n
  valid : ∀ v, ∀ e ∈ wires v, G₀.src e = site (input e) ∧ G₀.dst e = v
  bias : ∀ v, A v
  pin : ∀ v, Fin W → G → A v

namespace First
variable {G₀ : Wiring V W} {site : Fin n ↪ V}
  (P : First G₀ site A) (q : Packed U d w L)
  [∀ v, CommMonoid (A v)]

def layer : Layer V W A Data where
  incoming := P.wires
  side := fun e => origin q (P.input e)
  offset := P.bias
  vote := fun v e t => P.pin v e (q.raw t (P.input e))

theorem parts {v : V} {s : Origin} {x y : Sample k r} {t u : Data}
    (eq : Agree x y t u s) :
    (P.layer q).only v s (load x t) = (P.layer q).only v s (load y u) := by
  apply Layer.locality
  intro e _ he
  change origin q (P.input e) = s at he
  exact congrArg (P.pin v e) (raw_local q _ (he.symm ▸ eq))

def blank : Data := ⟨fun _ => false,fun _ => 0,fun _ _ => false,fun _ => (false,false)⟩

def test (k r : ℕ) (H : Finset V) : Test k r (∀ v : ↥H, A v.val) where
  left x v := (P.layer q).only v.val .first (load (x,fun _ _ => false) blank)
  right y v := (P.layer q).only v.val .second (load (fun _ _ => false,y) blank)
  merge := (· * ·)

theorem state_eq (H : Finset V) (x : Sample k r) (t : Data) (v : ↥H) :
    (P.test q k r H).state x v = (P.layer q).base v.val (load x t) := by
  change (P.layer q).only v.val .first (load (x.1,fun _ _ => false) blank) *
    (P.layer q).only v.val .second (load (fun _ _ => false,x.2) blank) = _
  exact congrArg₂ (· * ·) (P.parts q (s := .first) rfl) (P.parts q (s := .second) rfl)

end First

def Bounded (h : ℕ) (L : List Slot) := ∀ a ∈ L, ∀ i, port a.port = .sender i → i < h
lemma bounded_rev (le : Bounded h L) : Bounded h (rev L) := by
  intro s hs i
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
  exact le a ha i

lemma bounded_forest (w : ℕ → ℕ) (d i j : ℕ) (hi : i+d < h) :
    Bounded h (forest h w d i j) := by
  induction d generalizing i j with
  | zero =>
    intro a ha z eq
    rw [forest] at ha
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp ha
    simp only [leaf,bracket,rev,List.map_cons,List.map_nil,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl <;> cases eq
  | succ d ih =>
    intro a ha z eq
    rw [forest] at ha
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp ha
    have bd := ih (i+1) (j * fan h w i + b.val) (by omega)
    simp only [bracket,List.mem_append,List.mem_singleton] at hb
    rcases hb with ((rfl|u)|rfl)|u
    · simp [hook,port] at eq; omega
    · exact bd _ u _ eq
    · simp [Slot.flip,hook,port] at eq; omega
    · exact bounded_rev bd _ u _ eq

lemma bounded_switch (hp : 0 < h) (j : ℕ) (le : Bounded h L) : Bounded h (switch h j L) := by
  intro a ha i eq
  simp only [switch,List.mem_append,List.mem_singleton] at ha
  rcases ha with ((((rfl|u)|rfl)|u)|rfl)|rfl
  · cases eq; exact hp
  · exact le _ u _ eq
  · cases eq; exact hp
  · exact bounded_rev le _ u _ eq
  · cases eq; exact hp
  · cases eq; exact hp

theorem bounded_script (hp : 0 < h) (g : G) (k : ℕ) (w : ℕ → ℕ) :
    Bounded h (script g k h w) := by
  intro a ha i eq
  simp only [script,List.mem_append,List.mem_singleton] at ha
  rcases ha with rfl|ha
  · cases eq
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp ha
  rcases List.mem_append.mp hj with hr|hc
  · refine bounded_switch hp _ ?_ _ hr _ eq
    intro b hb z e
    rw [List.mem_singleton.mp hb] at e
    cases e
    exact hp
  · refine bounded_switch hp _ ?_ _ hc _ eq
    intro b hb z e
    rcases List.mem_append.mp hb with hb|hb
    · exact bounded_forest w (h-1) 0 _ (by omega) _ hb _ e
    · rw [(List.mem_replicate.mp hb).2] at e; cases e

namespace First
variable {G₀ : Wiring V W} {site : Fin n ↪ V} [DecidableEq V]
    (P : First G₀ site A) (q : Packed U (fun a => pins G₀.src (site a)) w L)

/-- Freeze pretests at the union of first contacts, not at every first
gate. A contact is counted at most once even if it sees several owners. -/
def contacts (G₀ : Wiring V W) (site : Fin n ↪ V) (q : Packed U d w L) (h : ℕ) :=
  (range h).biUnion fun i => G₀.nextSet ((q.roots i).map site)

theorem contacts_bill (shape : Fits (allowance h) h w) (wide : 40 ≤ w 0) :
    (contacts G₀ site q h).card * w (h-1) ≤ 40*h*W := by
  have step (i : ℕ) (hi : i+1 < h) : w (i+1) ≤ w i := by
    cases i with
    | zero =>
      have ap : 0 < allowance h := by unfold allowance; exact Nat.mul_pos (by positivity) (by omega)
      exact (Nat.le_mul_of_pos_left _ ap).trans shape.outer
    | succ i => exact shape.inner i hi
  have floor (i j : ℕ) (le : i ≤ j) (hj : j < h) : w j ≤ w i := by
    induction j with
    | zero => rw [show i = 0 by omega]
    | succ j ih =>
      by_cases e : i = j+1
      · rw [e]
      exact (step _ hj).trans (ih (by omega) (by omega))
  unfold contacts
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  refine (sum_le_sum fun i hi =>
    (Nat.mul_le_mul_left _ (floor i (h-1) (by have := mem_range.mp hi; omega)
      (by have := mem_range.mp hi; omega))).trans (first_contacts G₀ site q i wide)).trans_eq ?_
  rw [sum_const,card_range,smul_eq_mul]; ring

variable [∀ v, CommMonoid (A v)]
omit [∀ v, CommMonoid (A v)] in
theorem priority_contact (bd : Bounded h L) {v : V} {i : ℕ}
    (top : priority ((P.layer q).owners v) = some i) :
    v ∈ contacts G₀ site q h ∧ i < h ∧ v ∈ G₀.nextSet ((q.roots i).map site) := by
  obtain ⟨e,he,eq⟩ := (P.layer q).mem_owners.mp ((priority_spec ..).mp top).1
  change origin q (P.input e) = .sender i at eq
  unfold origin at eq
  split at eq
  next mem =>
    have hslot : q.code (P.input e) ∈ L := by
      apply (congrArg (fun T => q.code (P.input e) ∈ T) q.order).mp
      exact List.mem_map.mpr ⟨P.input e,by simpa using mem,rfl⟩
    have lt : i < h := bd _ hslot i eq
    have own : (q.code (P.input e)).port.owner = some i := by
      generalize (q.code (P.input e)).port = a at *
      cases a with
      | base j b => cases b <;> cases eq
      | fixed => cases eq
      | _ => cases eq; rfl
    have hit : v ∈ G₀.nextSet ((q.roots i).map site) := by
      obtain ⟨src,dst⟩ := P.valid v e he
      refine mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,?_⟩,dst⟩
      exact mem_map.mpr ⟨_,mem_filter.mpr ⟨mem,own⟩,src.symm⟩
    exact ⟨mem_biUnion.mpr ⟨i,mem_range.mpr lt,hit⟩,lt,hit⟩
  next => cases eq

/-- The chosen atom, one raw representative of each attained label, and
the fixed pretest contributions seen at every priority gate. -/
structure Frozen (h k l B : ℕ) (R : Finset (Fin M)) where
  X : Finset (Bits k)
  pick : Bits k → Sample k (w (h-1))
  fixed : ∀ v, A v
  sound : ∀ u ∈ X, ∀ t, truncate k (reduced h w (load (pick u) t) 0 (h-1)) = u
  constant : ∀ v i, priority ((P.layer q).owners v) = some i →
    ∀ u ∈ X, ∀ t, (P.layer q).base v (load (pick u) t) = fixed v
  pay : ∀ f : Bits k → Reply M, Paid (Bank.source X R f) l 1 B

variable [∀ v, Fintype (A v)]

theorem freeze (R : Finset (Fin M)) (bd : Bounded h L)
    (shape : Fits (allowance h) h w) (wide : 40 ≤ w 0) (count : ∀ v, Fintype.card (A v) ≤ m)
    (states : 2*m ≤ 2^ℓ) (bp : 4 ≤ B) (sz : 2*B ≤ k) (slots : R.card+l ≤ k/B)
    (base : 4*B*B ≤ w (h-1)) (zp : 0 < z) (price : z^2 ≤ w (h-1))
    (large : 4*(B*B)*ℓ*(40*h)*volume h ≤ z) (nodes : n ≤ volume h*k*w (h-1))
    (wire : W ≤ z*n) :
    Nonempty (P.Frozen q h k l B R) := by
  classical
  let H := contacts G₀ site q h
  have card : Fintype.card (∀ v : ↥H, A v.val) ≤ m^H.card := by
    rw [Fintype.card_pi]
    exact (prod_le_prod (fun v _ => count v.val)).trans_eq (by simp)
  have bill := base_bill zp price large nodes wire (contacts_bill q shape wide)
  obtain ⟨atom,pick,ok,pay⟩ := (P.test q k (w (h-1)) H).source card R bp sz slots base states bill
  let fixed : ∀ v, A v := fun v => if hv : v ∈ H then atom ⟨v,hv⟩ else 1
  refine ⟨⟨_,pick,fixed,fun u hu t => (bottom _ _ _ rfl).trans (ok u hu).2,?_,pay⟩⟩
  intro v i top u hu t
  have hv : v ∈ H := (P.priority_contact q bd top).1
  have eq := P.state_eq q H (pick u) t ⟨v,hv⟩
  rw [(ok u hu).1] at eq
  exact eq.symm.trans (by simp [fixed,hv])

def leaves (h n : ℕ) (w : ℕ → ℕ) := n / w 0 * desc (allowance h) w (h-2)

/-- Instantiate the bottom parameters at distance `h−1`: `N₁` label bits,
`r₁` raw pairs per bit, and the actual first contacts charged to `40hW`. -/
theorem hierarchy {C : ℕ} {r : ℕ → ℕ} (hh : 4 ≤ h) (cp : 2 ≤ C) (schedule : Widths C h z r)
    (shape : Fits (allowance h) h (fun i => r (h-i))) (room : r h ^ 100 < n)
    (large : minimum h ℓ ≤ z) (wire : W ≤ z*n) (g : G)
    (pack : Packed U (fun a => pins G₀.src (site a)) (fun i => r (h-i))
      (script g (n/r h) h (fun i => r (h-i)))) (count : ∀ v, Fintype.card (A v) ≤ m)
    (states : 2*m ≤ 2^ℓ) (R : Finset (Fin M))
    (slots : R.card+l ≤ leaves h n (fun i => r (h-i)) / precision (h-1)) :
    Nonempty (P.Frozen pack h (leaves h n (fun i => r (h-i))) l (precision (h-1)) R) := by
  have facts := inner_numbers schedule hh cp shape room large (h-2) (by omega)
  dsimp only at facts
  rw [show h-2+1 = h-1 by omega] at facts
  obtain ⟨base,nodes,_,sz,price,_,_,bill⟩ := facts
  have zp : 0 < z := by unfold minimum at large; dsimp only at large; omega
  have high := (outer_numbers schedule hh cp room large).1
  have huge : 40 ≤ r h := by
    have : 40 ≤ z := by unfold minimum at large; dsimp only at large; omega
    exact (this.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans high
  exact P.freeze pack R (bounded_script (by omega) _ _ _) shape huge count states
    ((by decide : 4 ≤ 4096).trans (precision_min _)) sz slots price zp base bill nodes wire

end First
end Physical

/-! Priority transition on a fixed history. A still isolated input can
be one step beyond its own protection window; it must *not* be thrown
into the mixed tail yet. This is the `i+1` sender at the last live layer. -/

section Transition
variable {V X : Type*} {A : V → Type*} [∀ v, CommMonoid (A v)]
  (same : ℕ → X → X → Prop) (baseEq : X → X → Prop)

def suffix (a : ℕ) (x y : X) := baseEq x y ∧ ∀ i, a ≤ i → same i x y

lemma suffix_weaken {a b : ℕ} {x y : X} (e : suffix same baseEq a x y) (ab : a ≤ b) :
    suffix same baseEq b x y := ⟨e.1,fun i hi => e.2 i (ab.trans hi)⟩

namespace Layer
variable (F : Layer V W A X) (v : V)

/-- `cap=h-j` for layer `j`. Previously unowned mixtures depend only on
the base and indices ≥ `cap+2`. The isolated messages are not mixtures. -/
structure Local (D : Set X) (cap : ℕ) : Prop where
  fixed : ∀ x ∈ D, ∀ y ∈ D, F.only v .fixed x = F.only v .fixed y
  owner : ∀ i, ∀ x ∈ D, ∀ y ∈ D, same i x y →
    ∀ e ∈ F.incoming v, F.side e = .sender i → F.vote v e x = F.vote v e y
  mixed : ∀ x ∈ D, ∀ y ∈ D, suffix same baseEq (cap+2) x y → F.base v x = F.base v y

def far (i : ℕ) (x : X) := F.base v x * F.tail v i x

lemma owner_part {D : Set X} {cap : ℕ} (loc : F.Local same baseEq v D cap) (i : ℕ)
    {x y : X} (hx : x ∈ D) (hy : y ∈ D) (eq : same i x y) :
    F.high v i x = F.high v i y :=
  F.locality (p := (· = Origin.sender i)) (loc.owner i x hx y hy eq)

lemma tail_part (i : ℕ) {x y : X}
    (agree : ∀ j, i+2 ≤ j → ∀ e ∈ F.incoming v, F.side e = .sender j →
      F.vote v e x = F.vote v e y) : F.tail v i x = F.tail v i y := by
  apply locality
  intro e he cond
  cases u : F.side e with
  | sender j => exact agree j (by simp [u,Origin.active] at cond; omega) e he u
  | _ => simp [u,Origin.active] at cond

/-- No messages are charged when even the least input index is expired. -/
theorem idle {D : Set X} {cap : ℕ} (loc : F.Local same baseEq v D cap)
    (none : ∀ i ∈ F.owners v, cap < i)
    {x y : X} (hx : x ∈ D) (hy : y ∈ D) (eq : suffix same baseEq (cap+1) x y) :
    F.eval v x = F.eval v y := by
  let live := fun s : Origin => s.active.isSome = true
  have all (t : X) : F.eval v t =
      F.offset v * (F.only v .fixed t * F.base v t * F.part v live t) := by
    simp only [eval,base,only,part,← prod_mul_distrib]
    refine congrArg (F.offset v * ·) (prod_congr rfl fun e _ => ?_)
    cases F.side e <;> simp [live,Origin.active]
  have act : F.part v live x = F.part v live y := by
    apply locality
    intro e he active
    cases u : F.side e with
    | sender i =>
      exact loc.owner i x hx y hy (eq.2 i (none i (F.mem_owners.mpr ⟨e,he,u⟩))) e he u
    | _ => simp [live,u,Origin.active] at active
  rw [all,all,loc.fixed x hx y hy,loc.mixed x hx y hy (suffix_weaken _ _ eq (by omega)),act]

/-- Two lower messages suffice. Each is local to the indicated sender;
on a history fixing them the gate has precisely the winner's dependence.
Requiring the winner's message as well at a stop removes that dependence. -/
theorem transition {D : Set X} {cap i : ℕ} (loc : F.Local same baseEq v D cap)
    (top : priority (F.owners v) = some i) (live : i ≤ cap)
    {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    (same (i+1) x y → F.next v i x = F.next v i y) ∧
    (suffix same baseEq (i+2) x y → F.far v i x = F.far v i y) ∧
    (same i x y → F.high v i x = F.high v i y) ∧
    (F.next v i x = F.next v i y → F.far v i x = F.far v i y →
      F.high v i x = F.high v i y → F.eval v x = F.eval v y) := by
  refine ⟨F.owner_part same baseEq v loc (i+1) hx hy,?_,
    F.owner_part same baseEq v loc i hx hy,?_⟩
  · intro e
    exact congrArg₂ (· * ·) (loc.mixed x hx y hy (suffix_weaken _ _ e (by omega)))
      (F.tail_part v i fun j hj => loc.owner j x hx y hy (e.2 j hj))
  · intro eq1 eq2 eq3
    unfold far at eq2
    rw [F.decode top,F.decode top,loc.fixed x hx y hy,eq1,eq3]
    rw [mul_right_comm _ (F.next v i y) (F.tail v i x),
      mul_right_comm _ (F.next v i y) (F.tail v i y),mul_assoc _ (F.base v x),
      mul_assoc _ (F.base v y),eq2]

omit [∀ v, CommMonoid (A v)] in
/-- Each charged partial state can be written in exactly `ℓ` bit slots. -/
theorem encode [Fintype (A v)] (count : Fintype.card (A v) ≤ m) (states : 2*m ≤ 2^ℓ) :
    Nonempty (A v ↪ Bits ℓ) :=
  Function.Embedding.nonempty_of_card_le (by simp [Bits]; omega)

end Layer
end Transition

namespace First
variable {V : Type*} [DecidableEq V] {A : V → Type*} [∀ v, CommMonoid (A v)]
  {U : Finset (Fin n)} {w : ℕ → ℕ} {L : List Slot} {G₀ : Wiring V W} {site : Fin n ↪ V}
  {P : First G₀ site A} {q : Packed U (fun a => pins G₀.src (site a)) w L}
  {R : Finset (Fin M)} (F : P.Frozen q h k l B R)

namespace Frozen

def input (x : Bits k × Data) := load (F.pick x.1) x.2

def live : Set (Bits k × Data) := {x | x.1 ∈ F.X}

def installed : Layer V W A (Bits k × Data) where
  incoming := P.wires
  side := (P.layer q).side
  offset := P.bias
  vote v e x := (P.layer q).vote v e (F.input x)

def owns (i : ℕ) (x y : Bits k × Data) := Same x.2 y.2 i
def pairEq (x y : Bits k × Data) := x.1 = y.1

theorem local_first (v : V) :
    F.installed.Local owns pairEq v F.live (h-1) := by
  constructor
  · intro x _ y _
    exact P.parts q (x := F.pick x.1) (y := F.pick y.1) (t := x.2) (u := y.2)
      (v := v) (s := .fixed) trivial
  · intro i x _ y _ same e _ he
    change origin q (P.input e) = .sender i at he
    refine congrArg (P.pin v e) (raw_local q (P.input e) (x := F.pick x.1)
      (y := F.pick y.1) (t := x.2) (u := y.2) ?_)
    rw [he]; exact same
  · intro x _ y _ eq
    have e : F.pick x.1 = F.pick y.1 := congrArg F.pick eq.1
    exact congrArg₂ (· * ·)
      (P.parts q (v := v) (s := .first) (t := x.2) (u := y.2) (congrArg Prod.fst e))
      (P.parts q (v := v) (s := .second) (t := x.2) (u := y.2) (congrArg Prod.snd e))

/-- The actual `ℓ`-bit packets for the first layer. Neither lower packet
needs the bottom sample, even when the underlying wires read both raw
sides of every pair. The winner's packet is needed only at a stop. -/
theorem packets {v : V} {i : ℕ} (top : priority ((P.layer q).owners v) = some i)
    (bd : Bounded h L) [Fintype (A v)] (count : Fintype.card (A v) ≤ m) (states : 2*m ≤ 2^ℓ) :
    ∃ winner next tail : Data → Bits ℓ,
      (∀ t u, Same t u i → winner t = winner u) ∧
      (∀ t u, Same t u (i+1) → next t = next u) ∧
      (∀ t u, (∀ j, i+2 ≤ j → Same t u j) → tail t = tail u) ∧
      ∀ x ∈ F.live, ∀ y ∈ F.live, next x.2 = next y.2 → tail x.2 = tail y.2 →
        (winner x.2 = winner y.2 ∨ Same x.2 y.2 i) →
        F.installed.eval v x = F.installed.eval v y := by
  obtain ⟨enc⟩ := Layer.encode v count states
  let zero : Sample k (w (h-1)) := (fun _ _ => false,fun _ _ => false)
  let hi := fun j t => (P.layer q).high v j (load zero t)
  let lo := fun t => (P.layer q).tail v i (load zero t)
  have exactHi (j : ℕ) (x : Bits k × Data) : F.installed.high v j x = hi j x.2 :=
    P.parts q (s := .sender j) (x := F.pick x.1) (y := zero) (v := v) (t := x.2) (u := x.2)
      (by cases j <;> simp [Agree,Same])
  have low {x y : Sample k (w (h-1))} {t u : Data}
      (same : ∀ j, i+2 ≤ j → Same t u j) :
      (P.layer q).tail v i (load x t) = (P.layer q).tail v i (load y u) := by
    apply Layer.tail_part
    intro j hj e _ he
    change origin q (P.input e) = .sender j at he
    exact congrArg (P.pin v e) (raw_local q _ (he.symm ▸ (show Agree x y t u (.sender j) from same j hj)))
  have exactLo (x : Bits k × Data) (hx : x ∈ F.live) :
      F.installed.far v i x = F.fixed v * lo x.2 := by
    refine congrArg₂ (· * ·) (F.constant v i top x.1 hx x.2) ?_
    exact low (x := F.pick x.1) (y := zero) (t := x.2) (u := x.2)
      (fun j _ => by cases j <;> simp [Same])
  have hloc (j : ℕ) (t u : Data) (e : Same t u j) : hi j t = hi j u :=
    P.parts q (v := v) (s := .sender j) (x := zero) (y := zero) (t := t) (u := u) e
  refine ⟨enc ∘ hi i,enc ∘ hi (i+1),enc ∘ lo,fun t u e => congrArg enc (hloc i t u e),
    fun t u e => congrArg enc (hloc (i+1) t u e),fun t u e => congrArg enc (low e),?_⟩
  intro x hx y hy n1 n2 win
  have lt := (P.priority_contact q bd top).2.1
  obtain ⟨_,_,_,step⟩ := F.installed.transition owns pairEq v (F.local_first v)
    (i := i) top (by omega) hx hy
  apply step
  · change F.installed.high v (i+1) x = F.installed.high v (i+1) y
    rw [exactHi,exactHi]
    exact enc.injective n1
  · rw [exactLo x hx,exactLo y hy,enc.injective (show enc (lo x.2) = enc (lo y.2) from n2)]
  · rw [exactHi,exactHi]
    exact win.elim (fun e => enc.injective e) (hloc i _ _)

/-- There are no pins below the innermost owner on the actual script. -/
theorem empty_lower (bd : Bounded h L) (v : V) (x y : Bits k × Data) :
    F.installed.next v (h-1) x = F.installed.next v (h-1) y ∧
    F.installed.tail v (h-1) x = F.installed.tail v (h-1) y := by
  have absent (j : ℕ) (hj : h-1 < j) (e : Fin W)
      (he : F.installed.side e = .sender j) : False := by
    change origin q (P.input e) = .sender j at he
    unfold origin at he
    split at he
    next mem =>
      have hs : q.code (P.input e) ∈ L := by
        apply (congrArg (fun T => q.code (P.input e) ∈ T) q.order).mp
        exact List.mem_map.mpr ⟨P.input e,by simpa using mem,rfl⟩
      have := bd _ hs _ he
      omega
    next => cases he
  exact ⟨F.installed.locality (p := (· = Origin.sender (h-1+1))) (v := v) (x := x) (y := y)
      (fun e _ he => (absent (h-1+1) (by omega) e he).elim),
    F.installed.tail_part v _ (fun j hj e _ he => (absent j (by omega) e he).elim)⟩

/-- Owner 1 is not billed for messages from a nonexistent lower sender:
there are no lower live pins, and the bottom contribution has been fixed. -/
theorem terminal {v : V} (top : priority ((P.layer q).owners v) = some (h-1))
    (bd : Bounded h L) {x y : Bits k × Data} (hx : x ∈ F.live) (hy : y ∈ F.live)
    (same : Same x.2 y.2 (h-1)) : F.installed.eval v x = F.installed.eval v y := by
  obtain ⟨_,_,high,dec⟩ := F.installed.transition owns pairEq v (F.local_first v)
    (i := h-1) top le_rfl hx hy
  obtain ⟨a,b⟩ := F.empty_lower bd v x y
  exact dec a (congrArg₂ (· * ·)
    ((F.constant v _ top x.1 hx x.2).trans (F.constant v _ top y.1 hy y.2).symm) b) (high same)

end Frozen
end First

namespace Layer
variable {V X : Type*} {A : V → Type*} [∀ v, CommMonoid (A v)]
  (F : Layer V W A X) (cap : ℕ) (stop : V → ℕ → Bool)

/-- The status of an output is public. A mixture has no live owner. -/
def status (v : V) := match priority (F.owners v) with
  | none => Origin.first
  | some i => if i ≤ cap then if stop v i then Origin.fixed else Origin.sender i else Origin.first

/-- Agreement on the transcript at this layer. -/
def sent (x y : X) := ∀ v i, priority (F.owners v) = some i → i ≤ cap →
    F.next v i x = F.next v i y ∧ F.far v i x = F.far v i y ∧
    (stop v i = true → F.high v i x = F.high v i y)

variable (same : ℕ → X → X → Prop) (baseEq : X → X → Prop)

def needs (x y : X) : Origin → Prop
  | .fixed => True
  | .sender i => same i x y
  | _ => suffix same baseEq (cap+1) x y

theorem stable {D : Set X} {v : V} {x y : X} (loc : F.Local same baseEq v D cap)
    (hx : x ∈ D) (hy : y ∈ D) (history : F.sent cap stop x y)
    (agree : needs cap same baseEq x y (F.status cap stop v)) :
    F.eval v x = F.eval v y := by
  unfold status at agree
  cases p : priority (F.owners v) with
  | none =>
    rw [p] at agree
    apply F.idle same baseEq v loc _ hx hy agree
    intro i hi
    unfold priority at p
    rw [dite_eq_left (show (F.owners v).Nonempty from ⟨_,hi⟩)] at p
    cases p
  | some i =>
    rw [p] at agree
    by_cases live : i ≤ cap
    · obtain ⟨n,t,s⟩ := history v i p live
      obtain ⟨_,_,h,d⟩ := F.transition same baseEq v loc p live hx hy
      apply d n t
      by_cases e : stop v i = true
      · exact s e
      exact h (by simpa [live,e,needs] using agree)
    · exact F.idle same baseEq v loc
        (fun j hj => (lt_of_not_ge live).trans_le (((priority_spec ..).mp p).2 j hj))
        hx hy (by simpa [live,needs] using agree)

/-- Rewire the actual prior values through arbitrary decoded unary pins.
The fixed history can be any subset with identical replies, not just the
history of a reference input. -/
def wire (incoming : V → Finset (Fin W)) (src : Fin W → V) (bias : ∀ v, A v)
    (pin : ∀ v, ∀ e, A (src e) → A v) : Layer V W A X where
  incoming := incoming
  side := fun e => F.status cap stop (src e)
  offset := bias
  vote := fun v e x => pin v e (F.eval (src e) x)

theorem propagate {D E : Set X} (pos : 0 < cap)
    (loc : ∀ v, F.Local same baseEq v D cap)
    (sub : E ⊆ D) (history : ∀ x ∈ E, ∀ y ∈ E, F.sent cap stop x y)
    (incoming : V → Finset (Fin W)) (src : Fin W → V) (bias : ∀ v, A v)
    (pin : ∀ v, ∀ e, A (src e) → A v) (v : V) :
    (F.wire cap stop incoming src bias pin).Local same baseEq v E (cap-1) := by
  let G := F.wire cap stop incoming src bias pin
  have gate (x : X) (hx : x ∈ E) (y : X) (hy : y ∈ E) (e : Fin W)
      (agree : needs cap same baseEq x y (G.side e)) : G.vote v e x = G.vote v e y :=
    congrArg (pin v e) (F.stable cap stop same baseEq (loc _) (sub hx) (sub hy)
      (history x hx y hy) agree)
  constructor
  · intro x hx y hy
    exact G.locality (p := (· = Origin.fixed)) (v := v)
      (fun e _ he => gate x hx y hy e (by rw [he]; trivial))
  · intro i x hx y hy eq e _ he
    change G.side e = .sender i at he
    exact gate x hx y hy e (by rw [he]; exact eq)
  · intro x hx y hy eq
    rw [show cap-1+2 = cap+1 by omega] at eq
    refine congrArg₂ (· * ·) ?_ ?_
    · exact G.locality (p := (· = Origin.first)) (v := v)
        (fun e _ he => gate x hx y hy e (by rw [he]; exact eq))
    · exact G.locality (p := (· = Origin.second)) (v := v)
        (fun e _ he => gate x hx y hy e (by rw [he]; exact eq))

/-- The final layer on a fixed transcript is genuinely one-sided. -/
theorem last {D E : Set X} (loc : ∀ v, F.Local same baseEq v D 0)
    (sub : E ⊆ D) (history : ∀ x ∈ E, ∀ y ∈ E, F.sent 0 stop x y) (v : V) :
    (∀ x ∈ E, ∀ y ∈ E, same 0 x y → F.eval v x = F.eval v y) ∨
    (∀ x ∈ E, ∀ y ∈ E, suffix same baseEq 1 x y → F.eval v x = F.eval v y) := by
  by_cases top : priority (F.owners v) = some 0
  · left
    intro x hx y hy eq
    obtain ⟨_,_,h,d⟩ := F.transition same baseEq v (loc v) top le_rfl (sub hx) (sub hy)
    obtain ⟨a,b,_⟩ := history x hx y hy v _ top le_rfl
    exact d a b (h eq)
  right
  intro x hx y hy eq
  refine F.idle same baseEq v (loc v) ?_ (sub hx) (sub hy) eq
  intro i hi
  by_contra! le
  rw [show i = 0 by omega] at hi
  exact top ((priority_spec ..).mpr ⟨hi,fun _ _ => Nat.zero_le _⟩)

/-- Actual priority contacts propagate along counted pins.  No edge from
a stop can witness the induction step. -/
theorem wire_hit [DecidableEq V] (G₀ : Wiring V W) (root : ℕ → Finset V)
    (S : ℕ → Finset V) (a : ℕ)
    (ih : ∀ v i, priority (F.owners v) = some i → i ≤ cap → v ∈ G₀.hit (root i) (S i) a)
    (incoming : V → Finset (Fin W)) (valid : ∀ v, ∀ e ∈ incoming v, G₀.dst e = v)
    (bias : ∀ v, A v) (pin : ∀ v, ∀ e, A (G₀.src e) → A v)
    (v : V) (i : ℕ) (top : priority ((F.wire cap (fun u j => decide (u ∈ S j))
      incoming G₀.src bias pin).owners v) = some i) :
    v ∈ G₀.hit (root i) (S i) (a+1) := by
  let L := F.wire cap (fun u j => decide (u ∈ S j)) incoming G₀.src bias pin
  obtain ⟨e,he,eq⟩ := L.mem_owners.mp ((priority_spec ..).mp top).1
  change F.status cap (fun u j => decide (u ∈ S j)) (G₀.src e) = .sender i at eq
  unfold status at eq
  cases p : priority (F.owners (G₀.src e)) with
  | none => rw [p] at eq; cases eq
  | some j =>
    rw [p] at eq
    by_cases live : j ≤ cap
    · by_cases stopped : G₀.src e ∈ S j
      · simp [live,stopped] at eq
      simp [live,stopped] at eq
      subst i
      rw [Wiring.hit]
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr
        ⟨ih _ j p live,stopped⟩⟩,valid v e he⟩
    · simp [live] at eq

end Layer
namespace First.Frozen
variable {V : Type*} [DecidableEq V] {A : V → Type*} [∀ v, CommMonoid (A v)]
  {U : Finset (Fin n)} {w : ℕ → ℕ} {L : List Slot} {G₀ : Wiring V W} {site : Fin n ↪ V}
  {P : First G₀ site A} {q : Packed U (fun a => pins G₀.src (site a)) w L}
  {R : Finset (Fin M)} (F : P.Frozen q h k l B R)

/-- The actual paid first-layer transcript suffices for `Layer.propagate`.
There is no tail or sibling message for owner 1. -/
theorem sent {x y : Bits k × Data} (hx : x ∈ F.live) (hy : y ∈ F.live)
    (stop : V → ℕ → Bool) (bd : Bounded h L)
    (paid : ∀ v i, priority ((P.layer q).owners v) = some i → i < h-1 →
      F.installed.next v i x = F.installed.next v i y ∧
      F.installed.tail v i x = F.installed.tail v i y)
    (stop_msg : ∀ v i, priority ((P.layer q).owners v) = some i → stop v i = true →
      F.installed.high v i x = F.installed.high v i y) :
    F.installed.sent (h-1) stop x y := by
  intro v i top le
  have low : F.installed.next v i x = F.installed.next v i y ∧
      F.installed.tail v i x = F.installed.tail v i y := by
    rcases eq_or_lt_of_le le with rfl|lt
    · exact F.empty_lower bd v x y
    · exact paid v i top lt
  exact ⟨low.1,congrArg₂ (· * ·) ((F.constant v i top x.1 hx x.2).trans
      (F.constant v i top y.1 hy y.2).symm) low.2,stop_msg v i top⟩
end First.Frozen

#check First.Frozen.sent
#print axioms First.Frozen.sent
#check Layer.wire_hit
#print axioms Layer.wire_hit
#check Layer.last
#print axioms Layer.last
#check Layer.propagate
#print axioms Layer.propagate
#check First.Frozen.terminal
#print axioms First.Frozen.terminal
#check First.Frozen.packets
#print axioms First.Frozen.packets
#check First.Frozen.local_first
#print axioms First.Frozen.local_first
#check Layer.transition
#print axioms Layer.transition
#check Layer.idle
#print axioms Layer.idle
#check First.hierarchy
#print axioms First.hierarchy

#check First.contacts_bill
#print axioms First.contacts_bill
#check First.priority_contact
#print axioms First.priority_contact

#check First.state_eq
#print axioms First.state_eq
#check bottom
#print axioms bottom
#check Layer.decode
#print axioms Layer.decode
#check Test.character
#print axioms Test.character
#check Test.source
#print axioms Test.source
end
end DepthThree.Sender.Pretest
