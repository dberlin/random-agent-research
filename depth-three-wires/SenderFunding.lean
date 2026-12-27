import SenderChronology

namespace DepthThree.Sender.Chronology
open Finset Nested Pretest Placement Hierarchy
noncomputable section

/-! Funding the chronological tape. `i` is distance from the root, so the
physical width of owner `i` is `r (h-i)`. All tape lengths below refer to
actual packets except the single reservation made before the base freeze. -/
namespace Funding
variable {n W h c z ℓ i d : ℕ} {w r : ℕ → ℕ}

def width (h : ℕ) (r : ℕ → ℕ) (i : ℕ) := r (h-i)

def nodes (h n : ℕ) (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => n / w 0
  | j+1 => n / w 0 * desc (allowance h) w j

lemma advance (h n : ℕ) (w : ℕ → ℕ) (i : ℕ) :
    nodes h n w i * fan h w i = nodes h n w (i+1) := by
  cases i <;> simp [nodes,fan,desc,mul_assoc]

lemma bottom (hh : 2 ≤ h) : nodes h n w (h-1) = First.leaves h n w := by
  rw [show h-1 = h-2+1 by omega,nodes,First.leaves]

theorem leaf_count (hh : 2 ≤ h) :
    Stack.leaves h w (h-1) 0 (n / w 0) = First.leaves h n w := by
  suffices ∀ i d, i+d = h-1 → Stack.leaves h w d i (nodes h n w i) = First.leaves h n w from
    this 0 (h-1) (by omega)
  intro i d
  induction d generalizing i with
  | zero => intro e; rw [Stack.leaves,show i = h-1 by omega,bottom hh]
  | succ d ih => intro e; rw [Stack.leaves,advance]; exact ih (i+1) (by omega)

/-- Reserve the whole integer exponent allowed to the base. The reservation
has no deletion slack of its own: the actual ancestor slack is paid out of it. -/
def reserve (h n : ℕ) (w : ℕ → ℕ) := First.leaves h n w / precision (h-1)

lemma reserved_cost {N b t : ℕ} (slots : Finset (Fin N)) (bill : slots.card + t ≤ b) :
    Bank.cost slots t ≤ Bank.cost (univ : Finset (Fin b)) 0 := by
  by_cases zero : b = 0
  · have emp : slots = ∅ := card_eq_zero.mp (by omega)
    simp [Bank.cost,emp,zero]
  have full : (univ : Finset (Fin b)) ≠ ∅ := by
    intro e
    have := congrArg Finset.card e
    simp [zero] at this
  rw [Bank.cost,Bank.cost,ite_eq_right full,card_univ,Fintype.card_fin,add_zero]
  split
  · exact Nat.one_le_pow _ _ (by decide)
  · exact Nat.pow_le_pow_right (by decide) bill

structure Scale (n W h c z ℓ : ℕ) (r : ℕ → ℕ) : Prop where
  depth : 4 ≤ h
  exponent : 2 ≤ c
  widths : Widths c h z r
  shape : Fits (allowance h) h (width h r)
  room : r h ^ 100 < n
  large : minimum h ℓ ≤ z
  wire : W ≤ z*n

namespace Scale
variable (S : Scale n W h c z ℓ r)
include S

lemma huge : 8192 ≤ z ∧ 8192 ≤ width h r 0 := by
  have big := S.large
  unfold minimum at big
  dsimp only at big
  have a : 8192 ≤ z := by omega
  exact ⟨a,a.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) z).trans
    (outer_numbers S.widths S.depth S.exponent S.room S.large).1)⟩

lemma shrink (hi : i+1 < h) : width h r (i+1) ≤ width h r i := by
  cases i with
  | zero =>
    have hp := S.depth
    have pos : 0 < allowance h := by unfold allowance; positivity
    exact (Nat.le_mul_of_pos_left _ pos).trans S.shape.outer
  | succ i => exact S.shape.inner i hi

lemma step (hi : i+1 < h) :
    2*precision i ≤ nodes h n (width h r) i ∧
    4*precision i*precision i ≤ fan h (width h r) i := by
  have a := inner_numbers S.widths S.depth S.exponent S.shape S.room S.large i hi
  dsimp only at a
  have bound := a.2.2.2.2.2.1
  rw [show h-(i+1)+1 = h-i by omega] at bound
  have le := precision_mono (Nat.le_succ i)
  constructor
  · cases i with
    | zero => exact (outer_numbers S.widths S.depth S.exponent S.room S.large).2.2.1
    | succ j => exact (inner_numbers S.widths S.depth S.exponent S.shape S.room S.large j
        (by omega)).2.2.2.1
  · refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ le) le).trans (bound.trans ?_)
    rw [fan]
    split
    next e => subst i; exact le_rfl
    next =>
      have hp := S.depth
      have pos : 0 < allowance h := by unfold allowance; positivity
      exact Nat.div_le_div_left (Nat.le_mul_of_pos_left _ pos) (S.shape.pos _ hi)

/-- All ancestor bills are kept in units of `W`, at the current width.
Only at the scale being tested do we add the common `2*K` deletion slack. -/
lemma afford {p : ℕ} (ip : 0 < i) (hi : i < h)
    (bill : p * width h r i ^ 2 ≤ h * (messageFactor h ℓ * W)) :
    p + 2 * (n / width h r 0) ≤ nodes h n (width h r) i / precision i := by
  cases i with
  | zero => omega
  | succ j =>
    obtain ⟨base,count,root,_,_,_,big,_⟩ :=
      inner_numbers S.widths S.depth S.exponent S.shape S.room S.large j hi
    have zp : 0 < z := lt_of_lt_of_le (by decide) S.huge.1
    have bp : 0 < precision (j+1) := lt_of_lt_of_le (by decide) (precision_min _)
    apply convert_bill zp base bp big count
    rw [add_mul,mul_assoc 2]
    have cost := bill.trans (Nat.mul_le_mul_left h (Nat.mul_le_mul_left _ S.wire))
    have extra := root.trans (Nat.le_mul_of_pos_left n zp)
    exact (Nat.add_le_add cost (Nat.mul_le_mul_left 2 extra)).trans_eq (by ring)

end Scale

variable {V : Type*} [DecidableEq V] {G₀ : Wiring V W} {site : Fin n ↪ V}
  {U : Finset (Fin n)} {L : List Slot}

/-- The chosen stop sets are shared by the two charges which refer to
an owner. At the innermost owner there are no stops. -/
structure Cuts (q : Packed U (fun a => pins G₀.src (site a)) w L)
    (h c : ℕ) (stops : ℕ → Finset V) : Prop where
  stop : ∀ i < h, (stops i).card * w i ^ c ≤ 2*W
  hits : ∀ i, i+1 < h →
    (G₀.reach (h-i) (stops i) ((q.roots i).map site)).card * w (i+1)^2 ≤
      (h-i) * (40*W + (h-i-1)/2*(2*W))

theorem choose_cuts {D : Finset V} (q : Packed U (fun a => pins G₀.src (site a)) (width h r) L)
    (wide : 40 ≤ width h r 0) (safe : ∀ a ∈ U, site a ∉ D)
    (spec : ∀ t, 2 ≤ t → t ≤ h → G₀.Spec c (1000*h*z) 2 t (r (t-1)) (r t) D) :
    ∃ stops, Cuts q h c stops ∧ stops (h-1) = ∅ := by
  have each (i : ℕ) : ∃ S : Finset V, S.card * width h r i ^ c ≤ 2*W ∧
      (i+1 < h → (G₀.reach (h-i) S ((q.roots i).map site)).card * width h r (i+1)^2 ≤
        (h-i) * (40*W + (h-i-1)/2*(2*W))) ∧ (i = h-1 → S = ∅) := by
    by_cases hi : i+1 < h
    · have a := spec (h-i) (by omega) (by omega)
      rw [show h-i-1 = h-(i+1) by omega] at a
      obtain ⟨S,stop,hits⟩ := Packed.owner_hits G₀ site q i wide safe a
      exact ⟨S,stop,fun _ => hits,fun e => by omega⟩
    · exact ⟨∅,by simp,fun lt => (hi lt).elim,fun _ => rfl⟩
  choose stops cut hit empty using each
  exact ⟨stops,⟨fun i _ => cut i,hit⟩,empty _ rfl⟩

end Funding

namespace Stack
open Funding
variable {n W h c z ℓ i : ℕ} {r : ℕ → ℕ} {V : Type*} [DecidableEq V] [Fintype V]
  {A : V → Type*} [∀ v, CommMonoid (A v)]
  {G₀ : Wiring V W} {site : Fin n ↪ V} {P : First G₀ site A}
  {U : Finset (Fin n)} {L : List Slot}
  {q : Packed U (fun a => pins G₀.src (site a)) (width h r) L}
  {F : P.Frozen q h (First.leaves h n (width h r)) 0 (precision (h-1))
    (univ : Finset (Fin (reserve h n (width h r))))}
  (D : Stack F ℓ) (S : Scale n W h c z ℓ r) (cut : Cuts q h c D.stops)
include S cut

theorem slot_bill (hi : i+1 < h) (a : Voice) (ha : a = .single (i+1) ∨ a = .joint (i+1)) :
    (D.slots a).card * width h r (i+1)^2 ≤ messageFactor h ℓ * W := by
  obtain ⟨pay⟩ := D.column_pay i a ha
  exact local_slots _ _ _ pay S.exponent (S.shape.pos _ hi) (Nat.sub_le h i)
    (cut.hits i hi) (cut.stop _ hi)

private lemma joint_bill (hi : i < h) :
    (D.slots (.joint i)).card * width h r i ^ 2 ≤ messageFactor h ℓ * W := by
  cases i with
  | zero => simp [D.no_root]
  | succ i => exact D.slot_bill S cut hi _ (.inr rfl)

omit S cut in
def ancestors (i : ℕ) := ∑ j ∈ range i, (D.slots (.joint j)).card

omit S cut in
lemma ancestors_step (i : ℕ) :
    D.ancestors (i+1) = (D.slots (.joint i)).card + D.ancestors i := by
  rw [ancestors,sum_range_succ,add_comm]; rfl

/-- Charge each ancestor once, at the width of the current test. -/
private lemma carry (hi : i < h) :
    D.ancestors i * width h r i ^ 2 ≤ i * (messageFactor h ℓ * W) := by
  induction i with
  | zero => simp [ancestors]
  | succ i ih =>
    have a := Nat.add_le_add (D.joint_bill S cut (by omega : i < h)) (ih (by omega))
    rw [← add_mul,← one_add_mul,add_comm 1 i,← D.ancestors_step] at a
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (S.shrink hi) 2)).trans a

/-- The singleton and joint sender at a level inherit exactly the same
ancestor cost, but neither inherits the sibling's charge. -/
theorem column_charge (ip : 0 < i) (hi : i < h) (a : Voice)
    (ha : a = .single i ∨ a = .joint i) :
    (D.slots a).card + (D.ancestors i + 2 * (n / width h r 0)) ≤
      nodes h n (width h r) i / precision i := by
  cases i with
  | zero => omega
  | succ i =>
    have charge := Nat.add_le_add (D.slot_bill S cut hi a ha) (D.carry S cut hi)
    rw [← add_mul,← one_add_mul] at charge
    rw [← add_assoc]
    exact S.afford ip hi (charge.trans (Nat.mul_le_mul_right _ (by omega)))

theorem leaf_charge :
    (D.slots (.joint (h-1))).card + (D.ancestors (h-1) + 2 * (n / width h r 0)) ≤
      reserve h n (width h r) := by
  have hh := S.depth
  have bill := D.column_charge S cut (by omega : 0 < h-1) (by omega) _ (.inr rfl)
  rw [Funding.bottom (by omega)] at bill
  exact bill

private theorem descend {d : ℕ} (depth : i+d = h-1) :
    D.Funded d i (nodes h n (width h r) i) (D.ancestors i + 2 * (n / width h r 0)) := by
  have hh := S.depth
  induction d generalizing i with
  | zero =>
    rw [Funded,show i = h-1 by omega]
    exact ⟨rfl,reserved_cost _ (D.leaf_charge S cut)⟩
  | succ d ih =>
    have hi : i+1 < h := by omega
    obtain ⟨sz,wide⟩ := S.step hi
    simp only [Funded,advance,← add_assoc (D.slots (.joint i)).card (D.ancestors i),
      ← D.ancestors_step]
    refine ⟨sz,wide,?_,D.column_charge S cut (by omega) hi _ (.inl rfl),ih (by omega)⟩
    split
    next e => simp [e,ancestors,nodes]
    next =>
      rw [D.ancestors_step,add_assoc]
      exact D.column_charge S cut (by omega) (by omega) _ (.inr rfl)

theorem funded : D.Funded (h-1) 0 (n / width h r 0) (2 * (n / width h r 0)) := by
  simpa only [ancestors,range_zero,sum_empty,zero_add,nodes] using
    D.descend S cut (i := 0) (d := h-1) (by omega)

theorem outer_charge : (D.slots (.single 0)).card ≤ (n / width h r 0) / 4096 := by
  obtain ⟨base,count,_,_,big⟩ := outer_numbers S.widths S.depth S.exponent S.room S.large
  let Z := D.assemble 0 (h-1) (n / width h r 0) (by omega) (leaf_count (by have := S.depth; omega))
  have a := outer_slots Z.bank (D.stops 0) Z.outer_pay
    (lt_of_lt_of_le (by decide) S.huge.1) base S.exponent big count S.wire
    (cut.stop 0 (by have := S.depth; omega))
  rw [Z.outer_slots] at a
  exact a

end Stack

namespace Funding
variable {n W h c ℓ m a : ℕ} {V : Type*} {A : V → Type*}
  {G₀ : Wiring V W} {site : Fin n ↪ V} {P : First G₀ site A}

/-- The fixed circuit data, before choosing any widths, physical sites,
frozen fibre, stops or encodings. -/
structure Layers (P : First G₀ site A) where
  incoming : ℕ → V → Finset (Fin W)
  bias : ℕ → ∀ v, A v
  pin : ℕ → ∀ v, ∀ e, A (G₀.src e) → A v
  valid : ∀ j v, ∀ e ∈ incoming j v, G₀.dst e = v
  level : V → ℕ
  first : ∀ v, ∀ e ∈ P.wires v, level v = 0
  later : ∀ j v, ∀ e ∈ incoming j v, level v = j+1

namespace Layers
variable [∀ v, CommMonoid (A v)] (T : Layers P)

def eval (x : Fin n → G) : ℕ → ∀ v, A v
  | 0,v => P.bias v * ∏ e ∈ P.wires v, P.pin v e (x (P.input e))
  | j+1,v => T.bias j v * ∏ e ∈ T.incoming j v, T.pin j v e (eval x j (G₀.src e))

variable [DecidableEq V] [Fintype V] [∀ v, Fintype (A v)]

/-- Prepare the very same circuit for `Stack.funded_release`. The threshold
depends on the height, the exponent used to pick bands and the state size;
there is no scale, layout, freeze, stop, slot or funding hypothesis. -/
theorem prepare (hh : 4 ≤ h) (cp : h+2 ≤ c)
    (size : ceilingAt h (divisor c h * (minimum h ℓ + cutoff c + 1000*h*h + allowance h)) < n)
    (wire : W ≤ rate h n / divisor c h * n)
    (count : ∀ v, Fintype.card (A v) ≤ m) (states : 2*m ≤ 2^ℓ)
    (g : G) (ha : 0 < a) (fit : a^100 ≤ n^49) :
    ∃ (w : ℕ → ℕ) (U : Finset (Fin n))
      (pack : Packed U (fun j => pins G₀.src (site j)) w (script g (n / w 0) h w))
      (F : P.Frozen pack h (First.leaves h n w) 0 (precision (h-1))
        (univ : Finset (Fin (reserve h n w)))) (D : Stack F ℓ),
      D.eval = T.eval ∧ Stack.leaves h w (h-1) 0 (n / w 0) = First.leaves h n w ∧
      D.Funded (h-1) 0 (n / w 0) (2 * (n / w 0)) ∧
      (D.slots (.single 0)).card ≤ (n / w 0) / 4096 ∧
      8192 ≤ n / w 0 ∧ 4*(2*(h-1)+1) ≤ n / w 0 ∧
      16*a^2+2 ≤ ((n / w 0)/32+1)/4+1 := by
  have data := inverse_width hh cp (minimum h ℓ) G₀ (univ.map site)
  rw [show (univ.map site).card = n by simp] at data
  obtain ⟨large,r,E,wr,room,stock,shape,spec⟩ := data size wire
  let w := width h r
  have scale : Scale n W h c (rate h n / divisor c h) ℓ r :=
    ⟨hh,by omega,wr,shape,room,large,wire⟩
  have wide : 8192 ≤ w 0 := scale.huge.2
  have fits : w 0 ≤ n := (Nat.le_self_pow (by decide : 100 ≠ 0) (r h)).trans room.le
  obtain ⟨U,_,safe,⟨pack⟩⟩ := on_wiring G₀ site E g (by omega : 2 ≤ h) scale.shape
    (by omega : 40 ≤ w 0) fits stock
  obtain ⟨stops,cut,_⟩ := choose_cuts pack (by omega : 40 ≤ w 0) safe spec
  obtain ⟨F⟩ := P.hierarchy hh scale.exponent wr shape room large wire g pack count states
    (univ : Finset (Fin (reserve h n w))) (l := 0)
    (by rw [card_univ,Fintype.card_fin,add_zero]; exact le_rfl)
  let D : Stack F ℓ := {
    stops := stops, incoming := T.incoming, bias := T.bias, pin := T.pin
    valid := T.valid, level := T.level, first := T.first, later := T.later
    enc := fun v => Classical.choice (Layer.encode (A := A) v (count v) states)
    bounded := bounded_script (by omega) _ _ _ }
  have eq : D.eval = T.eval := by
    funext x j v
    induction j generalizing v with
    | zero => rfl
    | succ j ih =>
      change T.bias j v * ∏ e ∈ T.incoming j v, T.pin j v e (D.eval x j (G₀.src e)) =
        T.bias j v * ∏ e ∈ T.incoming j v, T.pin j v e (T.eval x j (G₀.src e))
      exact congrArg (T.bias j v * ·) (prod_congr rfl fun e _ =>
        congrArg (T.pin j v e) (ih _))
  obtain ⟨_,_,many,few,_⟩ := outer_numbers wr hh scale.exponent room large
  exact ⟨w,U,pack,F,D,eq,leaf_count (by omega),D.funded scale cut,D.outer_charge scale cut,
    many,le_trans (by omega : 4*(2*(h-1)+1) ≤ 4*(2*h)) few,
    itinerary_room (by omega : 2304 ≤ w 0) room ha fit⟩

open Classical in
/-- Simultaneous physical readout and one-sidedness, for any initial wiring
within the inverse-hierarchy budget. No correctness assumption is used. -/
theorem release (hh : 4 ≤ h) (cp : h+2 ≤ c)
    (size : ceilingAt h (divisor c h * (minimum h ℓ + cutoff c + 1000*h*h + allowance h)) < n)
    (wire : W ≤ rate h n / divisor c h * n)
    (count : ∀ v, Fintype.card (A v) ≤ m) (states : 2*m ≤ 2^ℓ)
    (g u : G) (hu : Five u) (ha : 0 < a) (fit : a^100 ≤ n^49) :
    ∃ word : Bits a → Bits a → Setting a → Fin n → G,
      (∀ x y s, (List.ofFn (word x y s)).prod =
        g * (if Match x y s then (if s.2 then 1 else u) else (if s.2 then u else 1))) ∧
      ∀ j < h, ∀ v,
        (∀ x s y y', T.eval (word x y s) j v = T.eval (word x y' s) j v) ∨
        (∀ y x s x' s', T.eval (word x y s) j v = T.eval (word x' y s') j v) := by
  obtain ⟨w,U,pack,F,D,eq,len,fund,outer,many,few,space⟩ :=
    T.prepare hh cp size wire count states g ha fit
  obtain ⟨row,program,col,val,split⟩ :=
    D.funded_release (by omega) len fund outer many few ha space u hu
  rw [← eq]
  exact ⟨fun x y s => pack.raw (feed (row x) (program x s) (col y)),val,split⟩

end Layers
end Funding

#check Funding.Layers.prepare
#print axioms Funding.Layers.prepare
#check Funding.Layers.release
#print axioms Funding.Layers.release
#check Funding.leaf_count
#print axioms Funding.leaf_count
#check Funding.choose_cuts
#print axioms Funding.choose_cuts
#check Stack.slot_bill
#print axioms Stack.slot_bill
#check Stack.column_charge
#print axioms Stack.column_charge
#check Stack.leaf_charge
#print axioms Stack.leaf_charge
#check Stack.funded
#print axioms Stack.funded
#check Stack.outer_charge
#print axioms Stack.outer_charge

end
end DepthThree.Sender.Chronology
