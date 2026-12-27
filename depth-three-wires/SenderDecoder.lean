import SenderPlacement

/-! The aligned promise decoder. Input coordinates are individual one-hot
indicators; only the public itinerary, never a setting or a padding choice,
is used in wiring the five layers. -/
namespace DepthThree.Sender.Decoder
open Finset Nested Placement A5Switch Classical
noncomputable section

variable {a h n d k : ℕ} {w : ℕ → ℕ} {R P V : Type}

/-! A path is a tuple of child indices ending in a base-pair index. The
addresses use exactly the row-major convention of `Placement.forest`. -/
structure Routes (d : ℕ) where
  Path : Type
  [finite : Fintype Path]
  inner : ℕ → Path → Fin d → ℕ × ℕ
  base : ℕ → Path → ℕ

attribute [instance] Routes.finite

def routes (h : ℕ) (w : ℕ → ℕ) : (d : ℕ) → ℕ → Routes d
  | 0, i => ⟨Fin (w i), fun _ _ => Fin.elim0, fun j p => j*w i + p.val⟩
  | d+1, i =>
    let q := fan h w i
    let t := routes h w d (i+1)
    ⟨Fin q × t.Path, fun j p =>
      let b := j*q+p.1.val
      Fin.cases (i+1,b) (t.inner b p.2), fun j p => t.base (j*q+p.1.val) p.2⟩

def Routes.active (t : Routes d) (z : Data) (j : ℕ) (p : t.Path) :=
  decide ((∀ e, Function.uncurry z.inner (t.inner j p e) = true) ∧
    (z.pair (t.base j p)).1 = true ∧ (z.pair (t.base j p)).2 = true)

def Routes.count (t : Routes d) (z : Data) (j : ℕ) := ∑ p, (t.active z j p).toNat

private lemma parity_count (q : ℕ) (f g : ℕ → Bool) (j : ℕ) :
    (∑ p : Fin q, if f (j*q+p.val) = true ∧ g (j*q+p.val) = true then 1 else 0 : ℕ)
      ≡ (parity q f g j).toNat [MOD 2] := by
  rw [sum_boole, Nat.cast_id, parity]
  suffices ∀ N : ℕ, N ≡ (decide (Odd N)).toNat [MOD 2] from this _
  intro N
  by_cases e : N % 2 = 1 <;> simp [Nat.odd_iff,Nat.ModEq,e]
  omega

/-- Flattening the nested inner products to a single parity. -/
theorem path_expansion (h : ℕ) (w : ℕ → ℕ) (z : Data) (d i j : ℕ) :
    (routes h w d i).count z j ≡ (reduced h w z d i j).toNat [MOD 2] := by
  induction d generalizing i j with
  | zero =>
    rw [reduced]
    refine Nat.ModEq.trans ?_ (parity_count ..)
    apply Nat.ModEq.sum
    intro p _
    simp [Routes.active,routes,Bool.toNat,Nat.ModEq]
  | succ d ih =>
    let t := routes h w d (i+1)
    let q := fan h w i
    rw [reduced]
    refine Nat.ModEq.trans ?_ (parity_count ..)
    change (∑ p : Fin q × t.Path, ((routes h w (d+1) i).active z j p).toNat) ≡ _ [MOD 2]
    rw [Fintype.sum_prod_type]
    apply Nat.ModEq.sum
    intro p _
    cases e : z.inner (i+1) (j*fan h w i+p.val) with
    | false => simp [Routes.active,routes,Fin.forall_fin_succ,Function.uncurry,e,Nat.ModEq]
    | true =>
      have step (r : t.Path) : (routes h w (d+1) i).active z j (p,r) =
          t.active z (j*q+p.val) r := by
        apply Bool.eq_iff_iff.mpr
        simp only [Routes.active,decide_eq_true_iff]
        simp [routes,Fin.forall_fin_succ,Function.uncurry,q,e,t]
      simp only [step]
      simpa [Routes.count,Bool.toNat,t,q] using ih (i+1) (j*fan h w i+p.val)

/-! Every gate has a finite type of pin *occurrences*. The source of a pin
is a signed predecessor or a constant, and even constant pins are counted. -/
inductive Pin (V : Type) where
  | pos (v : V)
  | neg (v : V)
  | fixed (b : Bool)

def Pin.read (x : V → Bool) : Pin V → Bool
  | .pos v => x v
  | .neg v => !(x v)
  | .fixed b => b

inductive Kind where
  | disj | conj | mod6

structure Gate (V : Type) where
  kind : Kind
  Occ : Type
  [finite : Fintype Occ]
  pin : Occ → Pin V

attribute [instance] Gate.finite

def Gate.cost (g : Gate V) := Fintype.card g.Occ

def Gate.eval (g : Gate V) (x : V → Bool) : Bool :=
  let b := fun e => Pin.read x (g.pin e)
  match g.kind with
  | .disj => decide (∃ e, b e = true)
  | .conj => decide (∀ e, b e = true)
  | .mod6 => decide ((∑ e, (b e).toNat) % 6 ≠ 0)

lemma Gate.conj_eval (g : Gate V) (x : V → Bool) (hk : g.kind = .conj) :
    g.eval x = true ↔ ∀ i, Pin.read x (g.pin i) = true := by
  simp only [Gate.eval,hk,decide_eq_true_iff]

def relay (v : V) : Gate V := ⟨.disj,Unit,fun _ => .pos v⟩

@[simp] lemma relay_eval (v : V) (x : V → Bool) : (relay v).eval x = x v := by
  simp [relay,Gate.eval,Pin.read]

def triple {I : Type} [Fintype I] (pin : I → Pin V) : Gate V :=
  ⟨.mod6, Fin 3 × I, fun e => pin e.2⟩

lemma triple_eval {I : Type} [Fintype I] (pin : I → Pin V) (x : V → Bool) :
    (triple pin).eval x = decide ((∑ i, (Pin.read x (pin i)).toNat) % 2 = 1) := by
  change decide ((∑ e : Fin 3 × I, (Pin.read x (pin e.2)).toNat) % 6 ≠ 0) = _
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_iff]
  omega

abbrev Outer (a : ℕ) := Unit ⊕ (Fin a × Bool)
abbrev First (a : ℕ) (P R : Type) := Outer a ⊕ ((Fin a × P × Bool) ⊕ R)
abbrev Second (a : ℕ) (P : Type) := Outer a ⊕ (Fin a × P)
abbrev Input (n : ℕ) := Fin n × G

structure FiveLayers (n a : ℕ) (P R : Type) where
  one : First a P R → Gate (Input n)
  two : Second a P → Gate (First a P R)
  three : Option (Fin a) → Gate (Second a P)
  four : Bool → Gate (Option (Fin a))
  five : Gate Bool

def layer {U : Type} (g : U → Gate V) (x : V → Bool) (u : U) := (g u).eval x

def FiveLayers.eval (C : FiveLayers n a P R) (x : Input n → Bool) :=
  C.five.eval (layer C.four (layer C.three (layer C.two (layer C.one x))))

def FiveLayers.wires [Fintype P] [Fintype R] (C : FiveLayers n a P R) :=
  (∑ i, (C.one i).cost) + (∑ i, (C.two i).cost) + (∑ i, (C.three i).cost) +
    (∑ i, (C.four i).cost) + C.five.cost

/-- A public choice of one copy of each bit. `internal` may point to the
same OR gate on many paths. The base pair, in contrast, has its own two
slots per path. -/
structure Layout (n a d : ℕ) (P R : Type) where
  slot : First a P R → Finset (Fin n)
  occupied : ∀ v, (slot v).Nonempty
  disjoint : ∀ u v, u ≠ v → Disjoint (slot u) (slot v)
  internal : Fin a → P → Fin d → R
  root : Fin a → ℕ

def indicator (h : ℕ) : First a P R → G
  | .inl (.inr (_,false)) => A h
  | .inr (.inl (_,_,true)) => D
  | _ => T0

def mismatchPins (i : Fin a) : P ⊕ (Bool ⊕ Unit) → Pin (Second a P)
  | .inl p => .pos (.inr (i,p))
  | .inr (.inl b) => .pos (.inl (.inr (i,b)))
  | .inr (.inr _) => .fixed true

def topPins (pol : Bool) : Bool ⊕ Unit → Pin Bool
  | .inl b => .pos b
  | .inr _ => .fixed pol

namespace Layout
variable (L : Layout n a d P R)

def pathPins (i : Fin a) (p : P) : Fin d ⊕ Bool → Pin (First a P R)
  | .inl e => .pos (.inr (.inr (L.internal i p e)))
  | .inr b => .pos (.inr (.inl (i,p,b)))

def decoder [Fintype P] (h : ℕ) (pol : Bool) : FiveLayers n a P R where
  one v := ⟨.disj, ↥(L.slot v), fun j => .pos (j.val,indicator h v)⟩
  two
    | .inl o => relay (.inl o)
    | .inr (i,p) => ⟨.conj,Fin d ⊕ Bool,L.pathPins i p⟩
  three
    | none => relay (.inl (.inl ()))
    | some i => triple (mismatchPins i)
  four
    | false => relay none
    | true => ⟨.conj,Fin a,fun i => .neg (some i)⟩
  five := triple (topPins pol)

variable [Fintype P] [Fintype R]

/-- Count the OR incidences by disjointness, not by multiplying the widest
slot by the number of gates. -/
theorem occupied_budget : (∑ v, (L.slot v).card) ≤ n := by
  rw [← card_biUnion (fun u _ v _ ne => L.disjoint u v ne)]
  simpa using card_le_univ (univ.biUnion L.slot)

include L in
theorem path_budget : 1 + a*2 + (a * (Fintype.card P * 2) + Fintype.card R) ≤ n := by
  have bound : (∑ _ : First a P R, 1 : ℕ) ≤ n :=
    le_trans (sum_le_sum fun v _ => card_pos.mpr (L.occupied v)) L.occupied_budget
  simpa [First,Outer,Fintype.card_sum,Fintype.card_prod] using bound

private lemma triple_cost {I : Type} [Fintype I] (pin : I → Pin V) :
    (triple pin).cost = 3 * Fintype.card I := by
  change Fintype.card (Fin 3 × I) = _
  rw [Fintype.card_prod,Fintype.card_fin]

private lemma relay_cost (v : V) : (relay v).cost = 1 := by
  change Fintype.card Unit = 1
  simp

theorem decoder_wires (h : ℕ) (pol : Bool) :
    (L.decoder h pol).wires ≤ (d+20)*n := by
  let C := L.decoder h pol
  have first (v) : (C.one v).cost = (L.slot v).card := Fintype.card_coe _
  have second (i : Fin a × P) : (C.two (.inr i)).cost = d+2 := by
    change Fintype.card (Fin d ⊕ Bool) = _
    simp [Fintype.card_sum]
  have passthrough (o) : (C.two (.inl o)).cost = 1 := relay_cost _
  have mm (i) : (C.three (some i)).cost = 3*(Fintype.card P+(2+1)) := by
    rw [show C.three (some i) = triple (mismatchPins i) from rfl,triple_cost]
    simp [Fintype.card_sum]
  have last : C.five.cost = 3*(2+1) := by
    rw [show C.five = triple (topPins pol) from rfl,triple_cost]
    simp [Fintype.card_sum]
  have matchCost : (C.four true).cost = a := Fintype.card_fin _
  have shiftCost : (C.three none).cost = 1 := relay_cost _
  have flipCost : (C.four false).cost = 1 := relay_cost _
  change C.wires ≤ _
  rw [FiveLayers.wires,Fintype.sum_sum_type (fun i => (C.two i).cost),
    Fintype.sum_option,Fintype.sum_bool]
  simp only [first,second,passthrough,mm,matchCost,shiftCost,flipCost,last,
    sum_const,card_univ,smul_eq_mul,Outer,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_unit,Fintype.card_bool]
  have budget := L.path_budget
  have paths : a * Fintype.card P ≤ n := by rw [← mul_assoc] at budget; omega
  nlinarith only [budget,L.occupied_budget,Nat.mul_le_mul_left d paths,
    Nat.zero_le (Fintype.card R),Nat.zero_le (a * Fintype.card P),Nat.zero_le a]

end Layout

def oneHot (word : Fin n → G) (e : Input n) := decide (word e.1 = e.2)

/-- The location of the non-padding read may vary independently in each
slot. This specifies letters, not the result of evaluating a gate. -/
def Padded (word : Fin n → G) (S : Finset (Fin n)) (letter : G) :=
  ∃ j ∈ S, ∀ r ∈ S, word r = if r = j then letter else 1

private lemma indicator_ne (h : ℕ) (v : First a P R) : indicator h v ≠ 1 := by
  have ht : T0 ≠ 1 := fun e => absurd (congrArg (fun g : G => g.val 0) e) (by decide)
  have hd : D ≠ 1 := fun e => absurd (congrArg (fun g : G => g.val 0) e) (by decide)
  have ha : A h ≠ 1 := by
    rcases A_cases h with e|e|e <;> rw [e] <;>
      exact fun eq => absurd (congrArg (fun g : G => g.val 0) eq) (by decide)
  unfold indicator
  split <;> assumption

/-- The choice of nonzero reflection code is immaterial to its `t` slot. -/
def Control (word : Fin n → G) (S : Finset (Fin n)) (enabled : Bool) :=
  ∃ p : Fin 15, Padded word S (tap (if enabled then p.succ else 0))

lemma Control.letter {word : Fin n → G} {S : Finset (Fin n)} {enabled : Bool}
    (ok : Control word S enabled) : Padded word S (if enabled then T0 else 1) := by
  obtain ⟨p,hp⟩ := ok
  cases enabled <;> simpa [tap] using hp

lemma Layout.read_slot [Fintype P] (L : Layout n a d P R) (h : ℕ) (pol : Bool)
    (word : Fin n → G) (v : First a P R) (b : Bool)
    (ok : Padded word (L.slot v) (if b then indicator h v else 1)) :
    layer (L.decoder h pol).one (oneHot word) v = b := by
  obtain ⟨j,hj,letters⟩ := ok
  change decide (∃ r : L.slot v, oneHot word (r.val,indicator h v) = true) = b
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨r,hr⟩
    by_contra bad
    simp [oneHot,letters r.val r.property,bad,(indicator_ne h v).symm] at hr
  · intro e
    exact ⟨⟨j,hj⟩,by simp [oneHot,letters j hj,e]⟩

abbrev column (h : ℕ) (w : ℕ → ℕ) := routes h w (h-1) 0
abbrev Public (n a h : ℕ) (w : ℕ → ℕ) (R : Type) :=
  Layout n a (h-1) (column h w).Path R

/-- Only the designated forward copies are needed. For the row, shift,
and flip these are respectively the row switch, the `T` control of variant
one, and the `T` control of an insertion cell. At variant zero the label
is the complement even if this variant is disabled. -/
structure Readings (L : Public n a h w R) (word : Fin n → G) (z : Data)
    (x y : Bits a) (s : Setting a) : Prop where
  row : ∀ i, Padded word (L.slot (.inl (.inr (i,false)))) (if x i then A h else 1)
  shift : ∀ i, Control word (L.slot (.inl (.inr (i,true)))) (s.1 i)
  flip : Control word (L.slot (.inl (.inl ()))) s.2
  label : ∀ i, output h w z (L.root i) = !(y i)
  inner : ∀ i p e, Padded word (L.slot (.inr (.inr (L.internal i p e))))
    (if Function.uncurry z.inner ((column h w).inner (L.root i) p e) then T0 else 1)
  first : ∀ i p, Padded word (L.slot (.inr (.inl (i,p,false))))
    (if (z.pair ((column h w).base (L.root i) p)).1 then T0 else 1)
  second : ∀ i p, Padded word (L.slot (.inr (.inl (i,p,true))))
    (if (z.pair ((column h w).base (L.root i) p)).2 then D else 1)

private lemma mismatch_bit (count : ℕ) (x y u : Bool)
    (label : count ≡ (!y).toNat [MOD 2]) :
    decide ((count + (u.toNat + x.toNat + 1)) % 2 = 1) = false ↔ x = (y ^^ u) := by
  unfold Nat.ModEq at label
  cases x <;> cases y <;> cases u <;> simp_all <;> omega

theorem decode_readings (L : Public n a h w R) (pol : Bool)
    {word : Fin n → G} {z : Data} {x y : Bits a} {s : Setting a}
    (ok : Readings L word z x y s) :
    (L.decoder h pol).eval (oneHot word) = ((decide (Match x y s) ^^ s.2) ^^ pol) := by
  let C := L.decoder h pol
  let b := layer C.one (oneHot word)
  let t := layer C.two b
  let m := layer C.three t
  let r := layer C.four m
  have path (i p) : t (.inr (i,p)) = (column h w).active z (L.root i) p := by
    change decide (∀ e, Pin.read b (L.pathPins i p e) = true) = _
    have inner (e) : b (.inr (.inr (L.internal i p e))) = _ :=
      L.read_slot h pol word _ _ (ok.inner i p e)
    have left : b (.inr (.inl (i,p,false))) = _ := L.read_slot h pol word _ _ (ok.first i p)
    have right : b (.inr (.inl (i,p,true))) = _ := L.read_slot h pol word _ _ (ok.second i p)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff,Sum.forall,Bool.forall_bool,Layout.pathPins,Pin.read,
      inner,left,right,Routes.active]
  have pass (o) : t (.inl o) = b (.inl o) := relay_eval _ _
  have row (i) : t (.inl (.inr (i,false))) = x i :=
    (pass _).trans (L.read_slot h pol word _ _ (ok.row i))
  have shift (i) : t (.inl (.inr (i,true))) = s.1 i :=
    (pass _).trans (L.read_slot h pol word _ _ (ok.shift i).letter)
  have bit (i) : m (some i) = false ↔ x i = (y i ^^ s.1 i) := by
    change (triple (mismatchPins i)).eval t = false ↔ _
    rw [triple_eval,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool,
      Fintype.sum_unique (ι := Unit)]
    simp only [mismatchPins,Pin.read,path,shift,row,Bool.toNat_true]
    apply mismatch_bit
    have e := path_expansion h w z (h-1) 0 (L.root i)
    rw [← ok.label i]
    exact e
  have matched : r true = decide (Match x y s) := by
    apply Bool.eq_iff_iff.mpr
    exact ((C.four true).conj_eval m rfl).trans (Iff.trans
      (show (∀ i : Fin a, (!m (some i)) = true) ↔ Match x y s by
        exact forall_congr' fun i => (show (!m (some i)) = true ↔ m (some i) = false by
          cases m (some i) <;> decide).trans (bit i)) decide_eq_true_iff.symm)
  have flip : r false = s.2 := (relay_eval none m).trans
    ((relay_eval _ t).trans ((pass _).trans (L.read_slot h pol word _ _ ok.flip.letter)))
  change (triple (topPins pol)).eval r = _
  rw [triple_eval,Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_unique]
  simp only [topPins,Pin.read,matched,flip]
  cases decide (Match x y s) <;> cases s.2 <;> cases pol <;> decide

/-! The physical promise below is structural. In particular it does not
assume that the word computes equality, or that a circuit is correct.
The commutator may be parenthesized by any binary tree covering the indices. -/
inductive Tree (h a : ℕ) : Finset (Fin a) → (Bool → G) → List (Chip a) → Prop
  | literal (i : Fin a) (p q : Bool → Fin 16) :
      Tree h a {i} (fun b => emit h (p b) * emit h (q b))
        ([variant i p false,variant i p true] ++ [variant i q false,variant i q true])
  | pad (p q : Bool → Fin 16) :
      Tree h a ∅ (fun b => emit h (p b) * emit h (q b))
        [fixed (fun s => p s.2), fixed (fun s => q s.2)]
  | fork {S T u v l r} : Tree h a S u l → Tree h a T v r →
      Tree h a (S ∪ T) (fun b => u b * v b * (u b)⁻¹ * (v b)⁻¹)
        (l ++ r ++ l.reverse ++ r.reverse)

theorem Tree.run_eq {S c l} (tree : Tree h a S c l) (x y : Bits a) (s : Setting a) :
    run h x y s l = if ∀ i ∈ S, x i = (y i ^^ s.1 i) then c s.2 else 1 := by
  induction tree with
  | literal i p q =>
    rw [run_append,variant_pair,variant_pair]
    by_cases e : x i = (y i ^^ s.1 i) <;> simp [e]
  | pad p q => simp [run,Chip.read,fixed,act]
  | @fork S T u v l r _ _ left right =>
    rw [run_append,run_append,run_append,run_reverse,run_reverse,left,right]
    simp only [forall_mem_union]
    split <;> split <;> simp_all

def insertion (p q : Fin 16) : List (Chip a) :=
  [fixed (fun s => if s.2 then p else 0), fixed (fun s => if s.2 then q else 0)]

/-- The two insertion reflections multiply to the crossing cycle. The
targets of the tree are that cycle and its inverse. -/
def Program (h : ℕ) (c : G) (l : List (Chip a)) :=
  ∃ p q t, l = insertion p q ++ t ∧ emit h p * emit h q = c ∧
    Tree h a univ (fun b => if b then c⁻¹ else c) t

lemma Program.run_eq {c : G} {l : List (Chip a)} (prog : Program h c l)
    (x y : Bits a) (s : Setting a) :
    run h x y s l = if Match x y s then (if s.2 then 1 else c) else (if s.2 then c else 1) := by
  obtain ⟨p,q,t,rfl,pq,tree⟩ := prog
  rw [run_append,tree.run_eq]
  have e : (∀ i ∈ univ, x i = (y i ^^ s.1 i)) ↔ Match x y s := by simp [Match]
  rw [if_congr e rfl rfl]
  cases es : s.2 <;> split <;> simp [insertion,run,fixed,Chip.read,act,es,pq,emit_off]

/-- An ordered string of actual reads with arbitrary identity gaps. -/
def Installed (word : Fin n → G) (z : Data) (l : List Slot) :=
  ∃ U : Finset (Fin n), U.sort.map word = l.map (Slot.eval z) ∧ ∀ i ∉ U, word i = 1

/-- Every designated chip carries *all* its data. The only restriction
outside these chips is neutrality, including for row-dependent controls. -/
def Placed (h k : ℕ) (w : ℕ → ℕ) (z : Data) (x y : Bits a) (s : Setting a)
    (l : List (Chip a)) :=
  ∃ (I : Finset (Fin k)) (sz : I.card = l.length),
    (∀ i ∉ I, compressed h k w z i = 1) ∧
    ∀ j : Fin l.length, let b := (I.orderEmbOfFin sz j).val
      z.row b = (l.get j).r x ∧ output h w z b = (l.get j).y y ∧ z.ctl b = (l.get j).p s

lemma Placed.prod_eq {z : Data} {x y : Bits a} {s : Setting a} {l : List (Chip a)}
    (placed : Placed h k w z x y s l) : (List.ofFn (compressed h k w z)).prod = run h x y s l := by
  obtain ⟨I,sz,off,on⟩ := placed
  have eq (j : Fin l.length) :
      compressed h k w z (I.orderEmbOfFin sz j) = (l.get j).read h x y s := by
    obtain ⟨row,col,ctl⟩ := on j
    rw [compressed,row,col,ctl]
    rfl
  rw [squeeze I _ off,← listMap_orderEmbOfFin_finRange I sz,List.map_map]
  change ((List.finRange l.length).map (fun j => compressed h k w z (I.orderEmbOfFin sz j))).prod = _
  simp_rw [eq]
  change ((List.finRange l.length).map (Chip.read h x y s ∘ l.get)).prod = _
  rw [← List.map_map,List.map_get_finRange]
  rfl

/-- Proposition 23. The five layers are chosen before all settings, both
data strings, every physical witness, and the positions of the padding.
The polarity is the predicate at the public prefix. -/
theorem aligned_decoder [Fintype R] (hh : 4 ≤ h) (L : Public n a h w R)
    (g c : G) (f : G → Bool) (cross : f g ≠ f (g*c)) :
    ∃ C : FiveLayers n a (column h w).Path R, C.wires ≤ (h+19)*n ∧
      ∀ (x y : Bits a) (s : Setting a) (word : Fin n → G) (z : Data)
        (k : ℕ) (l : List (Chip a)), Program h c l → Placed h k w z x y s l →
        Installed word z (script g k h w) → Readings L word z x y s →
        C.eval (oneHot word) = f (List.ofFn word).prod := by
  refine ⟨L.decoder h (f g), ?_, ?_⟩
  · exact (L.decoder_wires h (f g)).trans (Nat.mul_le_mul_right n (by omega))
  intro x y s word z k l prog placed inst ok
  obtain ⟨U,order,off⟩ := inst
  have physical : (List.ofFn word).prod = value z (script g k h w) := by
    rw [squeeze U _ off,order]; rfl
  rw [decode_readings L _ ok,physical,script_value g k z (by omega),placed.prod_eq,prog.run_eq]
  by_cases eq : Match x y s <;> cases es : s.2 <;> simp [eq]
  all_goals cases a₀ : f g <;> cases a₁ : f (g*c) <;> simp_all

end
end DepthThree.Sender.Decoder
