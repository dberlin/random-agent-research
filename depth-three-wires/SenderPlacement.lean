import SenderBudgets
import SharpLayout

/-! Ordered installations on a purged set of positions.  A compressed word lists
one entry per occurrence, not per distinct variable.  Expanding an entry uses
one minimum-load physical position in its window. -/
namespace DepthThree.Sender.Placement
open Finset Nested A5Data A5Switch Equiv Equiv.Perm
noncomputable section

abbrev G := alternatingGroup (Fin 5)

/-- Depths of internal variables count from the outside, starting at one. -/
structure Data where
  row : ℕ → Bool
  ctl : ℕ → Fin 16
  inner : ℕ → ℕ → Bool
  pair : ℕ → Bool × Bool

inductive Port where
  | fixed
  | row (j : ℕ)
  | ctl (j : ℕ)
  | inner (i j : ℕ)
  | base (j : ℕ) (second : Bool)

def Port.Arg : Port → Type
  | .fixed => Unit
  | .ctl _ => Fin 16
  | _ => Bool

def Port.arg (x : Data) : (p : Port) → p.Arg
  | .fixed => ()
  | .ctl j => x.ctl j
  | .row j => x.row j
  | .inner i j => x.inner (i+1) j
  | .base j b => if b then (x.pair j).2 else (x.pair j).1

structure Slot where
  port : Port
  read : port.Arg → G

def Slot.eval (x : Data) (s : Slot) := s.read (s.port.arg x)
def const (g : G) : Slot := ⟨.fixed, fun _ => g⟩
def Slot.flip (s : Slot) : Slot := ⟨s.port, fun a => (s.read a)⁻¹⟩

def Slot.width (w : ℕ → ℕ) (s : Slot) : ℕ := match s.port with
  | .fixed | .base .. => 1
  | .row _ | .ctl _ => w 0 / 20
  | .inner i _ => w (i+1)

def bill (w : ℕ → ℕ) (L : List Slot) := (L.map (Slot.width w)).sum
def value (x : Data) (L : List Slot) := (L.map (Slot.eval x)).prod

variable {n k h W : ℕ} {w : ℕ → ℕ}

/-- Removing identity letters outside a sorted subset preserves the ordered
product, without commutativity. -/
theorem squeeze {M : Type} [Monoid M] (U : Finset (Fin n)) (f : Fin n → M)
    (off : ∀ i ∉ U, f i = 1) : (List.ofFn f).prod = (U.sort.map f).prod := by
  have eq : (List.finRange n).filter (fun i => decide (i ∈ U)) = U.sort := by
    exact ((List.sortedLT_finRange n).pairwise.filter _).sortedLT.eq_of_mem_iff
      U.sortedLT_sort (by simp)
  have e : (List.finRange n).map f = List.ofFn f := by simp [List.finRange,Function.comp_def]
  rw [← eq, ← e]
  suffices ∀ l : List (Fin n), (l.map f).prod = ((l.filter (fun i => decide (i ∈ U))).map f).prod
    from this _
  intro l
  induction l with
  | nil => rfl
  | cons i l ih => by_cases e : i ∈ U <;> simp [e, ih, off]

/-- The weighted inequality holds simultaneously for every owner. The `span`
windows are consecutive in the *retained* order; original positions need not
be consecutive. -/
structure Packed (U : Finset (Fin n)) (d : Fin n → ℕ) (w : ℕ → ℕ) (L : List Slot) where
  chosen : Finset (Fin n)
  code : Fin n → Slot
  kept : chosen ⊆ U
  order : chosen.sort.map code = L
  cheap : ∑ i ∈ chosen, d i * (code i).width w ≤ ∑ i ∈ U, d i

private lemma packList (d : Fin n → ℕ) (L : List Slot) (pos : ∀ s ∈ L, 0 < s.width w)
    (U : List (Fin n)) (inc : U.SortedLT) (room : bill w L ≤ U.length) :
    Nonempty (Packed U.toFinset d w L) := by
  induction L generalizing U with
  | nil => exact ⟨⟨∅,fun _ => const 1,empty_subset _,by simp,by simp⟩⟩
  | cons a L ih =>
    let b := a.width w
    change b + bill w L ≤ U.length at room
    have bp : 0 < b := pos a (by simp)
    let A := (U.take b).toFinset
    let B := (U.drop b).toFinset
    have split : U.toFinset = A ∪ B := by
      unfold A B; rw [← List.toFinset_append, List.take_append_drop]
    have lt : ∀ i ∈ A, ∀ j ∈ B, i < j := by
      have pw := inc.pairwise
      rw [← List.take_append_drop b U, List.pairwise_append] at pw
      exact fun i hi j hj => pw.2.2 i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj)
    have dis : Disjoint A B := disjoint_left.mpr fun i hi hj => (lt i hi i hj).false
    have card : A.card = b := by
      unfold A
      rw [List.toFinset_card_of_nodup inc.nodup.take, List.length_take, min_eq_left (by omega)]
    obtain ⟨i,hi,best⟩ := exists_min_image A d (card_pos.mp (card.symm ▸ bp))
    obtain ⟨p⟩ := ih (fun s hs => pos s (List.mem_cons_of_mem _ hs)) (U.drop b)
      inc.pairwise.drop.sortedLT (by rw [List.length_drop]; omega)
    have ni : i ∉ p.chosen := fun e => disjoint_left.mp dis hi (p.kept e)
    let c := Function.update p.code i a
    have ce : ∀ j ∈ p.chosen, c j = p.code j := fun j hj =>
      Function.update_of_ne (show j ≠ i from fun e => ni (e ▸ hj)) ..
    refine ⟨⟨insert i p.chosen,c,?_,?_,?_⟩⟩
    · rw [split]; exact insert_subset (mem_union_left _ hi) (p.kept.trans subset_union_right)
    · rw [sort_insert _ (fun j hj => (lt i hi j (p.kept hj)).le) ni, List.map_cons,
        List.map_congr_left (g := p.code) (fun j hj => ce j (by simpa using hj)), p.order]
      simp [c]
    · rw [sum_insert ni, split, sum_union dis]
      apply Nat.add_le_add
      · simp only [c, Function.update_self]
        exact le_trans (le_of_eq (by rw [sum_const,card,smul_eq_mul,mul_comm]))
          (sum_le_sum (fun j hj => best j hj))
      · exact le_trans (le_of_eq (sum_congr rfl (fun j hj => by rw [ce j hj]))) p.cheap

theorem install (U : Finset (Fin n)) (d : Fin n → ℕ) (L : List Slot)
    (pos : ∀ s ∈ L, 0 < s.width w) (room : bill w L ≤ U.card) :
    Nonempty (Packed U d w L) := by
  have e : U.sort.toFinset = U := by ext; simp
  exact e ▸ packList d L pos U.sort U.sortedLT_sort (by simpa)

namespace Packed
variable {U : Finset (Fin n)} {d : Fin n → ℕ} {L : List Slot} (p : Packed U d w L)

def raw (x : Data) (i : Fin n) := if i ∈ p.chosen then (p.code i).eval x else 1

theorem readout (x : Data) : (List.ofFn (p.raw x)).prod = value x L := by
  rw [squeeze p.chosen _ (fun i hi => by simp [raw,hi])]
  refine Eq.trans ?_ (congrArg (value x) p.order)
  rw [value, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i hi => ite_eq_left (by simpa using hi))

theorem deleted (x : Data) (i : Fin n) (hi : i ∉ U) : p.raw x i = 1 :=
  ite_eq_right fun h => hi (p.kept h)

theorem owner_bill (S : Finset (Fin n)) (sub : S ⊆ p.chosen) (r a : ℕ)
    (ratio : ∀ i ∈ S, r ≤ a * (p.code i).width w) (budget : ∑ i ∈ U, d i ≤ W) :
    (∑ i ∈ S, d i) * r ≤ a * W := by
  rw [sum_mul]
  refine le_trans ?_ (Nat.mul_le_mul_left a (p.cheap.trans budget))
  rw [mul_sum]
  exact le_trans (sum_le_sum fun i hi => (Nat.mul_le_mul_left (d i) (ratio i hi)).trans_eq
    (mul_left_comm ..)) (sum_le_sum_of_subset sub)

end Packed

/-! The concrete switches use the same two controls on the row and the column.
The 15 nonzero opcodes enumerate the double transpositions, not S₅ conjugators. -/

def pD : Perm (Fin 5) := mk5 ![3,2,1,0,4] ![3,2,1,0,4] (by decide) (by decide)
def D : G := mkA pD (by decide)
def phi (v : G) := T0 * v * T0⁻¹ * v⁻¹
def A (i : ℕ) := phi^[i] D

lemma A_step (i : ℕ) : A (i+1) = phi (A i) := Function.iterate_succ_apply' ..

lemma A_cases (i : ℕ) : A i = D ∨ A i = v0 ∨ A i = U0 := by
  induction i with
  | zero => exact .inl rfl
  | succ i ih =>
    rw [A_step]; rcases ih with e|e|e <;> rw [e]
    · exact .inr (.inl (Subtype.ext (by decide)))
    · exact .inr (.inr (Subtype.ext (by decide)))
    · exact .inl (Subtype.ext (by decide))

lemma A_sq (i : ℕ) : A i * A i = 1 := by
  rcases A_cases i with e|e|e <;> rw [e]
  exacts [Subtype.ext (by decide),v0_sq,U0_sq]

private lemma A_conj (i : ℕ) : ∃ a : G, a * A i * a⁻¹ = U0 := by
  rcases A_cases i with e|e|e <;> rw [e]
  · exact ⟨T0,Subtype.ext (by decide)⟩
  · exact ⟨T0⁻¹,Subtype.ext (by decide)⟩
  · exact ⟨1,by simp⟩

def pairings : Finset (Perm (Fin 5)) := univ.filter fun p => p.cycleType = {2,2}

lemma card_pairings : pairings.card = 15 := by
  unfold pairings
  rw [card_of_cycleType]
  decide

lemma U_type : pU.cycleType = {2,2} := by
  have ho : orderOf pU = 2 := orderOf_eq_prime (p := 2) pU_sq (by decide)
  obtain ⟨j,hj⟩ := cycleType_prime_order (σ := pU) (by rw [ho]; decide)
  have hs := sum_cycleType pU
  rw [hj,ho,Multiset.sum_replicate,smul_eq_mul,show pU.support.card = 4 by decide] at hs
  rw [hj,ho,show j = 1 by omega]
  rfl

def opcode : Fin 15 ≃ ↥pairings :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,card_pairings])).symm

private lemma controls (h : ℕ) (j : Fin 15) :
    ∃ l : G, ((l * A (h+1) * l⁻¹ : G) : Perm (Fin 5)) = (opcode j).val := by
  have hc : IsConj pU (opcode j).val :=
    isConj_iff_cycleType_eq.2 (U_type.trans (mem_filter.mp (opcode j).property).2.symm)
  obtain ⟨σ,e⟩ := isConj_iff.mp hc
  obtain ⟨l,hl⟩ := exists_conj σ
  obtain ⟨a,ha⟩ := A_conj (h+1)
  refine ⟨l*a,?_⟩
  rw [show l*a*A (h+1)*(l*a)⁻¹ = l*(a*A (h+1)*a⁻¹)*l⁻¹ by group,ha,hl,e]

def left (h : ℕ) : Fin 16 → G := Fin.cases 1 (fun j => (controls h j).choose)
def tap : Fin 16 → G := Fin.cases 1 (fun _ => T0)
def emit (h : ℕ) (j : Fin 16) : G :=
  left h j * (A h * tap j * (A h)⁻¹ * (tap j)⁻¹) * (left h j)⁻¹

lemma emit_off (h : ℕ) : emit h 0 = 1 := by simp [emit,left,tap]

lemma emit_on (h : ℕ) (j : Fin 15) :
    emit h j.succ = left h j.succ * A (h+1) * (left h j.succ)⁻¹ := by
  have e : A h * tap j.succ * (A h)⁻¹ * (tap j.succ)⁻¹ = (A (h+1))⁻¹ := by
    rw [A_step]; simp [tap,phi,mul_assoc]
  rw [emit,e,inv_eq_of_mul_eq_one_right (A_sq _)]

lemma emit_sq (h : ℕ) (j : Fin 16) : emit h j * emit h j = 1 := by
  cases j using Fin.cases with
  | zero => simp [emit_off]
  | succ i =>
    rw [emit_on]
    generalize left h i.succ = a
    calc
      _ = a * (A (h+1) * A (h+1)) * a⁻¹ := by group
      _ = 1 := by rw [A_sq]; simp

theorem emit_conj (h : ℕ) (l : G) : ∃ j, emit h j = l * U0 * l⁻¹ := by
  have mem : ((l * U0 * l⁻¹ : G) : Perm (Fin 5)) ∈ pairings := by
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,cycleType_conj]; exact U_type
  obtain ⟨j,hj⟩ := opcode.surjective ⟨_,mem⟩
  refine ⟨j.succ,?_⟩
  rw [emit_on]
  exact Subtype.ext ((controls h j).choose_spec.trans (congrArg Subtype.val hj))

theorem cycle_cells (h : ℕ) (c : G) (hc : (c : Perm (Fin 5)).cycleType = {5}) :
    ∃ a b, emit h a * emit h b = c := by
  obtain ⟨u,v,e⟩ := split_switch c hc
  obtain ⟨a,ha⟩ := emit_conj h u
  obtain ⟨b,hb⟩ := emit_conj h v
  exact ⟨a,b,by rw [ha,hb,e]⟩

/-! A forest with `d` internal levels remaining has `d+1` brackets on
every leaf path. Node numbers are row-major over the whole bank of cells. -/

def rev (L : List Slot) := (L.map Slot.flip).reverse
def bracket (s : Slot) (L : List Slot) := [s] ++ L ++ [s.flip] ++ rev L
def hook (i j : ℕ) : Slot := ⟨.inner i j,fun (b : Bool) => if b = true then T0 else 1⟩
def leaf (j : ℕ) := bracket ⟨.base j false,fun (b : Bool) => if b = true then T0 else 1⟩
  [⟨.base j true,fun (b : Bool) => if b = true then D else 1⟩]

def fan (h : ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  if i = 0 then w 0 / (allowance h * w 1) else w i / w (i+1)

def forest (h : ℕ) (w : ℕ → ℕ) : ℕ → ℕ → ℕ → List Slot
  | 0,i,j => (List.finRange (w i)).flatMap fun a => leaf (j*w i+a.val)
  | d+1,i,j => (List.finRange (fan h w i)).flatMap fun a =>
    let b := j * fan h w i + a.val
    bracket (hook i b) (forest h w d (i+1) b)

def parity (q : ℕ) (f g : ℕ → Bool) (j : ℕ) :=
  decide (Odd (univ.filter (fun a : Fin q =>
    f (j*q+a.val) = true ∧ g (j*q+a.val) = true)).card)

def reduced (h : ℕ) (w : ℕ → ℕ) (x : Data) : ℕ → ℕ → ℕ → Bool
  | 0,i => parity (w i) (fun a => (x.pair a).1) (fun a => (x.pair a).2)
  | d+1,i => parity (fan h w i) (x.inner (i+1)) (reduced h w x d (i+1))

def truncate (k : ℕ) (g : ℕ → Bool) : Bits k := fun i => g i.val

/-- The very same flattening used by `Bank.join`, including at the base. -/
theorem block_label (k q : ℕ) (f g : ℕ → Bool) :
    truncate k (parity q f g) =
      label (Bank.blocks (truncate (k*q) f)) (Bank.blocks (truncate (k*q) g)) := by
  funext j
  simp [truncate,parity,label,Bank.blocks,Nat.add_comm,Nat.mul_comm]

@[simp] theorem value_append (x : Data) (u v : List Slot) :
    value x (u ++ v) = value x u * value x v := by simp [value]
@[simp] theorem value_one (x : Data) (s : Slot) : value x [s] = s.eval x := by simp [value]
@[simp] theorem value_rev (x : Data) (L : List Slot) : value x (rev L) = (value x L)⁻¹ := by
  induction L with
  | nil => simp [rev,value]
  | cons s L ih =>
    rw [show rev (s::L) = rev L ++ [s.flip] by simp [rev], value_append, ih, value_one]
    simp [value,Slot.flip,Slot.eval]

lemma value_bracket (x : Data) (s : Slot) (L : List Slot) (i : ℕ) (a b : Bool)
    (first : s.eval x = if a then T0 else 1) (next : value x L = if b then A i else 1) :
    value x (bracket s L) = if a = true ∧ b = true then A (i+1) else 1 := by
  have e : s.flip.eval x = (s.eval x)⁻¹ := rfl
  rw [bracket,value_append,value_append,value_append,value_one,value_one,value_rev,e,first,next]
  cases a <;> cases b <;> simp [A_step,phi]

lemma value_block (x : Data) (i j q : ℕ) (f g : ℕ → Bool) (u : Fin q → List Slot)
    (ok : ∀ a, value x (u a) =
      if f (j*q+a.val) = true ∧ g (j*q+a.val) = true then A i else 1) :
    value x ((List.finRange q).flatMap u) = if parity q f g j then A i else 1 := by
  unfold value
  rw [List.map_flatMap,prod_flatMap']
  change ((List.finRange q).map (fun a => value x (u a))).prod = _
  simp_rw [ok]
  rw [prod_map_ite_sq _ _ _ (A_sq _), ← card_filter_univ_fin]
  simp [parity]

theorem forest_value (h : ℕ) (w : ℕ → ℕ) (x : Data) (d i j : ℕ) :
    value x (forest h w d i j) = if reduced h w x d i j then A (d+1) else 1 := by
  induction d generalizing i j with
  | zero =>
    rw [forest,reduced]
    apply value_block
    intro a
    exact value_bracket x _ _ 0 _ _ rfl (value_one ..)
  | succ d ih =>
    rw [forest,reduced]
    apply value_block
    intro a
    exact value_bracket x _ _ (d+1) _ _ rfl (ih _ _)

@[simp] lemma bill_append (w : ℕ → ℕ) (u v : List Slot) :
    bill w (u ++ v) = bill w u + bill w v := by simp [bill]
@[simp] lemma bill_one (w : ℕ → ℕ) (a : Slot) : bill w [a] = a.width w := by simp [bill]
@[simp] lemma bill_rev (w : ℕ → ℕ) (L : List Slot) : bill w (rev L) = bill w L := by
  rw [bill,bill,rev,List.map_reverse,List.sum_reverse,List.map_map]
  rfl
lemma bill_bracket (w : ℕ → ℕ) (s : Slot) (L : List Slot) :
    bill w (bracket s L) = 2*(s.width w + bill w L) := by
  simp only [bracket,bill_append,bill_rev,bill_one]
  have e : s.flip.width w = s.width w := rfl
  omega

lemma bill_many {q b : ℕ} (u : Fin q → List Slot) (bd : ∀ a, bill w (u a) ≤ b) :
    bill w ((List.finRange q).flatMap u) ≤ q*b := by
  suffices ∀ l : List (Fin q), bill w (l.flatMap u) ≤ l.length*b by
    simpa using this (List.finRange q)
  intro l
  induction l with
  | nil => simp [bill]
  | cons a l ih =>
    rw [List.flatMap_cons,bill_append,List.length_cons,add_mul,one_mul,add_comm]
    exact Nat.add_le_add ih (bd a)

lemma forest_bound (h : ℕ) (w : ℕ → ℕ) (d i j : ℕ) (ip : i ≠ 0) :
    bill w (forest h w d i j) ≤ 2^(d+2)*(d+1)*w i := by
  induction d generalizing i j with
  | zero =>
    rw [forest, mul_comm (2^(0+2)*(0+1)) (w i)]
    apply bill_many
    intro a
    rw [leaf,bill_bracket,bill_one]
    exact le_rfl
  | succ d ih =>
    rw [forest]
    refine le_trans (bill_many _ (b := 2^(d+1+2)*(d+1+1)*w (i+1)) (fun a => ?_)) ?_
    · rw [bill_bracket]
      change 2*(w (i+1) + bill _ _) ≤ _
      refine (Nat.mul_le_mul_left _ (Nat.add_le_add_left (ih (i+1) _ (by omega)) _)).trans ?_
      have p := Nat.mul_le_mul_right (w (i+1)) (Nat.one_le_pow (d+2) 2 (by decide))
      rw [show d+1+2 = d+2+1 by omega,pow_succ _ (d+2)]
      nlinarith only [p]
    · rw [mul_left_comm,fan,ite_eq_right ip]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)

/-- Both copies of the column fit even in a single band. -/
theorem column_bound (hh : 2 ≤ h) (w : ℕ → ℕ) (j : ℕ) :
    2 * bill w (forest h w (h-1) 0 j) ≤ w 0 / 20 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [show 2+d-1 = d+1 by omega,forest]
  refine (Nat.mul_le_mul_left _ (bill_many _ (b := 2^(d+1+2)*(d+2)*w 1) (fun a => ?_))).trans ?_
  · rw [bill_bracket]
    change 2*(w 1 + bill _ _) ≤ _
    refine (Nat.mul_le_mul_left _ (Nat.add_le_add_left (forest_bound _ _ d 1 _ (by decide)) _)).trans ?_
    have p := Nat.mul_le_mul_right (w 1) (Nat.one_le_pow (d+2) 2 (by decide))
    rw [show d+1+2 = d+2+1 by omega,pow_succ _ (d+2)]
    nlinarith only [p]
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 20)).mpr
    have hp := Nat.div_mul_le_self (w 0) (allowance (2+d) * w 1)
    rw [fan,ite_eq_left rfl]
    refine le_trans ?_ hp
    rw [allowance,show 2+d+12 = d+1+2+11 by omega,pow_add _ (d+1+2) 11,add_comm 2 d]
    ring_nf
    gcongr <;> norm_num

/-! Exactly twelve bands: six slots on the row side, four controls and
the two padded column intervals on the other side. -/

def gate (j : ℕ) (f : Fin 16 → G) : Slot := ⟨.ctl j,f⟩
def rowBit (h j : ℕ) : Slot := ⟨.row j,fun (b : Bool) => if b then A h else 1⟩
def switch (h j : ℕ) (L : List Slot) :=
  [gate j (left h)] ++ L ++ [gate j tap] ++ rev L ++ [(gate j tap).flip] ++
    [(gate j (left h)).flip]

def band (w : ℕ → ℕ) (L : List Slot) :=
  L ++ List.replicate (w 0 / 20 - bill w L) (const 1)
def cell (h : ℕ) (w : ℕ → ℕ) (j : ℕ) :=
  switch h j [rowBit h j] ++ switch h j (band w (forest h w (h-1) 0 j))
def script (g : G) (k h : ℕ) (w : ℕ → ℕ) :=
  [const g] ++ (List.finRange k).flatMap (fun j => cell h w j.val)

def act (h : ℕ) (j : Fin 16) (r y : Bool) := if r = y then (1 : G) else emit h j
def output (h : ℕ) (w : ℕ → ℕ) (x : Data) := reduced h w x (h-1) 0
def compressed (h k : ℕ) (w : ℕ → ℕ) (x : Data) : Fin k → G :=
  fun j => act h (x.ctl j.val) (x.row j.val) (output h w x j.val)

theorem switch_value (x : Data) (h j : ℕ) (L : List Slot) (b : Bool)
    (e : value x L = if b then A h else 1) :
    value x (switch h j L) = if b then emit h (x.ctl j) else 1 := by
  simp only [switch,value_append,value_one,value_rev,e]
  change left h (x.ctl j) * _ * tap (x.ctl j) * _ * (tap (x.ctl j))⁻¹ *
    (left h (x.ctl j))⁻¹ = _
  cases b <;> simp [emit,mul_assoc]

theorem cell_value (x : Data) (hh : 2 ≤ h) (w : ℕ → ℕ) (j : ℕ) :
    value x (cell h w j) = act h (x.ctl j) (x.row j) (output h w x j) := by
  have e : value x (band w (forest h w (h-1) 0 j)) =
      if output h w x j then A h else 1 := by
    rw [band,value_append,forest_value,Nat.sub_add_cancel (by omega : 1 ≤ h)]
    simp [value,const,Slot.eval,output]
    rfl
  rw [cell,value_append,switch_value x h j _ (x.row j) (value_one ..),switch_value _ _ _ _ _ e]
  unfold act
  cases x.row j <;> cases output h w x j <;> simp [emit_sq]

theorem script_value (g : G) (k : ℕ) (x : Data) (hh : 2 ≤ h) (w : ℕ → ℕ) :
    value x (script g k h w) = g * (List.ofFn (compressed h k w x)).prod := by
  rw [script,value_append,value_one]
  change g * value x _ = _
  rw [value,List.map_flatMap,prod_flatMap']
  change g * ((List.finRange k).map (fun j => value x (cell h w j.val))).prod = _
  simp_rw [cell_value x hh]
  simp [List.finRange,Function.comp_def]
  rfl

lemma switch_bill (h j : ℕ) (w : ℕ → ℕ) (L : List Slot) :
    bill w (switch h j L) = 4*(w 0/20) + 2*bill w L := by
  simp only [switch,bill_append,bill_one,bill_rev,Slot.flip,Slot.width,gate]
  ring

theorem cell_bill (hh : 2 ≤ h) (w : ℕ → ℕ) (j : ℕ) :
    bill w (cell h w j) = 12*(w 0/20) := by
  have pad : ∀ L : List Slot, bill w (band w L) = bill w L + (w 0/20 - bill w L) := by
    intro L
    rw [band,bill_append]
    simp [bill,const,Slot.width]
  rw [cell,bill_append,switch_bill,switch_bill,pad,bill_one]
  have : (rowBit h j).width w = w 0 / 20 := rfl
  have := column_bound hh w j
  omega

def Ready (w : ℕ → ℕ) (L : List Slot) := ∀ s ∈ L, 0 < s.width w
lemma ready_rev {L : List Slot} (e : Ready w L) : Ready w (rev L) := by
  intro s hs
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
  exact e a ha

lemma ready_forest (shape : Fits (allowance h) h w) (d i j : ℕ) (hi : i+d < h) :
    Ready w (forest h w d i j) := by
  induction d generalizing i j with
  | zero =>
    intro s hs
    rw [forest] at hs
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hs
    simp only [leaf,bracket,rev,List.map_cons,List.map_nil,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> exact Nat.zero_lt_one
  | succ d ih =>
    intro s hs
    rw [forest] at hs
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hs
    have e := ih (i+1) (j * fan h w i + a.val) (by omega)
    simp only [bracket,List.mem_append,List.mem_singleton] at ha
    rcases ha with ((rfl|u)|rfl)|u
    · exact shape.pos (i+1) (by omega)
    · exact e _ u
    · exact shape.pos (i+1) (by omega)
    · exact ready_rev e _ u

lemma ready_switch (h j : ℕ) (wide : 40 ≤ w 0) {L : List Slot} (ok : Ready w L) :
    Ready w (switch h j L) := by
  intro s hs
  have b : 0 < w 0 / 20 := by omega
  simp only [switch,List.mem_append,List.mem_singleton] at hs
  rcases hs with ((((rfl|u)|rfl)|u)|rfl)|rfl
  exacts [b,ok _ u,b,ready_rev ok _ u,b,b]

/-- Choose once, independently of the data, shifts, and compensator choices. -/
theorem physical (g : G) (U : Finset (Fin n)) (d : Fin n → ℕ)
    (hh : 2 ≤ h) (shape : Fits (allowance h) h w)
    (wide : 40 ≤ w 0) (fits : w 0 ≤ n) (stock : 249*n ≤ 250*U.card) :
    Nonempty (Packed U d w (script g (n/w 0) h w)) := by
  apply install
  · intro s hs
    simp only [script,List.mem_append,List.mem_singleton] at hs
    rcases hs with rfl|hs
    · exact Nat.zero_lt_one
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hs
    rcases List.mem_append.mp hj with hr|hc
    · apply ready_switch h j.val wide _ s hr
      intro a ha
      rw [List.mem_singleton.mp ha]
      change 0 < w 0 / 20
      omega
    · apply ready_switch h j.val wide _ s hc
      intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact ready_forest shape (h-1) 0 _ (by omega) _ ha
      · rw [(List.mem_replicate.mp ha).2]; exact Nat.zero_lt_one
  · rw [script,bill_append,bill_one]
    exact (Nat.add_le_add_left (bill_many _ (fun a => (cell_bill hh w a.val).le)) 1).trans
      (cell_space wide fits stock).1

theorem physical_readout {U : Finset (Fin n)} {d : Fin n → ℕ} {g : G}
    (p : Packed U d w (script g k h w)) (hh : 2 ≤ h) (x : Data) :
    (List.ofFn (p.raw x)).prod = g * (List.ofFn (compressed h k w x)).prod :=
  (p.readout x).trans (script_value g k x hh w)

/-! The actual sets of roots for contact accounting and the two sides of
the final split.  A base pair is not charged as a protected owner. -/

def Port.owner : Port → Option ℕ
  | .fixed | .base .. => none
  | .row _ | .ctl _ => some 0
  | .inner i _ => some (i+1)

namespace Packed
variable {U : Finset (Fin n)} {d : Fin n → ℕ} {L : List Slot} (p : Packed U d w L)

def roots (i : ℕ) := p.chosen.filter fun a => (p.code a).port.owner = some i

lemma roots_bill (i : ℕ) (budget : ∑ a ∈ U, d a ≤ W) (wide : 40 ≤ w 0) :
    (∑ a ∈ p.roots i, d a) * w i ≤ 40*W := by
  apply p.owner_bill _ (filter_subset _ _) _ _ _ budget
  intro a ha
  have e := (mem_filter.mp ha).2
  unfold Slot.width
  cases e' : (p.code a).port <;> simp [Port.owner,e'] at e <;> subst i <;> dsimp <;> omega

variable {V : Type*} [DecidableEq V] {C M : ℕ} (G₀ : Wiring V W) (site : Fin n ↪ V)
  (q : Packed U (fun a => pins G₀.src (site a)) w L)
include q in
theorem owner_hits {D₀ : Finset V} {t s : ℕ} (i : ℕ) (wide : 40 ≤ w 0)
    (safe : ∀ a ∈ U, site a ∉ D₀) (spec : G₀.Spec C M 2 t s (w i) D₀) :
    ∃ S : Finset V, S.card * (w i)^C ≤ 2*W ∧
      (G₀.reach t S ((q.roots i).map site)).card * s^2 ≤ t * (40*W + (t-1)/2*(2*W)) := by
  obtain ⟨_,_,S,stop,hits⟩ := spec
  refine ⟨S,stop,?_⟩
  have free : Disjoint ((q.roots i).map site) D₀ := by
    refine disjoint_left.mpr fun a ha => ?_
    obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
    exact safe b (q.kept (mem_filter.mp hb).1)
  have budget := pins_le G₀.src (U.map site)
  rw [sum_map] at budget
  exact (hits _ free).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (by rw [sum_map]; exact q.roots_bill i budget wide) _))

theorem separate (a : Fin n) (x y : Data) :
    (a ∈ p.roots 0 → x.row = y.row ∧ x.ctl = y.ctl) →
    (a ∉ p.roots 0 → x.inner = y.inner ∧ x.pair = y.pair) → p.raw x a = p.raw y a := by
  intro outer inner
  by_cases mem : a ∈ p.chosen
  · simp only [raw,mem,ite_true,Slot.eval]
    apply congrArg (p.code a).read
    by_cases active : (p.code a).port.owner = some 0
    · obtain ⟨r,c⟩ := outer (mem_filter.mpr ⟨mem,active⟩)
      cases e : (p.code a).port <;> simp [Port.arg,r,c,Port.owner,e] at active ⊢ <;> rfl
    · obtain ⟨u,v⟩ := inner (fun ha => active (mem_filter.mp ha).2)
      cases e : (p.code a).port <;> simp [Port.arg,u,v,Port.owner,e] at active ⊢ <;> rfl
  · simp [raw,mem]

end Packed

/-! One itinerary for all shifts and both polarities. The logical program
does not mention either input. Its physical extension may depend on the row. -/
variable {a : ℕ}
abbrev Setting (a : ℕ) := Bits a × Bool
structure Chip (a : ℕ) where
  r : Bits a → Bool
  y : Bits a → Bool
  p : Setting a → Fin 16

def Chip.read (h : ℕ) (x y : Bits a) (s : Setting a) (u : Chip a) :=
  act h (u.p s) (u.r x) (u.y y)

def run (h : ℕ) (x y : Bits a) (s : Setting a) (L : List (Chip a)) :=
  (L.map (Chip.read h x y s)).prod

@[simp] lemma run_append (h : ℕ) (x y : Bits a) (s : Setting a) (L R : List (Chip a)) :
    run h x y s (L ++ R) = run h x y s L * run h x y s R := by simp [run]

@[simp] lemma run_reverse (h : ℕ) (x y : Bits a) (s : Setting a) (L : List (Chip a)) :
    run h x y s L.reverse = (run h x y s L)⁻¹ := by
  induction L with
  | nil => simp [run]
  | cons u L ih =>
    have sq : u.read h x y s * u.read h x y s = 1 := by
      unfold Chip.read act; split <;> simp [emit_sq]
    rw [List.reverse_cons,run_append,ih]
    simp [run,inv_eq_of_mul_eq_one_right sq]

def variant (j : Fin a) (p : Bool → Fin 16) (b : Bool) : Chip a :=
  ⟨fun x => x j,fun y => !(y j ^^ b),fun s => if s.1 j = b then p s.2 else 0⟩

lemma variant_pair (h : ℕ) (x y : Bits a) (s : Setting a) (j : Fin a) (p : Bool → Fin 16) :
    run h x y s [variant j p false,variant j p true] =
      if x j = (y j ^^ s.1 j) then emit h (p s.2) else 1 := by
  simp only [run,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Chip.read,act,variant]
  cases x j <;> cases y j <;> cases s.1 j <;> simp [emit_off]

def fixed (p : Setting a → Fin 16) : Chip a := ⟨fun _ => true,fun _ => false,p⟩
def Five (c : G) := (c : Perm (Fin 5)).cycleType = {5}
def Literal (x y : Bits a) (s : Setting a) (i : ℕ) : Prop :=
  ∀ j : Fin a, j.val = i → x j = (y j ^^ s.1 j)

open Classical in
lemma single_read (h i : ℕ) (c : Bool → G) (hc : ∀ b, Five (c b)) :
    ∃ L : List (Chip a), L.length ≤ 4 ∧ ∀ (x y : Bits a) s,
      run h x y s L = if Literal x y s i then c s.2 else 1 := by
  choose p q eq using fun b => cycle_cells h _ (hc b)
  by_cases hi : i < a
  · let j : Fin a := ⟨i,hi⟩
    refine ⟨[variant j p false,variant j p true] ++ [variant j q false,variant j q true],
      le_rfl,fun x y s => ?_⟩
    have e : Literal x y s i ↔ x j = (y j ^^ s.1 j) :=
      ⟨fun t => t j rfl,fun t k hk => by rw [show k = j from Fin.ext hk]; exact t⟩
    rw [run_append,variant_pair,variant_pair,if_congr e rfl rfl]
    split <;> simp [eq]
  · refine ⟨[fixed (fun s => p s.2),fixed (fun s => q s.2)],by simp,fun x y s => ?_⟩
    have e : Literal x y s i := fun j hj => False.elim (hi (hj ▸ j.isLt))
    simp [e,run,fixed,Chip.read,act,eq]

lemma five_comm (c : G) (hc : Five c) :
    ∃ u v : G, Five u ∧ Five v ∧ u*v*u⁻¹*v⁻¹ = c := by
  obtain ⟨u,hu,v,hv,e⟩ := goodClass_A5.comm c hc
  exact ⟨v*u*v⁻¹,u,goodClass_A5.conj_mem u hu v,hu,e⟩

open Classical in
theorem balanced (h d j : ℕ) (c : Bool → G) (hc : ∀ b, Five (c b)) :
    ∃ L : List (Chip a), L.length ≤ 4*(2^d)^2 ∧ ∀ (x y : Bits a) s,
      run h x y s L = if ∀ i, j ≤ i → i < j+2^d → Literal x y s i then c s.2 else 1 := by
  induction d generalizing j c with
  | zero =>
    obtain ⟨L,b,ok⟩ := single_read (a := a) h j c hc
    refine ⟨L,b,fun x y s => ?_⟩
    have e : (∀ i, j ≤ i → i < j+2^0 → Literal x y s i) ↔ Literal x y s j :=
      ⟨fun r => r j le_rfl (by simp),fun r i lo up => by rw [show i = j by omega]; exact r⟩
    rw [ok,if_congr e rfl rfl]
  | succ d ih =>
    choose u v hu hv eq using fun b => five_comm (c b) (hc b)
    obtain ⟨L,bL,eL⟩ := ih j u hu
    obtain ⟨R,bR,eR⟩ := ih (j+2^d) v hv
    refine ⟨L ++ R ++ L.reverse ++ R.reverse,?_,fun x y s => ?_⟩
    · simp only [List.length_append,List.length_reverse,pow_succ 2 d]
      nlinarith only [bL,bR]
    · have e : (∀ i, j ≤ i → i < j+2^(d+1) → Literal x y s i) ↔
          (∀ i, j ≤ i → i < j+2^d → Literal x y s i) ∧
          (∀ i, j+2^d ≤ i → i < j+2^d+2^d → Literal x y s i) := by
        rw [pow_succ]
        exact ⟨fun t => ⟨fun i lo hi => t i lo (by omega),fun i lo hi => t i (by omega) (by omega)⟩,
          fun t i lo hi => if e : i < j+2^d then t.1 i lo e else t.2 i (by omega) (by omega)⟩
      rw [run_append,run_append,run_append,run_reverse,run_reverse,eL,eR,if_congr e rfl rfl]
      split <;> split
      · rename_i t u
        rw [ite_eq_left (And.intro t u),eq]
      · rename_i _ t
        rw [ite_eq_right (fun h => t h.2)]; simp
      · rename_i t _
        rw [ite_eq_right (fun h => t h.1)]; simp
      · rename_i t _
        rw [ite_eq_right (fun h => t h.1)]; simp

def Match (x y : Bits a) (s : Setting a) := ∀ j, x j = (y j ^^ s.1 j)

open Classical in
theorem itinerary (h : ℕ) (ha : 0 < a) (c : G) (hc : Five c) :
    ∃ L : List (Chip a), L.length ≤ 16*a^2+2 ∧ ∀ (x y : Bits a) s,
      run h x y s L = if Match x y s then (if s.2 then 1 else c) else (if s.2 then c else 1) := by
  let d := Nat.clog 2 a
  have lo := Nat.le_pow_clog (by decide : 1 < 2) a
  have hi : 2^d ≤ 2*a := by
    by_cases e : a = 1
    · simp [d,e]
    have le := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < a)
    have dp : 0 < d := by
      by_contra! hl
      rw [show Nat.clog 2 a = 0 by exact Nat.eq_zero_of_le_zero hl,pow_zero] at lo
      omega
    rw [← Nat.sub_add_cancel dp, pow_succ]
    exact (Nat.mul_le_mul_right _ le.le).trans_eq (mul_comm ..)
  let C : Bool → G := fun b => if b then c⁻¹ else c
  have ok : ∀ b, Five (C b) := by
    intro b; unfold C; split
    · exact goodClass_A5.inv_mem _ hc
    · exact hc
  obtain ⟨L,b,e⟩ := balanced (a := a) h d 0 C ok
  obtain ⟨p,q,pq⟩ := cycle_cells h c hc
  let front : List (Chip a) := [fixed (fun s => if s.2 then p else 0),
    fixed (fun s => if s.2 then q else 0)]
  refine ⟨front ++ L,?_,fun x y s => ?_⟩
  · rw [List.length_append,show front.length = 2 from rfl]
    nlinarith only [b,Nat.pow_le_pow_left hi 2]
  · have eq : (∀ i, 0 ≤ i → i < 0+2^d → Literal x y s i) ↔ Match x y s :=
      ⟨fun t j => t j.val (by omega) (by have : a ≤ 2^d := lo; omega) j rfl,
       fun t _ _ _ j _ => t j⟩
    rw [run_append,e,if_congr eq rfl rfl]
    cases es : s.2 <;> split <;> simp [front,run,Chip.read,fixed,act,emit_off,pq,C,es]

/-- Integer form of the room for `a = floor(n^(.49))`. -/
theorem itinerary_room {r : ℕ} (large : 2304 ≤ r) (stock : r^100 < n)
    (ha : 0 < a) (size : a^100 ≤ n^49) :
    16*a^2+2 ≤ ((n/r)/32+1)/4+1 := by
  have hpow : (2304*a^2*r)^100 ≤ n^100 := by
    calc
      _ = 2304^100 * (a^100)^2 * r^100 := by rw [mul_pow,mul_pow,← pow_mul,← pow_mul,
        mul_comm 2 100]
      _ ≤ n*(n^49)^2*n := Nat.mul_le_mul
        (Nat.mul_le_mul ((Nat.pow_le_pow_left large _).trans stock.le)
          (Nat.pow_le_pow_left size _)) stock.le
      _ = _ := by ring
  have fit : 2304*a^2 ≤ n/r := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr
    (le_of_not_gt fun e => (Nat.pow_lt_pow_left e (by decide : 100 ≠ 0)).not_ge hpow)
  have : 0 < a^2 := by positivity
  omega

def feed (r : Bits k) (p : Bank.Program k) (x : Data) : Data :=
  {x with row := fun i => if h : i < k then r ⟨i,h⟩ else false
          ctl := fun i => if h : i < k then p ⟨i,h⟩ else 0}

lemma feed_output (r : Bits k) (p : Bank.Program k) (x : Data) (d i : ℕ) :
    reduced h w (feed r p x) d i = reduced h w x d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => rw [reduced,reduced,ih]; rfl

lemma compressed_feed (r : Bits k) (p : Bank.Program k) (x : Data) (j : Fin k) :
    compressed h k w (feed r p x) j = act h (p j) (r j) (output h w x j.val) := by
  unfold compressed output
  rw [feed_output]
  simp [feed]

theorem play {T : Type} {m : ℕ} (B : Bank m k T) (o : Bank.Outer m k)
    (t : Bits m) (S J : Finset (Fin k)) (sub : J ⊆ S) (Γ : Finset (Bits k))
    (sh : ShattersB Γ J) (attain : ∀ r ∈ Γ, ∃ u ∈ B.live t ∅, B.output u = r)
    (ext : ∀ r ∈ Γ, ∀ pat : Bank.Program k, ∃ p : Bank.Program k, (∀ i ∈ S, p i = pat i) ∧
      ∀ u ∈ B.live t ∅, ∀ i, t i = B.protocol o u r p i (past t i))
    (pin : ∀ r ∈ Γ, ∀ v ∈ Γ, ∀ i ∉ S, r i = v i)
    (col : T → Data) (observe : ∀ u ∈ B.raw, truncate k (output h w (col u)) = B.output u)
    (L : List (Chip a)) (space : L.length ≤ J.card) :
    ∃ (r : Bits a → Bits k) (p : Bits a → Setting a → Bank.Program k) (u : Bits a → T),
      (∀ y, u y ∈ B.live t ∅) ∧
      (∀ x s y i, t i = B.protocol o (u y) (r x) (p x s) i (past t i)) ∧
      ∀ x y s, (List.ofFn (compressed h k w (feed (r x) (p x s) (col (u y))))).prod =
        run h x y s L := by
  obtain ⟨I,ij,sz⟩ := exists_subset_card_eq space
  let f := I.orderEmbOfFin sz
  have loc (i) : f i ∈ I := I.orderEmbOfFin_mem sz i
  let R := fun x => Function.extend f (fun j => (L.get j).r x) (fun _ => false)
  let Y := fun y => Function.extend f (fun j => (L.get j).y y) (fun _ => false)
  let P := fun s => Function.extend f (fun j => (L.get j).p s) (fun _ => 0)
  choose r mr er using fun x => sh (R x)
  choose v mv ev using fun y => sh (Y y)
  choose u mu eu using fun y => attain _ (mv y)
  choose p ep ok using fun x s => ext _ (mr x) (P s)
  refine ⟨r,p,u,mu,fun x s y => ok x s _ (mu y),fun x y s => ?_⟩
  let val := compressed h k w (feed (r x) (p x s) (col (u y)))
  have e (i : Fin k) : val i = act h (p x s i) (r x i) (v y i) := by
    have obs := congrFun ((observe _ (mem_filter.mp (mu y)).1).trans (eu y)) i
    exact (compressed_feed ..).trans (congrArg (act h (p x s i) (r x i)) obs)
  have outside (i : Fin k) (hi : i ∉ I) : val i = 1 := by
    rw [e,act]
    by_cases si : i ∈ S
    · have notmem : ¬∃ j, f j = i := by rintro ⟨j,rfl⟩; exact hi (loc _)
      rw [ep _ _ i si,show P s i = 0 from Function.extend_apply' _ _ _ notmem,emit_off]
      simp
    · exact ite_eq_left (pin _ (mr x) _ (mv y) _ si)
  have atsite (j : Fin L.length) : val (f j) = (L.get j).read h x y s := by
    have mem := ij (loc j)
    rw [e,ep _ _ _ (sub mem),er _ _ mem,ev _ _ mem]
    unfold P R Y
    rw [f.injective.extend_apply,f.injective.extend_apply,f.injective.extend_apply]
    rfl
  rw [squeeze I _ outside,← listMap_orderEmbOfFin_finRange I sz,List.map_map]
  change ((List.finRange L.length).map (fun i => val (f i))).prod = _
  simp_rw [atsite]
  change ((List.finRange L.length).map (Chip.read h x y s ∘ L.get)).prod = _
  rw [← List.map_map,List.map_get_finRange]
  rfl

open Classical in
/-- The physical and compressed products for an entire released family.
The column witness does not depend on the row or the setting. The row program
may depend on the row and the setting but not on the column. -/
theorem released_readout {T : Type} {m nodes loss : ℕ} {U : Finset (Fin n)} {d : Fin n → ℕ}
    {g : G} (q : Packed U d w (script g k h w)) (hh : 2 ≤ h)
    (B : Bank m k T) (o : Bank.Outer m k) (col : T → Data)
    (observe : ∀ u ∈ B.raw, truncate k (output h w (col u)) = B.output u)
    (built : Bank.Built m B (2*k) nodes loss)
    (room : nodes * 16^k + 2^B.slotsᶜ.card * Bank.price k ((k/32+1)/4) loss < 2^k * 16^k)
    (ha : 0 < a) (space : 16*a^2+2 ≤ (k/32+1)/4+1) (c : G) (hc : Five c) :
    ∃ (t : Bits m) (r : Bits a → Bits k) (p : Bits a → Setting a → Bank.Program k) (u : Bits a → T),
      (∀ y, u y ∈ B.live t ∅) ∧
      (∀ x s y i, t i = B.protocol o (u y) (r x) (p x s) i (past t i)) ∧
      ∀ x y s, (List.ofFn (q.raw (feed (r x) (p x s) (col (u y))))).prod =
        g * (if Match x y s then (if s.2 then 1 else c) else (if s.2 then c else 1)) := by
  obtain ⟨t,S,_,J,sub,card,Γ,sh,attain,ext,pin⟩ := Bank.nested_release o B built room
  obtain ⟨L,len,e⟩ := itinerary h ha c hc
  obtain ⟨r,p,u,mu,ok,val⟩ := play B o t S J sub Γ sh attain ext pin col observe L
    (len.trans (space.trans_eq card.symm))
  exact ⟨t,r,p,u,mu,ok,fun x y s => by rw [physical_readout q hh,val,e]⟩

/-- Convert a simultaneous graph purge to physical input indices, allowing
other sorts of vertices and arbitrary input numbering. -/
theorem on_wiring {V : Type*} [DecidableEq V] (G₀ : Wiring V W) (site : Fin n ↪ V)
    (D₀ : Finset V) (g : G) (hh : 2 ≤ h) (shape : Fits (allowance h) h w)
    (wide : 40 ≤ w 0) (fits : w 0 ≤ n) (stock : 249*n ≤ 250*(univ.map site \ D₀).card) :
    ∃ U : Finset (Fin n), U.map site = univ.map site \ D₀ ∧ (∀ i ∈ U, site i ∉ D₀) ∧
      Nonempty (Packed U (fun a => pins G₀.src (site a)) w (script g (n/w 0) h w)) := by
  let U := univ.filter (fun i => site i ∉ D₀)
  have eq : U.map site = univ.map site \ D₀ := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
      exact mem_sdiff.mpr ⟨mem_map.mpr ⟨i,mem_univ _,rfl⟩,(mem_filter.mp hi).2⟩
    · intro hv
      obtain ⟨le,ne⟩ := mem_sdiff.mp hv
      obtain ⟨i,hi,rfl⟩ := mem_map.mp le
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,ne⟩,rfl⟩
  rw [← eq,card_map] at stock
  exact ⟨U,eq,fun _ hi => (mem_filter.mp hi).2,physical g U _ hh shape wide fits stock⟩

/-- Explicit increasing injection into the original word. Repeated reads
at different compressed indices always use distinct physical sites. -/
theorem Packed.embedding {U : Finset (Fin n)} {d : Fin n → ℕ} {L : List Slot}
    (p : Packed U d w L) : ∃ e : Fin L.length ↪o Fin n, Set.range e = p.chosen ∧
      ∀ i, e i ∈ U ∧ p.code (e i) = L.get i ∧ ∀ x, p.raw x (e i) = (L.get i).eval x := by
  have sz : p.chosen.card = L.length := by simpa using congrArg List.length p.order
  let e := p.chosen.orderEmbOfFin sz
  have m (i) : e i ∈ p.chosen := p.chosen.orderEmbOfFin_mem sz i
  have eq : (List.finRange L.length).map (p.code ∘ e) = (List.finRange L.length).map L.get := by
    rw [← List.map_map,listMap_orderEmbOfFin_finRange,List.map_get_finRange,p.order]
  have same : p.code ∘ e = L.get := by
    simp only [List.finRange,List.map_ofFn] at eq
    exact List.ofFn_injective eq
  refine ⟨e,p.chosen.range_orderEmbOfFin sz,fun i => ⟨p.kept (m i),congrFun same i,?_⟩⟩
  intro x
  rw [raw,ite_eq_left (m i),show p.code (e i) = L.get i from congrFun same i]

/-- Crossing chosen before either placement or conditioning. -/
theorem crossing (f : G → Bool) (hf : ∃ u v, f u ≠ f v) :
    ∃ g c : G, Five c ∧ f g = false ∧ f (g*c) = true :=
  exists_separating goodClass_A5 f hf false

theorem first_contacts {V : Type*} [DecidableEq V] {U : Finset (Fin n)} {L : List Slot}
    (G₀ : Wiring V W) (site : Fin n ↪ V)
    (q : Packed U (fun a => pins G₀.src (site a)) w L) (i : ℕ) (wide : 40 ≤ w 0) :
    (G₀.nextSet ((q.roots i).map site)).card * w i ≤ 40*W := by
  have budget := pins_le G₀.src (U.map site)
  rw [sum_map] at budget
  refine (Nat.mul_le_mul_right _ (G₀.next_le _)).trans ?_
  rw [sum_map]
  exact q.roots_bill i budget wide

/-- Off on the programmable set is enough: arbitrary compensators elsewhere
are harmless when the two exterior labels agree. -/
theorem disabled {U : Finset (Fin n)} {d : Fin n → ℕ} {g : G}
    (q : Packed U d w (script g k h w)) (hh : 2 ≤ h)
    (S : Finset (Fin k)) (r : Bits k) (p : Bank.Program k) (x : Data)
    (off : ∀ i ∈ S, p i = 0) (pin : ∀ i ∉ S, r i = output h w x i.val) :
    (List.ofFn (q.raw (feed r p x))).prod = g := by
  rw [physical_readout q hh]
  suffices e : compressed h k w (feed r p x) = fun _ => 1 by simp [e]
  funext i
  rw [compressed_feed,act]
  by_cases hi : i ∈ S
  · rw [off _ hi,emit_off]; simp
  · exact ite_eq_left (pin _ hi)

#check disabled
#print axioms disabled
#check first_contacts
#print axioms first_contacts
#check Packed.embedding
#print axioms Packed.embedding
#check crossing
#print axioms crossing
#check on_wiring
#print axioms on_wiring
#check released_readout
#print axioms released_readout
#check itinerary_room
#print axioms itinerary_room
#check itinerary
#print axioms itinerary
#check Packed.owner_hits
#print axioms Packed.owner_hits
#check Packed.separate
#print axioms Packed.separate
#check physical
#print axioms physical
#check physical_readout
#print axioms physical_readout
#check block_label
#print axioms block_label
#check forest_value
#print axioms forest_value
#check column_bound
#print axioms column_bound
#check cycle_cells
#print axioms cycle_cells
#check install
#print axioms install
#check Packed.readout
#print axioms Packed.readout
#check Packed.owner_bill
#print axioms Packed.owner_bill
end
end DepthThree.Sender.Placement
