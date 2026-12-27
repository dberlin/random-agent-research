import SenderSeparation

/-! Serialize the two tapes before invoking nested deletion. Every old position
has two logical coordinates; the second coordinate of a column position is
public zero and has no slot. Thus no column cut or leaf reservation grows. -/
namespace DepthThree.Sender.Chronology
open Finset Nested Pretest Placement First.Frozen Hierarchy Classical
noncomputable section

namespace SplitTape
variable {n k m l loss : ℕ} {S : Finset (Fin n)} {T : Type}

abbrev Key (S : Finset (Fin n)) := Fin n ⊕ ↥S

def old : Key S → Fin n := Sum.elim id Subtype.val

private theorem number {I : Type} [Fintype I] (time : I → Fin n) (size : Fintype.card I = m) :
    ∃ e : I ≃ Fin m, ∀ i j, time i < time j → e i < e j := by
  let f := fun i : I => toLex (time i,Fintype.equivFin I i)
  let : LinearOrder I := LinearOrder.lift' f
    (fun _ _ eq => (Fintype.equivFin I).injective (congrArg (fun z => (ofLex z).2) eq))
  let e := Fintype.orderIsoFinOfCardEq I size
  refine ⟨e.symm.toEquiv,fun i j lt => e.symm.lt_iff_lt.mpr ?_⟩
  change f i < f j
  exact Prod.Lex.left _ _ lt

/-- The first copy is always present. Only outer positions have a second
copy, so a fixed padding bit is never charged as an outer message. -/
private theorem schedule (S : Finset (Fin n)) :
    ∃ e : Key S ≃ Fin (n + S.card), ∀ i j, old i < old j → e i < e j :=
  number old (by simp [Key])

def index (S : Finset (Fin n)) := (schedule S).choose

def first (S : Finset (Fin n)) : Fin n ↪ Fin (n + S.card) :=
  ⟨fun s => index S (.inl s),fun _ _ h => Sum.inl.inj ((index S).injective h)⟩

lemma first_apply (S : Finset (Fin n)) (s : Fin n) :
    first S s = index S (.inl s) := rfl

def left (S : Finset (Fin n)) (t : Bits (n + S.card)) : Bits n := fun s => t (first S s)

def right (S : Finset (Fin n)) (t : Bits (n + S.card)) : Bits n := fun s =>
  if h : s ∈ S then t (index S (.inr ⟨s,h⟩)) else false

/-- The two projections are masked again at the old index. In particular
the control copy cannot use the row bit from its own position. -/
def prior (S : Finset (Fin n)) (restore : Bits n → Bits n → Bits n)
    (s : Fin n) (t : Bits (n + S.card)) :=
  past (restore (past (left S t) s) (past (right S t) s)) s

theorem prior_past (restore : Bits n → Bits n → Bits n) (t : Bits (n + S.card)) (i : Key S) :
    prior S restore (old i) (past t (index S i)) = prior S restore (old i) t := by
  have e (j : Key S) (lt : old j < old i) :
      past t (index S i) (index S j) = t (index S j) :=
    ite_eq_left ((schedule S).choose_spec j i lt)
  unfold prior
  congr 2
  · funext s
    by_cases lt : s < old i
    · simp only [past,ite_eq_left lt]
      exact e (.inl s) lt
    · simp only [past,ite_eq_right lt]
  · funext s
    by_cases lt : s < old i
    · by_cases h : s ∈ S
      · simpa only [past,ite_eq_left lt,right,dite_eq_left h] using e (.inr ⟨s,h⟩) lt
      · simp only [past,right,dite_eq_right h]
    · simp only [past,ite_eq_right lt]

variable (S : Finset (Fin n)) (restore : Bits n → Bits n → Bits n)

def liftReply (f : Reply n) : Reply (n + S.card) := fun i t =>
  match (index S).symm i with
  | .inl s => f s (prior S restore s t)
  | .inr _ => false

def lift (B : Bank n k T) : Bank (n + S.card) k T where
  raw := B.raw
  slots := B.slots.map (first S)
  answer u := liftReply S restore (B.answer u)
  output := B.output

lemma mem_lift (B : Bank n k T) (i : Key S) :
    index S i ∈ (lift S restore B).slots ↔ ∃ s ∈ B.slots, Sum.inl s = i := by
  simp only [lift,mem_map,first_apply,EmbeddingLike.apply_eq_iff_eq]

private lemma lift_join {q : ℕ} {E : Type} (B : Bank n (k*q) T) (D : Bank n (k*q) E)
    (R : Finset (Fin n)) (f : T × E → Reply n) :
    lift S restore (Bank.join (k := k) (q := q) B D R f) =
    Bank.join (k := k) (q := q) (lift S restore B) (lift S restore D) (R.map (first S))
      (fun u => liftReply S restore (f u)) := by
  -- The second copy is always unused by a column, even in the total reply table.
  have eq (p : T × E) (i : Fin (n + S.card)) :
      (lift S restore (Bank.join (k := k) (q := q) B D R f)).answer p i =
      (Bank.join (k := k) (q := q) (lift S restore B) (lift S restore D) (R.map (first S))
        (fun u => liftReply S restore (f u))).answer p i := by
    obtain ⟨a,rfl⟩ := (index S).surjective i
    simp only [Bank.join,mem_lift]
    funext t
    cases a <;> simp [lift,liftReply]
    split_ifs <;> simp only [liftReply,Equiv.symm_apply_apply]
  simp only [lift,Bank.join,map_union] at eq ⊢
  rw [funext fun u => funext (eq u)]

private lemma cost (R : Finset (Fin n)) (l : ℕ) :
    Bank.cost (R.map (first S)) l = Bank.cost R l := by simp [Bank.cost]

/-- All cuts are transported injectively; the node count, slack and fibre
loss of the old construction are retained exactly. -/
theorem built {B : Bank n k T} (h : Bank.Built n B l m loss) :
    Bank.Built (n + S.card) (lift S restore B) l m loss := by
  induction h with
  | input X R f size =>
    rw [← cost S R]
    exact Bank.Built.input X (R.map (first S)) (fun u => liftReply S restore (f u)) size
  | layer R f dis _ _ budget ih jh =>
    rw [lift_join,← cost S R]
    exact Bank.Built.layer _ _ ((disjoint_map _).mpr dis) (by simpa only [card_map] using ih)
      (by simpa only [card_map] using jh) budget

theorem slots (B : Bank n k T) (outer : B.slotsᶜ = S) :
    (lift S restore B).slotsᶜ.card = 2 * S.card := by
  have h := card_compl_add_card B.slots
  rw [outer,Fintype.card_fin] at h
  rw [card_compl,Fintype.card_fin,lift,card_map]
  omega

def rows : Finset (Fin (n + S.card)) := univ.map (first S)

lemma mem_rows (i : Key S) : index S i ∈ rows S ↔ ∃ s, Sum.inl s = i := by
  simp only [rows,mem_map,first_apply,EmbeddingLike.apply_eq_iff_eq,mem_univ,true_and]

def send (f : Reply n) : Reply (n + S.card) := fun i t =>
  let s := old ((index S).symm i)
  f s (prior S restore s t)

lemma sent (f : Reply n) (t : Bits (n + S.card)) (i : Key S) :
    send S restore f (index S i) (past t (index S i)) =
      f (old i) (prior S restore (old i) t) := by
  simp only [send,Equiv.symm_apply_apply,prior_past]

end SplitTape

namespace Stack
variable {n W b M l B ℓ k d a : ℕ} {V : Type*} [DecidableEq V] [Fintype V]
  {A : V → Type*} [∀ v, CommMonoid (A v)]
  {G₀ : Wiring V W} {site : Fin n ↪ V} {P : First G₀ site A}
  {U : Finset (Fin n)} {w : ℕ → ℕ} {L : List Slot}
  {q : Packed U (fun a => pins G₀.src (site a)) w L}
  {R : Finset (Fin M)} {F : P.Frozen q 4 b l B R} (C : Stack F ℓ)

abbrev external := C.slots (.single 0)
abbrev serial := C.length + C.external.card

def rowSend (r : Bits k) : Reply C.serial :=
  SplitTape.send C.external C.restore fun s t =>
    if C.needed s then C.rowReply (feed r (fun _ => 0) First.blank).row s t else false

def controlSend (p : Bank.Program k) : Reply C.serial :=
  SplitTape.send C.external C.restore fun s t =>
    if C.needed s then C.controlReply (feed (fun _ => false) p First.blank).ctl s t else false

def splitOuter : Bank.Outer C.serial k := fun r p i =>
  if i ∈ SplitTape.rows C.external then C.rowSend r i else C.controlSend p i

namespace Columns
variable {C : Stack F ℓ} (Z : Columns C 0 d k)

def splitBank := SplitTape.lift C.external C.restore Z.bank

theorem split_slots : Z.splitBank.slotsᶜ.card = 2 * C.external.card :=
  SplitTape.slots _ _ _ Z.outer_slots

/-- The old joint sender is not used at any outer slot. It is only the
column branch of `Columns.protocol` which supplies the unchanged replies. -/
theorem split_replay (sep : Conflict.Separate G₀ site (C.stops 0) q)
    (t : Bits C.serial) (r : Bits k) (p : Bank.Program k) (u : Z.T) (hu : u ∈ Z.bank.raw)
    (run : ∀ i, t i = Z.splitBank.protocol C.splitOuter u r p i (past t i)) :
    Output.input Z.col r p u ∈ C.doubled (SplitTape.left C.external t) (SplitTape.right C.external t) := by
  apply (C.double_replay sep (Output.input Z.col r p u) (Z.live u hu) _ _).mp
  intro s need
  let i : SplitTape.Key C.external := .inl s
  have a := (run (SplitTape.index C.external i)).symm
  have prim : SplitTape.index C.external i ∈ Z.splitBank.slots ↔ s ∈ Z.bank.slots :=
    mem_map' (SplitTape.first C.external)
  have row : SplitTape.index C.external i ∈ SplitTape.rows C.external :=
    (SplitTape.mem_rows _ _).mpr ⟨s,rfl⟩
  rw [Bank.protocol] at a
  dsimp only
  split
  next outer =>
    have no : s ∉ Z.bank.slots := mem_compl.mp (Z.outer_slots.symm ▸ outer)
    rw [ite_eq_right (mt prim.mp no),splitOuter,ite_eq_left row,rowSend,SplitTape.sent] at a
    have hi : SplitTape.old i = s := rfl
    simp only [hi,ite_eq_left need] at a
    let j : SplitTape.Key C.external := .inr ⟨s,outer⟩
    have b' := (run (SplitTape.index C.external j)).symm
    have outside : SplitTape.index C.external j ∉ Z.splitBank.slots := by
      rw [splitBank,SplitTape.mem_lift]; simp [j]
    have ctl : SplitTape.index C.external j ∉ SplitTape.rows C.external := by
      rw [SplitTape.mem_rows]; simp [j]
    rw [Bank.protocol,ite_eq_right outside,splitOuter,ite_eq_right ctl,controlSend,
      SplitTape.sent] at b'
    have hj : SplitTape.old j = s := rfl
    simp only [hj,ite_eq_left need] at b'
    rw [SplitTape.right,dite_eq_left outer]
    exact ⟨a,b'⟩
  next inner =>
    have yes : s ∈ Z.bank.slots := notMem_compl.mp (by rw [Z.outer_slots]; exact inner)
    rw [ite_eq_left (prim.mpr yes)] at a
    have ans : Z.bank.answer u s = C.answer (Output.input Z.col r p u) s := by
      rw [← Z.protocol,Bank.protocol,ite_eq_left yes]
    have e := SplitTape.prior_past C.restore t i
    change SplitTape.prior _ _ s _ = SplitTape.prior _ _ s _ at e
    simp only [splitBank,SplitTape.lift,SplitTape.liftReply,Equiv.symm_apply_apply,i] at a
    rw [ans,e] at a
    exact a

theorem split_pay : Z.splitBank.slotsᶜ.card ≤ 2 * ((C.stops 0).card * ℓ) := by
  have h := Fintype.card_le_of_injective _ Z.outer_pay.injective
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Fintype.card_coe,Z.outer_slots] at h
  rw [Z.split_slots]
  exact Nat.mul_le_mul_left _ h

/-- Selection and compensation on the actual pair of tapes. The same
program extends the pattern simultaneously for every row and every column. -/
theorem split_release {nodes loss : ℕ} (sep : Conflict.Separate G₀ site (C.stops 0) q)
    (built : Bank.Built C.length Z.bank (2*k) nodes loss) (positive : 1 ≤ loss)
    (few : 4 * nodes ≤ 2 ^ k) (bits : 4 * 2 ^ (2 * C.external.card) * loss ≤ 2 ^ (k / 256)) :
    ∃ (t u : Bits C.length) (X : Finset Z.T) (S : Finset (Fin k)),
      X ⊆ Z.bank.raw ∧ S.card = k / 32 + 1 ∧
      ∃ J ⊆ S, J.card = S.card / 4 + 1 ∧ ∃ Γ : Finset (Bits k), ShattersB Γ J ∧
        (∀ r ∈ Γ, ∃ z ∈ X, Z.bank.output z = r) ∧
        (∀ pat : Bank.Program k, ∃ p : Bank.Program k, (∀ i ∈ S, p i = pat i) ∧
          ∀ r ∈ Γ, ∀ z ∈ X, Output.input Z.col r p z ∈ C.doubled t u) ∧
        ∀ v ∈ Γ, ∀ w ∈ Γ, ∀ i ∉ S, v i = w i := by
  have paid : Bank.Built C.serial Z.splitBank (2*k) nodes loss :=
    SplitTape.built C.external C.restore built
  obtain ⟨t,S,sz,J,sub,len,Γ,sh,attain,ext,pin⟩ := Bank.separate_release Z.splitBank
    paid positive few (by rw [Z.split_slots]; exact bits)
    (SplitTape.rows C.external) C.rowSend C.controlSend
  refine ⟨SplitTape.left C.external t,SplitTape.right C.external t,
    Z.splitBank.live t ∅,S,filter_subset _ _,sz,J,sub,len,Γ,sh,attain,?_,pin⟩
  intro pat
  obtain ⟨p,hp,run⟩ := ext pat
  exact ⟨p,hp,fun r hr z hz => Z.split_replay sep t r p z (mem_filter.mp hz).1 (run r hr z hz)⟩

end Columns

/-- Before the final layer the restored history suffices. At the final
layer use the lower packets directly, without requiring a terminal win. -/
theorem doubled_all (t u : Bits C.length) (j : ℕ) (hj : j < 4) (v : V) :
    (∀ x ∈ C.doubled t u, ∀ y ∈ C.doubled t u, owns 0 x y →
      C.eval (q.raw (F.input x)) j v = C.eval (q.raw (F.input y)) j v) ∨
    (∀ x ∈ C.doubled t u, ∀ y ∈ C.doubled t u, suffix owns pairEq 1 x y →
      C.eval (q.raw (F.input x)) j v = C.eval (q.raw (F.input y)) j v) := by
  by_cases last : j = 3
  · subst j; exact C.doubled_split t u v
  simp only [C.actual]
  let h := C.restore t u
  have sub : C.doubled t u ⊆ C.history h (j+1) :=
    (C.doubled_history t u).trans (C.earlier h (by omega))
  let a := (C.stage j).status (4-1-j) C.stop v
  have ok (x : Bits b × Data) (hx : x ∈ C.doubled t u)
      (y : Bits b × Data) (hy : y ∈ C.doubled t u)
      (eq : Layer.needs (4-1-j) owns pairEq x y a) :
      (C.stage j).eval v x = (C.stage j).eval v y :=
    (C.stage j).stable _ C.stop owns pairEq (C.locality h j hj v)
      (C.earlier h (Nat.le_succ j) (sub hx)) (C.earlier h (Nat.le_succ j) (sub hy))
      (C.sent h j hj x (sub hx) y (sub hy)) eq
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

/-- The seven-node construction leaves room for both outer encodings,
without changing the original bound on stops or doubling the fibre loss. -/
theorem split_budget {loss : ℕ} (bill : C.external.card ≤ k / 4096)
    (large : 8192 ≤ k) (cap : loss ≤ 2 ^ (4 * (k / 4096))) :
    4 * 7 ≤ 2 ^ k ∧ 4 * 2 ^ (2 * C.external.card) * loss ≤ 2 ^ (k / 256) := by
  refine ⟨le_trans (by omega : 4 * 7 ≤ k) Nat.lt_two_pow_self.le,
    (Nat.mul_le_mul_left _ cap).trans ?_⟩
  change 2^2 * 2^(2 * C.external.card) * 2^(4 * (k / 4096)) ≤ _
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

section Release
variable {g : G} {pack : Packed U (fun a => pins G₀.src (site a)) w (script g k 4 w)}
  {frozen : P.Frozen pack 4 b l B R} (D : Stack frozen ℓ)

/-- Choose the extension of the program pattern *once per setting*, even
outside the programmed subset. All the resulting physical inputs belong to
one doubled cylinder. -/
theorem split_play (sep : Conflict.Separate G₀ site (D.stops 0) pack)
    (size : leaves 4 w 3 0 k = b) (fund : D.Funded 3 0 k (2*k))
    (bill : D.external.card ≤ k / 4096) (large : 8192 ≤ k)
    (chips : List (Chip a)) (space : chips.length ≤ (k/32+1)/4+1) :
    ∃ (t u : Bits D.length) (r : Bits a → Bits k) (p : Setting a → Bank.Program k)
      (col : Bits a → Bits b × Data),
      (∀ x y s, Output.input col (r x) (p s) y ∈ D.doubled t u) ∧
      ∀ x y s, (List.ofFn (pack.raw (feed (r x) (p s) (frozen.input (col y))))).prod =
        g * run 4 x y s chips := by
  let Z := D.assemble 0 3 k rfl size
  have pay : Paid Z.bank (2*k) 7 4096 := D.paid rfl size fund
  obtain ⟨loss,built,pos,cap⟩ := pay
  obtain ⟨few,bits⟩ := D.split_budget bill large cap
  obtain ⟨t,u,X,S,raw,sz,J,sub,len,Γ,sh,attain,ext,pin⟩ :=
    Z.split_release sep built pos few bits
  rw [sz] at len
  obtain ⟨I,ij,card⟩ := exists_subset_card_eq (space.trans_eq len.symm)
  let f := I.orderEmbOfFin card
  have loc (i) : f i ∈ I := I.orderEmbOfFin_mem card i
  let rows := fun x => Function.extend f (fun j => (chips.get j).r x) (fun _ => false)
  let cols := fun y => Function.extend f (fun j => (chips.get j).y y) (fun _ => false)
  let pat := fun s => Function.extend f (fun j => (chips.get j).p s) (fun _ => 0)
  choose r mr er using fun x => sh (rows x)
  choose v mv ev using fun y => sh (cols y)
  choose z mz ez using fun y => attain _ (mv y)
  choose p ep ok using fun s => ext (pat s)
  refine ⟨t,u,r,p,fun y => Z.col (z y),fun x y s => ok s _ (mr x) _ (mz y),fun x y s => ?_⟩
  rw [physical_readout pack (by decide)]
  apply congrArg (g * ·)
  let val := compressed 4 k w (feed (r x) (p s) (frozen.input (Z.col (z y))))
  have e (i : Fin k) : val i = act 4 (p s i) (r x i) (v y i) := by
    have obs := congrFun ((Z.observe _ (raw (mz y))).trans (ez y)) i
    exact (compressed_feed ..).trans (congrArg (act 4 (p s i) (r x i)) obs)
  have outside (i : Fin k) (hi : i ∉ I) : val i = 1 := by
    rw [e,act]
    by_cases si : i ∈ S
    · have notmem : ¬∃ j, f j = i := by rintro ⟨j,rfl⟩; exact hi (loc _)
      rw [ep _ i si,show pat s i = 0 from Function.extend_apply' _ _ _ notmem,emit_off]
      simp
    · exact ite_eq_left (pin _ (mr x) _ (mv y) _ si)
  have atsite (j : Fin chips.length) : val (f j) = (chips.get j).read 4 x y s := by
    have mem := ij (loc j)
    rw [e,ep _ _ (sub mem),er _ _ mem,ev _ _ mem]
    unfold pat rows cols
    rw [f.injective.extend_apply,f.injective.extend_apply,f.injective.extend_apply]
    rfl
  rw [squeeze I _ outside,← listMap_orderEmbOfFin_finRange I card,List.map_map]
  change ((List.finRange chips.length).map (fun i => val (f i))).prod = _
  simp_rw [atsite]
  change ((List.finRange chips.length).map (Chip.read 4 x y s ∘ chips.get)).prod = _
  rw [← List.map_map,List.map_get_finRange]
  rfl

/-- The complete physical readout and simultaneous one-sidedness. Neither
the compensating program nor the column witness is allowed to depend on x. -/
theorem split_funded_release (sep : Conflict.Separate G₀ site (D.stops 0) pack)
    (size : leaves 4 w 3 0 k = b) (fund : D.Funded 3 0 k (2*k))
    (bill : D.external.card ≤ k / 4096) (large : 8192 ≤ k)
    (ha : 0 < a) (space : 16*a^2+2 ≤ (k/32+1)/4+1) (c : G) (hc : Five c) :
    ∃ (r : Bits a → Bits k) (p : Setting a → Bank.Program k) (col : Bits a → Data),
      let word := fun x y s => pack.raw (feed (r x) (p s) (col y))
      (∀ x y s, (List.ofFn (word x y s)).prod =
        g * (if Match x y s then (if s.2 then 1 else c) else (if s.2 then c else 1))) ∧
      ∀ j < 4, ∀ v,
        (∀ x s y y', D.eval (word x y s) j v = D.eval (word x y' s) j v) ∨
        (∀ y x s x' s', D.eval (word x y s) j v = D.eval (word x' y s') j v) := by
  obtain ⟨chips,len,word⟩ := itinerary 4 ha c hc
  obtain ⟨t,u,r,p,col,live,val⟩ := D.split_play sep size fund bill large chips (len.trans space)
  refine ⟨r,p,fun y => frozen.input (col y),fun x y s => by rw [val,word],fun j hj v => ?_⟩
  rcases D.doubled_all t u j hj v with row | column
  · exact .inl fun x s y y' => row _ (live x y s) _ (live x y' s) ⟨rfl,rfl⟩
  right
  intro y x s x' s'
  refine column _ (live x y s) _ (live x' y s') ⟨rfl,?_⟩
  rintro (_|i) hi
  · omega
  · rfl

end Release
end Stack

namespace Funding.Layers
variable {n W a k c ℓ m : ℕ} {V : Type*} {A : V → Type*}
  {G₀ : Wiring V W} {site : Fin n ↪ V} {P : First G₀ site A}

/-- In particular the control slots outside the programmed set cannot
hide any dependence on the row address. Each physical letter depends on
only one of the three arguments, with a public choice of argument. -/
theorem raw_sides {U : Finset (Fin n)} {d : Fin n → ℕ} {w : ℕ → ℕ} {L : List Slot}
    (q : Packed U d w L) (r : Bits a → Bits k) (p : Setting a → Bank.Program k)
    (col : Bits a → Data) :
    let word := fun x y s => q.raw (feed (r x) (p s) (col y))
    ∀ i, (∀ x y s y' s', word x y s i = word x y' s' i) ∨
      (∀ y x s x' s', word x y s i = word x' y s' i) ∨
      (∀ s x y x' y', word x y s i = word x' y' s i) := by
  intro word i
  by_cases h : i ∈ q.chosen
  · simp only [word,Packed.raw,ite_eq_left h]
    generalize q.code i = slot
    rcases slot with ⟨port,read⟩
    cases port with
    | fixed | row => exact .inl fun _ _ _ _ _ => rfl
    | inner | base => exact .inr (.inl fun _ _ _ _ _ => rfl)
    | ctl => exact .inr (.inr fun _ _ _ _ _ => rfl)
  exact .inl fun _ _ _ _ _ => by simp only [word,Packed.raw,ite_eq_right h]

variable [∀ v, CommMonoid (A v)] [DecidableEq V] [Fintype V] [∀ v, Fintype (A v)]

/-- From the inverse-hierarchy wire bound to the physical release. The
placement, separation and funding use the same stops. The only program
argument is the setting, including for all compensating letters. -/
theorem release_four (T : Layers P) (cp : 6 ≤ c)
    (size : ceilingAt 4 (divisor c 4 * (minimum 4 ℓ + cutoff c + 1000*4*4 + allowance 4)) < n)
    (wire : W ≤ rate 4 n / divisor c 4 * n)
    (count : ∀ v, Fintype.card (A v) ≤ m) (states : 2*m ≤ 2^ℓ)
    (g u : G) (hu : Five u) (ha : 0 < a) (fit : a^100 ≤ n^49) :
    ∃ (w : ℕ → ℕ) (U : Finset (Fin n))
      (pack : Packed U (fun i => pins G₀.src (site i)) w (script g (n / w 0) 4 w))
      (row : Bits a → Bits (n / w 0)) (program : Setting a → Bank.Program (n / w 0))
      (col : Bits a → Data),
      let word := fun x y s => pack.raw (feed (row x) (program s) (col y))
      (∀ i, (∀ x y s y' s', word x y s i = word x y' s' i) ∨
        (∀ y x s x' s', word x y s i = word x' y s' i) ∨
        (∀ s x y x' y', word x y s i = word x' y' s i)) ∧
      (∀ x y s, (List.ofFn (word x y s)).prod =
        g * (if Match x y s then (if s.2 then 1 else u) else (if s.2 then u else 1))) ∧
      ∀ j < 4, ∀ v,
        (∀ x s y y', T.eval (word x y s) j v = T.eval (word x y' s) j v) ∨
        (∀ y x s x' s', T.eval (word x y s) j v = T.eval (word x' y s') j v) := by
  obtain ⟨r,scale,U,pack,stops,cut,_,sep⟩ := Conflict.place_four G₀ site cp size wire g
  let w := width 4 r
  obtain ⟨F⟩ := P.hierarchy scale.depth scale.exponent scale.widths scale.shape scale.room
    scale.large wire g pack count states (univ : Finset (Fin (reserve 4 n w))) (l := 0)
    (by rw [card_univ,Fintype.card_fin,add_zero]; exact le_rfl)
  let D : Stack F ℓ := {
    stops := stops, incoming := T.incoming, bias := T.bias, pin := T.pin
    valid := T.valid, level := T.level, first := T.first, later := T.later
    enc := fun v => Classical.choice (Layer.encode (A := A) v (count v) states)
    bounded := bounded_script (by decide) _ _ _ }
  have eq : D.eval = T.eval := by
    funext x j v
    induction j generalizing v with
    | zero => rfl
    | succ j ih =>
      change T.bias j v * ∏ e ∈ T.incoming j v, T.pin j v e (D.eval x j (G₀.src e)) =
        T.bias j v * ∏ e ∈ T.incoming j v, T.pin j v e (T.eval x j (G₀.src e))
      exact congrArg (T.bias j v * ·) (prod_congr rfl fun e _ => congrArg (T.pin j v e) (ih _))
  have many := (outer_numbers scale.widths scale.depth scale.exponent scale.room scale.large).2.2.1
  have space := itinerary_room (by have := scale.huge.2; exact le_trans (by decide) this)
    scale.room ha fit
  obtain ⟨row,program,col,val,split⟩ := D.split_funded_release sep
    (leaf_count (h := 4) (w := w) (by decide)) (D.funded scale cut) (D.outer_charge scale cut)
    many ha space u hu
  rw [← eq]
  exact ⟨w,U,pack,row,program,col,raw_sides pack row program col,val,split⟩

end Funding.Layers

#check SplitTape.prior_past
#print axioms SplitTape.prior_past
#check SplitTape.built
#print axioms SplitTape.built
#check Stack.Columns.split_slots
#print axioms Stack.Columns.split_slots
#check Stack.Columns.split_pay
#print axioms Stack.Columns.split_pay
#check Stack.Columns.split_replay
#print axioms Stack.Columns.split_replay
#check Stack.Columns.split_release
#print axioms Stack.Columns.split_release
#check Stack.doubled_all
#print axioms Stack.doubled_all
#check Stack.split_budget
#print axioms Stack.split_budget
#check Stack.split_play
#print axioms Stack.split_play
#check Stack.split_funded_release
#print axioms Stack.split_funded_release
#check Funding.Layers.raw_sides
#print axioms Funding.Layers.raw_sides
#check Funding.Layers.release_four
#print axioms Funding.Layers.release_four

end
end DepthThree.Sender.Chronology
