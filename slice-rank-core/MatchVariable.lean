import MatchLevel
import MatchTensor
import MatchPrime
import MatchCritical
import HilbertCount
import HilbertProduct
import HilbertLead

noncomputable section
namespace SliceCore.Block.Rectangular.MonomialCover.Design.Variable
open Classical Finset Guard LevelMatch HilbertSeries MvPolynomial Filter

variable {r t b : ℕ} {U G D J F : Type} [Field F] {u : D → ℕ}

/-- The side is chosen separately for every matching. An empty matching
uses the least positive side, so it too has a tuple to expose. -/
def slot (hr : 3 ≤ r) (m : ℕ) : Fin m ↪ Tuple r (rankSide r m) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    have h : m ≤ rankSide r m ^ (max 2 r) := (Nat.find_spec (side_exists r m)).2
    rw [max_eq_right (show 2 ≤ r by omega)] at h
    simpa only [Tuple,Fintype.card_fun,Fintype.card_fin] using h))

def charge (r m : ℕ) := r * (2 * rankSide r m - 1) + 1

def overhead (r : ℕ) [Fintype D] (u : D → ℕ) := ∑ d, charge r (u d)

/-- The effective data have no common tuple alphabet. -/
structure Table (r : ℕ) (u : D → ℕ) (U G : Type) where
  plain : G → Fin r → U
  marked : Finset G
  edge : ∀ d, Fin (u d) → Fin r → U

namespace Table
variable (P : Table r u U G)

def Meets (A : Finset (Fin r × U)) := ∀ d j k,
  ¬ Hit A (P.edge d j) → ¬ Hit A (P.edge d k) → j = k

structure Priced (b : ℕ) : Prop where
  lower : ∀ A, P.Meets A → (∀ z, Hit A (P.plain z)) → b ≤ A.card
  expose : ∀ z ∈ P.marked, ∃ A, A.card + 1 ≤ b ∧ P.Meets A ∧
    ∀ w, w ≠ z → Hit A (P.plain w)

abbrev Side (r : ℕ) (u : D → ℕ) (d : D) := rankSide r (u d)
abbrev Room (r : ℕ) (u : D → ℕ) (d : D) := Private r (Side r u d)
abbrev Letter (r : ℕ) (u : D → ℕ) (U : Type) := U ⊕ (Σ d, Room r u d)
abbrev Row (r : ℕ) (u : D → ℕ) (G : Type) :=
  G ⊕ (Σ d, Example.Link r (Side r u d) 0 ⊕ Tuple r (Side r u d))

def Alphabet (r : ℕ) (u : D → ℕ) (U G J : Type) : Option (Fin r) → Type
  | none => J × Row r u G
  | some _ => Letter r u U

instance [Fintype D] [Fintype U] [Fintype G] [Fintype J] (i : Option (Fin r)) :
    Fintype (Alphabet r u U G J i) := by
  cases i <;> unfold Alphabet <;> infer_instance

abbrev Vert (r : ℕ) (u : D → ℕ) (U G J : Type) := Σ i, Alphabet r u U G J i
abbrev Entry (r : ℕ) (u : D → ℕ) (U G J : Type) := ∀ i, Alphabet r u U G J i

-- Use the same equality decision as the generic Hilbert support lemmas.
local instance vertDec : DecidableEq (Vert r u U G J) := fun _ _ => Classical.propDecidable _

def out (x : Entry r u U G J) : J × Row r u G := x none
def arg (x : Entry r u U G J) (i : Fin r) : Letter r u U := x (some i)

def left (hr : 3 ≤ r) : Row r u G → Fin r → Letter r u U
  | .inl z, i => .inl (P.plain z i)
  | .inr ⟨d,.inl z⟩, i => .inr ⟨d,Example.vertex hr (.inr (.inl z)) i⟩
  | .inr ⟨d,.inr e⟩, i => .inr ⟨d,.inl (.x i (e i))⟩

def right (hr : 3 ≤ r) : Row r u G → Option (Fin r → Letter r u U)
  | .inl _ | .inr ⟨_,.inl _⟩ => none
  | .inr ⟨d,.inr e⟩ => Level.place (slot hr (u d)) (fun j i => .inl (P.edge d j i)) e

def cell (F : Type) [Field F] (hr : 3 ≤ r) (z : Row r u G) (a : Fin r → Letter r u U) : F :=
  (if a = P.left hr z then 1 else 0) + (if P.right hr z = some a then 1 else 0)

def weighted (hr : 3 ≤ r) (w : J → F) (x : Entry r u U G J) :=
  w (out x).1 * P.cell F hr (out x).2 (arg x)

def data (F : Type) [Field F] (hr : 3 ≤ r) (j : J) := P.weighted hr (basis F j)

def omitRow (hr : 3 ≤ r) (w : J → F) (z : G) (x : Entry r u U G J) :=
  if (out x).2 = .inl z then 0 else P.weighted hr w x

theorem binary (F : Type) [Field F] (hr : 3 ≤ r) (j : J) (x : Entry r u U G J) :
    P.data F hr j x = 0 ∨ P.data F hr j x = 1 := by
  have ne (z) : P.right hr z ≠ some (P.left hr z) := by
    rintro h
    rcases z with z | ⟨d,z | e⟩
    · contradiction
    · contradiction
    obtain ⟨k,_,eq⟩ := Level.placed (slot hr (u d))
      (fun j i => (Sum.inl (P.edge d j i) : Letter r u U)) h
    have := congrFun eq (⟨0,by omega⟩ : Fin r)
    contradiction
  by_cases jx : (out x).1 = j
  · by_cases h : arg x = P.left hr (out x).2
    · simp [data,weighted,cell,basis,jx,h,ne]
    · by_cases a : P.right hr (out x).2 = some (arg x) <;> simp [data,weighted,cell,basis,jx,h,a]
  · simp [data,weighted,basis,jx]

theorem combine [Fintype J] {E : Type} [Field E] (hr : 3 ≤ r) (g : F →+* E) (w : J → E) :
    (fun x => ∑ j, w j * g (P.data F hr j x)) = P.weighted hr w := by
  funext x
  rw [sum_eq_single (out x).1]
  · simp [data,weighted,basis,cell,apply_ite g]
  · intro j _ h
    simp [data,weighted,basis,Ne.symm h]
  · simp

abbrev Local (r t : ℕ) := Fin r × Private r t

def protects (hr : 3 ≤ r) (S : Finset (Local r t)) :=
  ∀ z : Example.Link r t 0, ∃ i, (i,Example.vertex hr (.inr (.inl z)) i) ∈ S

def survives (S : Finset (Local r t)) (e : Tuple r t) :=
  ∀ i, (i,Sum.inl (.x i (e i))) ∉ S

/-- Charge a filler to the non-X endpoint and ignore off-axis copies.
Thus the debit changes neither the surviving tuples nor their indices. -/
private def debit (hr : 3 ≤ r) : Local r t → Guard.V r t 0
  | (i,.inl u) => if i = Example.site hr u then .inl u else .inr (fun _ => none,Fin.last r)
  | (_,.inr z) => .inl z.val.2

private theorem debit_x (hr : 3 ≤ r) (S : Finset (Local r t)) (i : Fin r) (j : Fin t) :
    Sum.inl (.x i j) ∈ S.image (debit hr) ↔ (i,Sum.inl (.x i j)) ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨k,u⟩,hk,eq⟩ := mem_image.mp h
    rcases u with u | ⟨⟨u,v⟩,hpair⟩
    · simp only [debit] at eq
      split at eq
      · rename_i he
        cases Sum.inl.inj eq
        subst k
        exact hk
      contradiction
    · cases hpair <;> simp [debit] at eq
  exact fun h => mem_image.mpr ⟨_,h,by simp [debit,Example.site]⟩

private theorem debit_pair {hr : 3 ≤ r} {S : Finset (Local r t)} (h : protects hr S)
    {a c : Atom r t 0} (p : Pair a c) :
    Sum.inl a ∈ S.image (debit hr) ∨ Sum.inl c ∈ S.image (debit hr) := by
  obtain ⟨i,hi⟩ := h ⟨(a,c),p⟩
  simp only [Example.vertex] at hi
  split at hi
  · rename_i he
    exact Or.inl (mem_image.mpr ⟨_,hi,by simp [debit,he]⟩)
  split at hi
  · rename_i he
    exact Or.inr (mem_image.mpr ⟨_,hi,by simp [debit,he]⟩)
  exact Or.inr (mem_image.mpr ⟨_,hi,rfl⟩)

private theorem pay_all {hr : 3 ≤ r} (ht : 1 ≤ t) {S : Finset (Local r t)}
    (h : protects hr S) (all : ∀ e, ¬ survives S e) : r * (2*t-1) + 1 ≤ S.card := by
  have cost : Costs (S.image (debit hr)) := by
    refine ⟨?_,fun p => debit_pair h p,fun j => Fin.elim0 j⟩
    intro e
    by_contra no
    exact all e fun i hi => no (.inl ⟨i,(debit_x hr S i _).mpr hi⟩)
  exact (cost.lower ht).trans card_image_le

private def exchange : Guard.V r t 0 → Guard.V r t 0
  | .inl (.x i j) => .inl (.b i j)
  | .inl (.b i j) => .inl (.x i j)
  | a => a

/-- At the guard threshold the price is exact, and exactly one X tuple
survives, even if the cover selected private completion variables. -/
theorem guard_equality {hr : 3 ≤ r} (ht : 1 ≤ t) {S : Finset (Local r t)}
    (h : protects hr S) (cheap : S.card ≤ r * (2*t-1)) :
    S.card = r * (2*t-1) ∧ ∃! e, survives S e := by
  obtain ⟨e,he⟩ : ∃ e, survives S e := by
    by_contra! no
    have := pay_all ht h no
    omega
  have unique (f : Tuple r t) (hf : survives S f) : f = e := by
    by_contra ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    let A := S.image (debit hr)
    have full (j : Fin t) : Sum.inl (.b i j) ∈ A := by
      by_cases hj : f i = j
      · exact (debit_pair h (.xb i (e i) j (hj ▸ hi.symm))).resolve_left
          (fun hx => he i ((debit_x hr S i _).mp hx))
      exact (debit_pair h (.xb i (f i) j hj)).resolve_left
        (fun hx => hf i ((debit_x hr S i _).mp hx))
    have cost : Costs (A.image exchange) := by
      refine ⟨fun g => Or.inl ⟨i,mem_image_of_mem exchange (full (g i))⟩,?_,fun j => Fin.elim0 j⟩
      intro a c p
      cases p with
      | ab k j =>
        exact (debit_pair h (.xa k j)).symm.imp (mem_image_of_mem exchange) (mem_image_of_mem exchange)
      | xa k j =>
        exact (debit_pair h (.ab k j)).symm.imp (mem_image_of_mem exchange) (mem_image_of_mem exchange)
      | xb k j l hj =>
        exact (debit_pair h (.xb k l j hj.symm)).symm.imp
          (mem_image_of_mem exchange) (mem_image_of_mem exchange)
    exact Nat.not_succ_le_self _ ((cost.lower ht).trans (card_image_le.trans (card_image_le.trans cheap)))
  refine ⟨le_antisymm cheap ?_,e,he,unique⟩
  let i : Fin r := ⟨0,by omega⟩
  let y : Local r t := (i,.inl (.x i (e i)))
  have prot : protects hr (insert y S) := fun z => (h z).imp fun _ hi => mem_insert_of_mem hi
  have all (f) (hf : survives (insert y S) f) : False := by
    obtain rfl := unique f (fun k hk => hf k (mem_insert_of_mem hk))
    exact hf i (mem_insert_self _ _)
  exact Nat.le_of_succ_le_succ ((pay_all ht prot all).trans (card_insert_le _ _))

private def input (i : Fin r) (a : Letter r u U) : Vert r u U G J := ⟨some i,a⟩
private def core (x : Fin r × U) : Vert r u U G J := input x.1 (.inl x.2)
private def room (d : D) (y : Local r (Side r u d)) : Vert r u U G J := input y.1 (.inr ⟨d,y.2⟩)

private theorem input_inj (a : Fin r → Letter r u U) :
    Function.Injective (fun i => input (G := G) (J := J) i (a i)) :=
  fun _ _ h => Option.some.inj (congrArg Sigma.fst h)

private def effective [Fintype U] (S : Finset (Vert r u U G J)) :=
  univ.filter fun x : Fin r × U => core x ∈ S

private def localPart (S : Finset (Vert r u U G J)) (d : D) :=
  univ.filter fun y : Local r (Side r u d) => room d y ∈ S

variable [Fintype D] [Fintype U] [Fintype G] [Fintype J]

omit [Fintype G] [Fintype J] in
/-- The core and all dependent rooms embed disjointly, with no padding
of any private alphabet to the largest side. -/
private theorem count_paid (S : Finset (Vert r u U G J)) (base : b ≤ #(effective S))
    (paid : ∀ d, charge r (u d) ≤ #(localPart S d)) : b + overhead r u ≤ S.card := by
  let X := (Fin r × U) ⊕ (Σ d, Local r (Side r u d))
  let f : X → Vert r u U G J := Sum.elim core (fun y => room y.1 y.2)
  have inj : Function.Injective f := by
    rintro (⟨i,x⟩ | ⟨d,i,x⟩) (⟨j,y⟩ | ⟨e,j,y⟩) h <;>
      obtain rfl : i = j := Option.some.inj (congrArg Sigma.fst h) <;>
      have he := eq_of_heq (Sigma.mk.inj h).2
    · exact congrArg (fun a => Sum.inl (i,a)) (Sum.inl.inj he)
    · contradiction
    · contradiction
    · have eq : (⟨d,x⟩ : Σ d, Room r u d) = ⟨e,y⟩ := Sum.inr.inj he
      obtain rfl : d = e := congrArg Sigma.fst eq
      cases eq_of_heq (Sigma.mk.inj eq).2
      rfl
  have sub : ((effective S).disjSum (univ.sigma (localPart S))).image f ⊆ S := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    rcases x with x | ⟨d,y⟩
    · exact (mem_filter.mp (inl_mem_disjSum.mp hx)).2
    · exact (mem_filter.mp (mem_sigma.mp (inr_mem_disjSum.mp hx)).2).2
  apply le_trans _ (card_le_card sub)
  rw [card_image_of_injective _ inj,card_disjSum,card_sigma]
  exact Nat.add_le_add base (sum_le_sum fun d _ => paid d)

private def light (B : Finset (Vert r u U G J)) (d : D) :=
  #(localPart B d) ≤ r * (2 * Side r u d - 1)

private def priority (B : Finset (Vert r u U G J)) : Vert r u U G J → ℕ
  | ⟨none,_⟩ => 0
  | ⟨some _,.inl _⟩ => 1
  | ⟨some _,.inr ⟨d,_⟩⟩ => if light B d then 2 else 0

private def guards (hr : 3 ≤ r) : Set (Finset (Vert r u U G J)) :=
  {e | ∃ d z, e = vertices fun i => input i (P.left hr (.inr ⟨d,.inl z⟩) i)}

private def rowPoly (hr : 3 ≤ r) (z : Row r u G) : MvPolynomial (Vert r u U G J) F :=
  (∏ i, X (input i (P.left hr z i))) +
    ((P.right hr z).map (fun a => ∏ i, X (input i (a i)))).getD 0

omit [Fintype G] [Fintype J] in
/-- Both lower bounds produce an initial set `B` of killed variables
and a larger cover `S`. A cheap room must pay for every tuple in `S`,
but its missed matching edges were already live in `B`. -/
private theorem price_cover (hr : 3 ≤ r) (hp : P.Priced b)
    (B S : Finset (Vert r u U G J))
    (prot : ∀ d, protects hr (localPart B d)) (kills : B ⊆ S)
    (point : ∀ z, P.right hr z = none → ∃ i, input i (P.left hr z i) ∈ S)
    (hit : ∀ d (j : Fin (u d)), light B d →
      ∃ i, room d (i,.inl (.x i (slot hr (u d) j i))) ∈ S)
    (live : ∀ d j, ¬ Hit (effective S) (P.edge d j) →
      light B d ∧ survives (localPart B d) (slot hr (u d) j)) :
    b + overhead r u ≤ S.card := by
  have ht (d : D) : 1 ≤ Side r u d := (Nat.find_spec (side_exists r (u d))).1
  apply count_paid S
  · apply hp.lower
    · intro d j k hj hk
      obtain ⟨low,hj'⟩ := live d j hj
      exact (slot hr (u d)).injective
        ((guard_equality (ht d) (prot d) low).2.unique hj' (live d k hk).2)
    intro z
    obtain ⟨i,hi⟩ := point (.inl z) rfl
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  intro d
  have sub : localPart B d ⊆ localPart S d := fun _ h =>
    mem_filter.mpr ⟨mem_univ _,kills (mem_filter.mp h).2⟩
  by_cases low : light B d
  · apply pay_all (ht d) (fun z => (prot d z).imp fun _ hi => sub hi)
    intro e he
    by_cases assigned : ∃ j, slot hr (u d) j = e
    · obtain ⟨j,rfl⟩ := assigned
      obtain ⟨i,hi⟩ := hit d j low
      exact he i (mem_filter.mpr ⟨mem_univ _,hi⟩)
    obtain ⟨i,hi⟩ := point (.inr ⟨d,.inr e⟩) (by simp [right,Level.place,assigned])
    exact he i (mem_filter.mpr ⟨mem_univ _,hi⟩)
  exact (Nat.lt_of_not_ge low).trans_le (card_le_card sub)

private theorem standard_price (hr : 3 ≤ r) (hp : P.Priced b)
    (I : Ideal (MvPolynomial (Vert r u U G J) F)) (rows : ∀ z, P.rowPoly hr z ∈ I)
    (B : Finset (Vert r u U G J)) (guard : ∀ e ∈ P.guards hr, ∃ v ∈ e, v ∈ B)
    {a : Vert r u U G J →₀ ℕ}
    (stuck : ¬ Reduces (I ⊔ coordinateIdeal F B) (Drops (priority B)) a) :
    b + overhead r u ≤ a.supportᶜ.card := by
  let S := a.supportᶜ
  let Q := I ⊔ coordinateIdeal F B
  have base : I ≤ Q := le_sup_left
  have zero (v) (hv : v ∈ B) : X v ∈ Q :=
    (show coordinateIdeal F B ≤ Q from le_sup_right)
      (Ideal.subset_span (Set.mem_image_of_mem X hv))
  have kills : B ⊆ S := by
    intro v hv
    have h := missing stuck (reduce_zero Q (priority B) (e := {v}) (by simpa using zero v hv))
    simpa [S] using h
  have prot (d : D) : protects hr (localPart B d) := by
    intro z
    obtain ⟨v,hv,h⟩ := guard _ ⟨d,z,rfl⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have point (z) (hz : P.right hr z = none) : ∃ i, input i (P.left hr z i) ∈ S := by
    apply missing_point stuck (input_inj (P.left hr z))
    exact base (by simpa [rowPoly,hz] using rows z)
  let aux (d : D) (e : Tuple r (Side r u d)) (i : Fin r) : Vert r u U G J :=
    room d (i,.inl (.x i (e i)))
  let edge (d : D) (j : Fin (u d)) (i : Fin r) : Vert r u U G J := core (i,P.edge d j i)
  have ia (d e) : Function.Injective (aux d e) :=
    fun _ _ h => Option.some.inj (congrArg Sigma.fst h)
  have ie (d j) : Function.Injective (edge d j) :=
    fun _ _ h => Option.some.inj (congrArg Sigma.fst h)
  have rel (d) (j : Fin (u d)) :
      (∏ i, X (aux d (slot hr (u d) j) i)) + (∏ i, X (edge d j i)) ∈ Q := by
    apply base
    simpa [rowPoly,left,right,Level.place_at,aux,edge,room,core] using
      rows (.inr ⟨d,.inr (slot hr (u d) j)⟩)
  have live (d j) (miss : ¬ Hit (effective S) (P.edge d j)) :
      light B d ∧ survives (localPart B d) (slot hr (u d) j) := by
    have no (i) (h : edge d j i ∈ S) := miss ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    let e := slot hr (u d) j
    have low : light B d := by
      by_contra high
      have alt := missing_pair stuck (ie d j) (ia d e)
        (by simp [priority,edge,aux,core,room,input,high]; omega)
        (by rw [add_comm]; exact rel d j)
      exact alt.elim no
    refine ⟨low,fun i hi => ?_⟩
    have killed : (∏ k, X (aux d e k)) ∈ Q :=
      Q.mem_of_dvd (dvd_prod_of_mem _ (mem_univ i)) (zero _ (mem_filter.mp hi).2)
    have first : (∏ k, X (edge d j k)) ∈ Q := by
      simpa [e] using Q.sub_mem (rel d j) killed
    exact (missing_point stuck (ie d j) first).elim no
  refine P.price_cover hr hp B S prot kills point ?_ live
  intro d j low
  exact missing_pair stuck (ia d (slot hr (u d) j)) (ie d j)
    (by simp [priority,edge,core,room,input,low]; omega) (rel d j)

private def owner : Vert r u U G J → Option D
  | ⟨some _,.inr ⟨d,_⟩⟩ => some d
  | _ => none

/-- Release the live auxiliary variables of light rooms first, then the
matching variables of the other rooms. The dependent room tag prevents
the first releases from destroying equations needed for the second. -/
private theorem lower_height {m : ℕ} (hr : 3 ≤ r) (hp : P.Priced b)
    {Q : Ideal (MvPolynomial (Vert r u U G J) F)} (prime : Q.IsPrime) (height : Q.height ≤ m)
    (rows : ∀ z, P.rowPoly hr z ∈ Q) : b + overhead r u ≤ m := by
  let B := univ.filter fun v : Vert r u U G J => X v ∈ Q
  have point (z) (hz : P.right hr z = none) : ∃ i, input i (P.left hr z i) ∈ B := by
    have row : (∏ i, X (input i (P.left hr z i))) ∈ Q := by
      simpa [rowPoly,hz] using rows z
    obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp row
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have prot (d : D) : protects hr (localPart B d) := by
    intro z
    obtain ⟨i,hi⟩ := point (.inr ⟨d,.inl z⟩) rfl
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let A := Σ d, Fin (u d)
  let edge (a : A) (i : Fin r) : Vert r u U G J := core (i,P.edge a.1 a.2 i)
  let aux (a : A) (i : Fin r) : Vert r u U G J :=
    room a.1 (i,.inl (.x i (slot hr (u a.1) a.2 i)))
  have rel (a : A) : (∏ i, X (edge a i)) + (∏ i, X (aux a i)) ∈ Q := by
    rw [add_comm]
    simpa [rowPoly,left,right,Level.place_at,aux,edge,room,core] using
      rows (.inr ⟨a.1,.inr (slot hr (u a.1) a.2)⟩)
  have splitAux (a c : A) (ha : light B a.1) (hc : ¬light B c.1)
      (i j : Fin r) : aux a i ≠ aux c j := by
    intro eq
    have same : a.1 = c.1 := Option.some.inj (congrArg owner eq)
    exact hc (same ▸ ha)
  let : Nonempty (Fin r) := ⟨⟨0,by omega⟩⟩
  obtain ⟨S,bound,killed,hit,miss⟩ := price_matching prime height edge aux (fun a => light B a.1)
    (fun _ _ _ h => Option.some.inj (congrArg Sigma.fst h))
    (fun _ _ _ h => Option.some.inj (congrArg Sigma.fst h))
    (by
      intro a c i j eq
      have impossible : some a.1 = none := congrArg owner eq
      contradiction) splitAux rel
  have sub : B ⊆ S := fun _ h => killed _ (mem_filter.mp h).2
  refine (P.price_cover hr hp B S prot sub ?_ (fun d j => hit ⟨d,j⟩) ?_).trans bound
  · exact fun z hz => (point z hz).imp fun _ hi => sub hi
  intro d j no
  obtain ⟨low,live⟩ := miss ⟨d,j⟩ (fun i hi => no ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  exact ⟨low,fun i hi => live i (mem_filter.mp (mem_filter.mp hi).2).2⟩

private theorem lower_hilbert {m : ℕ} (hr : 3 ≤ r) (hp : P.Priced b)
    (f : Fin m → MvPolynomial (Vert r u U G J) F) (k : Fin m → ℕ)
    (hk : ∀ i, 1 ≤ k i) (hf : ∀ i, (f i).IsHomogeneous (k i))
    (rows : ∀ z, P.rowPoly hr z ∈ Ideal.span (Set.range f)) : b + overhead r u ≤ m := by
  let I := Ideal.span (Set.range f)
  let L := (univ.filter fun B : Finset (Vert r u U G J) =>
    ∀ e ∈ P.guards hr, ∃ v ∈ e, v ∈ B).toList
  have prod : (L.map (coordinateIdeal F)).prod ≤ I := by
    apply product_le I (P.guards hr)
    · rintro _ ⟨d,z,rfl⟩
      rw [vertex_prod (input_inj _)]
      simpa [rowPoly,right] using rows (.inr ⟨d,.inl z⟩)
    · intro B h
      exact mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨K,inst,δ,C,mem,upper⟩ := filtration I L prod
  have cap : b + overhead r u ≤ Fintype.card (Vert r u U G J) := by
    let i : Fin r := ⟨0,by omega⟩
    rw [← card_univ]
    apply count_paid
    · have hit (x : Fin r → U) : Hit (effective (univ : Finset (Vert r u U G J))) x :=
        ⟨i,mem_filter.mpr ⟨mem_univ _,mem_univ _⟩⟩
      exact hp.lower _ (fun _ _ _ h => (h (hit _)).elim) (fun _ => hit _)
    intro d
    apply pay_all (hr := hr) (Nat.find_spec (side_exists r (u d))).1
    · exact fun _ => ⟨i,by simp [localPart]; exact mem_univ _⟩
    exact fun _ h => h i (by simp [localPart]; exact mem_univ _)
  refine count_pieces f k hk hf cap δ _ upper ?_
  intro j d
  apply dim_le_of_reduction _ _ _ _ (Drops.wf (priority (C j)))
  intro a _ large
  by_contra stuck
  have paid := P.standard_price hr hp I rows (C j) (mem_filter.mp (mem_toList.mp (mem j))).2 stuck
  rw [card_compl] at paid
  have := card_le_univ a.support
  omega

private def join (z : J × Row r u G) (a : Fin r → Letter r u U) : Entry r u U G J
  | none => z
  | some i => a i

private theorem pulse (z : J × Row r u G) (a : Fin r → Letter r u U) (c : F) :
    transform none z (fun x : Entry r u U G J => if arg x = a then c else 0) =
      C c * ∏ i, (X (input i (a i)) : MvPolynomial (Vert r u U G J) F) := by
  unfold transform
  rw [sum_eq_single (join z a)]
  · simp only [ite_eq_left (show join z a none = z from rfl),
      ite_eq_left (show arg (join z a) = a from rfl)]
    congr 1
    symm
    apply prod_bij (fun i _ => some i)
    · simp
    · exact fun _ _ _ _ h => Option.some.inj h
    · rintro (_ | i) h
      · simp at h
      · exact ⟨i,mem_univ _,rfl⟩
    · intros; rfl
  · intro x _ ne
    by_cases h : x none = z
    · have hu : arg x ≠ a := by
        intro e
        apply ne
        funext i
        cases i with
        | none => exact h
        | some i => exact congrFun e i
      simp [hu]
    · simp [h]
  · simp

private theorem transform_weighted (hr : 3 ≤ r) (w : J → F) (j : J) (z : Row r u G) :
    transform none (j,z) (P.weighted hr w) = C (w j) * P.rowPoly hr z := by
  let A (x : Entry r u U G J) := if arg x = P.left hr z then w j else 0
  let B (x : Entry r u U G J) := if P.right hr z = some (arg x) then w j else 0
  have eq (x) (h : out x = (j,z)) : P.weighted hr w x = A x + B x := by
    simp [weighted,cell,h,A,B,mul_add]
  have split : transform none (j,z) (P.weighted hr w) =
      transform none (j,z) A + transform none (j,z) B := by
    unfold transform
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : x none = (j,z)
    · rw [eq x h]
      simp only [ite_eq_left h,map_add,add_mul]
    · simp [h]
  rw [split,rowPoly,mul_add]
  congr 1
  · exact pulse (j,z) _ _
  · cases e : P.right hr z with
    | none => simp [B,e,transform]
    | some a =>
      have be : B = fun x => if arg x = a then w j else 0 := by
        funext x; simp [B,e,eq_comm]
      rw [be]
      exact pulse (j,z) a (w j)

variable {R : Set (Pattern (Option (Fin r)))}

/-- The Hilbert filtration counts each room at its own threshold. No
assumption on singleton cuts is needed for this direction. -/
theorem weighted_lower (hR : R.Nonempty) (proper : ∀ p ∈ R, 1 < p.parts.card)
    (hr : 3 ≤ r) (hp : P.Priced b) (hm : P.marked.Nonempty) {w : J → F} (hw : w ≠ 0) :
    b + overhead r u ≤ rank hR (P.weighted hr w) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  obtain ⟨z₀,_⟩ := hm
  let x₀ : Entry r u U G J := join (j,.inl z₀) (P.left hr (.inl z₀))
  obtain ⟨f,k,hk,hf,mem⟩ := row_generators none x₀ proper (ranked hR (P.weighted hr w))
  apply P.lower_hilbert hr hp f k hk hf
  intro z
  have row := mem (j,z)
  rw [P.transform_weighted hr w j z] at row
  simpa [← mul_assoc,← map_mul,show w j ≠ 0 from hj] using
    (Ideal.span (Set.range f)).mul_mem_left (C (w j)⁻¹) row

/-- Independent prime-height proof for the very same variable-size table. -/
theorem weighted_lower_height (hR : R.Nonempty) (proper : ∀ p ∈ R, 1 < p.parts.card)
    (hr : 3 ≤ r) (hp : P.Priced b) (hm : P.marked.Nonempty) {w : J → F} (hw : w ≠ 0) :
    b + overhead r u ≤ rank hR (P.weighted hr w) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  obtain ⟨z₀,_⟩ := hm
  let x₀ : Entry r u U G J := join (j,.inl z₀) (P.left hr (.inl z₀))
  obtain ⟨Q,prime,mem,height⟩ := row_prime_height none x₀ proper (ranked hR (P.weighted hr w))
  apply P.lower_height hr hp prime height
  intro z
  have row := mem (j,z)
  rw [P.transform_weighted hr w j z] at row
  exact (prime.mem_or_mem row).resolve_left
    (Q.notMem_of_isUnit ((isUnit_iff_ne_zero.mpr (show w j ≠ 0 from hj)).map C))

omit [Fintype D] [Fintype U] [Fintype G] [Fintype J] in
private theorem output_slice (cuts : HasCuts R) (hr : 3 ≤ r) (w : J → F) (z : Row r u G) :
    Admits R (fun x => if (out x).2 = z then P.weighted hr w x else 0) 1 := by
  let a (v : J × Row r u G) := if v.2 = z then w v.1 else 0
  let c (x : Entry r u U G J) := P.cell F hr z (arg x)
  have eq : (fun x => if (out x).2 = z then P.weighted hr w x else 0) =
      fun x => a (out x) * c x := by
    funext x
    by_cases hz : (out x).2 = z <;> simp [a,c,weighted,hz]
  rw [eq]
  apply admits_slice (X := Alphabet r u U G J) none (cuts none) a c
  intro x y h
  exact congrArg (P.cell F hr z) (funext fun i => h (some i) (by simp))

private def privatePoint (d : D) : Example.Vert Empty r (Side r u d) 0 → Vert r u U G J
  | ⟨none,j⟩ => Empty.elim j.1
  | ⟨some i,v⟩ => room d (i,v)

omit [Fintype D] [Fintype U] [Fintype G] [Fintype J] in
private theorem reserve (hr : 3 ≤ r) {A : Finset (Fin r × U)} (h : P.Meets A) (d : D) :
    ∃ e : Tuple r (Side r u d), ∀ j, ¬ Hit A (P.edge d j) → slot hr (u d) j = e := by
  by_cases missed : ∃ j, ¬ Hit A (P.edge d j)
  · obtain ⟨j,hj⟩ := missed
    exact ⟨slot hr (u d) j,fun k hk => congrArg (slot hr (u d)) (h d k j hk hj)⟩
  exact ⟨fun _ => ⟨0,(Nat.find_spec (side_exists r (u d))).1⟩,fun j hj => (missed ⟨j,hj⟩).elim⟩

/-- Pay for the exposed tuple of every gadget by one output singleton
shared across copies. The remaining entries use only input slices. -/
theorem omit_bound (hR : R.Nonempty) (cuts : HasCuts R) (hr : 3 ≤ r) (hp : P.Priced b)
    (w : J → F) {z : G} (hz : z ∈ P.marked) :
    rank hR (P.omitRow hr w z) + 1 ≤ b + overhead r u := by
  obtain ⟨A,ha,hm,hplain⟩ := hp.expose z hz
  choose e he using P.reserve hr hm
  let block (d : D) := (Example.near Empty hr (e d) 0).image
    (privatePoint (U := U) (G := G) (J := J) (u := u) d)
  let S : Finset (Vert r u U G J) := A.image core ∪ univ.biUnion block
  let label (d : D) : Row r u G := .inr ⟨d,.inr (e d)⟩
  let B := univ.image label
  let T := P.omitRow hr w z
  let residual (x : Entry r u U G J) := if (out x).2 ∈ B then 0 else T x
  let piece (l : B) (x : Entry r u U G J) :=
    if (out x).2 = l.val then P.weighted hr w x else 0
  have eq : T = fun x => residual x + ∑ l : B, piece l x := by
    funext x
    by_cases h : (out x).2 ∈ B
    · rw [sum_eq_single (⟨_,h⟩ : B)]
      · have ne : (out x).2 ≠ .inl z := by
          obtain ⟨d,_,hd⟩ := mem_image.mp h
          rw [← hd]
          simp [label]
        simp [residual,h,piece,T,omitRow,ne]
      · exact fun l _ ne => ite_eq_right (fun e => ne (Subtype.ext e.symm))
      · simp
    · have ne (l : B) : (out x).2 ≠ l.val := fun e => h (e.symm ▸ l.property)
      simp [residual,h,piece,ne]
  let paid (a : Fin r → Letter r u U) := ∃ i, input i (a i) ∈ S
  have eff (a : Fin r → U) (h : Hit A a) : paid (fun i => .inl (a i)) := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,mem_union_left _ (mem_image_of_mem core hi)⟩
  have guard (d : D) (l : Example.Label r (Side r u d) 0) (hl : l ≠ .inl (e d)) :
      paid (fun i => .inr ⟨d,Example.vertex hr l i⟩) := by
    obtain ⟨i,hi⟩ := Example.critical_cover Empty hr (e d) l hl
    exact ⟨i,mem_union_right _ (mem_biUnion.mpr ⟨d,mem_univ d,
      mem_image.mpr ⟨_,hi,rfl⟩⟩)⟩
  have pay (l : Row r u G) (ne : l ≠ .inl z) (no : l ∉ B) :
      paid (P.left hr l) ∧ ∀ a, P.right hr l = some a → paid a := by
    rcases l with y | ⟨d,y | f⟩
    · exact ⟨eff _ (hplain y (fun h => ne (congrArg Sum.inl h))),by simp [right]⟩
    · exact ⟨guard d (.inr (.inl y)) (by simp),by simp [right]⟩
    have hf : f ≠ e d := by
      rintro rfl
      exact no (mem_image_of_mem label (mem_univ d))
    refine ⟨guard d (.inl f) (by simpa using hf),?_⟩
    intro a h
    obtain ⟨j,hj,rfl⟩ := Level.placed (slot hr (u d))
      (fun j i => (Sum.inl (P.edge d j i) : Letter r u U)) h
    apply eff
    by_contra miss
    exact hf (hj.symm.trans (he d j miss))
  have base : Admits R residual S.card := by
    apply admits_supported _ (fun v _ => cuts v.1)
    intro x hx
    have no : (out x).2 ∉ B := fun h => hx (ite_eq_left h)
    have nz : T x ≠ 0 := by simpa only [residual,ite_eq_right no] using hx
    have ne : (out x).2 ≠ .inl z := fun h => nz (ite_eq_left h)
    obtain ⟨hl,ha'⟩ := pay (out x).2 ne no
    have hit : paid (arg x) := by
      by_cases l : arg x = P.left hr (out x).2
      · exact l.symm ▸ hl
      by_cases a : P.right hr (out x).2 = some (arg x)
      · exact ha' _ a
      exact False.elim (nz (by simp [T,omitRow,ne,weighted,cell,l,a]))
    obtain ⟨i,hi⟩ := hit
    exact ⟨some i,hi⟩
  have rem := admits_sum piece (fun l => P.output_slice cuts hr w l.val)
  have bound : rank hR T ≤ S.card + Fintype.card B := by
    rw [eq]
    exact rank_le hR (base.add rem)
  rw [Fintype.card_coe] at bound
  have hc : S.card ≤ A.card + ∑ d, r * (2 * Side r u d - 1) := by
    apply (card_union_le _ _).trans (Nat.add_le_add card_image_le (card_biUnion_le.trans ?_))
    refine sum_le_sum fun d _ => card_image_le.trans ?_
    have ht : 1 ≤ Side r u d := (Nat.find_spec (side_exists r (u d))).1
    exact Nat.le_of_succ_le_succ (Example.near_size Empty hr ht (e d) 0)
  have hb : B.card ≤ Fintype.card D := card_image_le.trans (le_of_eq card_univ)
  have price : overhead r u = (∑ d, r * (2 * Side r u d - 1)) + Fintype.card D := by
    simp [overhead,charge,Side,sum_add_distrib]
  change rank hR T + 1 ≤ _
  rw [price]
  omega

/-- Exact rank and a minimum decomposition containing any requested
marked output slice, simultaneously for every nonzero combination. -/
theorem critical (hR : R.Nonempty) (proper : ∀ p ∈ R, 1 < p.parts.card) (cuts : HasCuts R)
    (hr : 3 ≤ r) (hp : P.Priced b) {w : J → F} (hw : w ≠ 0) {z : G} (hz : z ∈ P.marked) :
    rank hR (P.weighted hr w) = b + overhead r u ∧
    rank hR (P.omitRow hr w z) + 1 = rank hR (P.weighted hr w) ∧
    ∃ f : Entry r u U G J → F, (∀ x y, (∀ i, i ≠ none → x i = y i) → f x = f y) ∧
      ∀ x, P.weighted hr w x = P.omitRow hr w z x +
        (if (out x).2 = .inl z then w (out x).1 else 0) * f x := by
  have lo := P.weighted_lower hR proper hr hp ⟨z,hz⟩ hw
  have hi := P.omit_bound hR cuts hr hp w hz
  have eq : P.weighted hr w = fun x => P.omitRow hr w z x +
      (if (out x).2 = .inl z then P.weighted hr w x else 0) := by
    funext x
    by_cases h : (out x).2 = .inl z <;> simp [omitRow,h]
  have add : rank hR (P.weighted hr w) ≤ rank hR (P.omitRow hr w z) + 1 := by
    apply rank_le hR
    exact eq.symm ▸ (ranked hR (P.omitRow hr w z)).add (P.output_slice cuts hr w (.inl z))
  refine ⟨le_antisymm (add.trans hi) lo,le_antisymm (hi.trans lo) add,
    fun x => P.cell F hr (.inl z) (arg x),?_,?_⟩
  · exact fun x y h => congrArg (P.cell F hr (.inl z)) (funext fun i => h (some i) (by simp))
  intro x
  by_cases h : (out x).2 = .inl z <;> simp [omitRow,weighted,h]

def label (p : J × P.marked) : J × Row r u G := (p.1,.inl p.2.val)

omit [Fintype D] [Fintype U] [Fintype G] [Fintype J] in
private theorem label_inj : Function.Injective (P.label (J := J)) := by
  rintro ⟨j,x⟩ ⟨k,y⟩ h
  exact Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Sum.inl.inj (Prod.mk.inj h).2))

def ContainsMinima (hR : R.Nonempty) (hr : 3 ≤ r) (W : Submodule F (J × Row r u G → F)) :=
  ∀ (j : J) (a : J × Row r u G → F) (f T : Entry r u U G J → F),
    (∀ x y, (∀ i, i ≠ none → x i = y i) → f x = f y) →
    (∀ x, P.data F hr j x = T x + a (out x) * f x) →
    rank hR T + 1 = rank hR (P.data F hr j) → a ∈ W

/-- Each marked position in each copy contributes its own independent
indicator to any common output space containing all minimum factors. -/
theorem dimension (hR : R.Nonempty) (proper : ∀ p ∈ R, 1 < p.parts.card) (cuts : HasCuts R)
    (hr : 3 ≤ r) (hp : P.Priced b)
    (W : Submodule F (J × Row r u G → F)) (h : P.ContainsMinima hR hr W) :
    Fintype.card J * #P.marked ≤ Module.finrank F W := by
  let a (p : J × P.marked) (v : J × Row r u G) : F := if v = P.label p then 1 else 0
  have mem (p : J × P.marked) : a p ∈ W := by
    have hw : basis F p.1 ≠ 0 := Function.ne_iff.mpr ⟨p.1,by simp [basis]⟩
    obtain ⟨_,len,f,dep,eq⟩ := P.critical hR proper cuts hr hp hw p.2.property
    refine h p.1 _ f (P.omitRow hr (basis F p.1) p.2.val) dep ?_ len
    intro x
    have iff : out x = P.label p ↔ (out x).1 = p.1 ∧ (out x).2 = .inl p.2.val := Prod.ext_iff
    by_cases hz : (out x).2 = .inl p.2.val <;> simpa [a,iff,hz,basis,data] using eq x
  let v := fun p => (⟨a p,mem p⟩ : W)
  have li : LinearIndependent F v := by
    apply linearIndependent_iff'.mpr
    intro S c eq z hz
    have ev := congrArg (fun w : W => (w : J × Row r u G → F) (P.label z)) eq
    simpa [v,a,sum_apply,P.label_inj.eq_iff,hz] using ev
  simpa only [Fintype.card_prod,Fintype.card_coe] using li.fintype_card_le_finrank

/-- Distinct copies require distinct output positions, despite using
exactly the same private input rooms. -/
theorem output_count (hR : R.Nonempty) (proper : ∀ p ∈ R, 1 < p.parts.card) (cuts : HasCuts R)
    (hr : 3 ≤ r) (hp : P.Priced b) (F : Type) [Field F]
    (S : ∀ i, Finset (Alphabet r u U G J i))
    (keep : ∀ j, b + overhead r u ≤ rank hR (Rect.keep S (P.data F hr j))) :
    Fintype.card J * #P.marked ≤ (S none).card := by
  have sub : univ.image (P.label (J := J)) ⊆ S none := by
    intro v hv
    obtain ⟨⟨j,z⟩,_,rfl⟩ := mem_image.mp hv
    by_contra missing
    have hw : basis F j ≠ 0 := Function.ne_iff.mpr ⟨j,by simp [basis]⟩
    obtain ⟨total,len,f,_,eq⟩ := P.critical hR proper cuts hr hp hw z.property
    let T := P.omitRow hr (basis F j) z.val
    have he : Rect.keep S (P.data F hr j) = Rect.keep S T := by
      funext x
      unfold Rect.keep
      split
      · rename_i hx
        have ne : out x ≠ (j,.inl z.val) := by
          intro e
          apply missing
          change (j,Sum.inl z.val) ∈ S none
          rw [← e]
          exact hx none
        change P.weighted hr (basis F j) x = _
        rw [eq x]
        by_cases h : (out x).2 = .inl z.val
        · have hj : (out x).1 ≠ j := fun hj => ne (Prod.ext hj h)
          simp [basis,h,hj,T]
        · simp [h,T]
      · rfl
    obtain ⟨p,ok,real⟩ := ranked hR T
    have le := keep j
    rw [he,← total,← len] at le
    exact Nat.not_succ_le_self _ (le.trans (rank_le hR ⟨p,ok,real.masked S⟩))
  have bound := card_le_card sub
  rw [card_image_of_injective _ P.label_inj,card_univ,Fintype.card_prod,Fintype.card_coe] at bound
  exact bound

#print axioms weighted_lower_height
#print axioms dimension
#print axioms output_count
#print axioms binary
#print axioms combine
#print axioms guard_equality
#print axioms weighted_lower
#print axioms omit_bound
#print axioms critical
end Table

variable {n v L pad : ℕ}

/-- The zero groups and positive requirements use different input sizes. -/
def sizes (v L : ℕ) (P : Pack r n) : Level.Gadget L P → ℕ
  | .inl _ => v
  | .inr _ => n

theorem overhead_sizes (v L : ℕ) (P : Pack r n) :
    overhead r (sizes v L P) = r * charge r v + #(requirements L P) * charge r n := by
  simp [overhead,Level.Gadget,Fintype.sum_sum_type,sizes]

def levelTable (v L pad : ℕ) [NeZero L] (P : Pack r n) :
    Table r (sizes v L P) (Level.Letter r v n L pad) (Level.Row r v n L pad) where
  plain
    | .inl x => Level.point x.val
    | .inr (.inl x) => Level.point x.val
    | .inr (.inr z) => fun _ => .inr (.inr (.inr z))
  marked := univ.image (Level.markRow pad)
  edge
    | .inl i => Level.zeroEdge i
    | .inr z => fun j => Level.point (Level.positive z j)

theorem level_priced [NeZero L] (hr : 3 ≤ r) (P : Pack r n)
    (lower : ∀ S : Selection r v n, S.Feasible L P → S.cost L ≤ budget r v n L →
      ∃ x ∈ marks r v n L, S.uncovered x)
    (expose : ∀ x ∈ marks r v n L, ∃ S : Selection r v n, S.Feasible L P ∧
      S.cost L = budget r v n L ∧ ∀ y ∈ marks r v n L, S.uncovered y ↔ y = x) :
    (levelTable v L pad P).Priced (budget r v n L + 1 + pad) := by
  -- Only the effective selection lemma needs a reference indexing. The
  -- equivalence below eliminates those indices before any rooms are made.
  let f := (Fin.castLEEmb (Nat.le_add_right v n)).trans (slot hr (v+n))
  let g := (Fin.castLEEmb (Nat.le_add_left n v)).trans (slot hr (v+n))
  have hp := Level.priced (pad := pad) f g ⟨0,by omega⟩ lower expose
  have eq (A) : (levelTable v L pad P).Meets A ↔ (Level.table f g L pad P).Meets A := by
    rw [Level.meets_iff]
    constructor
    · exact fun h => ⟨fun i => h (.inl i),fun z => h (.inr z)⟩
    · rintro ⟨h₁,h₂⟩ (i | z)
      · exact h₁ i
      · exact h₂ z
  have plain (z) : (levelTable v L pad P).plain z = (Level.table f g L pad P).plain z := by
    rcases z with _ | _ | _ <;> rfl
  constructor
  · intro A h hit
    exact hp.lower A ((eq A).mp h) (fun z => (plain z) ▸ hit z)
  intro z hz
  obtain ⟨A,ha,hm,h⟩ := hp.expose z hz
  exact ⟨A,ha,(eq A).mpr hm,fun w hw => (plain w).symm ▸ h w hw⟩

private theorem charge_le {m : ℕ} (hr : 3 ≤ r) (hm : m ≤ t^r) (ht : 0 < t) :
    charge r m ≤ r * (2*t-1) + 1 := by
  have side : rankSide r m ≤ t :=
    Nat.find_min' (side_exists r m) ⟨ht,by rwa [max_eq_right (show 2 ≤ r by omega)]⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _

/-- A numerical reserve is only a capacity bound. The actual padding is
the residual after subtracting the *individual* gadget charges. -/
theorem padded {M q : ℕ} (hr : 3 ≤ r) (hL : 0 < L) (h : PaddedLevel r L M v n t q) :
    ∃ (P : Pack r n) (pad : ℕ) (_ : NeZero L) (_ : Fintype (Level.Row r v n L pad)),
      r + #(requirements L P) ≤ M ∧
      budget r v n L + 1 + r * charge r v + #(requirements L P) * charge r n + pad = q ∧
      (levelTable v L pad P).Priced (budget r v n L + 1 + pad) ∧
      (levelTable v L pad P).marked.Nonempty ∧
      #(levelTable v L pad P).marked = #(marks r v n L) := by
  obtain ⟨hn,hv,ht,hs,P,old,hM,hq,hcount,lower,expose⟩ := h
  let : NeZero L := ⟨hL.ne'⟩
  let : Fintype (Level.Low r v n L) := Level.lowFinite r v n
  have hv' := Nat.mul_le_mul_left r (charge_le hr ((le_max_right _ _).trans hs) ht)
  have hn' := Nat.mul_le_mul_left #(requirements L P) (charge_le hr ((le_max_left _ _).trans hs) ht)
  rw [Nat.add_mul] at hq
  have cap : budget r v n L + 1 + r * charge r v + #(requirements L P) * charge r n ≤ q := by
    omega
  let p := q - (budget r v n L + 1 + r * charge r v + #(requirements L P) * charge r n)
  have count : #(levelTable v L p P).marked = #(marks r v n L) := by
    change #(univ.image (Level.markRow p (r := r) (v := v) (n := n) (L := L))) = _
    have inj : Function.Injective (Level.markRow p (r := r) (v := v) (n := n) (L := L)) :=
      fun _ _ he => Sum.inl.inj (Sum.inr.inj he)
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  refine ⟨P,p,inferInstance,inferInstance,hM,Nat.add_sub_of_le cap,
    level_priced hr P lower expose,?_,count⟩
  rw [← card_pos,count,hcount]
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨1,mem_Icc.mpr ⟨le_rfl,le_min (by omega) hL⟩,?_⟩
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega))
    (Nat.choose_pos (by omega))) (pow_pos hn _)) (pow_pos hv _)

private theorem side_pow (hr : 3 ≤ r) (hn : 0 < n) :
    (rankSide r n)^r ≤ 2^r * n := by
  obtain ⟨_,_,last⟩ := (rankSide_spec (by omega : 2 ≤ r) n).resolve_right hn.ne'
  by_cases small : rankSide r n ≤ 1
  · exact (Nat.pow_le_pow_left (show rankSide r n ≤ 2 by omega) r).trans
      (Nat.le_mul_of_pos_right _ hn)
  calc
    _ ≤ (2 * (rankSide r n - 1))^r := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ last.le

/-- The allowance subtracted before taking the floor in `rankSize` also
has root order, independently of the pack that will be chosen. -/
theorem reserve_pow (M : ℕ) (hr : 3 ≤ r) (hn : 0 < n) :
    (LevelMatch.reserve r M n)^r ≤ (M * (2*r+1) + 1)^r * (2^r * n) := by
  have pos : 1 ≤ rankSide r n := (Nat.find_spec (side_exists r n)).1
  have bound : LevelMatch.reserve r M n ≤ (M * (2*r+1) + 1) * rankSide r n := by
    rw [LevelMatch.reserve,add_mul,one_mul,mul_assoc,add_mul,one_mul,Nat.mul_comm 2 r,
      mul_assoc r 2]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left pos _)) pos
  apply (Nat.pow_le_pow_left bound r).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (side_pow hr hn)

/-- Integer form of the root-order error: the r-th power of the sum of
the private charges is at most a fixed multiple of n if v ≤ A n. -/
theorem overhead_pow {A M : ℕ} (hr : 3 ≤ r) (P : Pack r n) (hn : 0 < n) (hv : 0 < v)
    (hA : 1 ≤ A) (hsize : v ≤ A*n) (hM : r + #(requirements L P) ≤ M) :
    (overhead r (sizes v L P))^r ≤ (M * (2*r+1))^r * (2^r * (A*n)) := by
  have price (m : ℕ) : charge r m ≤ (2*r+1) * rankSide r m := by
    have pos := (Nat.find_spec (side_exists r m)).1
    have le := Nat.mul_le_mul_left r (Nat.sub_le (2 * rankSide r m) 1)
    change 0 < rankSide r m at pos
    rw [charge,add_mul,one_mul,Nat.mul_comm 2 r,mul_assoc]
    exact Nat.add_le_add le pos
  let t := max (rankSide r v) (rankSide r n)
  have ht : t^r ≤ 2^r * (A*n) := by
    rcases le_total (rankSide r v) (rankSide r n) with h | h
    · rw [show t = rankSide r n from max_eq_right h]
      exact (side_pow hr hn).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hA))
    rw [show t = rankSide r v from max_eq_left h]
    exact (side_pow hr hv).trans (Nat.mul_le_mul_left _ hsize)
  have bound : overhead r (sizes v L P) ≤ M * (2*r+1) * t := by
    rw [overhead_sizes,mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_right _ hM)
    rw [add_mul]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ ((price v).trans (Nat.mul_le_mul_left _ (le_max_left _ _))))
      (Nat.mul_le_mul_left _ ((price n).trans (Nat.mul_le_mul_left _ (le_max_right _ _))))
  apply (Nat.pow_le_pow_left bound r).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ ht

/-- The actual table with individually sized rooms, for either rank
cutoff. The fixed numerical reserve only chooses n. Every unused unit is
returned as an isolated row, and the output estimate uses the same n. -/
theorem scaled {α : ℝ} (hr : 3 ≤ r) (hL : 0 < L) (hα : 0 < α) :
    ∃ M : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop,
      q-1 < q ∧ ∀ k : ℕ, k = q ∨ k = q-1 →
        let n := rankSize r L M α k
        let v := zeroSize α n
        ∃ (P : Pack r n) (pad : ℕ) (l : NeZero L) (g : Fintype (Level.Row r v n L pad)),
          letI := l
          letI := g
          let T := levelTable v L pad P
          r + #(requirements L P) ≤ M ∧
          budget r v n L + 1 + r * charge r v + #(requirements L P) * charge r n + pad = k ∧
          #T.marked = #(marks r v n L) ∧
          ∀ (J : Type) [Fintype J] (F : Type) [Field F]
            (R : Set (Pattern (Option (Fin r)))) (hR : R.Nonempty),
            (∀ p ∈ R, 1 < p.parts.card) → HasCuts R →
            (∀ (E : Type) [Field E] (f : F →+* E) (w : J → E), w ≠ 0 →
              rank hR (fun x => ∑ j, w j * f (T.data F hr j x)) = k) ∧
            (∀ S : ∀ i, Finset (Table.Alphabet r (sizes v L P) (Level.Letter r v n L pad)
                (Level.Row r v n L pad) J i),
              (∀ j, k ≤ rank hR (Rect.keep S (T.data F hr j))) →
              Fintype.card J * (coefficient r L α - ε) * ((q : ℝ)/r)^r ≤ (S none).card) ∧
            (∀ W : Submodule F (J × Table.Row r (sizes v L P) (Level.Row r v n L pad) → F),
              T.ContainsMinima hR hr W →
              Fintype.card J * (coefficient r L α - ε) * ((q : ℝ)/r)^r ≤ Module.finrank F W) := by
  obtain ⟨M,hM⟩ := scaled_level_theorem (show 2 ≤ r by omega) hL hα
  refine ⟨M,fun ε hε => ?_⟩
  filter_upwards [hM ε hε] with q hq
  refine ⟨hq.1,fun k hk => ?_⟩
  obtain ⟨h,scale⟩ := hq.2 k hk
  obtain ⟨P,pad,l,g,number,total,hp,hm,count⟩ := padded hr hL h
  let _ := l
  let _ := g
  let n := rankSize r L M α k
  let v := zeroSize α n
  let T := levelTable v L pad P
  have price : budget r v n L + 1 + pad + overhead r (sizes v L P) = k := by
    rw [overhead_sizes,Nat.add_right_comm _ pad,← Nat.add_assoc (budget r v n L + 1)]
    exact total
  refine ⟨P,pad,l,g,number,total,count,?_⟩
  intro J _ F _ R hR proper cuts
  constructor
  · intro E _ f w hw
    obtain ⟨z,hz⟩ := hm
    rw [T.combine hr f w]
    exact (T.critical hR proper cuts hr hp hw hz).1.trans price
  have bound : Fintype.card J * (coefficient r L α - ε) * ((q : ℝ)/r)^r ≤
      ((Fintype.card J * #T.marked : ℕ) : ℝ) := by
    rw [count]
    exact scale _
  constructor
  · intro S keep
    exact bound.trans (Nat.cast_le.mpr
      (T.output_count hR proper cuts hr hp F S (fun j => price.le.trans (keep j))))
  intro W hW
  exact bound.trans (Nat.cast_le.mpr (T.dimension hR proper cuts hr hp W hW))

#print axioms reserve_pow
#print axioms overhead_pow
#check scaled
#print axioms scaled
#check overhead_sizes
#print axioms overhead_sizes
#print axioms level_priced
#print axioms padded
end SliceCore.Block.Rectangular.MonomialCover.Design.Variable
