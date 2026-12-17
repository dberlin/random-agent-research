module
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Exact semantic certificates. A bit is a proposition; a mask is a finite set of
physical coordinates. Separate fields below are disjoint parts of one bit string. -/
namespace Adjacent
open Finset
open scoped Classical
noncomputable section

variable {n r m p g a : ℕ}
abbrev Word (n : ℕ) := Fin n → Bool
abbrev Slot (n r : ℕ) := Fin n × Option (Bool × Fin r)
abbrev Row (n r : ℕ) := Slot n r → Prop
abbrev Test (n : ℕ) := Word n → Word n → Prop

def Agree {ι : Type} (s : Finset ι) (x y : ι → Prop) := ∀ i ∈ s, x i ↔ y i

theorem fixed {ι : Type} [Fintype ι] {x y : ι → Prop} (h : Agree univ x y) : x = y :=
  funext fun i => propext (h i (mem_univ i))

def lit (i : Fin n) (b : Bool) (j : Fin r) : Slot n r := (i, some (b,j))
def Has (x : Row n r) (i : Fin n) (b : Bool) := ∃ j, x (lit i b j)
def Full (x : Row n r) := ∀ i b, Has x i b
def challenge (x : Row n r) : Word n := fun i => decide (x (i,none))
def Displays (x : Row n r) (w : Word n) := ∀ i b, Has x i b → b = w i
def Good (V : Test n) (x : Row n r) :=
  (∀ i, ∃ b, Has x i b) ∧ ∀ w, Displays x w → V w (challenge x)

theorem doubled {V : Test n} {x : Row n r} (h : ∀ i, ∃ b, Has x i b)
    (i : Fin n) (h₀ : Has x i false) (h₁ : Has x i true) : Good V x := by
  refine ⟨h, fun w hw => ?_⟩
  have bad := (hw i false h₀).trans (hw i true h₁).symm
  contradiction

theorem full_good [NeZero n] {V : Test n} {x : Row n r} (h : Full x) : Good V x :=
  doubled (fun i => ⟨false, h i false⟩) 0 (h 0 false) (h 0 true)

def Keeps (V : Test n) (x : Row n r) (s : Finset (Slot n r)) :=
  ∀ y, Agree s x y → Good V y

/-- Each pair must contribute a pinned positive bit. -/
theorem mandatory {V : Test n} {x : Row n r} {s : Finset (Slot n r)} (h : Keeps V x s)
    (i : Fin n) : ∃ z : Bool × Fin r, (i,some z) ∈ s ∧ x (i,some z) := by
  obtain ⟨b,j,hj⟩ := (h (fun c => c ∈ s ∧ x c)
    (fun c hc => ⟨fun hx => ⟨hc,hx⟩, And.right⟩)).1 i
  exact ⟨(b,j),hj⟩

/-- At equality there is no challenge pin. The literals read off the mask defeat
all challenges, not just the one at the given input. -/
theorem read_mask {V : Test n} {x : Row n r} {s : Finset (Slot n r)} (h : Keeps V x s) :
    n ≤ s.card ∧ (s.card ≤ n → ∃ w, (∀ i, ∃ j, lit i (w i) j ∈ s) ∧ ∀ z, V w z) := by
  choose d hd using mandatory h
  let f : Fin n → Slot n r := fun i => (i, some (d i))
  have sub : univ.image f ⊆ s := by
    intro c hc
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    exact (hd i).1
  have len : (univ.image f).card = n := by
    rw [card_image_of_injective _ (show Function.Injective f from fun _ _ e => congrArg Prod.fst e)]
    simp
  refine ⟨len.ge.trans (card_le_card sub), fun hs => ?_⟩
  have eq := eq_of_subset_of_card_le sub (hs.trans len.ge)
  refine ⟨fun i => (d i).1, fun i => ⟨(d i).2, (hd i).1⟩, fun z => ?_⟩
  let y : Row n r := fun c => match c.2 with
    | none => z c.1 = true
    | some t => t.1 = (d c.1).1
  have hy : Agree s x y := by
    rw [← eq]
    intro c hc
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    exact ⟨fun _ => rfl, fun _ => (hd i).2⟩
  have hz : challenge y = z := by funext i; simp [challenge, y]
  rw [← hz]
  exact (h y hy).2 _ (fun _ _ hb => by obtain ⟨_,hj⟩ := hb; exact hj)

theorem pin_word {V : Test n} {x : Row n r} (hx : Full x) (w : Word n)
    (hw : ∀ z, V w z) : ∃ s, Keeps V x s ∧ s.card ≤ n := by
  unfold Full Has at hx
  choose d hd using hx
  refine ⟨univ.image (fun i => lit i (w i) (d i (w i))), ?_, card_image_le.trans (by simp)⟩
  intro y hy
  have pos : ∀ i, Has y i (w i) := fun i => ⟨d i (w i),
    (hy _ (mem_image_of_mem _ (mem_univ i))).mp (hd i (w i))⟩
  refine ⟨fun i => ⟨_,pos i⟩, fun v hv => ?_⟩
  rw [← show w = v from funext fun i => hv i _ (pos i)]
  exact hw _

theorem bypass [NeZero n] {V : Test n} {x : Row n r} (hx : Full x) :
    ∃ s, Keeps V x s ∧ s.card ≤ n+1 := by
  unfold Full Has at hx
  choose d hd using hx
  let t := univ.image (fun i => lit i false (d i false))
  have ht : t.card ≤ n := card_image_le.trans (by simp)
  refine ⟨insert (lit 0 true (d 0 true)) t, ?_, (card_insert_le ..).trans (Nat.add_le_add_right ht 1)⟩
  intro y hy
  have pos : ∀ i, Has y i false := fun i => ⟨d i false,
    (hy _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))).mp (hd i false)⟩
  exact doubled (fun i => ⟨_,pos i⟩) 0 (pos 0)
    ⟨d 0 true, (hy _ (mem_insert_self ..)).mp (hd 0 true)⟩

/-- Off the full region keep every originally present literal and all challenges. -/
theorem preserve [NeZero r] {V : Test n} {x : Row n r} (hx : Good V x) :
    ∃ s, Keeps V x s ∧ s.card ≤ 3*n := by
  have pick : ∀ i b, ∃ j, Has x i b → x (lit i b j) := by
    intro i b
    by_cases he : Has x i b
    · obtain ⟨j,hj⟩ := he; exact ⟨j,fun _ => hj⟩
    · exact ⟨0,fun h => (he h).elim⟩
  choose d hd using pick
  let f : Fin n × Bool → Slot n r := fun u => lit u.1 u.2 (d u.1 u.2)
  refine ⟨univ.image f ∪ univ.image (fun i : Fin n => ((i,none) : Slot n r)), ?_,
    (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans (by simp; omega))⟩
  intro y hy
  have pos : ∀ i b, Has x i b → Has y i b := fun i b hb => ⟨d i b,
    (hy _ (mem_union_left _ (mem_image_of_mem f (mem_univ (i,b))))).mp (hd i b hb)⟩
  have eq : challenge y = challenge x := by
    funext i
    have he := hy (i,none) (mem_union_right _ (mem_image_of_mem (fun k => (k,none)) (mem_univ i)))
    simp only [challenge, he]
  constructor
  · intro i; obtain ⟨b,hb⟩ := hx.1 i; exact ⟨b,pos i b hb⟩
  · intro w hw; rw [eq]; exact hx.2 w (fun i b hb => hw i b (pos i b hb))

/-- The payload is xored with the test bit. -/
def parity (x : Fin p → Prop) := (univ.filter x).card % 2 = 0

theorem parity_pins {s : Finset (Fin p)} {x : Fin p → Prop}
    (h : ∀ y, Agree s x y → (parity x ↔ parity y)) : s.card = p := by
  suffices s = univ by simp [this]
  apply eq_univ_of_forall
  intro i
  by_contra hi
  let y := fun j => j ≠ i ∧ x j
  let z := fun j => j = i ∨ y j
  have hy : Agree s x y := fun j hj => ⟨fun t => ⟨by rintro rfl; contradiction,t⟩,And.right⟩
  have hz : Agree s x z := by
    intro j hj
    have ne : j ≠ i := by rintro rfl; contradiction
    simp [z,y,ne]
  have e := (h y hy).symm.trans (h z hz)
  have flip : ∀ u v : Fin p → Prop, (∀ j, v j ↔ j = i ∨ u j) → ¬u i →
      ¬(parity u ↔ parity v) := by
    intro u v hv hu eq
    have ins : univ.filter v = insert i (univ.filter u) := by ext; simp [hv]
    have ni : i ∉ univ.filter u := by simp [hu]
    unfold parity at eq
    rw [ins,card_insert_of_notMem ni] at eq
    omega
  exact flip y z (fun _ => Iff.rfl) (by simp [y]) e

structure Input (p g a m n r : ℕ) where
  data : Fin p → Prop
  gate : Fin g → Prop
  bank : Fin a → Fin r → Prop
  rows : Fin (m+1) → Row n r

structure Mask (p g a m n r : ℕ) where
  data : Finset (Fin p)
  gate : Finset (Fin g)
  bank : Fin a → Finset (Fin r)
  rows : Fin (m+1) → Finset (Slot n r)

abbrev Family (p m n : ℕ) := (Fin p → Prop) → Fin (m+1) → Test n
variable (V : Family p m n) (x : Input p g a m n r) (s : Mask p g a m n r)

def cost := s.data.card + s.gate.card + (∑ i, (s.bank i).card) + ∑ i, (s.rows i).card
def Wide := ∀ j, Full (x.rows j)
def Enabled := ∃ i, x.gate i
def Funded := ∀ i, ∃ k, x.bank i k
def Regular := Enabled x ∧ Funded x ∧ Wide x
def Pass := Enabled x ∧ (Wide x → Funded x) ∧ ∀ j, Good (V x.data j) (x.rows j)
def eval := parity x.data ↔ Pass V x

def Matches (y : Input p g a m n r) := Agree s.data x.data y.data ∧ Agree s.gate x.gate y.gate ∧
  (∀ i, Agree (s.bank i) (x.bank i) (y.bank i)) ∧ ∀ j, Agree (s.rows j) (x.rows j) (y.rows j)
def Cert := ∀ y, Matches x s y → (eval V x ↔ eval V y)

theorem regular_pass [NeZero n] (hx : Regular x) : Pass V x :=
  ⟨hx.1, fun _ => hx.2.1, fun j => full_good (hx.2.2 j)⟩

theorem cert_of_pass (data : s.data = univ)
    (h : ∀ y, Matches x s y → (Pass V x ↔ Pass V y)) : Cert V x s := by
  intro y hy
  have e : x.data = y.data := fixed (data ▸ hy.1)
  exact iff_congr (by rw [e]) (h y hy)

theorem follows [NeZero n] (hx : Regular x) (hc : Cert V x s)
    (y : Input p g a m n r) (hy : Matches x s y) (e : x.data = y.data) : Pass V y := by
  have t := hc y hy
  unfold eval at t
  rw [e] at t
  have h := regular_pass V x hx
  by_cases b : parity y.data <;> simpa [b,h] using t

theorem necessary [NeZero n] (hx : Regular x) (hc : Cert V x s) :
    p+1+a + (∑ j, (s.rows j).card) ≤ cost s ∧ ∀ j, Keeps (V x.data j) (x.rows j) (s.rows j) := by
  have hd : s.data.card = p := by
    apply parity_pins (x := x.data)
    intro y hy
    have eq := hc {x with data := y} ⟨hy,fun _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
    have ok := regular_pass V {x with data := y} hx
    simpa only [eval, regular_pass V x hx, ok, iff_true] using eq
  have hg : 1 ≤ s.gate.card := by
    have ok := follows V x s hx hc {x with gate := fun i => i ∈ s.gate ∧ x.gate i}
      ⟨fun _ _ => Iff.rfl,fun _ hi => ⟨fun t => ⟨hi,t⟩,And.right⟩,
        fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩ rfl
    obtain ⟨i,hi,_⟩ := ok.1
    exact card_pos.mpr ⟨i,hi⟩
  have ha : a ≤ ∑ i, (s.bank i).card := by
    have ok := follows V x s hx hc {x with bank := fun i k => k ∈ s.bank i ∧ x.bank i k}
      ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ hk => ⟨fun t => ⟨hk,t⟩,And.right⟩,
        fun _ _ _ => Iff.rfl⟩ rfl
    calc
      a = ∑ _ : Fin a, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => by
        obtain ⟨k,hk,_⟩ := ok.2.1 hx.2.2 i
        exact card_pos.mpr ⟨k,hk⟩
  refine ⟨by unfold cost; omega, ?_⟩
  intro j y hy
  let z := {x with rows := fun i => if i = j then y else x.rows i}
  have hz : Matches x s z := by
    refine ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,?_⟩
    intro i
    by_cases h : i = j
    · subst i; simpa [z] using hy
    · simp only [z,ite_eq_right h]; exact fun _ _ => Iff.rfl
  simpa [z] using (follows V x s hx hc z hz rfl).2.2 j

def budget (p a m n : ℕ) := p + (a + (m+1)*n + m)

/-- K forces a mixed row. K+1 still forces some row. -/
theorem extract [NeZero n] (hx : Regular x) (hc : Cert V x s) (d : ℕ) (hd : d ≤ 1)
    (bound : cost s ≤ budget p a m n + d) :
    ∃ j, (d = 0 → j ≠ 0) ∧ ∃ w, (∀ i, ∃ k, lit i (w i) k ∈ s.rows j) ∧ ∀ z, V x.data j w z := by
  obtain ⟨base,keeps⟩ := necessary V x s hx hc
  let t : Fin (m+1) → ℕ := fun j => if j = 0 then 1-d else 0
  have st : ∑ j, t j = 1-d := by rw [sum_eq_single 0] <;> simp_all [t]
  have hsum : ∑ j, ((s.rows j).card + t j) < ∑ _ : Fin (m+1), (n+1) := by
    rw [sum_add_distrib, st, sum_const_nat (m := n+1) (fun _ _ => rfl), card_univ,
      Fintype.card_fin, Nat.mul_add, Nat.mul_one]
    unfold budget at bound
    omega
  obtain ⟨j,_,hj⟩ := exists_lt_of_sum_lt hsum
  obtain ⟨lo,read⟩ := read_mask (keeps j)
  refine ⟨j,?_,read (by omega)⟩
  intro e ej; subst j; simp [t,e] at hj; omega

/-- Assemble independent certificates, paying exactly one per gate and anchor. -/
theorem assemble (hx : Regular x) (u : Fin (m+1) → Finset (Slot n r))
    (hu : ∀ i, Keeps (V x.data i) (x.rows i) (u i)) :
    ∃ s, Cert V x s ∧ cost s = p+1+a + ∑ j, (u j).card := by
  obtain ⟨i,hi⟩ := hx.1
  choose k hk using hx.2.1
  let z : Mask p g a m n r := ⟨univ,{i},fun j => {k j},u⟩
  refine ⟨z,cert_of_pass V x z rfl ?_,by simp [cost,z]⟩
  intro y hy
  have e : x.data = y.data := fixed hy.1
  have h : Pass V y := by
    refine ⟨⟨i,(hy.2.1 i (mem_singleton_self i)).mp hi⟩,
      fun _ j => ⟨k j,(hy.2.2.1 j _ (mem_singleton_self _)).mp (hk j)⟩,?_⟩
    rw [← e]; exact fun j => hu j _ (hy.2.2.2 j)
  exact iff_of_true ⟨hx.1,fun _ => hx.2.1,fun j => hu j _ (fun _ _ => Iff.rfl)⟩ h

/-- A set D of bypassed rows is paid for one bit at a time. -/
theorem select [NeZero n] (hx : Regular x) (D : Finset (Fin (m+1)))
    (answers : ∀ j ∉ D, ∃ w, ∀ z, V x.data j w z) :
    ∃ s, Cert V x s ∧ cost s ≤ p+1+a+(m+1)*n+D.card := by
  have pick : ∀ j, ∃ u, Keeps (V x.data j) (x.rows j) u ∧ u.card ≤ n + if j ∈ D then 1 else 0 := by
    intro j
    by_cases hj : j ∈ D
    · rw [ite_eq_left hj]; exact bypass (hx.2.2 j)
    · rw [ite_eq_right hj,Nat.add_zero]
      obtain ⟨w,hw⟩ := answers j hj
      exact pin_word (hx.2.2 j) w hw
  choose u hu using pick
  obtain ⟨z,hz,hcost⟩ := assemble V x hx u (fun i => (hu i).1)
  have hsum := sum_le_sum (s := univ) (fun i _ => (hu i).2)
  rw [sum_add_distrib] at hsum
  rw [sum_const_nat (m := n) (fun _ _ => rfl),card_univ,Fintype.card_fin] at hsum
  have e : (∑ j : Fin (m+1), if j ∈ D then 1 else 0) = D.card := by
    rw [← sum_filter]; simp
  rw [e] at hsum
  exact ⟨z,hz,by omega⟩

/-- Enough space to store one failed row, a failed bank test, or the
non-full-row override. -/
structure Fits (g a m n r : ℕ) : Prop where
  size : g = a + (m+1)*n + m
  failure : n*(2*r+1) ≤ g
  bank : 2*((m+1)*n) + r ≤ g
  overrideCost : 1 + 3*((m+1)*n) + r ≤ g

theorem parameters [NeZero n] : Fits (5*((m+1)*n)+m) (4*((m+1)*n)) m n m := by
  have hn := NeZero.pos n
  have he := Nat.mul_le_mul_left (m+1) hn
  rw [Nat.mul_one] at he
  have h : n*(2*m+1) = 2*(m*n)+n := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm n, Nat.mul_assoc]
  rw [Nat.add_mul,Nat.one_mul] at he
  constructor <;> rw [Nat.add_mul m 1 n,Nat.one_mul] <;> omega

private theorem singleCost {ι κ : Type} [Fintype ι] [DecidableEq ι] (j : ι)
    (t : Finset κ) : (∑ i : ι, (if i = j then t else ∅).card) = t.card := by
  rw [sum_eq_single j] <;> simp_all

/-- All exceptional inputs have efficient certificates, without solving any query. -/
theorem exceptional [NeZero r] (fit : Fits g a m n r) (hx : ¬Regular x) :
    ∃ s, Cert V x s ∧ cost s ≤ p+g := by
  by_cases en : Enabled x
  swap
  · let z : Mask p g a m n r := ⟨univ,univ,fun _ => ∅,fun _ => ∅⟩
    refine ⟨z,cert_of_pass V x z rfl ?_,by simp [z,cost]⟩
    intro y hy
    have eg : x.gate = y.gate := fixed hy.2.1
    have ne : ¬Enabled y := fun t => en (by unfold Enabled; rw [eg]; exact t)
    simp [Pass,en,ne]
  by_cases good : ∀ j, Good (V x.data j) (x.rows j)
  swap
  · obtain ⟨j,hj⟩ := not_forall.mp good
    let z : Mask p g a m n r := ⟨univ,∅,fun _ => ∅,fun i => if i = j then univ else ∅⟩
    refine ⟨z,cert_of_pass V x z rfl ?_,?_⟩
    · intro y hy
      have ed : x.data = y.data := fixed hy.1
      have er : x.rows j = y.rows j := fixed (by simpa [z] using hy.2.2.2 j)
      exact iff_of_false (fun h => hj (h.2.2 j)) (fun h => hj (by rw [ed,er]; exact h.2.2 j))
    · unfold cost z
      simp only [card_univ,Fintype.card_fin,card_empty,sum_const_zero,Nat.add_zero]
      rw [singleCost]
      simpa [Slot,Fintype.card_prod,Fintype.card_option] using fit.failure
  by_cases wide : Wide x
  · have nf : ¬Funded x := fun h => hx ⟨en,h,wide⟩
    obtain ⟨i,hi⟩ := not_forall.mp nf
    have hw : ∀ j l b, ∃ k, x.rows j (lit l b k) := wide
    choose d hd using hw
    let f := fun j (u : Fin n × Bool) => lit u.1 u.2 (d j u.1 u.2)
    let z : Mask p g a m n r := ⟨univ,∅,fun t => if t = i then univ else ∅,fun j => univ.image (f j)⟩
    refine ⟨z,cert_of_pass V x z rfl ?_,?_⟩
    · intro y hy
      have ew : Wide y := fun j l b => ⟨d j l b,
        (hy.2.2.2 j _ (mem_image_of_mem (f j) (mem_univ (l,b)))).mp (hd j l b)⟩
      have eb : x.bank i = y.bank i := fixed (by simpa [z] using hy.2.2.1 i)
      exact iff_of_false (fun h => nf (h.2.1 wide)) (fun h => hi (by rw [eb]; exact h.2.1 ew i))
    · have hsum := sum_le_sum (s := univ) (fun j _ => (show (univ.image (f j)).card ≤ n*2 from
        card_image_le.trans (by simp)))
      rw [sum_const_nat (m := n*2) (fun _ _ => rfl),card_univ,Fintype.card_fin,
        ← Nat.mul_assoc,Nat.mul_comm _ 2] at hsum
      unfold cost z
      rw [singleCost]
      simp only [card_univ,Fintype.card_fin,card_empty]
      have := fit.bank
      omega
  · obtain ⟨j,hj⟩ := not_forall.mp wide
    obtain ⟨i,hi⟩ := not_forall.mp hj
    obtain ⟨b,hb⟩ := not_forall.mp hi
    obtain ⟨k,hk⟩ := en
    choose u hu using fun j => preserve (good j)
    let t := univ.image (lit i b : Fin r → Slot n r)
    let v := fun l => u l ∪ (if l = j then t else ∅)
    let z : Mask p g a m n r := ⟨univ,{k},fun _ => ∅,v⟩
    refine ⟨z,cert_of_pass V x z rfl ?_,?_⟩
    · intro y hy
      have ed : x.data = y.data := fixed hy.1
      have ny : ¬Wide y := by
        intro w
        obtain ⟨l,hl⟩ := w j i b
        have hm : lit i b l ∈ v j := mem_union_right _ (by
          rw [ite_eq_left rfl]; exact mem_image_of_mem _ (mem_univ l))
        exact hb ⟨l,(hy.2.2.2 j _ hm).mpr hl⟩
      refine iff_of_true ⟨⟨k,hk⟩,fun h => (wide h).elim,good⟩
        ⟨⟨k,(hy.2.1 _ (mem_singleton_self _)).mp hk⟩,fun h => (ny h).elim,?_⟩
      rw [← ed]
      exact fun l => (hu l).1 _ (fun c hc => hy.2.2.2 l c (mem_union_left _ hc))
    · have hsum := sum_le_sum (s := univ) (fun l _ => (show (v l).card ≤ 3*n +
          (if l = j then t else ∅).card from (card_union_le ..).trans (Nat.add_le_add (hu l).2 (le_refl _))))
      rw [sum_add_distrib,singleCost,sum_const_nat (m := 3*n) (fun _ _ => rfl),card_univ,
        Fintype.card_fin,Nat.mul_left_comm] at hsum
      have ht : t.card ≤ r := card_image_le.trans (by simp)
      simp only [cost,z,card_univ,Fintype.card_fin,card_singleton,card_empty,sum_const_zero]
      have := fit.overrideCost
      omega

/-- A closed gate on a full, funded input forces all gate and payload bits. -/
theorem tight [NeZero n] [NeZero r] :
    ∃ x : Input p g a m n r, ∀ s, Cert V x s → p+g ≤ cost s := by
  let x : Input p g a m n r := ⟨fun _ => False,fun _ => False,fun _ _ => True,fun _ _ => True⟩
  have off : ¬Pass V x := fun h => by obtain ⟨_,hi⟩ := h.1; exact hi
  refine ⟨x,fun s hc => ?_⟩
  have hd : s.data.card = p := by
    apply parity_pins (x := x.data)
    intro y hy
    have h := hc {x with data := y} ⟨hy,fun _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
    have no : ¬Pass V {x with data := y} := fun t => by obtain ⟨_,hi⟩ := t.1; exact hi
    simpa only [eval,off,no,iff_false,not_iff_not] using h
  have hg : s.gate = univ := by
    apply eq_univ_of_forall
    intro i
    by_contra hi
    let y := {x with gate := fun j => j = i}
    have ok : Regular y := ⟨⟨i,rfl⟩,fun _ => ⟨0,trivial⟩,fun _ _ _ => ⟨0,trivial⟩⟩
    have mt : Matches x s y := by
      refine ⟨fun _ _ => Iff.rfl,?_,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
      intro j hj; exact iff_of_false id (fun e => hi (e ▸ hj))
    have h := hc y mt
    simp only [eval,off,regular_pass V y ok,iff_false,iff_true] at h
    change (¬parity x.data ↔ parity x.data) at h
    exact (fun hn => hn (h.mp hn)) (fun hp => h.mpr hp hp)
  simp only [cost,hd,hg,card_univ,Fintype.card_fin]
  omega

/-- The minimum global budget is exactly p+g. -/
theorem global [NeZero n] [NeZero r] [NeZero m] (fit : Fits g a m n r)
    (total : ∀ data j, ∃ w, ∀ z, V data j w z) :
    (∀ x : Input p g a m n r, ∃ s, Cert V x s ∧ cost s ≤ p+g) ∧
    (∃ x : Input p g a m n r, ∀ s, Cert V x s → p+g ≤ cost s) := by
  refine ⟨fun y => ?_,tight V⟩
  by_cases hy : Regular y
  · obtain ⟨z,hz,hc⟩ := select V y hy ∅ (fun j _ => total _ j)
    have := fit.size
    have := NeZero.pos m
    simp only [card_empty] at hc
    exact ⟨z,hz,by omega⟩
  exact exceptional V y fit hy

theorem inversion [NeZero n] (fit : Fits g a m n r) (hx : Regular x)
    (special : ∃ w, ∀ z, V x.data 0 w z) : ∃ s, Cert V x s ∧ cost s ≤ p+g+1 := by
  obtain ⟨z,hz,hc⟩ := select V x hx (univ.erase 0) (by
    intro j hj; have : j = 0 := by simpa using hj
    rw [this]; exact special)
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hc
  have := fit.size
  exact ⟨z,hz,by omega⟩

theorem easy [NeZero n] [NeZero r] (fit : Fits g a m n r) :
    ∃ s, Cert V x s ∧ cost s ≤ p+g+2 := by
  by_cases hx : Regular x
  · obtain ⟨z,hz,hc⟩ := select V x hx univ (fun j hj => (hj (mem_univ j)).elim)
    rw [card_univ,Fintype.card_fin] at hc
    have := fit.size
    exact ⟨z,hz,by omega⟩
  obtain ⟨z,hz,hc⟩ := exceptional V x fit hx
  exact ⟨z,hz,by omega⟩

#print axioms global
#print axioms extract
#print axioms inversion
#print axioms easy
#print axioms parameters
end
end Adjacent
