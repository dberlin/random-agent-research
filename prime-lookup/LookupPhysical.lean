module

public import LookupMoment

@[expose] public section

namespace PrimeLookup

open Finset
open scoped Classical

noncomputable section

/-- One *outgoing occurrence* of a bottom gate. A pin stores a coordinate and
its required value. Lists retain repeated and inconsistent pins. An OR is a
complemented conjunction with the required values reversed; an empty gate is
constant. Different occurrences may have identical data. -/
structure BottomWire (I : Type*) (b : ℕ) where
  addr : I → List (Fin b × Bool)
  table : List ((Fin b → Bool) × Bool)
  neg : Bool

namespace BottomWire

variable {I E : Type*} {b : ℕ}

def holds {α : Type*} (pins : List (α × Bool)) (v : α → Bool) : Prop :=
  ∀ p ∈ pins, v p.1 = p.2

/-- The only table information needed by a live occurrence. -/
def tableBit (w : BottomWire I b) (y : (Fin b → Bool) → Bool) : Bool :=
  decide (holds w.table y)

def signed (w : BottomWire I b) (pass : Prop) : Bool :=
  if pass then !w.neg else w.neg

def eval (w : BottomWire I b) (y : (Fin b → Bool) → Bool) (x : I → Fin b → Bool) : Bool :=
  w.signed (w.tableBit y = true ∧ ∀ j, holds (w.addr j) (x j))

/-- Direct literal skips use unary occurrences, with either polarity. -/
def unaryAddr [DecidableEq I] (i : I) (p : Fin b × Bool) : BottomWire I b :=
  ⟨Function.update (fun _ => []) i [p], [], false⟩

def unaryTable (p : (Fin b → Bool) × Bool) : BottomWire I b :=
  ⟨fun _ => [], [p], false⟩

theorem eval_unaryAddr [DecidableEq I] (i : I) (p : Fin b × Bool)
    (y : (Fin b → Bool) → Bool) (x : I → Fin b → Bool) :
    (unaryAddr i p).eval y x = decide (x i p.1 = p.2) := by
  have h : (∀ j, holds ((unaryAddr i p).addr j) (x j)) ↔ x i p.1 = p.2 := by
    constructor
    · intro hall
      simpa [unaryAddr, holds] using hall i
    · intro hp j
      by_cases hj : j = i
      · subst j; simpa [unaryAddr, holds] using hp
      simp [unaryAddr, holds, Function.update_of_ne hj]
  simp only [eval, h]
  simp [signed, tableBit, unaryAddr, holds]

theorem eval_unaryTable (p : (Fin b → Bool) × Bool)
    (y : (Fin b → Bool) → Bool) (x : I → Fin b → Bool) :
    (unaryTable p).eval y x = decide (y p.1 = p.2) := by
  simp [eval, signed, tableBit, unaryTable, holds]

/-- Known function of the free address once the table bit is supplied. -/
def decode (w : BottomWire I b) (i : I) (t : Bool) (u : Fin b → Bool) : Bool :=
  w.signed (t = true ∧ holds (w.addr i) u)

variable [Fintype I]

def A (w : BottomWire I b) : Finset I := univ.filter fun j => w.addr j ≠ []

theorem mem_A (w : BottomWire I b) (j : I) : j ∈ w.A ↔ w.addr j ≠ [] := by
  simp [A]

def live (w : BottomWire I b) (i : I) (x : I → Fin b → Bool) : Prop :=
  i ∈ w.A ∧ ∀ j, j ≠ i → holds (w.addr j) (x j)

theorem live_congr (w : BottomWire I b) (i : I) {x x' : I → Fin b → Bool}
    (h : ∀ j, j ≠ i → x j = x' j) : w.live i x ↔ w.live i x' := by
  unfold live
  apply and_congr_right
  intro _
  exact forall_congr' fun j => forall_congr' fun hj => by rw [h j hj]

/-- The off-support hypothesis of `lookupWireBound`. -/
theorem hoff (W : E → BottomWire I b) :
    ∀ e i, i ∉ (W e).A → ∀ x, ¬ (W e).live i x :=
  fun _ _ hi _ h => hi h.1

variable [DecidableEq I]

/-- On the event, one bit in every block in `S` is prescribed. Overwriting
these coordinates embeds the event times `2^|S|` into the full uniform cube. -/
private theorem pinned_prob (q : (I → Fin b → Bool) → Prop) (S : Finset I)
    (hp : ∀ j ∈ S, ∃ p : Fin b × Bool, ∀ x, q x → x j p.1 = p.2) :
    enableProb q ≤ 1 / (2 : ℝ) ^ S.card := by
  choose pin hpin using (fun j : S => hp j.val j.property)
  let write (z : {x // q x} × (↥S → Bool)) (j : I) :=
    if hj : j ∈ S then Function.update (z.1.val j) (pin ⟨j, hj⟩).1 (z.2 ⟨j, hj⟩)
    else z.1.val j
  have inj : Function.Injective write := by
    intro a c h
    apply Prod.ext
    · apply Subtype.ext
      funext j k
      have he := congrFun (congrFun h j) k
      by_cases hj : j ∈ S
      · by_cases hk : k = (pin ⟨j, hj⟩).1
        · subst k
          exact (hpin ⟨j, hj⟩ _ a.1.property).trans (hpin ⟨j, hj⟩ _ c.1.property).symm
        simpa only [write, dite_eq_left hj, Function.update_of_ne hk] using he
      simpa only [write, dite_eq_right hj] using he
    · funext j
      simpa only [write, dite_eq_left j.property, Function.update_self] using
        congrFun (congrFun h j.val) (pin j).1
  have hc := Fintype.card_le_of_injective write inj
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_coe] at hc
  rw [enableProb, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hc

/-- The survival hypothesis of `lookupWireBound`, with no assumptions about
consistency of pins, sharing, or independence between occurrences. -/
theorem hprob (W : E → BottomWire I b) :
    ∀ e i, i ∈ (W e).A → enableProb ((W e).live i) ≤ 1 / (2 : ℝ) ^ ((W e).A.card - 1) := by
  intro e i hi
  rw [← card_erase_of_mem hi]
  apply pinned_prob
  intro j hj
  obtain ⟨hne, hmem⟩ := mem_erase.mp hj
  have hn := ((W e).mem_A j).mp hmem
  exact ⟨((W e).addr j).head hn, fun _ hx => hx.2 j hne _ (List.head_mem hn)⟩

section

variable (w : BottomWire I b) (i : I) (x : I → Fin b → Bool)

omit [Fintype I] in
private theorem holds_update (u : Fin b → Bool) :
    (∀ j, holds (w.addr j) (Function.update x i u j)) ↔
      holds (w.addr i) u ∧ ∀ j, j ≠ i → holds (w.addr j) (x j) := by
  constructor
  · intro h
    exact ⟨by simpa using h i, fun j hj => by simpa only [Function.update_of_ne hj] using h j⟩
  rintro ⟨hu, ho⟩ j
  by_cases hj : j = i
  · subst j; simpa using hu
  simpa only [Function.update_of_ne hj] using ho j hj

theorem eval_update_of_live (h : w.live i x) (y : (Fin b → Bool) → Bool) (u : Fin b → Bool) :
    w.eval y (Function.update x i u) = w.decode i (w.tableBit y) u := by
  have he := (w.holds_update i x u).trans (and_iff_left h.2)
  simp only [eval, decode, he]

theorem eval_update_of_not_live (h : ¬ w.live i x) (y : (Fin b → Bool) → Bool)
    (u : Fin b → Bool) : w.eval y (Function.update x i u) = w.eval y x := by
  have he : (∀ j, holds (w.addr j) (Function.update x i u j)) ↔
      ∀ j, holds (w.addr j) (x j) := by
    have hself := w.holds_update i x (x i)
    rw [Function.update_eq_self] at hself
    rw [holds_update, hself]
    by_cases hi : i ∈ w.A
    · have ho : ¬ ∀ j, j ≠ i → holds (w.addr j) (x j) := fun hs => h ⟨hi, hs⟩
      simp [ho]
    have hn := not_not.mp (mt (w.mem_A i).mpr hi)
    simp [hn, holds]
  simp only [eval, he]

end

variable [Fintype E] (W : E → BottomWire I b) (i : I) (x : I → Fin b → Bool)

/-- The decoder knows the entire set, including any skips. -/
def liveSet (W : E → BottomWire I b) (i : I) (x : I → Fin b → Bool) : Finset E :=
  univ.filter fun e => (W e).live i x

omit [DecidableEq I] in
theorem liveSet_congr {x x' : I → Fin b → Bool} (h : ∀ j, j ≠ i → x j = x' j) :
    liveSet W i x = liveSet W i x' :=
  filter_congr fun e _ => (W e).live_congr i h

/-- Joint codebook for the live inputs to the next layers. -/
def known (W : E → BottomWire I b) (i : I) (x : I → Fin b → Bool)
    (k : ↥(liveSet W i x) → Bool) (u : Fin b → Bool) (e : ↥(liveSet W i x)) : Bool :=
  (W e).decode i (k e) u

omit [DecidableEq I] in
theorem card_code : Fintype.card (↥(liveSet W i x) → Bool) =
    2 ^ liveCount (fun e => (W e).live) i x := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rfl

/-- A single codeword describes all live rows simultaneously. The other
occurrences need only arbitrary constants, independent of the free address. -/
theorem rows (y : (Fin b → Bool) → Bool) :
    ∃ (k : ↥(liveSet W i x) → Bool) (c : E → Bool), ∀ u e,
      (W e).eval y (Function.update x i u) =
        if h : e ∈ liveSet W i x then known W i x k u ⟨e, h⟩ else c e := by
  refine ⟨fun e => (W e).tableBit y, fun e => (W e).eval y x, ?_⟩
  intro u e
  split
  · rename_i h
    exact (W e).eval_update_of_live i x (mem_filter.mp h).2 y u
  · rename_i h
    exact (W e).eval_update_of_not_live i x (fun hl => h (mem_filter.mpr ⟨mem_univ _, hl⟩)) y u

end BottomWire

end

end PrimeLookup
