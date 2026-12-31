module

public import DenseHCFactor
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

variable {V : Type} {f : V → V} {v : V}

def Closed (f : V → V) (P : V → Prop) : Prop := ∀ i, P i → P (f i)

def Reach (f : V → V) (v w : V) : Prop := ∀ P, Closed f P → P v → P w

theorem reach_self (f : V → V) (v : V) : Reach f v v := fun _ _ h => h

theorem reach_closed (f : V → V) (v : V) : Closed f (Reach f v) :=
  fun i hi P hp hv => hp i (hi P hp hv)

theorem Closed.back [Finite V] {P : V → Prop} (hp : Closed f P) (inj : Function.Injective f)
    (i : V) (hi : P (f i)) : P i := by
  let g : {x // P x} → {x // P x} := fun x => ⟨f x, hp _ x.2⟩
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h))
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hg) ⟨f i, hi⟩
  have e : x.val = i := inj (congrArg Subtype.val hx)
  exact e ▸ x.property

noncomputable def exchange (f : V → V) (a b i : V) : V :=
  if i = a then f b else if i = b then f a else f i

/-- Swapping the successors at two different cycles joins the entire first cycle
to the second. The orbit is specified by induction, without choosing an order. -/
theorem exchange_grows [Finite V] (inj : Function.Injective f)
    {a b : V} (ha : Reach f v a) (hb : ¬ Reach f v b) :
    (∀ i, Reach f v i → Reach (exchange f a b) v i) ∧ Reach (exchange f a b) v b := by
  let P := Reach f v
  let Q := Reach (exchange f a b) v
  have hp : Closed f P := reach_closed _ _
  have hq : Closed (exchange f a b) Q := reach_closed _ _
  have ab : a ≠ b := fun e => hb (e ▸ ha)
  have jump : Q a → Q b := by
    intro h
    by_contra hn
    let S := fun i => ¬ P i ∧ Q i
    have hs : Closed f S := by
      intro i hi
      have ia : i ≠ a := fun e => hi.1 (e.symm ▸ ha)
      have ib : i ≠ b := fun e => hn (e ▸ hi.2)
      exact ⟨fun h' => hi.1 (hp.back inj _ h'), by simpa [exchange, ia, ib] using hq i hi.2⟩
    have sf : S (f b) := ⟨fun h' => hb (hp.back inj _ h'), by simpa [exchange] using hq a h⟩
    exact hn (hs.back inj b sf).2
  have together : Closed f (fun i => P i ∧ Q i) := by
    intro i hi
    refine ⟨hp _ hi.1, ?_⟩
    by_cases ia : i = a
    · subst i; simpa [exchange, ab.symm] using hq b (jump hi.2)
    · have ib : i ≠ b := fun e => hb (e ▸ hi.1)
      simpa [exchange, ia, ib] using hq i hi.2
  have sub : ∀ i, P i → Q i := fun _ h =>
    (h _ together ⟨reach_self _ _, reach_self _ _⟩).2
  exact ⟨sub, jump (sub _ ha)⟩

/-- Abstract Euler joining criterion. `Allowed` describes admissible completed
permutations. An exchange across every proper orbit suffices. -/
theorem join_cycles [Fintype V] (v : V) (Allowed : (V → V) → Prop)
    (seed : ∃ f, Allowed f) (inj : ∀ f, Allowed f → Function.Injective f)
    (cross : ∀ f, Allowed f → ∀ P, Closed f P → P v → (∃ b, ¬ P b) →
      ∃ a b, P a ∧ ¬ P b ∧ Allowed (exchange f a b)) :
    ∃ f, Allowed f ∧ OneCycle f := by
  let S := univ.filter Allowed
  let R := fun f => univ.filter (Reach f v)
  obtain ⟨g, hg⟩ := seed
  have ne : S.Nonempty := ⟨g, mem_filter.mpr ⟨mem_univ _, hg⟩⟩
  obtain ⟨f, hf, hm⟩ := exists_max_image S (fun f => (R f).card) ne
  have ok := (mem_filter.mp hf).2
  have hi := inj f ok
  have all : ∀ i, Reach f v i := by
    intro i
    by_contra h
    obtain ⟨a,b,ha,hb,he⟩ := cross f ok _ (reach_closed f v) (reach_self f v) ⟨i,h⟩
    obtain ⟨sub, hit⟩ := exchange_grows hi ha hb
    have lt : R f ⊂ R (exchange f a b) := by
      refine ⟨fun j hj => mem_filter.mpr ⟨mem_univ _, sub _ (mem_filter.mp hj).2⟩, ?_⟩
      intro back
      exact hb (mem_filter.mp (back (mem_filter.mpr ⟨mem_univ _, hit⟩))).2
    exact (not_lt_of_ge (hm _ (mem_filter.mpr ⟨mem_univ _, he⟩))) (card_lt_card lt)
  refine ⟨f, ok, ?_⟩
  intro P hp i hip j
  have hv : P v := by
    by_contra hn
    have comp : Closed f (fun a => ¬ P a) := fun a h h' => h (Closed.back hp hi a h')
    exact all i _ comp hn hip
  exact all j P hp hv

end DenseHC.Factor
