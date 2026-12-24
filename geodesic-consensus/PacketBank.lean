module

public import PacketCuts
public import PacketSchedule

@[expose] public section
namespace GeodesicConsensus.Reference
open Finset Equiv Switch
open scoped Classical
noncomputable section

/-- Fix a physical layout and the original words on the ordered buffers. -/
structure Bank (I B K : Type) [Fintype B] (P : ℕ) where
  w : I ⊕ (Fin P × B) ≃ K
  u : Fin P → Word B
  a : ℕ
  H : ℕ
  j : ℕ
  size : Fintype.card B = 2*a
  width : 2 ≤ H
  room : 2*H ≤ a

namespace Bank
variable {I B K : Type} [Fintype B]
  {P k b : ℕ} {S : Word I} (L : Bank I B K P)

abbrev Outside (t : Fin P) (B : Type) := {q : Fin P // q ≠ t} × B

/-- Expose one buffer beside the active coordinates. -/
def expose (t : Fin P) : (I ⊕ B) ⊕ Outside t B ≃ K :=
  Equiv.trans {
    toFun := fun z => match z with
      | .inl (.inl x) => .inl x
      | .inl (.inr y) => .inr (t,y)
      | .inr (q,y) => .inr (q.val,y)
    invFun := fun z => match z with
      | .inl x => .inl (.inl x)
      | .inr (q,y) => if h : q = t then .inl (.inr y) else .inr (⟨q,h⟩,y)
    left_inv := by
      rintro ((x|y)|⟨q,y⟩)
      · rfl
      · simp
      · simp [q.property]
    right_inv := by
      rintro (x|⟨q,y⟩)
      · rfl
      · by_cases h : q = t <;> simp [h]
  } L.w

def oriented (n : ℕ) (q : Fin P) : Word B :=
  if q.val < n then antipode (L.u q) else L.u q

def word (n : ℕ) (x : Word I) : Word K :=
  Sum.elim x (fun z => L.oriented n z.1 z.2) ∘ L.w.symm

def exterior (t : Fin P) (n : ℕ) : Word (Outside t B) :=
  fun z => L.oriented n z.1.val z.2

private lemma install (t : Fin P) (n r : ℕ) (x : Word I) (v : Word B)
    (own : v = L.oriented n t) (away : ∀ q : Fin P, q ≠ t → L.oriented r q = L.oriented n q) :
    Packet.assemble (L.expose t) (L.exterior t r) v x = L.word n x := by
  funext z
  obtain ⟨z,rfl⟩ := (L.expose t).surjective z
  rw [Packet.assemble,Function.comp_apply,Equiv.symm_apply_apply,word,Function.comp_apply,
    expose,Equiv.trans_apply,Equiv.symm_apply_apply]
  rcases z with ((i|y)|⟨q,y⟩)
  · rfl
  · exact congrFun own y
  · exact congrFun (away q.val q.property) y

lemma initial (t : Fin P) (x : Word I) :
    Packet.assemble (L.expose t) (L.exterior t 0) (L.u t) x = L.word 0 x :=
  L.install t 0 0 x _ (by simp [oriented]) (fun _ _ => rfl)

lemma enter (t : Fin P) (x : Word I) :
    Packet.assemble (L.expose t) (L.exterior t t.val) (L.u t) x = L.word t.val x :=
  L.install t t.val t.val x _ (by simp [oriented]) (fun _ _ => rfl)

lemma leave (t : Fin P) (x : Word I) :
    Packet.assemble (L.expose t) (L.exterior t t.val) (antipode (L.u t)) x = L.word (t.val+1) x := by
  refine L.install t _ _ x _ (by simp [oriented]) ?_
  intro q h
  have ne : q.val ≠ t.val := fun eq => h (Fin.ext eq)
  simp only [oriented,show q.val < t.val+1 ↔ q.val < t.val by omega]

variable [Fintype I] [DecidableEq I] [DecidableEq B]
  (F : Word K → Bool) (C : Cuts k b P) (O : ActiveOrder S k)

def rule (t : Fin P) (z : Word (I ⊕ B)) :=
  F (Sum.elim z (L.exterior t t.val) ∘ (L.expose t).symm)

def leg (i : Fin C.count) : Leg F S B where
  E := Outside (C.slot i) B
  w := L.expose (C.slot i)
  u := L.exterior (C.slot i) 0
  v := L.exterior (C.slot i) i.val
  b := L.u (C.slot i)
  a := L.a
  H := L.H
  j := L.j
  size := L.size
  width := L.width
  room := L.room
  n := 2*C.extra i
  P := O.packet _ (C.bound i) (reverse_event (L.rule F (C.slot i)) L.size L.width L.room L.j)
  chain := O.chain _ (reverse_event (L.rule F (C.slot i)) L.size L.width L.room L.j) (C.bound i)

/-- The very same physical word occurs on both sides of each boundary,
with all earlier buffers complemented and every later one untouched. -/
def schedule : Schedule F S B C.count where
  leg := L.leg F C O
  origin := L.word 0
  boundary i σ := L.word i.val (O.x (C.cut i) ∘ σ)
  same i := funext fun s => L.initial (C.slot i) s
  enter i := by
    funext σ
    change Packet.assemble (L.expose (C.slot i)) (L.exterior (C.slot i) (C.slot i).val)
      (L.u (C.slot i)) ((O.packet _ (C.bound i)
        (reverse_event (L.rule F (C.slot i)) L.size L.width L.room L.j)).first ∘ σ) = _
    rw [L.enter,O.first]
    rfl
  leave i := by
    funext σ
    change Packet.assemble (L.expose (C.slot i)) (L.exterior (C.slot i) (C.slot i).val)
      (antipode (L.u (C.slot i))) ((O.packet _ (C.bound i)
        (reverse_event (L.rule F (C.slot i)) L.size L.width L.room L.j)).last ∘ σ) = _
    rw [L.leave,O.last,C.step]
    rfl

theorem bill [Fintype K] [DecidableEq K] (s : Word I) (weight : ones s = ones S) :
    ((2*k : ℕ) : ℝ) ≤ W F (L.word 0 s) + (L.schedule F C O).launches s +
      2*b*(L.schedule F C O).internalCost s := by
  have len : (L.schedule F C O).length = 2*k := C.length
  rw [← len]
  apply (L.schedule F C O).bill s weight b
  intro i
  change 2*C.extra i+2 ≤ 2*b
  have := C.cap i
  omega

theorem moment {p : ℝ} (hp : 1 ≤ p) :
    (layerMean (ones S) (fun s => (L.schedule F C O).internalCost s ^ p)) ^ (1/p) ≤
      (2*Real.sqrt L.H + 2*Real.sqrt p) * ActiveOrder.potential S k := by
  let D := fun i : Fin C.count => physical (L.rule F (C.slot i)) L.size L.width L.room L.j
  have cost := C.price O D (fun i => reverse_event (L.rule F (C.slot i)) L.size L.width L.room L.j)
  refine ((L.schedule F C O).moment hp).trans ?_
  have out := mul_le_mul_of_nonneg_left cost
    (show 0 ≤ 2*Real.sqrt L.H + 2*Real.sqrt p by positivity)
  simp only [mul_sum,← div_eq_mul_inv] at out
  exact out

end Bank
end
end GeodesicConsensus.Reference
