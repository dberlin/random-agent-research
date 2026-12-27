module

public import Thm6_Greedy
public import Thm6S_Coord
public import Thm6B_Asm

/-!
# Coordinates for physical AND probes

Use the actual layer-four indices, with their multiplicities in the output XOR.
The first wire of each gate gives its table row. The remaining wires give the
address map; missing factors are constant ones, not extra gates of the net.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm6.Physical

open Finset Thm6S AffineXor
open scoped Classical

noncomputable section

variable {b B k : ℕ}

/-- The same table coordinates as in the literal layer of the construction. -/
def table (b : ℕ) : Vec (2 ^ b) ≃ (Word b → Bool) where
  toFun y u := decide (y (Thm6B.eT b u) = 1)
  invFun Y i := toZ (Y ((Thm6B.eT b).symm i))
  left_inv y := by funext i; simp only [Equiv.apply_symm_apply, toZ_decide]
  right_inv Y := by
    funext u
    simp only [Equiv.symm_apply_apply]
    cases Y u <;> decide

theorem table_add (y y' : Vec (2 ^ b)) :
    table b (y + y') = fun u => xor (table b y u) (table b y' u) := by
  funext u
  exact dec_add (y (Thm6B.eT b u)) (y' (Thm6B.eT b u))

variable (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b)

def index : ↥free ≃ Fin free.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)

/-- Injection into the ambient address space, including the pinned bits. -/
def pins : Vec free.card →ᵃ[ZMod 2] VA B b where
  toFun x q := if h : q ∈ free then x (index free ⟨q, h⟩) else toZ (pin q.1 q.2)
  linear := {
    toFun v q := if h : q ∈ free then v (index free ⟨q, h⟩) else 0
    map_add' v w := by funext q; simp only [Pi.add_apply]; split <;> simp
    map_smul' c v := by funext q; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp
  }
  map_vadd' x v := by
    funext q
    simp only [vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    split <;> simp

theorem pins_injective : Function.Injective (pins free pin) := by
  intro x x' h
  funext i
  obtain ⟨q, rfl⟩ := (index free).surjective i
  simpa [pins, q.property] using congrFun h q.val

theorem cube_iff (X : Fin B → Word b) :
    X ∈ cube free pin ↔ ∃ x, ofVA (pins free pin x) = X := by
  simp only [cube, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    refine ⟨fun i => toZ (X ((index free).symm i).val.1 ((index free).symm i).val.2), ?_⟩
    refine Eq.trans (congrArg ofVA ?_) (ofVA_surj X)
    funext q
    by_cases hq : q ∈ free
    · simp [pins, hq]
    · simp [pins, hq, h q hq]
  · rintro ⟨x, rfl⟩ q hq
    simp only [ofVA, pins, AffineMap.coe_mk, Prod.mk.eta, hq, ↓reduceDIte]
    cases pin q.1 q.2 <;> decide

variable (N : Net b B)

/-- Read a layer-three row at the zero address. -/
def row (s : ℕ) : Vec (2 ^ b) →ₗ[ZMod 2] ZMod 2 :=
  AddMonoidHom.toZModLinearMap 2
    (AddMonoidHom.mk' (fun y => toZ (N.val (table b y, fun _ _ => false) 3 s)) fun y y' => by
      have he : ((table b (y + y'), fun _ _ => false) : LookupInput b B) =
          Net.xorInput (table b y, fun _ _ => false) (table b y', fun _ _ => false) := by
        rw [table_add]; rfl
      change toZ (N.val (table b (y + y'), fun _ _ => false) 3 s) = _
      rw [he, N.val_xorInput _ _ 3 le_rfl, toZ_xor])

/-- The actual address sources, in order, padded to arity `k`. -/
def factors (k : ℕ) (rest : List ℕ) : Vec free.card →ᵃ[ZMod 2] Vec k where
  toFun x j := if h : j.val < rest.length then
    NetL.valL N le_rfl rest[j.val] (pins free pin x) else 1
  linear := LinearMap.pi fun j => if h : j.val < rest.length then
    (NetL.valL N le_rfl rest[j.val]).comp (pins free pin).linear else 0
  map_vadd' x v := by
    funext j
    simp only [vadd_eq_add, LinearMap.pi_apply, Pi.add_apply]
    split
    · rw [show pins free pin (v + x) = (pins free pin).linear v + pins free pin x from
        (pins free pin).map_vadd x v, map_add]
      rfl
    · simp

private theorem toZ_one (c : Bool) : toZ c = 1 ↔ c = true := by cases c <;> decide

theorem factors_one (rest : List ℕ) (hr : rest.length ≤ k) (x : Vec free.card) :
    factors free pin N k rest x = 1 ↔
      rest.all (N.val (Net.zeroTable, ofVA (pins free pin x)) 3) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h s hs
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hs
    have hj := congrFun h (⟨j.val, lt_of_lt_of_le j.isLt hr⟩ : Fin k)
    simpa only [factors, AffineMap.coe_mk, j.isLt, ↓reduceDIte, NetL.valL_apply, Pi.one_apply,
      toZ_one, List.get_eq_getElem] using hj
  · intro h
    funext j
    by_cases hj : j.val < rest.length
    · simp only [factors, AffineMap.coe_mk, hj, ↓reduceDIte, NetL.valL_apply, Pi.one_apply, toZ_one]
      exact h _ (List.getElem_mem hj)
    · simp [factors, hj]

/-- The coordinates model each AND separately, not the unexpanded product. -/
def layer (k : ℕ) : AndLayer free.card (2 ^ b) k where
  size := N.width 4
  row i := row N ((N.src 4 i).headD 0)
  addr i := factors free pin N k (N.src 4 i).tail

theorem gate_one (ht : N.Typed k) (i : Fin (N.width 4)) (x : Vec free.card) (y : Vec (2 ^ b)) :
    ((layer free pin N k).network.gate i).bit x y = 1 ↔
      N.val (table b y, ofVA (pins free pin x)) 4 i = true := by
  obtain ⟨c, rest, he, hr, hc, -, hv⟩ := N.val_and_typed ht i.isLt
  refine ((layer free pin N k).gate_one i x y).trans ?_
  rw [hv, Bool.and_eq_true]
  change factors free pin N k (N.src 4 i).tail x = 1 ∧
    toZ (N.val (table b y, fun _ _ => false) 3 ((N.src 4 i).headD 0)) = 1 ↔ _
  rw [he, List.tail_cons, List.headD_cons, factors_one free pin N rest hr, toZ_one,
    hc (table b y) (fun _ _ => false) (ofVA (pins free pin x)), and_comm]

theorem output (hw : N.WF) (ht : N.Typed k) (x : Vec free.card) (y : Vec (2 ^ b)) :
    toZ (N.circuit.eval (table b y, ofVA (pins free pin x))) =
      (layer free pin N k).network.bit x y := by
  rw [N.circuit_eval hw, N.val_out, toZ_xorL, List.map_map, list_range_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  refine Eq.trans (congrArg toZ ?_) (toZ_decide _)
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact (gate_one free pin N ht i x y).symm

#print axioms gate_one
#print axioms output

end

end SelectiveLookup.Thm6.Physical
