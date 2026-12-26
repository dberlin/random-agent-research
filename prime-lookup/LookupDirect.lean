module

public import LookupChunks

@[expose] public section

namespace PrimeLookup

open Finset
noncomputable section

variable {p s : ℕ} {a : ℕ+} {es : List ℕ+}

theorem lookupDegree_zero_digit (hp : p.Prime) (hd : lookupDegree p (a :: es) s = 0) :
    s = 0 := by
  have ht := upperT_pos hp (a :: es)
  have hl : 0 < upperL p (a :: es) :=
    Nat.mul_pos (upperT_pos hp es) (Nat.totient_pos.mpr (pow_pos hp.pos _))
  unfold lookupDegree at hd
  by_contra hs
  have := Nat.mul_pos (Nat.pos_of_ne_zero hs) hl
  omega

namespace Direct

abbrev Signal (I : Type) (b : ℕ) := I × (Fin b → Bool)

variable {I : Type} {b : ℕ}

def identity (_ : Signal I b) (z : Unit → Bool) : Bool := z ()

theorem lower (q : ℕ) (g : Signal I b) : LowerSignal q (identity g) := .skip

def project (g : Signal I b) (z : Signal I b → Bool) : Bool := z g

theorem upper (p : ℕ) (es : List ℕ+) (g : Signal I b) :
    UpperSignal p (Signal I b) es (project g) := by
  induction es with
  | nil => exact .input g
  | cons a _ ih => exact .skip a ih

variable [DecidableEq I]

/-- One positive table literal and the full address equality in the same conjunction. -/
def wire (e : Σ _ : Signal I b, Unit) : BottomWire I b :=
  ⟨Function.update (fun _ => []) e.1.1 (List.ofFn fun k => (k, e.1.2 k)),
    [(e.1.2, true)], false⟩

theorem eval_wire (y : (Fin b → Bool) → Bool) (x : I → Fin b → Bool)
    (i : I) (u : Fin b → Bool) :
    (wire ⟨(i, u), ()⟩).eval y x = if x i = u then y u else false := by
  have h : (∀ j, BottomWire.holds ((wire ⟨(i, u), ()⟩).addr j) (x j)) ↔ x i = u := by
    constructor
    · intro hall
      funext k
      have hi := hall i
      simp only [wire, Function.update_self] at hi
      exact hi _ (List.mem_ofFn.mpr ⟨k, rfl⟩)
    · intro hx j
      by_cases hj : j = i
      · subst j
        simp only [wire, Function.update_self]
        intro v hv
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
        exact congrFun hx k
      simp [wire, BottomWire.holds, Function.update_of_ne hj]
  simp only [BottomWire.eval, h]
  by_cases hx : x i = u <;> simp [BottomWire.signed, BottomWire.tableBit, wire,
    BottomWire.holds, hx]

variable [Fintype I]

theorem wireCount (I : Type) [Fintype I] (b : ℕ) :
    Fintype.card (Σ _ : Signal I b, Unit) = Fintype.card I * 2 ^ b := by
  simp [Signal, Fintype.card_sigma]

theorem outputCount (I : Type) [Fintype I] (b : ℕ) :
    (univ : Finset (Signal I b)).card = Fintype.card I * 2 ^ b := by
  simp [Signal]

theorem wire_pins (e : Σ _ : Signal I b, Unit) : (wire e).pinCount = b + 1 := by
  unfold BottomWire.pinCount
  rw [sum_eq_single_of_mem e.1.1 (mem_univ _)]
  · simp [wire, add_comm]
  · intro j _ hj
    simp [wire, Function.update_of_ne hj]

theorem inputCount (I : Type) [Fintype I] [DecidableEq I] (b : ℕ) :
    (∑ e : Σ _ : Signal I b, Unit, (wire e).pinCount) = Fintype.card I * (b + 1) * 2 ^ b := by
  simp only [wire_pins, sum_const, card_univ, wireCount, smul_eq_mul]
  exact mul_right_comm _ _ _

theorem physical_eq {e : ℕ} (test : ZMod (p ^ e) → ℝ)
    (y : (Fin b → Bool) → Bool) (x : I → Fin b → Bool) :
    physicalOutput (p := p) (e := e) wire identity test (fun _ => 1) univ 0 project y x =
      test (∑ i, if y (x i) then 1 else 0) := by
  unfold physicalOutput
  simp only [Int.cast_zero, zero_add, Int.cast_one, one_mul, project, identity,
    Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (x i) (mem_univ _)]
  · rw [eval_wire, ite_eq_left rfl]
    cases y (x i) <;> simp
  · intro u _ hu
    simp [eval_wire, Ne.symm hu]

/-- The direct circuit, with one unit-weight output occurrence per address and word. -/
theorem construction (hp : p.Prime) (hd : lookupDegree p (a :: es) s = 0)
    (I : Type) [Fintype I] [DecidableEq I] (b q : ℕ) (f : ZMod p → ℝ)
    (hf : ∀ z, |f z| = 1) :
    ∃ test : ZMod (p ^ (s + 1)) → ℝ, (∀ z, |test z| = 1) ∧
      (∀ g : Signal I b, LowerSignal q (identity g)) ∧
      (∀ j ∈ (univ : Finset (Signal I b)), UpperSignal p (Signal I b) (a :: es) (project j)) ∧
      (∀ y x, physicalOutput (p := p) (e := s + 1) (I := I) (b := b) wire identity test
        (fun _ => 1) univ 0 project y x = f (∑ i, if y (x i) then 1 else 0)) ∧
      Fintype.card (Σ _ : Signal I b, Unit) = Fintype.card I * 2 ^ b ∧
      (∑ e : Σ _ : Signal I b, Unit, (wire e).pinCount) = Fintype.card I * (b + 1) * 2 ^ b ∧
      (univ : Finset (Signal I b)).card = Fintype.card I * 2 ^ b := by
  have hs := lookupDegree_zero_digit hp hd
  subst s
  have hm : p ^ (0 + 1) = p := pow_one p
  refine ⟨fun z => f (hm ▸ z), fun _ => hf _, lower q, fun j _ => upper p _ j,
    ?_, wireCount I b, inputCount I b, outputCount I b⟩
  intro y x
  rw [physical_eq]
  generalize p ^ (0 + 1) = m at hm ⊢
  subst m
  rfl

end Direct
end
end PrimeLookup
