module

public import HardCells

@[expose] public section
namespace Multi.Hard.Path
open Multi.TM

variable {X : Type} {m : X → ℕ} {Γ : X → Store} {f g : X → Bool} {x y : X → List Bool}
    {i j : X → ℕ}

def Bit (m : X → ℕ) (Γ : X → Store) (f : X → Bool) := U m Γ (fun z => (f z).toNat)

theorem Bit.word (h : Bit m Γ f) : U m Γ (fun z => (f z).toNat) := h

theorem Bit.const (b : Bool) : Bit m Γ (fun _ => b) := U.const b.toNat

theorem Bit.eq (a : U m Γ i) (b : U m Γ j) : Bit m Γ (fun z => decide (i z = j z)) := by
  refine (a.op b .eq).congr ?_
  intro z; by_cases h : i z = j z <;> simp [Exec.Op.apply,h]

theorem Bit.lt (a : U m Γ i) (b : U m Γ j) : Bit m Γ (fun z => decide (i z < j z)) := by
  refine (a.op b .lt).congr ?_
  intro z; by_cases h : i z < j z <;> simp [Exec.Op.apply,h]

theorem Bit.branch (test : Bit m Γ f) (yes : C m Γ x) (no : C m Γ y) :
    C m Γ (fun z => if f z then x z else y z) := by
  refine (test.word.bits.cond (some true) yes no).congr ?_
  intro z
  by_cases h : f z = true
  · simp [h,unary]
  · simp [Bool.eq_false_iff.mpr h,unary]

theorem Bit.number (test : Bit m Γ f) (yes : U m Γ i) (no : U m Γ j) :
    U m Γ (fun z => if f z then i z else j z) := by
  refine (test.branch yes.bits no.bits).congr ?_
  intro z; by_cases h : f z = true <;> simp [h]

theorem Bit.pick {g' : X → Bool} (test : Bit m Γ f) (yes : Bit m Γ g) (no : Bit m Γ g') :
    Bit m Γ (fun z => if f z then g z else g' z) := by
  refine (test.number yes.word no.word).congr ?_
  intro z; by_cases h : f z = true <;> simp [h]

theorem Bit.prepend (test : Bit m Γ f) (rest : C m Γ x) : C m Γ (fun z => f z :: x z) := by
  refine (test.branch (rest.cons true) (rest.cons false)).congr ?_
  intro z
  by_cases h : f z = true
  · simp [h]
  · simp [Bool.eq_false_iff.mpr h]

theorem Bit.congr (test : Bit m Γ f) (h : ∀ z, f z = g z) : Bit m Γ g := funext h ▸ test

/-- Prepend n generated bits to an existing buffer with a reverse scan.
    Source and accumulator lengths are both in the compiler's cost bound. -/
theorem prefixBits {n : X → ℕ} (hn : U m Γ n) (rest : C m Γ x) (f : X → ℕ → Bool)
    (each : ∀ {Y : Type} {d : Y → ℕ} {Δ : Y → Store} (r : Y → X) (i : Y → ℕ),
      (∀ y, i y < n (r y)) → Lift m Γ d Δ r → U d Δ i → Bit d Δ (fun y => f (r y) (i y))) :
    C m Γ (fun z => (List.range (n z)).map (f z) ++ x z) := by
  let v := fun z i => ((List.range (n z)).drop i).map (f z) ++ x z
  have init : C m Γ (fun z => v z (n z)) := by
    refine rest.congr ?_
    intro z; unfold v
    rw [List.drop_eq_nil_of_le (by simp : (List.range (n z)).length ≤ n z)]
    rfl
  have len (z : X) (i : ℕ) (_hi : i ≤ n z) : (v z i).length ≤ n z + (x z).length := by simp [v]
  refine (C_range hn v _ (hn.bound.add rest.bound) len init ?_).congr fun z => by simp [v]
  intro Y d Δ r i hi lift idx acc
  refine ((each r i hi lift idx).prepend acc).congr ?_
  intro z
  unfold v
  rw [List.drop_eq_getElem_cons (show i z < (List.range (n (r z))).length by simpa using hi z),
    List.getElem_range,List.map_cons,List.cons_append]

theorem appendBits (hx : C m Γ x) (hy : C m Γ y) : C m Γ (fun z => x z ++ y z) := by
  refine (prefixBits hx.length hy (fun z k => (x z)[k]?.getD false) ?_).congr ?_
  · intro Y d Δ r k _ lift idx
    exact (lift hx).bit idx
  · intro z
    apply congrArg (· ++ y z)
    apply List.ext_getElem
    · simp
    · intro k _ hk
      simp [hk]

end Multi.Hard.Path
