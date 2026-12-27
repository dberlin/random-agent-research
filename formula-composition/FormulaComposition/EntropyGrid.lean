module

public import FormulaComposition.EntropyLines
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real Function FormulaComposition.Count Blocks
open scoped Classical
noncomputable section

variable {k u : ℕ}

def grid (u : ℕ) : Bits u × Bits u ≃ Input 2 u where
  toFun p i := if i = 0 then p.1 else p.2
  invFun x := (x 0,x 1)
  left_inv p := by simp
  right_inv x := by funext i; fin_cases i <;> rfl

theorem grid_prob (P : Input 2 u → Prop) :
    avg (fun i j => P (grid u (i,j))) = prob P := by
  have hh := mean_equiv (grid u) (fun p => bit (P (grid u p))) (fun x => bit (P x)) (fun _ => rfl)
  rw [mean_pair] at hh
  exact (expUnif_swap (fun j i => bit (P (grid u (i,j))))).trans hh

def parityRow (v : Bool) (X : Row (Bits u)) : Row (Bits u) := fun i => xor v (X i)

theorem parityRow_inj (v : Bool) : Injective (parityRow (u := u) v) := by
  intro X Y h
  funext i; have hh := congrFun h i
  cases v <;> simpa [parityRow] using hh

theorem rows_inj (v : Bool) {s : Finset (Tables 2 (Bits u))} :
    Knows s (join (fun R => parityRow v (R 0)) (fun R => R 1)) id := by
  intro R _ S _ he
  obtain ⟨h0,h1⟩ : parityRow v (R 0) = parityRow v (S 0) ∧ R 1 = S 1 := Prod.mk.inj he
  change R = S
  funext i; fin_cases i
  · exact parityRow_inj v h0
  exact h1

theorem live_grid {R : Tables 2 (Bits u)} {F : Input 2 u → Input 2 u} {T : Input 2 u → Bool}
    (h : ∀ j, Live R F T j) : F = id ∧ ∃ v : Bool,
    ∀ i j, T (grid u (i,j)) = xor (parityRow v (R 0) i) (R 1 j) := by
  have hi (x : Input 2 u) (j : Fin 2) : F x j = x j := by
    have he := congrFun ((h j x).1 (x j)) j
    rwa [update_eq_self,update_self] at he
  refine ⟨funext (fun x => funext (hi x)),?_⟩
  let a : Bits u := fun _ => false
  obtain ⟨b,hb⟩ := (h 0 (grid u (a,a))).2
  refine ⟨xor b (R 1 a),?_⟩
  intro i j
  obtain ⟨d,hd⟩ := (h 1 (grid u (i,a))).2
  have h0 : update (grid u (a,a)) 0 i = grid u (i,a) := by funext l; fin_cases l <;> simp [grid]
  have h1 : update (grid u (i,a)) 1 j = grid u (i,j) := by funext l; fin_cases l <;> simp [grid]
  have h2 : update (grid u (i,a)) 1 a = grid u (i,a) := by funext l; fin_cases l <;> simp [grid]
  have hm := hb i
  have hn := hd a
  rw [h0] at hm
  rw [h2,hm] at hn
  rw [← h1,hd,parityRow]
  have aux (b d x y : Bool) (h : xor b x = xor d y) : d = xor (xor b y) x := by
    cases b <;> cases d <;> cases x <;> cases y <;> trivial
  exact congrArg (fun z => xor z (R 1 j)) (aux _ _ _ _ hn)

theorem near_grid {R : Tables 2 (Bits u)} {P : Piece 2 u} {δ : ℝ}
    (h : Fits R δ P) : ∃ v, avg (fun i j => P (grid u (i,j)) false ≠
      xor (parityRow v (R 0) i) (R 1 j)) ≤ δ := by
  obtain ⟨F,T,hf,he⟩ := h univ (by simp)
  obtain ⟨rfl,v,hv⟩ := live_grid (fun j => hf j (mem_univ _))
  rw [← grid_prob] at he
  exact ⟨v,by simpa only [id_eq,hv] using he⟩

def data (J : Bits u → Bits u → Input k u) (b : Bool) (P : Piece k u) : Data (Bits u) :=
  fun i j => xor b (P (J i j) false)

def mask (J : Bits u → Bits u → Input k u) (b : Bool) (P : Piece k u) : Mask (Bits u) :=
  fun i j => (force (P (J i j))).map (xor b)

def grid2 (i j : Bits u) : Input 2 u := grid u (i,j)

theorem gate_data (J : Bits u → Bits u → Input k u) (C A B : Piece k u) (b : Bool) (i j : Bits u) :
    (mask J b C i j).getD (data J b A i j || data J b B i j) =
      xor b (bind force C (bind (test b) A B) (J i j) false) := by
  unfold mask data Count.bind test
  cases force (C (J i j)) <;> cases b <;> cases A (J i j) false <;> simp

end
end FormulaComposition.Entropy

#print axioms FormulaComposition.Entropy.live_grid
