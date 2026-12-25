module
public import LinkedNextData
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Linked.Next
open Classical Finset

abbrev I := Bool × Option Bool
abbrev a : I := (false,none)
abbrev b : I := (false,some false)
abbrev c : I := (false,some true)
abbrev d : I := (true,none)
abbrev h : I := (true,some false)
abbrev o : I := (true,some true)

abbrev grid (A B C D E O : Type) : I → Type
  | (false,none) => A
  | (false,some false) => B
  | (false,some true) => C
  | (true,none) => D
  | (true,some false) => E
  | (true,some true) => O

def tuple {A B C D E O : Type} (x : A) (y : B) (z : C) (w : D) (v : E) (u : O) :
    ∀ i, grid A B C D E O i
  | (false,none) => x
  | (false,some false) => y
  | (false,some true) => z
  | (true,none) => w
  | (true,some false) => v
  | (true,some true) => u

instance gridFinite {A B C D E O : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] [Fintype O] : ∀ i, Fintype (grid A B C D E O i)
  | (false,none) => inferInstanceAs (Fintype A)
  | (false,some false) => inferInstanceAs (Fintype B)
  | (false,some true) => inferInstanceAs (Fintype C)
  | (true,none) => inferInstanceAs (Fintype D)
  | (true,some false) => inferInstanceAs (Fintype E)
  | (true,some true) => inferInstanceAs (Fintype O)

instance gridPopulated {A B C D E O : Type} [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    [Nonempty E] [Nonempty O] : ∀ i, Nonempty (grid A B C D E O i)
  | (false,none) => inferInstanceAs (Nonempty A)
  | (false,some false) => inferInstanceAs (Nonempty B)
  | (false,some true) => inferInstanceAs (Nonempty C)
  | (true,none) => inferInstanceAs (Nonempty D)
  | (true,some false) => inferInstanceAs (Nonempty E)
  | (true,some true) => inferInstanceAs (Nonempty O)

abbrev t (k : ℕ) := k*k
abbrev U (k : ℕ) := Fin (t k+k)
abbrev V (k : ℕ) := Fin (t k*k+1)
abbrev W (k : ℕ) := Fin (t k*t k+1)
abbrev E (k : ℕ) := Fin (t k*(t k*t k)+1)
abbrev Fresh (k : ℕ) := Fin (2*t k)

abbrev Base (k : ℕ) := grid (U k) (U k) (V k) Unit Unit Unit
abbrev Small (k : ℕ) := grid (Fin 2) (Fin (t k+1)) (Fin (t k)) Unit Unit Unit
abbrev Old (k : ℕ) := grid (U k ⊕ Fin 2) (U k ⊕ Fin (t k+1)) (V k ⊕ Fin (t k)) (W k) Unit Unit
abbrev Aux (k : ℕ) := grid (Fin (2*k)) (Fin k) (Fin (t k*k)) (V k) Unit Unit

abbrev A (k : ℕ) := (Old k a ⊕ Aux k a) ⊕ Fresh k
abbrev B (k : ℕ) := (Old k b ⊕ Aux k b) ⊕ Fresh k
abbrev C (k : ℕ) := (Old k c ⊕ Aux k c) ⊕ Fin (t k)
abbrev D (k : ℕ) := W k ⊕ V k
abbrev P₀ (k : ℕ) := U k × U k × V k
abbrev P₁ (k : ℕ) := P₀ k × W k
abbrev P (k : ℕ) := P₁ k × E k

def good (k : ℕ) (p : A k × B k) :=
  (∃ x : U k, p.1 = .inl (.inl (.inl x))) ∧ (∃ y : U k, p.2 = .inl (.inl (.inl y)))

abbrev Bad (k : ℕ) := {p // ¬ good k p}
abbrev Out (k : ℕ) (J : Type) := J × (P k ⊕ (Bad k × Fin (t k)))
abbrev X (k : ℕ) (J : Type) := grid (A k) (B k) (C k) (D k) (E k) (Out k J)

variable {k : ℕ} {J : Type}

-- Match the decidability used by the polymorphic linked-step and guard lemmas.
local instance axisEq : DecidableEq I := fun _ _ => Classical.propDecidable _

theorem inputs_eq : insert h ({d,c,b,a} : Finset I) = univ.erase o := by
  ext ⟨i,j⟩
  rcases i with _|_ <;> rcases j with _|(_|_) <;> simp [a,b,c,d,h,o]

theorem sizes (k : ℕ) : Fintype.card (C k) = 2*t k*k + 2*t k + 1 ∧
    Fintype.card (D k) = (t k)^2 + t k*k + 2 ∧ Fintype.card (E k) = (t k)^3 + 1 ∧
    Fintype.card (P k) = (t k+k)^2 * (t k*k+1) * ((t k)^2+1) * ((t k)^3+1) := by
  simp only [C,D,E,P,P₁,P₀,Old,Aux,grid,c,U,V,W,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem guard_budget (hk : 2 ≤ k) : Fintype.card (Guard.Slot (X k J) a b (t k)) < 18*t k := by
  change Fintype.card ((Except (A k) ⊕ Except (B k)) ⊕ Fin (t k-1)) < _
  simp only [Except,A,B,Old,Aux,grid,a,b,Fresh,U,Fintype.card_sum,Fintype.card_fin]
  have kt : k ≤ t k := Nat.le_mul_of_pos_right _ (by omega)
  omega

#check sizes
#print axioms sizes
#check guard_budget
#print axioms guard_budget
end SliceCore.Block.Joint.TwoList.Linked.Next
