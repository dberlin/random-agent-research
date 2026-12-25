module

public import MatchDesign

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.MonomialCover.Design
open Classical Finset

variable {r t : ℕ} {U G D J F E : Type} [Field F] [Field E]
  (P : Design r t U G D)

def Alphabet (r t : ℕ) (U G D J : Type) : Option (Fin r) → Type
  | none => J × Label r t G D
  | some _ => Input r t U D

instance [Fintype U] [Fintype G] [Fintype D] [Fintype J] (i : Option (Fin r)) :
    Fintype (Alphabet r t U G D J i) := by
  cases i <;> unfold Alphabet <;> infer_instance

abbrev Point (r t : ℕ) (U G D J : Type) := ∀ i, Alphabet r t U G D J i

def out (x : Point r t U G D J) : J × Label r t G D := x none

def arg (x : Point r t U G D J) (i : Fin r) : Input r t U D := x (some i)

def join (z : J × Label r t G D) (u : Fin r → Input r t U D) : Point r t U G D J
  | none => z
  | some i => u i

def inputVar (J : Type) : Fin r × Input r t U D ↪ Σ i, Alphabet r t U G D J i where
  toFun v := ⟨some v.1, v.2⟩
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    obtain rfl : i = j := Option.some.inj (congrArg Sigma.fst h)
    exact congrArg (Prod.mk i) (eq_of_heq (Sigma.mk.inj h).2)

def cell (F : Type) [Field F] (hr : 3 ≤ r) (z : Label r t G D) (u : Fin r → Input r t U D) : F :=
  (if u = P.left hr z then 1 else 0) + (if P.right z = some u then 1 else 0)

def weighted (hr : 3 ≤ r) (w : J → F) (x : Point r t U G D J) : F :=
  w (out x).1 * P.cell F hr (out x).2 (arg x)

def basis (F : Type) [Field F] (j : J) (k : J) : F := if k = j then 1 else 0

def data (F : Type) [Field F] (hr : 3 ≤ r) (j : J) := P.weighted hr (basis F j)

private theorem distinct (hr : 3 ≤ r) (z : Label r t G D) :
    P.right z ≠ some (P.left hr z) := by
  rcases z with z | ⟨d,z | e⟩
  · simp [right]
  · simp [right]
  · simp only [right]
    cases P.edge d e with
    | none => simp
    | some u =>
      simp only [Option.map_some,ne_eq,Option.some.injEq]
      intro h
      have he := congrFun h (⟨0,by omega⟩ : Fin r)
      simp [left] at he

theorem binary (F : Type) [Field F] (hr : 3 ≤ r) (j : J) (x : Point r t U G D J) :
    P.data F hr j x = 0 ∨ P.data F hr j x = 1 := by
  by_cases jx : (out x).1 = j
  · by_cases h : arg x = P.left hr (out x).2
    · simp [data,weighted,cell,basis,jx,h,P.distinct hr]
    · by_cases u : P.right (out x).2 = some (arg x) <;> simp [data,weighted,cell,basis,jx,h,u]
  · simp [data,weighted,basis,jx]

theorem combine [Fintype J] (hr : 3 ≤ r) (g : F →+* E) (w : J → E) :
    (fun x => ∑ j, w j * g (P.data F hr j x)) = P.weighted hr w := by
  funext x
  rw [sum_eq_single (out x).1]
  · simp [data,weighted,basis,cell,apply_ite g]
  · intro j _ h
    simp [data,weighted,basis,Ne.symm h]
  · simp

def HasCuts {I : Type} [Fintype I] (R : Set (Pattern I)) :=
  ∀ i, ∃ p ∈ R, p.parts = {{i}, univ.erase i}

/-- One row index costs one output singleton across all copies together. -/
theorem output_slice {R : Set (Pattern (Option (Fin r)))}
    (cut : HasCuts R)
    (hr : 3 ≤ r) (w : J → F) (z : Label r t G D) :
    Admits R (fun x => if (out x).2 = z then P.weighted hr w x else 0) 1 := by
  let a (v : J × Label r t G D) := if v.2 = z then w v.1 else 0
  let b (x : Point r t U G D J) := P.cell F hr z (arg x)
  have eq : (fun x => if (out x).2 = z then P.weighted hr w x else 0) =
      fun x => a (out x) * b x := by
    funext x
    by_cases hz : (out x).2 = z <;> simp [a,b,weighted,hz]
  rw [eq]
  apply admits_slice (X := Alphabet r t U G D J) none (cut none) a b
  intro x y h
  exact congrArg (P.cell F hr z) (funext fun i => h (some i) (by simp))

#check binary
#print axioms binary
#check combine
#print axioms combine
#check output_slice
#print axioms output_slice
end SliceCore.Block.Rectangular.MonomialCover.Design
