module

public import PromiseTotalFibres

@[expose] public section
noncomputable section
namespace PartialComposition.ParityReset
open Finset
open scoped Classical
open Weighted

variable {I : Type} {J : I → Type} {M : ℕ}

def repeatPrice (M : ℕ) (w : I → ℕ) (a : Fin M × I) := w a.2

abbrev repeatBlock (M : ℕ) (J : I → Type) (a : Fin M × I) := J a.2

def repeatInner (M : ℕ) (g : ∀ i, Promise (Cube (J i))) (a : Fin M × I) :
    Promise (Cube (repeatBlock M J a)) := g a.2

def layout (M : ℕ) (J : I → Type) : Sigma (repeatBlock M J) ≃ Fin M × Sigma J where
  toFun x := (x.1.1,⟨x.1.2,x.2⟩)
  invFun y := ⟨(y.1,y.2.1),y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Defined (g : ∀ i, Promise (Cube (J i))) := ∀ i x, ∃ b, g i x = some b

lemma Defined.repeat {g : ∀ i, Promise (Cube (J i))} (all : Defined g) :
    Defined (repeatInner M g) := fun a x => all a.2 x

variable [Fintype I]

lemma forced (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i))) (all : Defined g) :
    wildcard f g = composition f g := by
  funext x
  let z : Cube I := fun i => (all i (x i)).choose
  have hz (i) : g i (x i) = some (z i) := (all i (x i)).choose_spec
  have yes : agrees g x z := fun i b e => Option.some.inj ((hz i).symm.trans e)
  have unique (y : Cube I) (h : agrees g x y) : y = z := funext fun i => h i _ (hz i)
  rw [composition_done f g x z hz,wildcard]
  split
  · rename_i legal
    exact (legal.choose_spec z yes).symm
  rename_i no
  cases e : f z with
  | none => rfl
  | some b => exact (no ⟨b,fun y h => by rw [unique y h,e]⟩).elim

/-- Pointwise identity including the invalid-outer case. It would not
follow for inners having invalid blocks. -/
theorem repeated (M : ℕ) (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i)))
    (all : Defined g) (x : Cube (Fin M × Sigma J)) :
    packed (total M f) (repeatInner M g) (x ∘ layout M J) = total M (packed f g) x := by
  let z (a : Fin M × I) := (all a.2 (unpack (rows x a.1) a.2)).choose
  have hz (a : Fin M × I) : g a.2 (unpack (rows x a.1) a.2) = some (z a) :=
    (all a.2 (unpack (rows x a.1) a.2)).choose_spec
  have row (j : Fin M) : packed f g (rows x j) = f (rows z j) :=
    composition_done f g _ _ (fun i => hz (j,i))
  have e : parallel M (packed f g) (rows x) = parallel M f (rows z) := by
    by_cases h : ∃ j, packed f g (rows x j) = none
    · obtain ⟨j,bad⟩ := h
      exact ((invalid_iff _ _).mpr ⟨j,bad⟩).trans
        ((invalid_iff _ _).mpr ⟨j,(row j).symm.trans bad⟩).symm
    have legal (j) : ∃ b, packed f g (rows x j) = some b := by
      cases v : packed f g (rows x j) with
      | none => exact (h ⟨j,v⟩).elim
      | some b => exact ⟨b,rfl⟩
    let y (j) := (legal j).choose
    rw [valid _ _ y (fun j => (legal j).choose_spec),
      valid _ _ y (fun j => (row j).symm.trans (legal j).choose_spec)]
  have hd : packed (total M f) (repeatInner M g) (x ∘ layout M J) = total M f z :=
    composition_done (total M f) (repeatInner M g) _ z hz
  rw [hd,total,total,e]

variable [∀ i, Fintype (J i)]

theorem physical_eq (M : ℕ) (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i)))
    (all : Defined g) :
    degree (blocks (repeatBlock M J)) (composition (total M f) (repeatInner M g)) =
      bdeg (total M (packed f g)) := by
  refine (packed_degree (J:=repeatBlock M J) (total M f) (repeatInner M g)).symm.trans ?_
  exact permute (layout M J) _ _ (repeated M f g all)

theorem repeated_price {w : I → ℕ} (p : ∀ i, 0 < w i) (M : ℕ) (f : Promise (Cube I)) :
    price (repeatPrice M w) (total M f) = bdeg (total M (fibres w f)) := by
  rw [price_eq (w:=repeatPrice M w) (fun a => p a.2)]
  exact permute (layout M (fun i => Fin (w i))) _ _
    (repeated M f (fun i => parity (w i)) (fun _ _ => ⟨_,rfl⟩))

end PartialComposition.ParityReset
