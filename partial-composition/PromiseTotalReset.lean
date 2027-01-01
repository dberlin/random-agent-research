module

public import WeightedParity
public import LowerComposition
public import UpperComposition

@[expose] public section
noncomputable section
namespace PartialComposition.ParityReset
open Finset
open scoped Classical
open Weighted

variable {I : Type} {M : ℕ}

/-- A copy has to be fully legal. On a failure the **entire** output is
reset to +1; no local extension of h is used in the parity calculation. -/
def rows (x : Cube (Fin M × I)) (j : Fin M) (i : I) := x (j,i)

def parallel (M : ℕ) (h : Promise (Cube I)) : Promise (Fin M → Cube I) :=
  composition (J:=fun _ => I) (parity M) (fun _ => h)

def total (M : ℕ) (h : Promise (Cube I)) : Promise (Cube (Fin M × I)) :=
  fun x => some ((parallel M h (rows x)).getD true)

lemma total_defined (h : Promise (Cube I)) (x : Cube (Fin M × I)) :
    ∃ b, total M h x = some b := ⟨_,rfl⟩

lemma composition_done [Fintype I] {J : I → Type} (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i)))
    (x : Blocks J) (z : Cube I) (good : ∀ i, g i (x i) = some (z i)) : composition f g x = f z :=
  Spectral.complete_value (g:=g) (x:=x) (z:=z) f good

lemma valid (h : Promise (Cube I)) (x : Fin M → Cube I) (z : Cube (Fin M))
    (all : ∀ j, h (x j) = some (z j)) : parallel M h x = some (parityBit M z) :=
  composition_done (J:=fun _ => I) (parity M) (fun _ => h) x z all

lemma invalid_iff (h : Promise (Cube I)) (x : Fin M → Cube I) :
    parallel M h x = none ↔ ∃ j, h (x j) = none := by
  constructor
  · intro bad
    by_contra! hn
    let z (j : Fin M) := (h (x j)).getD false
    have all (j) : h (x j) = some (z j) := by
      unfold z
      cases e : h (x j) with
      | none => exact (hn j e).elim
      | some b => rfl
    rw [valid h x z all] at bad
    contradiction
  rintro ⟨j,hj⟩
  have no : ¬ ∃ y, complete (J:=fun _ : Fin M => I) (fun _ => h) x y := by
    rintro ⟨y,hy⟩
    exact (by simpa [hj] using hy j)
  rw [parallel,composition,dite_eq_right no]

variable [Fintype I]

def loss := 3*32768*3^12

lemma restricted (M : ℕ) (h : Promise (Cube I)) :
    degree (blocks fun _ : Fin M => I) (parallel M h) ≤ bdeg (total M h) := by
  obtain ⟨p,d,u,l⟩ := optimal (ordinary _) (total M h)
  let flat (x : Fin M → Cube I) (a : Fin M × I) := x a.1 a.2
  have hd := d.subst flat (y:=(blocks fun _ : Fin M => I).coord) (a:=1)
    (fun a => Deg.var (x:=(blocks fun _ : Fin M => I).coord) ⟨a.1,a.2⟩)
  rw [mul_one] at hd
  refine minimum (p:=fun x => p (flat x)) ⟨hd,fun x => u _,?_⟩
  intro x b e
  apply l _ b
  change some ((parallel M h x).getD true) = some b
  rw [e]; rfl

/-- Restriction suffices; this does not require a perfect-correlation dual. -/
theorem lower (M : ℕ) (h : Promise (Cube I)) : M * bdeg h ≤ loss * bdeg (total M h) := by
  have a := deg_lower (J:=fun _ : Fin M => I) (parity M) (fun _ => h)
    (m:=bdeg h) (fun _ => le_rfl)
  rw [bdeg_parity] at a
  exact a.trans (Nat.mul_le_mul_left loss (restricted M h))

theorem parity_upper : ∃ C : ℕ, 0 < C ∧ ∀ (I : Type) [Fintype I] (M : ℕ) (h : Promise (Cube I)),
    degree (blocks fun _ : Fin M => I) (parallel M h) ≤ C*M*bdeg h := by
  obtain ⟨C,p,b⟩ := PartialComposition.upper
  refine ⟨C,p,?_⟩
  intro I _ M h
  have e := (b (Fin M) (fun _ => I) (parity M) (fun _ => h)).1
  rw [bdeg_parity] at e
  exact e.trans (Nat.mul_le_mul_left _ (Finset.sup_le fun _ _ => le_rfl))

end PartialComposition.ParityReset
