module

public import PromiseExtractionBudget

@[expose] public section
noncomputable section
namespace PartialComposition.BinExtraction
open Finset
open scoped Classical
open Weighted

open Spectral ParityReset
variable {I : Type} {J : I → Type} {D j : ℕ} {w : I → ℕ}

abbrev Group (J : I → Type) (D : ℕ) (w : I → ℕ) (j : ℕ) (i : Band D w j) := J i.val

def plug (x : Blocks J) (y : Blocks (Group J D w j)) : Blocks J :=
  fun i => if e : bucket D (w i) = j then y ⟨i,e⟩ else x i


lemma plug_inside {p : Blocks J → ℝ} (d : Deg (blocks J).coord D p) (x : Blocks J) :
    Deg (blocks (Group J D w j)).coord D (fun y => p (plug x y)) := by
  have h (q : Sigma J) : Deg (blocks (Group J D w j)).coord 1
      (fun y => (blocks J).coord q (plug x y)) := by
    by_cases a : bucket D (w q.1) = j
    · convert Deg.var (x:=(blocks (Group J D w j)).coord) ⟨⟨q.1,a⟩,q.2⟩ using 1
      funext y
      simp only [Bits.coord,blocks,bit,plug,dite_eq_left a]
    · convert Deg.constant (bit q.2 (x q.1)) using 1
      funext y
      simp only [Bits.coord,blocks,bit,plug,dite_eq_right a]
  simpa only [Nat.mul_one] using d.subst (plug x) h

lemma plug_outside {p : Blocks J → ℝ} (d : Deg (blocks J).coord D p) (y : Blocks (Group J D w j)) :
    Deg (blocks J).coord D (fun x => p (plug x y)) := by
  have h (q : Sigma J) : Deg (blocks J).coord 1 (fun x => (blocks J).coord q (plug x y)) := by
    by_cases a : bucket D (w q.1) = j
    · convert Deg.constant (bit q.2 (y ⟨q.1,a⟩)) using 1
      funext x
      simp only [Bits.coord,blocks,bit,plug,dite_eq_left a]
    · convert Deg.var (x:=(blocks J).coord) q using 1
      funext x
      simp only [Bits.coord,blocks,bit,plug,dite_eq_right a]
  simpa only [Nat.mul_one] using d.subst (fun x => plug x y) h

variable [Fintype I] [∀ i,Fintype (J i)] {g : ∀ i, Promise (Cube (J i))}

abbrev localInner (g : ∀ i, Promise (Cube (J i))) (D j : ℕ) (i : Band D (actual g) j) := g i.val

def samples (g : ∀ i, Promise (Cube (J i))) (D : ℕ) (hj : 0 < j)
    (pos : ∀ i, 0 < actual g i) : System (localInner g D j) (16384 * 2^j) :=
  fun i => Classical.choice (Spectral.pair (ordinary _) (g i.val) (by positivity)
    (tariff hj i.property (pos i.val)))

variable {r : ℕ} (P : System (localInner g D j) r)

def sweep (q : Cube I → Blocks J → ℝ) (z : Cube I) (x : Blocks J) : ℝ :=
  slice P (depth D j) (fun y => q z (plug x y)) (restrictSigns z)

lemma sweep_raw {q : Cube I → Blocks J → ℝ} (z : Cube I)
    (d : Deg (blocks J).coord D (q z)) : Deg (blocks J).coord D (sweep P q z) := by
  unfold sweep
  simp_rw [slice_expand]
  exact Deg.sum _ (fun y x => column P (depth D j) y (restrictSigns z)*q z (plug x y))
    fun y _ => (plug_outside d y).smul _

lemma sweep_signs {q : Cube I → Blocks J → ℝ} {k : ℕ} (x : Blocks J)
    (d : ∀ y, Budget (actual g) bit k (fun z => q z y)) :
    Budget (actual g) bit (D*charge+k) (fun z => sweep P q z x) := by
  unfold sweep
  simp_rw [slice_expand]
  apply Budget.sum _ (fun y z => column P (depth D j) y (restrictSigns z)*q z (plug x y))
  intro y _
  exact (stage_budget (D:=D) (w:=actual g) (j:=j) (slice_degree P (depth D j)
    (fun u => if y=u then 1 else 0))).mul (d _)

end PartialComposition.BinExtraction
