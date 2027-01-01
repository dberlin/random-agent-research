module

public import PromiseExtractionResidual

@[expose] public section
noncomputable section
namespace PartialComposition.BinExtraction
open Finset
open scoped Classical
open Weighted

open Spectral ParityReset
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {f : Promise (Cube I)} {D j : ℕ} {S : Finset ℕ}

def ready (g : ∀ i, Promise (Cube (J i))) (D : ℕ) (S : Finset ℕ) (z : Cube I) (x : Blocks J) :=
  ∀ i, bucket D (actual g i) ≠ 0 → bucket D (actual g i) ∉ S → g i (x i) = some (z i)

structure State (g : ∀ i, Promise (Cube (J i))) (f : Promise (Cube I)) (D : ℕ) (S : Finset ℕ)
    (q : Cube I → Blocks J → ℝ) : Prop where
  raw : ∀ z, Deg (blocks J).coord D (q z)
  price : ∀ x, Budget (actual g) bit ((S.card+1)*(D*charge)) (fun z => q z x)
  cap : ∀ z x, |q z x| ≤ 1 + bill D S
  valid : ∀ z b, f z = some b → ∀ x, ready g D S z x → 1/3 - bill D S ≤ sgn b * q z x

/-- Bypass the spectral algorithm on price ≤ 2^35: plug in one legal
representative for each output, consuming at most that price per degree. -/
theorem start (both : ∀ i, Unbounded.Nonconstant (g i)) {p : Blocks J → ℝ}
    (h : Approx (blocks J) (composition f g) D p (1/3)) : ∃ q, State g f D ∅ q := by
  choose a ha using (show ∀ i b, ∃ y, g i y = some b from both)
  let u (z : Cube I) (x : Blocks J) : Blocks J :=
    fun i => if bucket D (actual g i) = 0 then a i (z i) else x i
  refine ⟨fun z x => p (u z x),?_,?_,?_,?_⟩
  · intro z
    have var (i : Sigma J) : Deg (blocks J).coord 1 (fun x => (blocks J).coord i (u z x)) := by
      by_cases e : bucket D (actual g i.1) = 0
      · convert Deg.constant (bit i.2 (a i.1 (z i.1))) using 1
        funext x
        simp only [Bits.coord,blocks,bit,u,ite_eq_left e]
      · convert Deg.var (x:=(blocks J).coord) i using 1
        funext x
        simp only [Bits.coord,blocks,bit,u,ite_eq_right e]
    simpa only [Nat.mul_one] using h.1.subst (u z) var
  · intro x
    rw [card_empty,zero_add,one_mul]
    apply budget_subst h.1 (fun z => u z x)
    intro i
    by_cases e : bucket D (actual g i.1) = 0
    · convert unary i.1 (w:=actual g) (cheap e) (fun b => bit i.2 (a i.1 b)) using 1
      funext z
      simp only [Bits.coord,blocks,bit,u,ite_eq_left e]
    · convert Budget.constant (bit i.2 (x i.1)) using 1
      funext z
      simp only [Bits.coord,blocks,bit,u,ite_eq_right e]
  · intro z x
    simpa only [bill,sum_empty,add_zero] using h.2.1 (u z x)
  · intro z b hz x hx
    have legal : complete g (u z x) z := by
      intro i
      by_cases e : bucket D (actual g i) = 0
      · simpa only [u,ite_eq_left e] using ha i (z i)
      simpa only [u,ite_eq_right e] using hx i e (notMem_empty _)
    simpa only [bill,sum_empty,sub_zero] using h.2.2 (u z x) b ((complete_value f legal).trans hz)

end PartialComposition.BinExtraction
