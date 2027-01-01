module

public import PromiseGuardUniform
public import WeightedRounding
public import WeightedOutput

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard
open Unbounded.PromiseCode
open Finset
open scoped Classical

open Weighted

abbrev Wire {G : Type} (J : G → Type) (I : Type) := (Σ i, J i) ⊕ I

def cost {G : Type} {J : G → Type} {I : Type} (w : G → ℕ) : Wire J I → ℕ :=
  Sum.elim (fun p => w p.1) (fun _ => 1)

private lemma power_cost {U Ω : Type} {w : U → ℕ} {x : U → Ω → ℝ} {f : Ω → ℝ} {k : ℕ}
    (h : Budget w x k f) (n : ℕ) : Budget w x (k*n) (fun y => f y ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact Budget.constant _
  | succ n ih => simp only [pow_succ,Nat.mul_succ]; exact ih.mul h

private lemma pairing_cost {U Ω T : Type} [Fintype T] {w : U → ℕ} {x : U → Ω → ℝ}
    {k : ℕ} (u : T → ℝ) (y : Ω → T → ℝ) (h : ∀ j, Budget w x k (fun z => y z j)) :
    Budget w x k (fun z => corr u (y z)) := by
  simp only [corr,div_eq_inv_mul]
  exact (Budget.sum univ (fun j z => u j * y z j) (fun j _ => (h j).smul _)).smul _

variable {G A : Type} {J : G → Type} [Fintype G] [Fintype A] [∀ i, Fintype (J i)]

variable {I : Type} {d D : ℕ} [Fintype I]

/-- All scalar class scores are charged at w, not necessarily the model
weight v. Auxiliary coordinates are charged one. -/
def Frame.supportPrice (F : Frame J I A d) (w : G → ℕ) (D : ℕ) :=
  ∀ α ∈ F.P.support, (∑ i, w i * α i) ≤ D

def Frame.eval (F : Frame J I A d) (x : Wire J I → ℝ) :=
  F.output (fun i j => x (.inl ⟨i,j⟩)) (fun j => x (.inr j))

theorem Frame.budget {Ω : Type} (F : Frame J I A d) {w : G → ℕ} (bound : F.supportPrice w D)
    (x : Wire J I → Ω → ℝ) : Budget (cost w) x (32*d + 2*D)
      (fun z => F.eval (fun j => x j z)) := by
  let y := fun z i j => x (.inl ⟨i,j⟩) z
  let u := fun z a => corr (word F.aux a) (fun j => x (.inr j) z)
  let t := fun z a => scores F.main (y z) a
  have one (a : A) : Budget (cost w) x 1 (fun z => u z a) :=
    pairing_cost (word F.aux a) (fun z j => x (.inr j) z) (fun j => Budget.var (w:=cost w) (x:=x) (Sum.inr j))
  have each (a : A) (i : G) : Budget (cost w) x (w i) (fun z => t z a i) :=
    pairing_cost (word (F.main i) a) (fun z => y z i) (fun j => Budget.var (w:=cost w) (x:=x) (Sum.inl ⟨i,j⟩))
  have series (a : A) : Budget (cost w) x D (fun z => F.P.value (t z a)) := by
    apply Budget.sum F.P.support (fun α z => F.P.coeff α * mon α (t z a))
    intro α h
    apply Budget.smul
    exact (WeightedRounding.budget_product univ (fun i => w i * α i)
      (fun i z => (t z a i)^α i) (fun i _ => power_cost (each a i) _)).mono (bound α h)
  have parts (a : A) : Budget (cost w) x (32*d+2*D)
      (fun z => term (32*d) F.label (u z) (fun b => F.P.value (t z b)) a) := by
    unfold term
    apply Budget.smul
    simpa only [one_mul,Nat.mul_comm D 2] using
      (power_cost (one a) (32*d)).mul (power_cost (series a) 2)
  change Budget (cost w) x (32*d+2*D)
    (fun z => (∑ a, term (32*d) F.label (u z) (fun b => F.P.value (t z b)) a)/2)
  simp only [div_eq_inv_mul]
  exact (Budget.sum univ (fun a z => term (32*d) F.label (u z)
    (fun b => F.P.value (t z b)) a) (fun a _ => parts a)).smul _

end PartialComposition.PromiseGuard
