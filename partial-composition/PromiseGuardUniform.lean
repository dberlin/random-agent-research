module

public import PromiseGuardResidual

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard
open Unbounded.PromiseCode
open Finset
open scoped Classical

variable {G A : Type} {J : G → Type} [Fintype G] [Fintype A] [∀ i, Fintype (J i)]

/-- The support condition is a lower bound at the *model* weights. It is
not an assumption about the charged upper degree, which is separate. -/
structure Frame (J : G → Type) (I : Type) [Fintype I] [∀ i, Fintype (J i)] (A : Type)
    [Fintype A] (d : ℕ) where
  main : ∀ i, A → Cube (J i)
  aux : A → Cube I
  label : A → Bool
  v : G → ℕ
  B : ℕ
  L : ℕ
  n : ℕ
  P : Series G
  pos : 0 < d
  size : Fintype.card A = 2^n
  price : 8*n ≤ B*L
  order : ∀ α ∈ P.support, L ≤ ∑ i, v i * α i
  main_coh : ∀ i a b, a ≠ b → |corr (word (main i) a) (word (main i) b)| ≤ radius B (v i)
  aux_coh : ∀ a b, a ≠ b → |corr (word aux a) (word aux b)| ≤ 1/10
  mass : P.mass ≤ Real.exp d
  cubeBound : ∀ t, (∀ i, |t i| ≤ 1) → |P.value t| ≤ 4/3

variable {I : Type} [Fintype I] [Nonempty I] [∀ i, Nonempty (J i)] {d : ℕ}

def Frame.output (F : Frame J I A d) (y : ∀ i, J i → ℝ) (z : I → ℝ) :=
  guard (32*d) F.label (fun a => corr (word F.aux a) z) (fun a => F.P.value (scores F.main y a))

/-- A pointwise guarantee on the full product of real cubes, not merely
on a distribution of legal inputs. -/
theorem Frame.uniform (F : Frame J I A d) (y : ∀ i, J i → ℝ) (z : I → ℝ)
    (uy : ∀ i j, |y i j| ≤ 1) (uz : ∀ j, |z j| ≤ 1) :
    |F.output y z| ≤ 1 ∧ ∀ a, z = word F.aux a → 19/20 ≤ F.P.value (scores F.main y a) →
      1/3 ≤ sgn (F.label a) * F.output y z := by
  let p := fun a => F.P.value (scores F.main y a)
  let u := fun a => corr (word F.aux a) z
  have energy' : ∑ a, p a ^ 2 ≤ 2*(Real.exp d)^2 :=
    (coded_energy F.P F.v F.main y F.size F.price F.order F.main_coh uy).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ F.P.mass_nn F.mass 2) (by norm_num))
  have sep (a b) (ha : 4/5 < |u a|) (hb : 4/5 < |u b|) : a=b :=
    unique F.aux z uz F.aux_coh ha hb
  have cap (a : A) : |p a| ≤ 4/3 :=
    F.cubeBound _ (fun i => Unbounded.PromiseCode.range (c:=F.main i) a (uy i))
  refine ⟨bounded F.label u p F.pos le_rfl energy'
    (fun a => Unbounded.PromiseCode.range (c:=F.aux) a uz) sep cap,?_⟩
  intro a h peak
  exact hit F.label u p F.pos le_rfl energy' sep a (by unfold u; rw [h,diagonal]) peak

end PartialComposition.PromiseGuard
