module

public import TwoListGuardPrimary

@[expose] public section
namespace SliceCore.Block.Joint.TwoList
open Classical Finset

/-- A prefix hyperplane with `r` independent contractions. `w` and `v` are
biorthogonal across the split J | A \ J. Outside the prefix A there may be
dummy axes; only generation of tables depending on A is required. -/
def Auxiliary {I : Type} [Fintype I] (Y : I → Type) (A J : Finset I)
    (F : Type) [Field F] {n : ℕ} (cuts : Fin n → Cut I) (r : ℕ) : Prop :=
  ∃ (g : Fin n → (∀ i, Y i) → F) (φ : ((∀ i, Y i) → F) →ₗ[F] F)
    (w v : Fin r → (∀ i, Y i) → F),
    Fixed cuts g ∧ (∀ u, Free cuts u → φ (eval g u) = 0) ∧
    (∀ f, Dep A f → φ f = 0 → ∃ u, Free cuts u ∧ f = eval g u) ∧
    (∀ i, Dep J (w i)) ∧ (∀ i, Dep (A \ J) (v i)) ∧
    ∀ i j, φ (fun x => w i x * v j x) = if i = j then 1 else 0

#check Auxiliary
end SliceCore.Block.Joint.TwoList
