module

public import AtomSearch
public import Ports

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Exec
variable {X : Type} {Γ : X → Env} {u b : X → ℕ}

private def stack (v : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, 0 => v (n+1)
  | n+1, i+1 => stack v n i

/-- Fixed cost-accounted table, with the zero-step case separately
    selected. The proof supplies only expressions for the initializer and
    individual step, and the bound guarantees that clipping never occurs. -/
lemma iterate_code (hu : N Γ u) (hb : N Γ b) (v : X → ℕ → ℕ)
    (init : N Γ (fun x => v x 0)) (fit : ∀ x i, i < u x → v x (i+1) ≤ b x)
    (next : ∀ {Y : Type} (ρ : Y → Env) (f : Y → X) (i : Y → ℕ), Under ρ Γ f 2 →
      N ρ i → N ρ (fun y => v (f y) (i y)) → N ρ (fun y => v (f y) (i y + 1))) :
    N Γ (fun x => v x (u x)) := by
  let prev := fun x => stack (v x)
  let ρ := stepEnv Γ prev u
  let f := fun y : Σ x, Fin (u x) => y.1
  let i := fun y : Σ x, Fin (u x) => y.2.val
  have under : Under ρ Γ f 2 := by intro y j; rw [Nat.add_comm]; rfl
  have pos : N ρ i := N.read 0 (N.const 0)
  have old : N ρ (fun y => v (f y) (i y)) := by
    refine (((pos.eq (N.const 0)).ite (under.lift init) (N.read 1 (N.const 0)))).congr fun y => ?_
    split
    · rename_i e
      rw [e]
    · rename_i e
      change stack (v (f y)) (i y) 0 = _
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero e
      rw [hk,stack]
  have step := next ρ f i under pos old
  have table := hu.tab hb (N.const 0) prev (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun x t => fit x _ t.isLt) step
  refine (((hu.eq (N.const 0)).ite init table)).congr fun x => ?_
  split
  · rename_i e
    rw [e]
  · rename_i e
    change stack (v x) (u x) 0 = _
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero e
    rw [hk,stack]

lemma modpow_code {a p : X → ℕ} (ha : N Γ a) (hp : N Γ p) (hu : N Γ u)
    (pos : ∀ x, 0 < p x) : N Γ (fun x => (a x)^(u x) % p x) := by
  refine iterate_code hu hp (fun x j => a x ^ j % p x) ?_
    (fun x _ _ => (Nat.mod_lt _ (pos x)).le) ?_
  · exact ((N.const 1).mod hp).congr fun x => by rw [pow_zero]
  intro Y ρ f i under _ old
  refine ((old.mul (under.lift ha)).mod (under.lift hp)).congr fun y => ?_
  rw [pow_succ,Nat.mod_mul_mod]

end Multi.UnorderedGap.Atoms
