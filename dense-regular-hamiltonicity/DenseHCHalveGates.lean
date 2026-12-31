module

public import DenseHCVoteGates

@[expose] public section

namespace DenseHC.Factor.Circuit
open Sample Pool Finset
open scoped Classical

variable {X V I : Type} [Fintype V] [Nonempty V] [Fintype I] [Nonempty I] {S : Env X}
  {r b b' : ℕ} {p a : ℝ}

omit [Nonempty V] in
/-- Each output vote uses a fixed constant number of Hamming tests and
finite-alphabet tables per vertex. Orientations are not supplied to the gates. -/
theorem pool_layer (ready : Ready S) (q : X → Fin b → V → I)
    (hq : ∀ i, NamedLabels S (fun x => q x i)) (a : ℝ) (hn : 1 ≤ Fintype.card V)
    (t : Fin b' → Fin r → Fin b) :
    ∃ T, Spent S T (b' * (voteCost (Fin r) I * Fintype.card V)) ∧
      ∀ i, NamedLabels T (fun x => shrink t (q x) a i) := by
  obtain ⟨T,u,h⟩ := parallel (S := S) (P := fun T i => NamedLabels T (fun x => shrink t (q x) a i))
    (voteCost (Fin r) I * Fintype.card V) (fun e h => h.save e) (fun e i =>
      reduce_gate (ready.save e) (fun x j => q x (t i j)) (fun j => (hq (t i j)).save e) a hn)
  rw [Fintype.card_fin] at u
  exact ⟨T,u,h⟩

/-- All fixed tapes precede the input, truth, exceptional set, and aligning
permutations. The strong induction pays the sum of the rounded pool sizes. -/
theorem collapse (ap : 0 < a) (pp : 0 < p) (pa : 100 * p ≤ a) (p1 : p ≤ 1 / 100)
    (rp : 0 < r) (sample : ∀ b b' : ℕ, 0 < b → b ≤ 2*b' → ∃ t : Fin b' → Fin r → Fin b, Halves t p)
    (ready : Ready S) (q : X → Fin b → V → I) (hq : ∀ i, NamedLabels S (fun x => q x i)) (bp : 0 < b) :
    ∃ T, ∃ g : X → V → I, Spent S T (3*b * (voteCost (Fin r) I * Fintype.card V)) ∧
      NamedLabels T g ∧ ∀ x (f : V → I) (E : V → Prop), Large f a → size E ≤ a * Nat.card V →
        Stable f E p (q x) → ∃ π : Equiv.Perm I, errors (g x) (π ∘ f) ≤ size E := by
  induction b using Nat.strongRecOn generalizing S with
  | _ b ih =>
    by_cases one : b = 1
    · subst b
      exact ⟨S,fun x => q x 0,(Spent.same S).le (Nat.zero_le _),hq 0,
        fun _ _ _ _ _ good => final_one (by linarith) good⟩
    let m := (b+1)/2
    have lt : m < b := by unfold m; omega
    have pos : 0 < m := by unfold m; omega
    obtain ⟨t,ok⟩ := sample b m bp (by unfold m; omega)
    obtain ⟨T,u,l⟩ := pool_layer ready q hq a Fintype.card_pos t
    obtain ⟨U,g,v,tags,valid⟩ := ih m lt (ready.save u) (fun x => shrink t (q x) a) l pos
    refine ⟨U,g,u.join v ?_,tags,?_⟩
    · rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by unfold m; omega)
    · intro x f E large tiny good
      exact valid x f E large tiny (halve ap pp pa p1 large tiny good rp ok)

end DenseHC.Factor.Circuit
