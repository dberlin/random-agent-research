module

public import JointKeys

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m H : ℕ} {V : Type} {I : Finset (Fin m)} {idx : Fin m → V → ℕ}

theorem initial_exists
    (gap : ∀ a v i, 0 < i → i ≤ idx a v → ∃ w, idx a w = i)
    (outside : ∃ a, a ∉ I) (z : High idx I H) : Nonempty (Initial idx I (H+1)) := by
  let A := {a : Fin m // a ∉ I}
  obtain ⟨a, ha⟩ := outside
  have hn : Nonempty A := ⟨⟨a, ha⟩⟩
  obtain ⟨h, hh⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_pos_iff.mpr hn).ne'
  let e : A ≃ Fin (h+1) := Fintype.equivFinOfCardEq hh
  have letters (b : A) (i : Fin (H+1)) : ∃ w, idx b w = i.val + 1 :=
    gap b (z.val b) _ (Nat.succ_pos _) ((Nat.succ_le_of_lt i.isLt).trans (z.property b))
  choose letter hletter using letters
  refine ⟨⟨h, fun y b => letter b (y (e b)), ?_, ?_, ?_⟩⟩
  · intro y y' hy
    funext i
    obtain ⟨b, rfl⟩ := e.surjective i
    have he := congrArg (idx b) (congrFun hy b)
    change idx b (letter b (y (e b))) = idx b (letter b (y' (e b))) at he
    rw [hletter, hletter] at he
    exact Fin.ext (Nat.succ.inj he)
  · intro y b
    rw [hletter]
    exact (y (e b)).isLt
  · intro b
    refine ⟨e b, ?_⟩
    intro y v c hc
    rw [Function.update_of_ne (e.injective.ne hc)]

theorem initial_decreases (p : Initial idx I (H+1)) (y : Fin (p.h+1) → Fin (H+1))
    (x : Row I V) (z : High idx I H) (a : Fin m) :
    idx a (combine I x (p.place y) a) ≤ idx a (combine I x z.val a) := by
  let e := Equiv.piEquivPiSubtypeProd (fun b => b ∈ I) (fun _ => V)
  have split (u : Col I V) := e.apply_symm_apply (x, u)
  by_cases ha : a ∈ I
  · have low (u : Col I V) : combine I x u a = x ⟨a, ha⟩ :=
      congrFun (congrArg Prod.fst (split u)) ⟨a, ha⟩
    rw [low, low]
  · have high (u : Col I V) : combine I x u a = u ⟨a, ha⟩ :=
      congrFun (congrArg Prod.snd (split u)) ⟨a, ha⟩
    rw [high, high]
    exact (p.small y ⟨a, ha⟩).trans (z.property ⟨a, ha⟩)

#check initial_exists
#print axioms initial_exists
#check initial_decreases
#print axioms initial_decreases
end SliceCore.Block.Joint
