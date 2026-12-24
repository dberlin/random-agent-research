module

public import Nesting

@[expose] public section
namespace MonoidRestrictions.Physical
open RankScale Separators Finset

variable {I M : Type} [DecidableEq I] [Fintype I] [Monoid M] [Fintype M] [DecidableEq M]
  {owner : ℕ → I} {active : Finset ℕ} {u : ℕ → Bool → M} {N R j : ℕ}
  {S : Finset I} {loc : I → Finset ℕ} {x : I → Bool}

/-- Convert position-indexed tests into the two flank tests in every parent.
Changing a single owner changes all its occurrences, including distant ones. -/
theorem transfer (hr : 0 < R) (bounded : active ⊆ range N)
    (positions : ∀ i z, z ∈ loc i ↔ z ∈ active ∧ owner z = i)
    (digit : Fin N ≃ Fin R × Fin (N/R)) (l r : Equiv.Perm (Fin N))
    (moves : ∀ p : Fin N, (digit p).1.val = p.val / R^j % R ∧
      (0 < (digit p).1.val → (l p).val + R^j = p.val) ∧
      ((digit p).1.val + 1 < R → (r p).val = p.val + R^j))
    (good : ∀ p : Fin N, owner p.val ∈ S → (digit p).1 ≠ ⟨0,hr⟩ ∧
      (digit p).1 ≠ ⟨R-1,by omega⟩ ∧
      ∀ q, q = l p ∨ q = r p → ∀ y, y = x ∨ y = flip (owner p.val) x →
        rank (block owner active u R y j q) = rank (block owner active u R y (j+1) q))
    (h : ℕ) :
    let D := R^j
    let a := h*(R*D)
    let hit := locHit S loc a D R
    (∀ i k, hit i k → 0 < k ∧ k+1 < R) ∧
      Tests R hit (childValue owner (· ∈ active) (rebase owner active u x) a D) := by
  intro D a hit
  have atHit (i k) (mem : hit i k) : (0 < k ∧ k+1 < R) ∧
      ∀ b, b+1 = k ∨ b = k+1 → ∃ q : Fin N,
        origin D q.val = a+b*D ∧ origin (R*D) q.val = a ∧
        ∀ y, y = x ∨ y = flip i x →
          rank (block owner active u R y j q) = rank (block owner active u R y (j+1) q) := by
    obtain ⟨si,kr,z,hz,lo,hi⟩ := mem
    obtain ⟨act,own⟩ := (positions i z).mp hz
    let p : Fin N := ⟨z,mem_range.mp (bounded act)⟩
    obtain ⟨first,last,test⟩ := good p (own.symm ▸ si)
    obtain ⟨d,left,right⟩ := moves p
    have eq : (digit p).1.val = k := d.trans (address kr lo hi).1
    have pos : 0 < k := by by_contra! e; exact first (Fin.ext (by simp only [eq]; omega))
    have endlt : k+1 < R := by by_contra! e; exact last (Fin.ext (by simp only [eq]; omega))
    refine ⟨⟨pos,endlt⟩,?_⟩
    intro b hb
    have br : b < R := by omega
    have witness : ∃ q : Fin N, (q = l p ∨ q = r p) ∧ a+b*D ≤ q.val ∧ q.val < a+(b+1)*D := by
      change a+k*D ≤ p.val at lo
      change p.val < a+(k+1)*D at hi
      rcases hb with e|e
      · have m : (l p).val + D = p.val := left (eq.symm ▸ pos)
        rw [← e] at lo hi
        refine ⟨l p,Or.inl rfl,?_⟩
        simp only [Nat.succ_mul] at lo hi ⊢
        omega
      · have m : (r p).val = p.val + D := right (by omega)
        subst b
        refine ⟨r p,Or.inr rfl,?_⟩
        simp only [Nat.succ_mul] at hi ⊢
        omega
    obtain ⟨q,hq,low,high⟩ := witness
    obtain ⟨_,child,parent⟩ := address br low high
    refine ⟨q,child,parent,?_⟩
    have same : owner p.val = i := own
    rw [same] at test
    exact test q hq
  refine ⟨fun i k hk => (atHit i k hk).1,?_⟩
  intro i k hk b hb B hB
  obtain ⟨q,child,parent,test⟩ := (atHit i k hk).2 b hb
  have choice : toggle x B = x ∨ toggle x B = flip i x := by
    rcases hB with rfl|rfl
    · left; funext t; simp [toggle]
    · right; funext t; simp [toggle,RankScale.flip]
  have eq := test _ choice
  have scale : R^(j+1) = R*D := pow_succ' R j
  rw [rebased_child,rebased_parent]
  unfold block at eq
  rw [scale,child,parent] at eq
  exact eq

#print axioms transfer
end MonoidRestrictions.Physical
