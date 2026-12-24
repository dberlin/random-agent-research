module

public import BufferLaw
public import PacketRoute
public import ZigTransfer

@[expose] public section
namespace GeodesicConsensus.Reference.Switch
open Finset Equiv Settings
open scoped Classical
noncomputable section

variable {I B A : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype A] {S : Word I} {D : Menu I A} {n a H : ℕ}

/-- The menu reads the actual two endpoint colours with the same buffer. -/
def physical (F : Word (I ⊕ B) → Bool) (size : Fintype.card B = 2*a)
    (width : 2 ≤ H) (room : 2*H ≤ a) (j : ℕ) : Menu I (Fin H × Word B) where
  base := Buffer.base (a-j-1) H
  nn := Buffer.nonneg _ _
  unit := Buffer.unit size width room j
  H := H
  width := by exact_mod_cast (show 1 ≤ H by omega)
  event x i := univ.filter fun t => F (Sum.elim x t.2) ≠ F (Sum.elim (flip x i) t.2)

omit [Fintype I] in
lemma reverse_event (F : Word (I ⊕ B) → Bool) (size : Fintype.card B = 2*a)
    (width : 2 ≤ H) (room : 2*H ≤ a) (j : ℕ) (x : Word I) (i : I) :
    (physical F size width room j).event (flip x i) i = (physical F size width room j).event x i := by
  ext t; simp [physical,ne_comm]

/-- The incoming mark has been used and the outgoing mark is still fresh. -/
def Oriented (t : Switch S) := t.Y t.i ≠ S t.i ∧ t.Y t.j = S t.j

def Next (t u : Switch S) := t.j = u.i ∧ flip t.Y t.j = u.Y

lemma Next.agree {t u : Switch S} (h : Next t u)
    (rev : ∀ x i, D.event (flip x i) i = D.event x i) (σ : Perm I) :
    t.test D t.j σ = u.test D u.i σ := by
  rw [test,test,← h.1,← h.2,← relabel,rev]

namespace Packet

variable (P : Packet S D n)

def Chain := (∀ k ≤ n, (P.turn k).Oriented) ∧ ∀ k < n, (P.turn k).Next (P.turn (k+1))

def first := flip (P.turn 0).Y (P.turn 0).i

def last := flip (P.turn n).Y (P.turn n).j

omit [Fintype I] in
private lemma single (f : Word I → Bool) (s x : Word I) (i : I) {c : ℕ}
    (fresh : x i = s i) (paid : c ≤ jump (f x) (f (flip x i))) : Segment f s x (flip x i) c := by
  refine ⟨[i],by simp,by simpa using fresh,rfl,?_⟩
  simpa [changes] using paid

/-- Reconstruct the active segment one edge at a time. At a turn the two
relabellings agree on the physical vertex, not necessarily on the marks. -/
private theorem run (chain : P.Chain) {s : Word I} {p : ℕ → State I A} (good : P.Good s p)
    (f : Word I → Bool) (c : ℕ)
    (paid : ∀ k ≤ n,
      let t := P.turn k
      let y := t.Y ∘ (p k).2
      c ≤ jump (f y) (f (flip y ((p k).2.symm t.i))) ∧
      c ≤ jump (f y) (f (flip y ((p (k+1)).2.symm t.j)))) :
    Segment f s (P.first ∘ (p 0).2) (P.last ∘ (p (n+1)).2) ((n+2)*c) := by
  let y := fun k => (P.turn k).Y ∘ (p k).2
  have step (k : ℕ) (hk : k ≤ n) : Segment f s (y k)
      (flip (P.turn k).Y (P.turn k).j ∘ (p (k+1)).2) c := by
    have eq : y k = (P.turn k).Y ∘ (p (k+1)).2 := (good k hk).2.2
    rw [← relabel,← eq]
    refine single f s _ _ ?_ (paid k hk).2
    rw [eq,← (good k hk).2.1]; simp [(chain.1 k hk).2]
  have partialPath (k : ℕ) (hk : k ≤ n) : Segment f s (P.first ∘ (p 0).2) (y k) ((k+1)*c) := by
    induction k with
    | zero =>
      let i := (p 0).2.symm (P.turn 0).i
      have fresh : flip (y 0) i i = s i := by
        rw [← (good 0 (Nat.zero_le n)).1]
        have diff := (chain.1 0 (Nat.zero_le n)).1
        simp [y,i,flip]; revert diff; cases (P.turn 0).Y (P.turn 0).i <;> cases S (P.turn 0).i <;> decide
      have amount : c ≤ jump (f (flip (y 0) i)) (f (flip (flip (y 0) i) i)) := by
        rw [flip_twice]; simpa only [jump,eq_comm] using (paid 0 (Nat.zero_le n)).1
      have one := single f s _ _ fresh amount
      rw [flip_twice] at one
      rw [first,← relabel,zero_add,one_mul]; exact one
    | succ k ih =>
      have h := (ih (by omega)).trans (step k (by omega))
      rw [(chain.2 k (by omega)).2] at h
      rw [Nat.succ_mul]; exact h
  rw [show (n+2)*c = (n+1)*c+c by rw [Nat.succ_mul]]
  exact (partialPath n le_rfl).trans (step n le_rfl)

variable {F : Word (I ⊕ B) → Bool} {size : Fintype.card B = 2*a}
  {width : 2 ≤ H} {room : 2*H ≤ a} {j : ℕ}
  {R : Packet S (physical F size width room j) n} {s : Word I}
  {p : ℕ → State I (Fin H × Word B)}

/-- On success every one of the n+2 active flips changes the actual rule. -/
theorem success (chain : R.Chain) (good : R.Good s p) (works : R.Works p) (b : Word B) :
    Segment F (Sum.elim s b) (Sum.elim (R.first ∘ (p 0).2) b)
      (Sum.elim (R.last ∘ (p (n+1)).2) (antipode b)) (n+2) := by
  obtain ⟨t,ok⟩ := works
  apply Segment.packet F s b t.2
  have h := R.run chain good (fun x => F (Sum.elim x t.2)) 1 (by
    intro k hk
    obtain ⟨a₁,a₂⟩ := ok k hk
    rw [← (good k hk).2.2] at a₂
    dsimp only
    simp only [physical,mem_filter,mem_univ,true_and] at a₁ a₂
    simp [jump,a₁,a₂])
  simpa only [mul_one] using h

theorem failure_route (chain : R.Chain) (good : R.Good s p) (b : Word B) :
    Segment F (Sum.elim s b) (Sum.elim (R.first ∘ (p 0).2) b)
      (Sum.elim (R.last ∘ (p (n+1)).2) (antipode b)) 0 := by
  exact Segment.fallback F s b (R.run chain good (fun _ => false) 0
    (fun _ _ => ⟨Nat.zero_le _,Nat.zero_le _⟩))

end Packet
end
end GeodesicConsensus.Reference.Switch
