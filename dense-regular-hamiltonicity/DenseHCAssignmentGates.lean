module

public import DenseHCMenuGates

@[expose] public section

namespace DenseHC.Factor.Circuit
open Assign Finset
open scoped Classical

variable {X I V : Type} [Fintype V] [Fintype I] {S : Env X} {p : X → Labels V I}
  {G : X → DGraph V} {m : X → Menu V I}

theorem moves (ready : Ready S) (l : Labeled S p) (menu : Menus S m)
    (hn : 1 ≤ Fintype.card V) (t : ℕ) :
    ∃ T, ∃ r : ℕ → X → Labels V I, Spent S T (t * (moveCost I * Fintype.card V)) ∧
      Labeled T (r t) ∧ r 0 = p ∧ ∀ i < t, ∀ x, LegalAssignment (m x) (r i x) →
        Iteration (m x) (r i x) (r (i+1) x) := by
  induction t with
  | zero => exact ⟨S,fun _ => p,(Spent.same S).le (by omega),l,rfl,by simp⟩
  | succ t ih =>
    obtain ⟨T,r,k,tags,start,steps⟩ := ih
    obtain ⟨U,v,u,w,step⟩ := move_one (ready.save k) tags (menu.save k) hn
    let r' := fun i => if i = t+1 then v else r i
    refine ⟨U,r',k.join u (by rw [Nat.succ_mul]),by simpa [r'] using w,by simp [r',start],?_⟩
    intro i hi
    by_cases eq : i = t
    · subst i; simpa [r'] using step
    · have a : i ≠ t+1 := by omega
      have b : i+1 ≠ t+1 := by omega
      simpa only [r',ite_eq_right a,ite_eq_right b] using steps i (by omega)

noncomputable def assignCost (I : Type) [Fintype I] :=
  78 * Fintype.card I + 2 * startCost I + moveCost I

theorem assign (ready : Ready S) (g : Matrix S G) (l : Labeled S p) (A : ℝ)
    (hn : 1 ≤ Fintype.card V) :
    ∃ T, ∃ r : X → Labels V I, Spent S T (assignCost I * Fintype.card V ^ 2) ∧ Labeled T r ∧
      ∀ x, Optimized (eligible (G x) (p x) A) (p x) (r x) := by
  obtain ⟨T,t,menu⟩ := menus ready g l A hn
  obtain ⟨U,q,u,h,init⟩ := «initialize» (ready.save t) (l.save t) menu
  obtain ⟨W,r,w,tags,start,steps⟩ := moves (ready.save (t.thenPay u)) h (menu.save u) hn (Nat.card V)
  refine ⟨W,_,(t.thenPay u).join w ?_,tags,?_⟩
  · rw [Nat.card_eq_fintype_card]
    unfold assignCost
    linarith only [Nat.mul_le_mul_left (2 * startCost I * Fintype.card V) hn]
  · intro x
    exact solution (fun i => r i x) (by rw [start]; exact init x) (fun i hi => steps i hi x)

noncomputable def checkCost (I : Type) [Fintype I] :=
  Fintype.card (Finset I) * (2 * Fintype.card I + 65)

theorem failing (ready : Ready S) (l : Labeled S p) (b : ℕ) (hn : 1 ≤ Fintype.card V) :
    ∃ T, Spent S T (checkCost I * Fintype.card V) ∧ Wire T (fun x => ¬ Imbalance (p x) b) := by
  let P := fun s x => excess (p x) s > b
  obtain ⟨T,t,bits⟩ := wires (S := S) P
    (2 * Fintype.card V * Fintype.card I + (49 * Fintype.card V + 15)) (by
      intro D n e s
      obtain ⟨U,u,row⟩ := wires (S := D) (fun i x => (p x).row i ∈ s) (Fintype.card I)
        (fun a i => ((l.1 i).save (e.thenPay a)).table (ready.save (e.thenPay a)) (· ∈ s))
      obtain ⟨W,w,col⟩ := wires (S := U) (fun i x => (p x).col i ∈ s) (Fintype.card I)
        (fun a i => ((l.2 i).save ((e.thenPay u).thenPay a)).table (ready.save ((e.thenPay u).thenPay a)) (· ∈ s))
      obtain ⟨H,h,out⟩ := more (ready.save ((e.thenPay u).thenPay w)) (fun x i => (p x).row i ∈ s)
        (fun x i => (p x).col i ∈ s) (fun i => (row i).save w) col b
      exact ⟨H,(u.thenPay w).join h (le_of_eq (by ring)),out⟩)
  obtain ⟨U,u,out⟩ := any_of (ready.save t) bits
  refine ⟨U,t.join u ?_,out.eq (by intro x; simp [P,imbalance_iff])⟩
  unfold checkCost
  linarith only [Nat.mul_le_mul_left (Fintype.card (Finset I)) hn]

noncomputable def guardCost (I : Type) [Fintype I] (K b : ℕ) :=
  assignCost I + checkCost I + kernelCost I b (budget K b) + 1

/-- Reject only with a bounded-imbalance virtual graph that fails. On a yes
input no bad branch can reject, even if its eligibility menu was empty. -/
theorem guard_test [Nontrivial V] (ready : Ready S) (g : Matrix S G) (l : Labeled S p)
    (A : ℝ) {K b : ℕ} (hk : Fintype.card I ≤ K) (fit : budget K b < Fintype.card V) :
    ∃ T w, Spent S T (guardCost I K b * Fintype.card V ^ 2) ∧ Wire T w ∧
      ∀ x, Legal false (G x) →
        ∃ r, Optimized (eligible (G x) (p x) A) (p x) r ∧
          (w x ↔ ¬ Imbalance r b ∨ Hamiltonian (virtual (G x) r)) := by
  have hn : 1 ≤ Fintype.card V := by omega
  obtain ⟨T,r,t,tags,sol⟩ := assign ready g l A hn
  obtain ⟨U,u,bad⟩ := failing (ready.save t) tags b hn
  obtain ⟨D,w,d,test,spec⟩ := virtual_test (ready.save (t.thenPay u)) (g.save (t.thenPay u))
    (tags.save u) hk (le_refl (budget K b)) fit
  obtain ⟨W,h,out⟩ := disj (bad.save d) test
  refine ⟨W,_,((t.thenPay u).thenPay d).join h ?_,out,?_⟩
  · unfold guardCost
    linarith only [Nat.mul_le_mul_left (checkCost I * Fintype.card V) hn,
      Nat.mul_le_mul_left (Fintype.card V) hn,hn]
  · intro x legal
    refine ⟨_,sol x,?_⟩
    by_cases imb : Imbalance (r x) b
    · rw [spec x legal imb]
    · simp [imb]

end DenseHC.Factor.Circuit
