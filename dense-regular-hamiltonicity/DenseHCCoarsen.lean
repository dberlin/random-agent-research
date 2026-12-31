module

public import DenseHCLabelRecovery
public import DenseHCAssignmentGates

@[expose] public section

namespace DenseHC.Factor.Circuit
open Finset Assign
open scoped Classical

variable {X I : Type} {S : Env X} {n : ℕ} {G : X → DGraph (Fin n)}

/-- Every legal YES must pass. A branch claiming to be relevant is required
only to imply the actual answer if it passes. -/
def Sound (G : X → DGraph (Fin n)) (P w : Test X) :=
  ∀ x, Legal false (G x) → (Hamiltonian (G x) → w x) ∧ (P x → w x → Hamiltonian (G x))

theorem collect (ready : Ready S) (hn : 0 < n) (s : Finset I) (cost : I → ℕ) (P : I → Test X)
    (body : ∀ {T : Env X} {m}, Spent S T m → ∀ i,
      ∃ U w, Spent T U (cost i * n^2) ∧ Wire U w ∧ Sound G (P i) w) :
    ∃ T w, Spent S T ((∑ i ∈ s, (cost i + 1)) * n^2) ∧ Wire T w ∧
      Sound G (fun x => ∃ i ∈ s, P i x) w := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨S,fun _ => True,(Spent.same _).le (Nat.zero_le _),ready.1,?_⟩
    exact fun _ _ => ⟨fun _ => trivial,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨T,w,t,b,ok⟩ := ih
    obtain ⟨U,y,u,c,good⟩ := body t i
    obtain ⟨W,k,out⟩ := conj (b.save u) c
    refine ⟨W,_,(t.thenPay u).join k ?_,out,?_⟩
    · rw [sum_insert hi]
      linarith only [show 1 ≤ n^2 by simpa using Nat.pow_le_pow_left hn 2]
    · intro x legal
      refine ⟨fun h => ⟨(ok x legal).1 h,(good x legal).1 h⟩,?_⟩
      rintro ⟨j,hj,pj⟩ ⟨a,d⟩
      rcases mem_insert.mp hj with rfl|old
      · exact (good x legal).2 pj d
      · exact (ok x legal).2 ⟨_,old,pj⟩ a

variable {V : Type} [Fintype I] [Fintype V] {q : X → Labels V I}

theorem relabel (ready : Ready S) (h : Labeled S q) (f : I → I) :
    ∃ T, Spent S T (2 * Fintype.card V * (Fintype.card I * Fintype.card I)) ∧
      Labeled T (fun x => (q x).map f) := by
  let cost := Fintype.card I * Fintype.card I
  obtain ⟨T,t,rows⟩ := parallel (S := S)
    (P := fun W i => Tagged W (fun x => f ((q x).row i))) cost (fun e a => a.save e)
    (fun e i => ((h.1 i).save e).map (ready.save e) f)
  obtain ⟨U,u,cols⟩ := parallel (S := T)
    (P := fun W i => Tagged W (fun x => f ((q x).col i))) cost (fun e a => a.save e)
    (fun e i => ((h.2 i).save (t.thenPay e)).map (ready.save (t.thenPay e)) f)
  exact ⟨U,t.join u (le_of_eq (by unfold cost; ring)),fun i => (rows i).save u,cols⟩

end DenseHC.Factor.Circuit

namespace DenseHC.Factor.Design
open Circuit Assign Finset
open scoped Classical

variable {α : ℝ} (d : Design α)

noncomputable def candidateCost (k : ℕ) := 2*k*k + guardCost (Fin k) d.K d.imbalanceCap

noncomputable def coarsenCost (k : ℕ) := ∑ _f : Fin k → Fin k, (d.candidateCost k + 1)

variable {X : Type} {S : Env X} {n k : ℕ} {G : X → DGraph (Fin n)}
    {q : X → Labels (Fin n) (Fin k)}

def useful (G : DGraph (Fin n)) (q : Labels (Fin n) (Fin k)) :=
  ∃ (R : DGraph (Fin n)) (D j : ℕ) (ε : ℝ) (p : Labels (Fin n) (Fin k)) (g : Fin k → Fin k),
    d.Target G R D j ε p g ∧ Contains G R ∧ changes (p.map g) q ≤ d.accuracy * n

theorem candidate (ready : Ready S) (g : Matrix S G) (l : Labeled S q)
    (large : d.Ample n) (hk : k ≤ d.K) (f : Fin k → Fin k) :
    ∃ T w, Spent S T (d.candidateCost k * n^2) ∧ Wire T w ∧
      Sound G (fun x => d.useful (G x) ((q x).map f)) w := by
  have n3 := large.1.1
  let _ : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,fun e =>
    Nat.zero_ne_one (congrArg Fin.val e)⟩⟩
  have cap : budget d.K d.imbalanceCap < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact large.1.2.1
  have bound : Fintype.card (Fin k) ≤ d.K := by rw [Fintype.card_fin]; exact hk
  obtain ⟨T,t,labels⟩ := relabel ready l f
  obtain ⟨U,w,u,out,valid⟩ := guard_test (ready.save t) (g.save t) labels (2*(d.c*n)) bound cap
  simp only [Fintype.card_fin] at t u
  refine ⟨U,w,t.join u ?_,out,?_⟩
  · unfold candidateCost
    linarith only [Nat.mul_le_mul_left (2*k*k*n) (show 1 ≤ n by omega)]
  · intro x legal
    obtain ⟨r,sol,eq⟩ := valid x legal
    refine ⟨fun yes => eq.mpr (Or.inr ((virtual_contains _ _).tour yes)),?_⟩
    rintro ⟨R,D,j,ε,p,a,target,sub,fit⟩ pass
    obtain ⟨imb,exactness⟩ := target.optimized sub large fit sol
    exact exactness.mp ((eq.mp pass).resolve_left (not_not.mpr imb))

theorem coarsen (ready : Ready S) (g : Matrix S G) (l : Labeled S q) (large : d.Ample n)
    (hk : k ≤ d.K) : ∃ T w, Spent S T (d.coarsenCost k * n^2) ∧ Wire T w ∧
      Sound G (fun x => ∃ f : Fin k → Fin k, d.useful (G x) ((q x).map f)) w := by
  obtain ⟨T,w,t,b,valid⟩ := collect (G := G) ready (by have := large.1.1; omega)
    (univ : Finset (Fin k → Fin k)) (fun _ => d.candidateCost k)
    (fun f x => d.useful (G x) ((q x).map f)) (fun e f =>
      d.candidate (ready.save e) (g.save e) (l.save e) large hk f)
  exact ⟨T,w,t,b,by simpa only [mem_univ,true_and] using valid⟩

variable {d} {G₀ R : DGraph (Fin n)} {D j : ℕ} {ε : ℝ} {p r : Labels (Fin n) (Fin k)} {g : Fin k → Fin k}

theorem Target.useful (t : d.Target G₀ R D j ε p g) (sub : Contains G₀ R)
    (good : ∃ π : Equiv.Perm (Fin k), changes (p.map π) r ≤ d.accuracy * n) :
    ∃ f : Fin k → Fin k, d.useful G₀ (r.map f) := by
  obtain ⟨π,le⟩ := good
  let f := g ∘ π.symm
  have eq : (p.map π).map f = p.map g := by
    cases p; simp [Labels.map,f,Function.comp_def]
  exact ⟨f,R,D,j,ε,p,g,t,sub,by rw [← eq]; exact (changes_map _ _ f).trans le⟩

end DenseHC.Factor.Design
