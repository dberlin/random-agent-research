module

public import DenseHCCoarsen
public import DenseHCApproxGates
public import DenseHCObstruction

@[expose] public section

namespace DenseHC.Factor.Design
open Circuit Pool Approx Finset
open scoped Classical

variable {α : ℝ} (d : Design α)

/-- Demand for a particular number of classes. No assumption on an
inaccurate or even malformed relation is needed for the YES direction. -/
def matching {n : ℕ} (δ : ℝ) (k : ℕ) (G B : DGraph (Fin n)) :=
  ∃ (R : DGraph (Fin n)) (D j : ℕ) (ε : ℝ) (p : Labels (Fin n) (Fin k)) (g : Fin k → Fin k),
    d.Target G R D j ε p g ∧ Contains G R ∧ distance B (Walk.agrees p) ≤ δ * (n : ℝ)^2

theorem all_counts :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℕ, ∀ n : ℕ, d.Ample n →
      ∀ {X : Type} {S : Env X} {G B : X → DGraph (Fin n)}, Ready S → Matrix S G → Matrix S B →
        ∃ T w, Spent S T (C*n^2) ∧ Wire T w ∧ Sound G (fun x => ∃ k, d.matching δ k (G x) (B x)) w := by
  obtain ⟨δ,dp,gate⟩ := label_recovery d.small d.below d.accuracy_pos d.K
  choose cost recover using fun i : Fin d.K => gate (Fin (i.val+1)) (by rw [Fintype.card_fin]; exact i.isLt)
  let count := fun i : Fin d.K => cost i + d.coarsenCost (i.val+1)
  refine ⟨δ,dp,∑ i, (count i + 1),?_⟩
  intro n large X S G B ready g matrixB
  have hn : 0 < n := by have := large.1.1; omega
  let P := fun i : Fin d.K => fun x => d.matching δ (i.val+1) (G x) (B x)
  have body : ∀ {T : Env X} {m}, Spent S T m → ∀ i,
      ∃ U w, Spent T U (count i * n^2) ∧ Wire U w ∧ Sound G (P i) w := by
    intro T m e i
    obtain ⟨U,q,u,labels,good⟩ := recover i n hn (ready.save e) (matrixB.save e)
    obtain ⟨W,w,h,out,sound⟩ := d.coarsen (ready.save (e.thenPay u)) (g.save (e.thenPay u)) labels large i.isLt
    refine ⟨W,w,u.join h (by unfold count; rw [add_mul]),out,?_⟩
    intro x legal
    refine ⟨(sound x legal).1,?_⟩
    rintro ⟨R,D,j,ε,p,a,target,sub,near⟩ pass
    have sized : Sized p d.c := by
      refine ⟨target.blocks.large,fun a => ?_⟩
      rw [Nat.card_eq_fintype_card,Fintype.card_fin]; exact target.columns a
    exact (sound x legal).2 (target.useful sub (good x p sized near)) pass
  obtain ⟨T,w,t,out,sound⟩ := collect ready hn univ count P body
  refine ⟨T,w,t,out,?_⟩
  intro x legal
  refine ⟨(sound x legal).1,?_⟩
  rintro ⟨k,h⟩ pass
  have kp : 0 < k ∧ k ≤ d.K := by
    obtain ⟨R,D,j,ε,p,a,target,_⟩ := h
    exact ⟨(Nat.zero_le _).trans_lt (p.row ⟨0,hn⟩).isLt,target.count⟩
  cases k with
  | zero => omega
  | succ k => exact (sound x legal).2 ⟨⟨k,kp.2⟩,mem_univ _,h⟩ pass

/-- The tolerance is chosen for each scale, before LPY35 is invoked. -/
def relevant {n : ℕ} (j : ℕ) (ε : ℝ) (G A : DGraph (Fin n)) :=
  ∃ (R : DGraph (Fin n)) (D k : ℕ) (p : Labels (Fin n) (Fin k)) (g : Fin k → Fin k),
    d.Target G R D j ε p g ∧ Contains G R ∧ Regular R D ∧ α*n ≤ D ∧
      distance A R ≤ ε * (n : ℝ)^2

theorem at_scale (j : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℕ, ∀ n : ℕ, d.Ample n →
      ∀ {X : Type} {S : Env X} {G A : X → DGraph (Fin n)}, Ready S → Matrix S G → Matrix S A →
        ∃ T w, Spent S T (C*n^2) ∧ Wire T w ∧ Sound G (fun x => d.relevant j ε (G x) (A x)) w := by
  obtain ⟨δ,dp,C,counts⟩ := d.all_counts
  obtain ⟨ε,ep,F,recover⟩ := d.recover_pairs j dp
  refine ⟨ε,ep,F+C,?_⟩
  intro n large X S G A ready g a
  have hn : 0 < n := by have := large.1.1; omega
  obtain ⟨T,B,t,bits,near⟩ := recover n hn ready a
  obtain ⟨U,w,u,out,sound⟩ := counts n large (ready.save t) (g.save t) bits
  refine ⟨U,w,t.join u (by rw [add_mul]),out,?_⟩
  intro x legal
  refine ⟨(sound x legal).1,?_⟩
  rintro ⟨R,D,k,p,f,target,sub,reg,deg,dist⟩ pass
  exact (sound x legal).2 ⟨k,R,D,j,ε,p,f,target,sub,near x target reg deg dist⟩ pass

include d in
/-- One precision chosen after the finite prefix is known, used once for A.
The closest regular factor is existential in the postcondition of the paid
approximation; no gate can inspect it. -/
theorem decision (lp : LPY35) : ∃ C N : ℕ, ∀ n ≥ N,
    ∀ {X : Type} {S : Env X} {G : X → DGraph (Fin n)}, Ready S → Matrix S G →
      ∃ T w, Spent S T (C*n^2) ∧ Wire T w ∧ ∀ x, Legal false (G x) → HasFactor α (G x) →
        (w x ↔ Hamiltonian (G x)) := by
  choose ε data using d.at_scale
  choose cost run using fun j => (data j).2
  have pos : ∀ j, 0 < ε j := fun j => (data j).1
  obtain ⟨J,N,targets⟩ := d.targets lp ε pos
  let χ := lower ε J
  have cp : 0 < χ := lower_pos pos J
  obtain ⟨C,M,approx⟩ := approximation (α := α) cp
  obtain ⟨L,ample⟩ := d.eventually_ample
  refine ⟨C + ∑ j ∈ range (J+1), (cost j + 1),max N (max M L),?_⟩
  intro n hn X S G ready g
  have large := ample n (by omega)
  have hp : 0 < n := by have := large.1.1; omega
  obtain ⟨T,A,t,a,near⟩ := approx n (by omega) ready g
  let P := fun j x => d.relevant j (ε j) (G x) (A x)
  obtain ⟨U,w,u,out,sound⟩ := collect (G := G) (ready.save t) hp (range (J+1)) cost P
    (fun e j => run j n large (ready.save (t.thenPay e)) (g.save (t.thenPay e)) (a.save e))
  refine ⟨U,w,t.join u (by rw [add_mul]),out,?_⟩
  intro x legal promised
  obtain ⟨_,R,sub,reg,close⟩ := near x promised
  have deg : α * n ≤ fixedDegree α n := fixed_ge _ _
  obtain ⟨j,hj,k,p,f,target⟩ := targets n (by omega) _ deg (G x) R legal sub reg
  have le : χ ≤ ε j := (lower_anti ε hj).trans (lower_le ε j)
  have demand : P j x := ⟨R,_,k,p,f,target,sub,reg,deg,
    close.trans (mul_le_mul_of_nonneg_right le (sq_nonneg _))⟩
  exact ⟨(sound x legal).2 ⟨j,mem_range.mpr (by omega),demand⟩,(sound x legal).1⟩

end DenseHC.Factor.Design
