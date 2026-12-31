module

public import DenseHCPopcount
public import DenseHCBatches

@[expose] public section

namespace DenseHC.Factor.Circuit
open Approx Finset
open scoped Classical

variable {X V : Type} {A G : X → DGraph V} {S T : Env X} {n : ℕ}

def Matrix (S : Env X) (A : X → DGraph V) := ∀ i j, Wire S (fun x => A x i j)

theorem Matrix.save (h : Matrix S A) (e : Spent S T n) : Matrix T A :=
  fun i j => (h i j).save e

theorem selected_unary {p : Test X} (h : Wire S p) (P : Bool → Prop) :
    ∃ T, Spent S T 1 ∧ Wire T (fun x => P (decide (p x))) :=
  gate h h (fun a _ => decide (P a)) (fun _ => decide_eq_true_iff)

variable [Fintype V]

theorem matrix (A : X → DGraph V) (cost : ℕ)
    (body : ∀ {T : Env X} {n}, Spent S T n → ∀ i j,
      ∃ U, Spent T U cost ∧ Wire U (fun x => A x i j)) :
    ∃ T, Spent S T (Fintype.card V ^ 2 * cost) ∧ Matrix T A := by
  obtain ⟨T,t,h⟩ := wires (S := S) (fun ij : V × V => fun x => A x ij.1 ij.2) cost
    (fun e ij => body e ij.1 ij.2)
  rw [Fintype.card_prod,← pow_two] at t
  exact ⟨T,t,fun i j => h (i,j)⟩

theorem bin_wire (ready : Ready S) (f : X → V → Prop) (h : ∀ i, Wire S (fun x => f x i))
    {m : ℕ} (b : Fin (m + 1)) :
    ∃ T, Spent S T (48 * Fintype.card V + 29) ∧
      Wire T (fun x => InBin m (Nat.card V) (size (f x)) b) := by
  obtain ⟨T,t,lo⟩ := threshold_size ready f h (edge m (Nat.card V) b.val)
  obtain ⟨U,u,hi⟩ := threshold_size (ready.save t) f (fun i => (h i).save t)
    (edge m (Nat.card V) (b.val + 1))
  obtain ⟨W,w,k⟩ := gate (r := fun x => InBin m (Nat.card V) (size (f x)) b)
    (lo.save u) hi (fun a b => a && !b) (by intro x; simp [InBin])
  exact ⟨W,(t.thenPay u).join w (by omega),k⟩

theorem bin_array (ready : Ready S) (h : Matrix S A) (m : ℕ) :
    ∃ T, Spent S T (Fintype.card V * (m + 1) * (48 * Fintype.card V + 29)) ∧
      ∀ i b, Wire T (fun x => InBin m (Nat.card V) (size (A x i)) b) := by
  obtain ⟨T,t,all⟩ := wires (S := S) (fun ib : V × Fin (m + 1) => fun x =>
    InBin m (Nat.card V) (size (A x ib.1)) ib.2) (48 * Fintype.card V + 29)
    (fun e ib => bin_wire (ready.save e) (fun x => A x ib.1)
      (fun j => (h ib.1 j).save e) ib.2)
  rw [Fintype.card_prod,Fintype.card_fin] at t
  exact ⟨T,t,fun i b => all (i,b)⟩

theorem local_eligibility (ready : Ready S) (a : Matrix S A) (g : Matrix S G)
    (m d : ℕ) (θ : ℝ) (i j : V)
    (rows : ∀ b, Wire S (fun x => InBin m (Nat.card V) (size (A x i)) b))
    (cols : ∀ b, Wire S (fun x => InBin m (Nat.card V) (size (fun v => A x v j)) b)) :
    ∃ T, Spent S T ((m+1)^2 * 4 + 1) ∧ Wire T (fun x => rounded m θ d (G x) (A x) i j) := by
  let test := fun ab : Fin (m+1) × Fin (m+1) => fun b : Bool =>
    7 * θ * Nat.card V / 16 ≤ -(sign (b = true)) * (edge m (Nat.card V) ab.1.val +
      edge m (Nat.card V) ab.2.val - 2 * d)
  let clause := fun ab : Fin (m+1) × Fin (m+1) => fun x =>
    InBin m (Nat.card V) (size (A x i)) ab.1 ∧
    InBin m (Nat.card V) (size (fun v => A x v j)) ab.2 ∧ test ab (decide (A x i j))
  obtain ⟨T,t,all⟩ := wires (S := S) clause 3 (by
    intro U n e ab
    obtain ⟨W,w,signbit⟩ := selected_unary ((a i j).save e) (test ab)
    obtain ⟨D,k,tail⟩ := conj ((cols ab.2).save (e.thenPay w)) signbit
    obtain ⟨F,l,whole⟩ := conj ((rows ab.1).save ((e.thenPay w).thenPay k)) tail
    exact ⟨F,(w.thenPay k).thenPay l,whole⟩)
  obtain ⟨U,u,any⟩ := any_of (ready.save t) all
  obtain ⟨W,w,out⟩ := conj ((g i j).save (t.thenPay u)) any
  refine ⟨W,(t.thenPay u).join w (by simp [pow_two]; omega),out.eq ?_⟩
  intro x
  simp [rounded,clause,test]

def roundBins (m : ℕ) := 154 * (m + 1) + ((m + 1) ^ 2 * 4 + 1)

theorem eligibility (ready : Ready S) (a : Matrix S A) (g : Matrix S G)
    (m d : ℕ) (θ : ℝ) (hn : 1 ≤ Fintype.card V) :
    ∃ T, Spent S T (roundBins m * Fintype.card V ^ 2) ∧
      Matrix T (fun x => rounded m θ d (G x) (A x)) := by
  obtain ⟨T,t,rows⟩ := bin_array ready a m
  have h : Matrix T (fun x i j => A x j i) := fun i j => (a j i).save t
  obtain ⟨U,u,cols⟩ := bin_array (ready.save t) h m
  obtain ⟨W,w,out⟩ := matrix (S := U) (fun x => rounded m θ d (G x) (A x)) ((m+1)^2 * 4 + 1)
    (fun e i j => local_eligibility (ready.save ((t.thenPay u).thenPay e))
      (a.save ((t.thenPay u).thenPay e)) (g.save ((t.thenPay u).thenPay e)) m d θ i j
      (fun b => (rows i b).save (u.thenPay e)) (fun b => (cols j b).save e))
  refine ⟨W,(t.thenPay u).join w ?_,out⟩
  unfold roundBins
  linarith only [Nat.mul_le_mul_left (Fintype.card V * (m+1)) hn]

end DenseHC.Factor.Circuit
