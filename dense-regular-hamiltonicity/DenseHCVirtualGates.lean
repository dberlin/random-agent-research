module

public import DenseHCColorGates

@[expose] public section

namespace DenseHC.Factor.Circuit
open Profile Finset
open scoped Classical

variable {X V I B : Type} [Fintype V] [Fintype I] [Fintype B] {S : Env X}
  {G : X → DGraph V} {p : X → Labels V I} {Z : X → B → V → Prop} {b L K : ℕ}

noncomputable def featureCost (B : Type) [Fintype B] := 10 * Fintype.card B + 64

omit [Fintype I] [Fintype B] in
private theorem filter_agree {P : V → Prop} {a b : DecidablePred P} {m : ℕ} :
    m ≤ (@Finset.filter V P a univ).card ↔ m ≤ (@Finset.filter V P b univ).card := by
  rw [Subsingleton.elim a b]

omit [Fintype I] in
theorem feature (ready : Ready S) (g : Matrix S G) (l : Labeled S p) (names : Named S Z)
    (hn : 1 ≤ Fintype.card V) (a : Features I B b L) :
    ∃ T, Spent S T (featureCost B * Fintype.card V ^ 2) ∧
      Wire T (fun x => features (G x) (p x) (Z x) b L a = true) := by
  rcases a with ⟨i,j⟩|t|⟨c,j⟩
  · obtain ⟨T,t,w⟩ := probe_wire ready l i j
    refine ⟨T,t.le ?_,w.eq (by intro x; simp [features])⟩
    unfold featureCost
    linarith only [Nat.mul_le_mul_left (Fintype.card V) hn,hn,
      Nat.zero_le (Fintype.card B * Fintype.card V ^ 2)]
  · obtain ⟨T,k,w⟩ := type_wire ready l g names t
    exact ⟨T,k.le (Nat.mul_le_mul_right _ (by unfold featureCost; omega)),w.eq (by intro x; simp [features])⟩
  · obtain ⟨T,t,w⟩ := color_threshold ready g l names hn c j.val
    refine ⟨T,t.le (Nat.mul_le_mul_right _ (by unfold featureCost; omega)),w.eq ?_⟩
    intro x
    simp only [features,decide_eq_true_eq]
    exact filter_agree

@[instance_reducible] noncomputable def finiteFeatures : Fintype (Features I B b L) := by
  unfold Features Color
  infer_instance

attribute [local instance] finiteFeatures

noncomputable def kernelCost (I : Type) [Fintype I] (b L : ℕ) :=
  slotCost I L + Fintype.card (Features I (Slots I L) b L) * featureCost (Slots I L) +
    tableCost (Features I (Slots I L) b L)

/-- A real binary circuit for the finite virtual test. Its output is specified
on every legal graph and every bounded-imbalance labeling, not just recovered
or accurate labelings. Outside that domain the same gates remain total. -/
theorem virtual_test [Nontrivial V] (ready : Ready S) (g : Matrix S G) (l : Labeled S p)
    (hk : Fintype.card I ≤ K) (le : budget K b ≤ L) (fit : L < Fintype.card V) :
    ∃ T w, Spent S T (kernelCost I b L * Fintype.card V ^ 2) ∧ Wire T w ∧
      ∀ x, Legal false (G x) → Imbalance (p x) b →
        (w x ↔ Hamiltonian (virtual (G x) (p x))) := by
  have hn : 1 ≤ Fintype.card V := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le L) fit)
  obtain ⟨T,Z,t,names,pack⟩ := slots ready g l hn L
  let vec := fun x => features (G x) (p x) (Z x) b L
  obtain ⟨U,u,probes⟩ := wires (S := T) (fun a x => vec x a = true)
    (featureCost (Slots I L) * Fintype.card V ^ 2) (fun e a =>
      feature (ready.save (t.thenPay e)) (g.save (t.thenPay e)) (l.save (t.thenPay e))
        (names.save e) hn a)
  obtain ⟨W,w,out⟩ := table (ready.save (t.thenPay u)) vec probes (accepts V I (Slots I L) b L)
  refine ⟨W,_,(t.thenPay u).join w ?_,out,?_⟩
  · let D := tableCost (Features I (Slots I L) b L)
    have bound : D ≤ D * Fintype.card V ^ 2 := Nat.le_mul_of_pos_right D (by positivity)
    unfold kernelCost
    unfold D at bound
    linarith only [bound]
  · intro x legal imb
    exact accepts_iff (pack x) legal imb hk le fit

end DenseHC.Factor.Circuit
