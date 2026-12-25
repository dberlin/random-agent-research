module
public import LinkedFirst
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Linked.First
open Classical Finset Rectangular

/-- The paper's floor choice, with both sides of the rounding estimate. -/
def scale (q : ℕ) := Nat.sqrt ((q-8)/12)

theorem parameters {q : ℕ} (hq : 56 ≤ q) :
    2 ≤ scale q ∧ 12*t (scale q)+8 ≤ q ∧ q ≤ 32*t (scale q) := by
  have lo := Nat.sqrt_le ((q-8)/12)
  have hi := Nat.lt_succ_sqrt ((q-8)/12)
  have hk : 2 ≤ scale q := by unfold scale; rw [Nat.le_sqrt]; omega
  change t (scale q) ≤ _ at lo
  change (q-8)/12 < (scale q + 1)*(scale q + 1) at hi
  have up : q ≤ 12*((scale q + 1)*(scale q + 1))+8 := by omega
  exact ⟨hk,by omega,by unfold t; nlinarith⟩

theorem growth {k q : ℕ} (s : ℕ) (h : q ≤ 32*t k) :
    s*q^5*Nat.sqrt q ≤ (6*32^5) * (s * Width k) := by
  have root : Nat.sqrt q ≤ 6*k := by unfold t at h; nlinarith [Nat.sqrt_le q]
  have small : (t k)^2 * (t k*k) * (t k*t k) ≤ Width k :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
      (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  calc
    _ ≤ s*(32*t k)^5*(6*k) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)) root
    _ = (6*32^5) * (s * ((t k)^2 * (t k*k) * (t k*t k))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small)

/-- The same explicit family works for the two-list trace test without any
singleton constraints, and for the competing sections of Theorem 11. -/
theorem lower (F : Type) [Field F] {s q : ℕ} (hs : 0 < s) (hq : 56 ≤ q) :
    let k := scale q
    Fintype.card (FirstList k s) < q ∧ Fintype.card (Slots k) = 10*t k+6 ∧
    Fintype.card (Slots k) < q ∧
    ∃ (T : Fin s → (∀ i, Input k s i) → F)
      (p : Fin (Fintype.card (FirstList k s)) → Pattern Axis)
      (l : Fin (Fintype.card (Slots k)) → Pattern Axis),
      (∀ j, ¬ Rectangular.Realizes (T j) p) ∧ (∀ j, Rectangular.Realizes (T j) l) ∧
      (∀ S, (∀ j, Extends S (T j) p) → (∀ j, Extends S (T j) l) →
        s * ((t k+k)^2 * (t k*k+1) * (t k*t k+1)) ≤ (S o).card ∧
        s*q^5*Nat.sqrt q ≤ (6*32^5) * (S o).card) ∧
      ∀ B, RigidPreserves T q B → s * Width k ≤ (B.letters o).card ∧
        s*q^5*Nat.sqrt q ≤ (6*32^5) * (B.letters o).card := by
  intro k
  obtain ⟨hk,lo,hi⟩ := parameters hq
  obtain ⟨_,len,a,b⟩ := budget s hk
  have hp := lt_of_lt_of_le a lo
  have hl := lt_of_lt_of_le b lo
  obtain ⟨T,p,l,_,_,fail,works,_,force⟩ := construction F hk hs
  have bound (S) (h : ∀ j, Extends S (T j) p) (h' : ∀ j, Extends S (T j) l) :
      s * Width k ≤ (S o).card ∧ s*q^5*Nat.sqrt q ≤ (6*32^5) * (S o).card := by
    have count := (force S h h').2.2
    exact ⟨count,(growth s hi).trans (Nat.mul_le_mul_left _ count)⟩
  exact ⟨hp,len,hl,T,p,l,fail,works,bound,fun B h => bound B.letters
    (fun j => (h.reverse j hp p).extendsList) (fun j => (h.reverse j hl l).extendsList)⟩

#check parameters
#print axioms parameters
#check growth
#print axioms growth
#check lower
#print axioms lower
end SliceCore.Block.Joint.TwoList.Linked.First
