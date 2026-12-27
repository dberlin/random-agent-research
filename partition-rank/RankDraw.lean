module

public import RankCoins
public import RankDiagonal

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical Finset GraphWitness Coins

variable {E I X : Type*}

def sample (l r : E → I) (c : E → X → Bool) (i : I) : Set X :=
  {x | ∀ e, (i = l e → c e x = false) ∧ (i = r e → c e x = true)}

theorem sample_admissible (l r : E → I) (c : E → X → Bool) : Admissible l r (sample l r c) := by
  intro e
  apply Set.disjoint_left.mpr
  intro x h k
  exact Bool.false_ne_true (((h e).1 rfl).symm.trans ((k e).2 rfl))

def cut (i j : I) (d : X → Bool) (a : I) : Set X :=
  {x | (a = i → d x = false) ∧ (a = j → d x = true)}

abbrev Other (e : E) := {a : E // a ≠ e}

def splitDraw (e : E) (X : Type*) : (E → X → Bool) ≃ ((Other e → X → Bool) × (X → Bool)) where
  toFun c := (fun j => c j.val,c e)
  invFun p j := if h : j = e then p.2 else p.1 ⟨j,h⟩
  left_inv := by intro c; funext j; by_cases h : j = e <;> simp [h]
  right_inv := by
    rintro ⟨c,d⟩
    refine Prod.ext ?_ (by simp)
    funext j
    simp [j.property]

def prior (l r : E → I) (e : E) (c : Other e → X → Bool) (i : I) :=
  sample (reduced l e) (reduced r e) c (some i)

theorem sample_split (l r : E → I) (e : E) (c : E → X → Bool) (i : I) :
    sample l r c i = prior l r e (fun j => c j.val) i ∩ cut (l e) (r e) (c e) i := by
  ext x
  constructor
  · intro h
    refine ⟨fun j => ?_,h e⟩
    simpa [reduced] using h j.val
  · rintro ⟨h,k⟩ j
    by_cases he : j = e
    · subst j; exact k
    · simpa [reduced] using h ⟨j,he⟩

theorem Coins.Rare.pair {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    (e : U ≃ V × W) {p : V → Prop} {q : V → W → Prop} {δ ε : ℝ}
    (hp : Rare p δ) (hq : ∀ v, Rare (q v) ε) :
    Rare (fun u => p (e u).1 ∨ q (e u).1 (e u).2) (δ+ε) := by
  unfold Rare
  rw [Equiv.sum_comp e (fun t => bit (p t.1 ∨ q t.1 t.2)),Fintype.card_congr e,
    Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  calc
    _ ≤ ∑ v, (bit (p v) + ε) * (Fintype.card W : ℝ) := by
      apply sum_le_sum
      intro v _
      have base : Rare (fun _ : W => p v) (bit (p v)) := by simp [Rare,mul_comm]
      exact base.union (hq v)
    _ ≤ _ := by
      rw [← sum_mul,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,
        add_mul δ ε,mul_comm (Fintype.card V : ℝ) ε]
      exact mul_le_mul_of_nonneg_right (add_le_add hp le_rfl) (Nat.cast_nonneg _)

end PartitionRank
end
