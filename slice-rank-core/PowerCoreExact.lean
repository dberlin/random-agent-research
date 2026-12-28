module

public import PowerCore

/-! Reciprocal retention with a separate term for every shortened object.
Neither induction imposes a lower bound on the cap relative to the energy. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset

variable {I F R S : Type*} [Fintype I] [Nonempty I] [Field F] {X Y : I → Type*}
  [∀ i, Fintype (X i)] {s : ℝ} {ρ : I → ℝ} {b : ℕ}

def budget (L : ℝ) (b n : ℕ) := L / b - L / (max b n : ℕ)

private theorem shorten {M N L : ℝ} {m n : ℕ} (hb : 0 < b) (hp : 0 < M) (hl : 0 ≤ L)
    (hi : b < n) (hn : m+1 = n) (loss : M-N ≤ min (M/n) (L*(M/n)^2)) :
    0 < N ∧ 1/N + budget L b m ≤ 1/M + budget L b n := by
  have le : b ≤ m := by omega
  obtain ⟨pos,step⟩ := reciprocal_step hp (Nat.cast_pos.mpr (hb.trans_le le))
    (by exact_mod_cast hn.symm : (n : ℝ) = (m : ℝ)+1) hl
    (le_min_iff.mp loss).1 (le_min_iff.mp loss).2
  refine ⟨pos,?_⟩
  rw [budget,budget,max_eq_right le,max_eq_right hi.le]
  linarith only [step]

theorem axes_exact [∀ i, Fintype (Y i)] (hs : 1 < s) (hs' : s ≤ 2) (hr : ∀ i, 0 < ρ i)
    (T : R → (∀ i, X i) → F) (hb : 0 < b) (hp : 0 < energy s ρ T)
    (size : ∀ i, Fintype.card (Y i) = min b (Fintype.card (X i))) :
    ∃ f : ∀ i, Y i ↪ X i, let U := fun r (y : ∀ i, Y i) => T r (fun i => f i (y i))
      0 < energy s ρ U ∧ 1/energy s ρ U ≤ 1/energy s ρ T + ∑ i, budget (lossScale s ρ) b (Fintype.card (X i)) := by
  generalize hsize : (∑ i, Fintype.card (X i)) = n
  induction n using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    by_cases done : ∀ i, Fintype.card (X i) ≤ b
    · let e (i : I) := Fintype.equivOfCardEq ((size i).trans (min_eq_right (done i)))
      refine ⟨fun i => (e i).toEmbedding,?_⟩
      have eq := energy_relabel hs hr e (Equiv.refl R) T
      simp only [Equiv.refl_apply] at eq
      simpa only [Equiv.toEmbedding_apply,eq,budget,max_eq_left (done _),sub_self,sum_const_zero,
        add_zero,le_refl,and_true] using hp
    push Not at done
    obtain ⟨i,hi⟩ := done
    have : Nonempty (X i) := Fintype.card_pos_iff.mp (hb.trans hi)
    obtain ⟨_,_,opt,_⟩ := exists_optimum hs (fun k => (hr k).le) T
    obtain ⟨x,_,_,new,loss⟩ := opt.deleted_minimum hs hs' hr i
    let Z := Retained i x
    have hc : Fintype.card (Z i)+1 = Fintype.card (X i) := by
      rw [show Fintype.card (Z i) = _ from card_retained_self i x]; omega
    have hn : b ≤ Fintype.card (Z i) := by omega
    have other (k : I) (ne : k ≠ i) : Fintype.card (Z k) = Fintype.card (X k) := card_retained_of_ne x ne
    have lt : (∑ k, Fintype.card (Z k)) < n := by
      rw [← hsize]
      apply sum_lt_sum _ ⟨i,mem_univ _,by omega⟩
      intro k _
      by_cases h : k = i
      · subst k; omega
      exact (other k h).le
    have size' (k : I) : Fintype.card (Y k) = min b (Fintype.card (Z k)) := by
      rw [size]
      by_cases h : k = i
      · subst k; rw [min_eq_left hi.le,min_eq_left hn]
      rw [other k h]
    rw [← opt.energy_eq,← new.energy_eq] at loss
    obtain ⟨pos,step⟩ := shorten hb hp (lossScale_nonneg hs hr) hi hc loss
    obtain ⟨f,good,recip⟩ := ih _ lt (fun r => deleteTable (T r) i x) pos size' rfl
    refine ⟨fun k => (f k).trans ⟨Subtype.val,Subtype.val_injective⟩,good,recip.trans ?_⟩
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i,Fintype.sum_eq_add_sum_subtype_ne
      (fun k => budget (lossScale s ρ) b (Fintype.card (X k))) i]
    change 1/energy s ρ (fun r => deleteTable (T r) i x) + (budget (lossScale s ρ) b (Fintype.card (Z i)) +
      ∑ k : {k // k ≠ i}, budget (lossScale s ρ) b (Fintype.card (Z k))) ≤ _
    simp_rw [fun k : {k // k ≠ i} => other k k.property]
    rw [← add_assoc,← add_assoc]
    exact add_le_add_left step _

theorem members_exact [Fintype R] [Fintype S] (hs : 1 < s) (hs' : s ≤ 2) (hr : ∀ i, 0 < ρ i)
    (T : R → (∀ i, X i) → F) (hb : 0 < b) (hp : 0 < energy s ρ T)
    (size : Fintype.card S = min b (Fintype.card R)) :
    ∃ g : S ↪ R, 0 < energy s ρ (fun r => T (g r)) ∧
      1/energy s ρ (fun r => T (g r)) ≤ 1/energy s ρ T + budget (lossScale s ρ) b (Fintype.card R) := by
  generalize hsize : Fintype.card R = n
  induction n using Nat.strong_induction_on generalizing R with
  | ind n ih =>
    subst n
    by_cases done : Fintype.card R ≤ b
    · let e := Fintype.equivOfCardEq (size.trans (min_eq_right done))
      refine ⟨e.toEmbedding,?_⟩
      have eq := energy_relabel hs hr (fun i => Equiv.refl (X i)) e T
      simp only [Equiv.refl_apply] at eq
      simpa only [Equiv.toEmbedding_apply,eq,budget,max_eq_left done,sub_self,add_zero,le_refl,and_true] using hp
    have hi := lt_of_not_ge done
    have : Nonempty R := Fintype.card_pos_iff.mp (hb.trans hi)
    obtain ⟨_,_,opt,_⟩ := exists_optimum hs (fun k => (hr k).le) T
    obtain ⟨r,_,_,new,loss⟩ := opt.member_deletion hs hs' hr
    let Z := {j : R // j ≠ r}
    have hc : Fintype.card Z + 1 = Fintype.card R := by
      unfold Z
      rw [Fintype.card_subtype_compl (fun j => j = r)]
      simp; omega
    have size' : Fintype.card S = min b (Fintype.card Z) := by omega
    rw [← opt.energy_eq,← new.energy_eq] at loss
    obtain ⟨pos,step⟩ := shorten hb hp (lossScale_nonneg hs hr) hi hc loss
    obtain ⟨g,good,recip⟩ := ih (Fintype.card Z) (by omega) (omitMember T r) pos size' rfl
    exact ⟨g.trans ⟨Subtype.val,Subtype.val_injective⟩,good,recip.trans step⟩

#check axes_exact
#print axioms axes_exact
#check members_exact
#print axioms members_exact
end SliceCore.TensorTransport.Power
