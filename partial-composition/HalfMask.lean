module
public import HalfStart
public import HalfStep
public import HalfFlat

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

private theorem dimension (large : 16 ≤ depth N) : 16 * bits N + 4 ≤ labels N - 1 := by
  have growth (n : ℕ) (hn : 16 ≤ n) : 16 * (n+11) + 5 ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  have nz : Nat.log 2 N ≠ 0 := by
    intro h
    simp [depth,h] at large
  have cap : Nat.log 2 N ≤ labels N := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.pow_log_le_self 2 (by have := base_size large; omega : N ≠ 0)).trans
      ((Nat.le_self_pow (by decide) N).trans (label_bound N))
  have h := (growth _ large).trans ((Nat.pow_log_le_self 2 nz).trans cap)
  have := bits_bound N
  omega

private def Flat (S : Finset (Mask (labels N))) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, joinMask (joinMask x y) z ∈ S

private theorem cut_flat {S : Finset (Mask (labels N))} (flat : Flat (N:=N) S) (j : Group N) :
    Flat (N:=N) (S.filter fun x => j ∈ active N x) := by
  intro x hx y hy z hz
  simp only [mem_filter,active,mem_univ,true_and] at hx hy hz ⊢
  refine ⟨flat _ hx.1 _ hy.1 _ hz.1, ?_⟩
  norm_num [joinMask,hx.2,hy.2,hz.2]

/-- Conditioning on a negative column value loses at most one dimension.
    Under the weight gap each cut increases the excess over k/2-1 geometrically. -/
theorem half_mask (large : 16 ≤ depth N) :
    ∃ f : Mask (labels N), f.val 1 = -1 ∧ groups N ≤ 2 * (active N f).card ∧
      (active N f).card < 2 * dist N := by
  by_contra! gap
  obtain ⟨_,big,dv⟩ := group_bound large
  have even := dvd_trans (by decide : 2 ∣ 8) dv
  let W (x : Mask (labels N)) : ℝ := (active N x).card
  let r : ℝ := 1 + 1/16
  have go (t : ℕ) (ht : t ≤ 16 * bits N) :
      ∃ S : Finset (Mask (labels N)), Flat (N:=N) S ∧
        (∀ g ∈ S, g.val 1 = -1) ∧ 2^(labels N - 1 - t) ≤ S.card ∧
        (S.card : ℝ) * ((groups N : ℝ)/2 - 1 + r^t) ≤ ∑ x ∈ S, W x := by
    induction t with
    | zero =>
      obtain ⟨S,mem,size,avg⟩ := initial_masks large
      refine ⟨S,?_,fun g => (mem g).mp,size,by simpa only [pow_zero, sub_add_cancel] using avg⟩
      intro x hx y hy z hz
      apply (mem _).mpr
      norm_num [joinMask,(mem _).mp hx,(mem _).mp hy,(mem _).mp hz]
    | succ t ih =>
      obtain ⟨S,flat,root,size,avg⟩ := ih (by omega)
      have dim := dimension large
      have many : 16 ≤ S.card := (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 4 ≤ labels N - 1 - t by omega)).trans size
      have bad (x) (hx : x ∈ S) : 2 * (active N x).card < groups N ∨
          8 * groups N ≤ 11 * (active N x).card := by
        by_cases low : groups N ≤ 2 * (active N x).card
        · have h := gap x (root x hx) low
          unfold dist at h
          omega
        · exact Or.inl (not_le.mp low)
      obtain ⟨j,hit,next⟩ := boost_weight S (active N) (groups N) (Fintype.card_fin _)
        (card_pos.mp (by omega)) big bad (r^t) (by unfold r; positivity) avg even
        (flat_upper large S flat many)
      refine ⟨_,cut_flat flat j,fun g h => root g (mem_filter.mp h).1,?_,?_⟩
      · have h := size.trans (flat_half S flat j hit)
        rw [show labels N - 1 - t = labels N - 1 - (t+1) + 1 by omega, pow_succ'] at h
        exact Nat.le_of_mul_le_mul_left h (by decide)
      · rw [pow_succ']; exact next
  obtain ⟨S,flat,_,size,avg⟩ := go _ le_rfl
  have dim := dimension large
  have many : 16 ≤ S.card := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 4 ≤ labels N - 1 - 16*bits N by omega)).trans size
  have gain : (groups N : ℝ) ≤ r^(16 * bits N) := by
    rw [groups, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num [r]) _
  have h := le_of_mul_le_mul_left (avg.trans (flat_upper large S flat many))
    (show (0:ℝ) < S.card by exact_mod_cast (by omega : 0 < S.card))
  have impossible (k u : ℝ) (big' : 128 ≤ k) (le : k ≤ u) (cap : k/2 - 1 + u ≤ 2*k/3) :
      False := by linarith
  exact impossible _ _ (by exact_mod_cast big : (128 : ℝ) ≤ (groups N : ℝ)) gain h

#check half_mask
#print axioms half_mask
end
end PartialComposition.Secret.Linear.ParityPrice
