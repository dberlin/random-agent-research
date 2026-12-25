module

public import CornerLocateSystem

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Locate
open Classical Finset Module Block Block.Joint

variable {K : Type} [Field K] {m n t : ℕ}
  {G : System (univ : Finset (Fin m)) (Fin n) K t} {f : Table (Fin m) (Fin n) K}

/-- Interpolation below a pivot is onto the full rectangle. Each free
multiplier needs only its own restriction to the indicated sides. -/
private theorem rectangle_count {J : Type} [Fintype J] [LinearOrder J] {e : Positions m n ≃ J}
    (down : Down positionIndex (pivots G e)) (x : Positions m n) (hx : x ∈ pivots G e) :
    (∏ a, ((x a).val + 1)) ≤ ∑ j, ∏ a ∈ G.D j, ((x a).val + 1) := by
  let H a := (x a).val + 1
  let Y := ∀ a, Fin (H a)
  let emb (y : Y) : Positions m n := fun a => Fin.castLE (x a).isLt (y a)
  have inj : Function.Injective emb := by
    intro y z h
    exact funext fun a => Fin.ext (congrArg (@Fin.val n) (congrFun h a))
  have full (y : Y) : emb y ∈ pivots G e :=
    down x hx _ fun a => (y a).isLt
  let D := Σ j : Fin t, ∀ a : ↥(G.D j), Fin (H a.val)
  let L : (D → K) →ₗ[K] (Y → K) :=
    { toFun := fun c y => ∑ j, G.g j (emb y) * c ⟨j, fun a => y a.val⟩
      map_add' := by
        intro c d
        funext y
        simp only [Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' := by
        intro r c
        funext y
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm] }
  have onto : Function.Surjective L := by
    intro v
    let w := Function.extend emb v (fun _ => 0)
    obtain ⟨g, hg⟩ := pivotRestriction_surjective (reading e) G.space (fun j => w (e.symm j.val))
    obtain ⟨u, hu, repr⟩ := (G.mem _).mp g.property
    let c := fun p : D => u p.1 (fun a => if h : a ∈ G.D p.1 then
      Fin.castLE (x a).isLt (p.2 ⟨a,h⟩) else x a)
    refine ⟨c, ?_⟩
    funext y
    have hit := congrFun hg ⟨e (emb y), full y⟩
    change g.val (e.symm (e (emb y))) = w (e.symm (e (emb y))) at hit
    rw [Equiv.symm_apply_apply] at hit
    refine Eq.trans ?_ (hit.trans (inj.extend_apply v (fun _ => 0) y))
    rw [repr, Finset.sum_apply (M := fun _ => K) (emb y) univ (fun j => G.g j * u j)]
    change (∑ j, G.g j (emb y) * c ⟨j, fun a => y a.val⟩) = ∑ j, G.g j (emb y) * u j (emb y)
    apply sum_congr rfl
    intro j _
    apply congrArg (G.g j (emb y) * ·)
    apply hu j
    intro a ha
    simp only [dite_eq_left ha, emb]
  have dim := LinearMap.finrank_le_finrank_of_surjective onto
  simp only [finrank_pi, Y, D, Fintype.card_sigma, Fintype.card_pi, Fintype.card_fin] at dim
  exact dim.trans (sum_le_sum fun j _ => (prod_coe_sort (G.D j) H).le)

/-- The two smallest one-based indices have product at most the number of
terms. Ties may be broken arbitrarily. -/
theorem pivot_pair_bound {J : Type} [Fintype J] [LinearOrder J] {e : Positions m n ≃ J}
    (fixed : ∀ j, (G.D j).card + 2 ≤ m)
    (down : Down positionIndex (pivots G e)) (x : Positions m n) (hx : x ∈ pivots G e)
    (i j : Fin m) (hij : i ≠ j) (high : ∀ k, k ≠ i → k ≠ j → max (x i) (x j) ≤ x k) :
    ((x i).val + 1) * ((x j).val + 1) ≤ t := by
  let H a := (x a).val + 1
  have left (k) (ne : k ≠ j) : H i ≤ H k := by
    by_cases e : k = i
    · rw [e]
    exact Nat.succ_le_succ ((max_le_iff.mp (high k e ne)).1 : x i ≤ x k)
  have right (k) (ne : k ≠ i) : H j ≤ H k := by
    by_cases e : k = j
    · rw [e]
    exact Nat.succ_le_succ ((max_le_iff.mp (high k ne e)).2 : x j ≤ x k)
  have price (r : Fin t) : H i * H j ≤ ∏ k ∈ (G.D r)ᶜ, H k := by
    have many : 1 < (G.D r)ᶜ.card := by
      rw [card_compl, Fintype.card_fin]
      have := fixed r
      omega
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp many
    have sub : ({a,b} : Finset (Fin m)) ⊆ (G.D r)ᶜ := insert_subset ha (singleton_subset_iff.mpr hb)
    refine le_trans ?_ (prod_le_prod_of_subset_of_one_le (f := H) sub (fun _ _ _ => Nat.succ_pos _))
    rw [prod_insert (by simpa using ab), prod_singleton]
    by_cases e : a = j ∨ b = i
    · rw [mul_comm (H a)]
      exact Nat.mul_le_mul (left b (by grind)) (right a (by grind))
    exact Nat.mul_le_mul (left a (not_or.mp e).1) (right b (not_or.mp e).2)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < ∏ a, H a from prod_pos fun _ _ => Nat.succ_pos _)
  refine (Nat.mul_le_mul_left _ (rectangle_count down x hx)).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ _ : Fin t, ∏ a, H a := sum_le_sum fun r _ =>
      (Nat.mul_le_mul_right _ (price r)).trans (prod_compl_mul_prod (G.D r) H).le
    _ = _ := by simp

theorem Certified.pair_bound (cert : Certified G f) (fixed : ∀ j, (G.D j).card + 2 ≤ m)
    (down : Down positionIndex (pivots G (sorted m n))) (x : Positions m n) (hx : f x ≠ 0)
    (i j : Fin m) (hij : i ≠ j) (high : ∀ k, k ≠ i → k ≠ j → max (x i) (x j) ≤ x k) :
    ((x i).val + 1) * ((x j).val + 1) ≤ t :=
  pivot_pair_bound fixed down x (cert.supp x hx) i j hij high

#check pivot_pair_bound
#print axioms pivot_pair_bound
#check Certified.pair_bound
#print axioms Certified.pair_bound
end SliceCore.Corner.Locate
