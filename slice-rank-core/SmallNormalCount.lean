module

public import GridAdmissible

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.GridTest
open Classical Finset Module

variable {n t q : ℕ} {K J : Type} [Field K] [Fintype J] [LinearOrder J]
  {G : System (univ : Finset (Fin 3)) (Fin n) K t} {e : Positions 3 n ≃ J}

/-- Any distinct pivots in the low cube can be interpolated independently.
Each free multiplier needs at most one axis of the cube. -/
theorem low_pivot_count_three {Y : Type} [Fintype Y] (hq : 0 < q) (hn : q ≤ n)
    (fixed : ∀ j, (G.D j).card + 2 ≤ 3) (emb : Y → Positions 3 n)
    (inj : Function.Injective emb) (full : ∀ y, emb y ∈ pivots G e)
    (low : ∀ y a, (emb y a).val < q) : Fintype.card Y ≤ t*q := by
  let D := Σ j : Fin t, (↥(G.D j) → Fin q)
  let code (y : Y) (a : Fin 3) : Fin q := ⟨_,low y a⟩
  let L : (D → K) →ₗ[K] (Y → K) :=
    { toFun := fun c y => ∑ j, G.g j (emb y) * c ⟨j,fun a => code y a.val⟩
      map_add' := by intros; funext; simp [mul_add,sum_add_distrib]
      map_smul' := by intros; funext; simp [mul_sum,mul_left_comm] }
  have onto : Function.Surjective L := by
    intro w
    let f := Function.extend emb w (fun _ => 0)
    obtain ⟨g,hg⟩ := pivotRestriction_surjective (reading e) G.space (fun j => f (e.symm j.val))
    obtain ⟨u,hu,repr⟩ := (G.mem _).mp g.property
    let c := fun p : D => u p.1 (fun a => Fin.castLE hn
      (if h : a ∈ G.D p.1 then p.2 ⟨a,h⟩ else ⟨0,hq⟩))
    refine ⟨c,?_⟩
    funext y
    have hit := congrFun hg ⟨e (emb y),full y⟩
    change g.val (e.symm (e (emb y))) = f (e.symm (e (emb y))) at hit
    rw [Equiv.symm_apply_apply] at hit
    refine Eq.trans ?_ (hit.trans (inj.extend_apply w (fun _ => 0) y))
    rw [repr,Finset.sum_apply (M := fun _ => K) (emb y) univ (fun j => G.g j * u j)]
    change (∑ j, G.g j (emb y) * c ⟨j,fun a => code y a.val⟩) =
      ∑ j, G.g j (emb y) * u j (emb y)
    refine sum_congr rfl fun j _ => congrArg (G.g j (emb y) * ·) ?_
    apply hu j
    intro a ha
    simp only [dite_eq_left ha,code,Fin.castLE_mk,Fin.eta]
  have dim := LinearMap.finrank_le_finrank_of_surjective onto
  simp only [finrank_pi,D,Fintype.card_sigma,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe] at dim
  exact dim.trans ((sum_le_sum (g := fun _ => q ^ 1) fun j _ =>
    Nat.pow_le_pow_right hq (by have := fixed j; omega)).trans (by simp))

private theorem low_off {x : Positions 3 n} (pair : ShortPair q x) {a : Fin 3}
    (high : q ≤ (x a).val) (b : Fin 3) (ne : b ≠ a) : (x b).val < q := by
  obtain ⟨i,j,ij,prod⟩ := pair
  have hi : (x i).val < q := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans prod
  have hj : (x j).val < q := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans prod
  have ia : i ≠ a := fun h => high.not_gt (h ▸ hi)
  have ja : j ≠ a := fun h => high.not_gt (h ▸ hj)
  rcases (by omega : b = i ∨ b = j) with rfl | rfl <;> assumption

/-- Project the pivot rows beyond the first `q` onto the other two axes.
Each projected column contributes all `q` low rows by downward closure. -/
theorem high_columns_three {A : Type} [DecidableEq A] (size : t < q)
    (fixed : ∀ j, (G.D j).card + 2 ≤ 3) (down : Down positionIndex (pivots G e))
    (a : Fin 3) (code : Positions 3 n → A)
    (same : ∀ x y, code x = code y ↔ ∀ b, b ≠ a → x b = y b) :
    ((univ.filter fun x => x ∈ pivots G e ∧ q ≤ (x a).val).image code).card ≤ t := by
  let D := (univ.filter fun x => x ∈ pivots G e ∧ q ≤ (x a).val).image code
  change D.card ≤ t
  rcases D.eq_empty_or_nonempty with empty | ⟨d,hd⟩
  · simp [empty]
  have reps (p : ↥D) : ∃ x ∈ pivots G e, q ≤ (x a).val ∧ code x = p.val := by
    obtain ⟨x,hx,eq⟩ := mem_image.mp p.property
    exact ⟨x,(mem_filter.mp hx).2.1,(mem_filter.mp hx).2.2,eq⟩
  choose x hx high read using reps
  have hn : q ≤ n := (high ⟨d,hd⟩).trans (Fin.isLt _).le
  have hq : 0 < q := by omega
  let emb (v : ↥D × Fin q) := Function.update (x v.1) a (Fin.castLE hn v.2)
  have off (v : ↥D × Fin q) (b : Fin 3) (ne : b ≠ a) : emb v b = x v.1 b :=
    Function.update_of_ne ne _ _
  have row (v : ↥D × Fin q) : emb v a = Fin.castLE hn v.2 := Function.update_self _ _ _
  have inj : Function.Injective emb := by
    intro v w eq
    apply Prod.ext
    · apply Subtype.ext
      rw [← read,← read,same]
      intro b ne
      rw [← off v b ne,← off w b ne,eq]
    · apply Fin.castLE_injective hn
      rw [← row,← row,eq]
  have full (v : ↥D × Fin q) : emb v ∈ pivots G e := by
    apply down _ (hx v.1)
    intro b
    by_cases ne : b = a
    · rw [ne,row]
      exact Nat.succ_le_succ (v.2.isLt.le.trans (high _))
    rw [off _ _ ne]
  have low (v : ↥D × Fin q) (b : Fin 3) : (emb v b).val < q := by
    by_cases ne : b = a
    · rw [ne,row]; exact v.2.isLt
    rw [off _ _ ne]
    exact low_off (short_pivot (by decide) size.le fixed down (hx _)) (high _) b ne
  have bound := low_pivot_count_three hq hn fixed emb inj full low
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at bound
  exact Nat.le_of_mul_le_mul_right bound hq

#check low_pivot_count_three
#print axioms low_pivot_count_three
#check high_columns_three
#print axioms high_columns_three
end SliceCore.Block.Joint.GridTest
