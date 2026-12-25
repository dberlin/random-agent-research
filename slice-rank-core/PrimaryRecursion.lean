module

public import PrimaryForcing
public import PrimaryStep

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList
open Classical Finset

variable {n k m B : ℕ}

abbrev initial (n m : ℕ) := univ.filter fun i : Axis n => i.val < m

private theorem reindex {I P Q YF : Type} [Fintype I] [Field YF] {Y : I → Type}
    {A : Finset I} {c : Fin B → Cut I} {p : P → ∀ i, Y i}
    (sys : Primary A YF c p) (e : Q ≃ P) : Primary A YF c (p ∘ e) := by
  intro r
  obtain ⟨g,f,d,h,z,ne⟩ := sys (e r)
  exact ⟨g,f,d,fun s diff => h (e s) (e.injective.ne diff),z,ne⟩

theorem prefix_base (hn : 2 ≤ n) (hk : 2 ≤ k) :
    Nonempty (Prefix (I := Axis n) Fin.val k (4^2) 2) := by
  let a : Axis n := ⟨0,by omega⟩
  let b : Axis n := ⟨1,by omega⟩
  let X (i : Axis n) := Fin (k ^ increment i.val)
  let : ∀ i, Nonempty (X i) := fun i => ⟨⟨0,by positivity⟩⟩
  have ab : a ≠ b := by simp [a,b]
  let : DecidableEq (Axis n) := fun _ _ => Classical.propDecidable _
  have axes : initial n 2 = {a,b} := by
    ext i
    simp only [initial,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,a,b,Fin.ext_iff]
    omega
  obtain ⟨c,p,early,sys⟩ := Primary.base_of_card (X := X) (t := k^2) ab
    (Fintype.card_fin _).ge (Fintype.card_fin _).ge
  obtain ⟨e⟩ : Nonempty (Fin (points k 2) ≃ Fin (k^2) × Fin (k^2)) := by
    apply Fintype.card_eq.mp
    simp [points,prod_range_succ,increment]
  refine ⟨⟨X,inferInstance,inferInstance,?_,_,?_,c,?_,p ∘ e,?_⟩⟩
  · intro i
    rw [Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ (by decide)
  · norm_num; omega
  · intro j i hi
    exact (mem_filter.mp (axes.symm ▸ early j hi : i ∈ initial n 2)).2
  · intro F _
    change Primary (initial n 2) F c _
    rw [axes]
    exact reindex (sys F) e

/-- The extra factor in the number of points is exact, including the omitted letter. -/
theorem next_points (hm : 2 ≤ m) :
    points k (m+1) = points k m * (k^2 * k^(increment m - 2) + 1) := by
  have := increment_ge hm
  rw [points,prod_range_succ,ite_eq_right (not_lt.mpr hm),← pow_add,
    Nat.add_sub_of_le (show 2 ≤ increment m by omega)]
  rfl

theorem prefix_next (hm : 2 ≤ m) (hn : m < n) (hk : 2 ≤ k)
    (old : Prefix (I := Axis n) Fin.val k (4^m) m)
    (w : Axis n → ℕ) (J : Finset (Axis n)) {l : ℕ} (c : Fin l → Cut (Axis n))
    (pos : ∀ i, 0 < w i) (width : ∀ i, w i ≤ 4^m * k^increment i.val)
    (cost : l ≤ 4^m * k^2) (sub : J ⊆ initial n m) (early : ∀ j, (c j).fixed ⊆ initial n m)
    (aux : ∀ (F : Type) [Field F], Auxiliary (fun i => Fin (w i)) (initial n m) J F c
      (k^(increment m - 2))) : Nonempty (Prefix (I := Axis n) Fin.val k (4^(m+1)) (m+1)) := by
  let d : Axis n := ⟨m,by omega⟩
  let X (i : Axis n) := Fin (4^(m+1)*k^increment i.val)
  let : ∀ i, Nonempty (X i) := fun i => ⟨⟨0,by positivity⟩⟩
  let : ∀ i, Nonempty (Fin (w i)) := fun i => ⟨⟨0,pos i⟩⟩
  let : ∀ i, Fintype (old.Y i) := old.finite
  let : ∀ i, Nonempty (old.Y i) := old.populated
  let : DecidableEq (Axis n) := fun _ _ => Classical.propDecidable _
  have nxt : initial n (m+1) = insert d (initial n m) := by
    ext i
    simp only [initial,mem_insert,mem_filter,mem_univ,true_and,d,Fin.ext_iff]
    omega
  have ne : (initial n m).Nonempty := ⟨⟨0,by omega⟩,mem_filter.mpr ⟨mem_univ _,by simp; omega⟩⟩
  have hd : d ∉ initial n m := by simp [d,initial]
  have out : ∃ i, i ∉ insert d (initial n m) := by
    rw [← nxt]; exact ⟨Fin.last n,by simp [initial]; omega⟩
  have space (i) (_ : i ∈ initial n m) : Fintype.card (old.Y i) + Fintype.card (Fin (w i)) ≤
      Fintype.card (X i) := by
    rw [Fintype.card_fin,Fintype.card_fin]
    apply (Nat.add_le_add (old.width i) (width i)).trans
    rw [← add_mul,pow_succ]
    exact Nat.mul_le_mul_right _ (by omega)
  have letters : k^2 * k^(increment m-2) + 1 ≤ Fintype.card (X d) := by
    have := increment_ge hm
    rw [Fintype.card_fin,← pow_add,Nat.add_sub_of_le (show 2 ≤ increment m by omega)]
    change k^increment m + 1 ≤ 4^(m+1) * k^increment m
    have h : 1 < 4^(m+1) := by
      rw [pow_succ]
      have h : 0 < 4^m := by positivity
      omega
    apply Nat.succ_le_of_lt
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right h (show 0 < k^increment m by positivity)
  obtain ⟨cuts,p,support,sys⟩ := Primary.step_of_card (X := X) old.primary aux
    (fun j i hi => mem_filter.mpr ⟨mem_univ _,old.early j i hi⟩) early ne hd sub out
    (by positivity) space letters
  obtain ⟨e⟩ : Nonempty (Fin (points k (m+1)) ≃ Fin (points k m) × Fin (k^2*k^(increment m-2)+1)) :=
    Fintype.card_eq.mp (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,next_points hm])
  refine ⟨⟨X,inferInstance,inferInstance,fun _ => (Fintype.card_fin _).le,_,?_,cuts,?_,p ∘ e,?_⟩⟩
  · have prev := old.cost
    have big : k^2 ≤ 4^m*k^2 := Nat.le_mul_of_pos_left _ (by positivity)
    have kp : 0 < k^2 := by positivity
    rw [pow_succ 4 m, mul_right_comm (4^m) 4]
    omega
  · intro j i hi
    exact (mem_filter.mp (nxt.symm ▸ support j hi : i ∈ initial n (m+1))).2
  · intro F _
    change Primary (initial n (m+1)) F cuts _
    rw [nxt]
    exact reindex (sys F) e

theorem Prefix.enlarge {B' : ℕ} (p : Prefix (I := Axis n) Fin.val k B m) (le : B ≤ B') :
    Nonempty (Prefix (I := Axis n) Fin.val k B' m) := by
  exact ⟨⟨p.Y,p.finite,p.populated,fun i => (p.width i).trans (Nat.mul_le_mul_right _ le),
    p.n,p.cost.trans (Nat.mul_le_mul_right _ le),p.cuts,p.early,p.p,p.primary⟩⟩

#check prefix_base
#print axioms prefix_base
#check next_points
#print axioms next_points
#check prefix_next
#print axioms prefix_next
#check Prefix.enlarge
#print axioms Prefix.enlarge
end SliceCore.Block.Joint.TwoList
