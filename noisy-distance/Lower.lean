module

public import Layout
public import Targets
public import Walsh
public import Parameters

@[expose] public section
namespace Noise
noncomputable section
open Finset
open scoped Classical

variable {n a d t q s K g W B : ℕ}

theorem corr_misses (X : Bits a → Bool) (i : Bits a) :
    corr X i = (2:ℝ)^a - 2*misses X i := by
  calc
    _ = ∑ j, ((1:ℝ) - 2 * (if X j ≠ walshBit i j then 1 else 0)) := by
      apply sum_congr rfl
      intro j _
      by_cases h : X j = walshBit i j <;> norm_num [h]
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, ← sum_filter]
      simp [misses,dist]

private theorem near_table (size : Sizes n K g a d t W) (P : Finset (Cell a d)) (hp : P.card = W)
    (X : Bits a → Bool) (i : Bits a) (f : Cube (Tail q a d) → Bool)
    (hs : Small s f)
    (hf : ∀ e x rep, f (tailRow (fun _ => false) false (fun _ => false) e x rep) =
        if e then false else walshBit i x)
    (h : Real.sqrt ((2:ℝ)^a)/16 ≤ corr X i) :
    Near (circuits (Vars t q a d) s) K (table t P X f) := by
  refine ⟨liftTail t f, mem_circuits.mpr ?_, ?_⟩
  · exact hs.subst (fun u j => u (Sum.inr j)) (fun j => Small.var (Sum.inr j))
  · rw [table_cost t P X i f hf, hp]
    exact size.yes _ ((corr_misses X i) ▸ h)

private theorem far_table (size : Sizes n K g a d t W) (P : Finset (Cell a d)) (hp : P.card = W)
    (X : Bits a → Bool) (i : Bits a) (f : Cube (Tail q a d) → Bool)
    (hh : ¬ Small (s-1) f)
    (hf : ∀ e x rep, f (tailRow (fun _ => false) false (fun _ => false) e x rep) =
        if e then false else walshBit i x)
    (h : corr X i ≤ -(Real.sqrt ((2:ℝ)^a)/16)) :
    Far (circuits (Vars t q a d) s) (K+g) (table t P X f) := by
  intro C hC
  by_contra! hbad
  obtain ⟨u,hu⟩ := exact_slice size.slices P X f C hbad
  have hc := mem_circuits.mp hC
  have hi := hc.rigid u (by rw [hu]; exact hh)
  have eq : C = liftTail t f := by
    funext z
    let v : Cube (Tail q a d) := fun j => z (.inr j)
    have he : z = Sum.elim (fun j => z (.inl j)) v := by funext j; cases j <;> rfl
    exact (congrArg C he).trans ((hi _ u v).trans (congrFun hu v))
  rw [eq,table_cost t P X i f hf,hp] at hbad
  rw [corr_misses] at h
  exact (size.no _ h).not_gt hbad

/-- No restriction on the order inside either side of the cut. -/
theorem lower_bound (size : Sizes n K g a d t W) (hs : n ≤ s)
    (hard : ∃ f : Bits q → Bool, ¬ Small s f)
    (l r : List (Point t q a d)) (hl : l.toFinset = front t q a d)
    (hr : ∀ u ∈ r, u ∉ front t q a d)
    {S R : Type} [Fintype S] [Fintype R] (M : R → Machine (Point t q a d) S)
    (w : R → ℝ) (hB : Fintype.card S ≤ 2^B)
    (hok : Correct (circuits (Vars t q a d) s) K g w (fun z => (M z).run (l ++ r))) :
    scale K g ≤ 4718592 * B := by
  have hc : W ≤ (univ : Finset (Cell a d)).card := by
    simpa [Cell,bits_card] using size.pad
  obtain ⟨P,_,hp⟩ := exists_subset_card_eq hc
  choose f hsmall hhard hbit using fun i : Bits a =>
    exists_target (d := d) i (size.gates.trans hs) hard
  let send := fun z X => l.foldl (fun u j => (M z).step u j (alice P X j)) (M z).start
  let out := fun z u i => (M z).report (r.foldl (fun v j => (M z).step v j (liftTail t (f i) j)) u)
  have eq (z X i) : out z (send z X) i = (M z).run (l ++ r) (table t P X (f i)) :=
    (cut_run (M z) l r hl hr P X (f i)).symm
  have h : 2^a ≤ 576 * B := by
    apply walsh_menu w hok.1 hok.2.1 send out hB
    · intro X i h
      simp_rw [eq]
      exact (hok.2.2 _).1 (near_table size P hp X i (f i) (hsmall i) (hbit i) h)
    · intro X i h
      simp_rw [eq]
      rw [neg_div] at h
      exact (hok.2.2 _).2 (far_table size P hp X i (f i) (hhard i) (hbit i) h)
  exact size.space.trans (by omega)

end
end Noise
