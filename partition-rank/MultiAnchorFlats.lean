module

public import MultiAnchorCommon
public import MultiAnchorExact

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Finset Matrix

variable {I W : Type} [Fintype I] [Fintype W] {F : Type*} [Field F] {n : I → ℕ} {t : ℕ}

def completion (w : Fin t → Term n W F) : Tensor n W F :=
  fun p => Matrix.of fun u v => ∑ l, (w l).eval univ p u v

theorem completion_rank (w : Fin t → Term n W F) (z : I → Bool) :
    (flat (completion w) z).rank ≤ t := by
  let L : Matrix (Tuple n × W) (Fin t) F := of fun x l =>
    (∏ i, if z i then (w l).b i (x.1 i) else (w l).a i (x.1 i)) * (w l).c x.2
  let R : Matrix (Fin t) (Tuple n × W) F := of fun l y =>
    (∏ i, if z i then (w l).a i (y.1 i) else (w l).b i (y.1 i)) * (w l).d y.2
  have eq : flat (completion w) z = L * R := by
    ext x y
    simp only [flat,completion,of_apply,Matrix.mul_apply,L,R,Term.eval]
    apply sum_congr rfl; intro l _
    rw [mul_mul_mul_comm (∏ i, if z i then (w l).b i (x.1 i) else (w l).a i (x.1 i)),
      ← prod_mul_distrib,← mul_assoc]
    congr 2
    apply prod_congr rfl; intro i _; cases h : z i <;> simp [swap,h,mul_comm]
  rw [eq]; exact (rank_mul_le_left L R).trans ((rank_le_card_width L).trans_eq (Fintype.card_fin t))

theorem simultaneous_upper {T : Tensor n W F} (h : Presents T clear t) : Simultaneous T t := by
  obtain ⟨w,e⟩ := h
  let φ := algebraMap F (AlgebraicClosure F)
  let b (l : Fin t) : Term n W (AlgebraicClosure F) :=
    ⟨fun i x => φ ((w l).a i x),fun i y => φ ((w l).b i y),φ ∘ (w l).c,φ ∘ (w l).d⟩
  have eq : project φ T = project (RingHom.id _) (completion b) := by
    funext p
    simp only [project,e _ p.1.property,map_sum,completion,of_apply,RingHom.id_apply,b,Term.eval,
      map_mul,map_prod,Function.comp_apply]
  intro q hq; rw [eq]
  exact hq _ (completion_rank b)

def FlatPrices (F : Type*) [Field F] (n : I → ℕ) (r c : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (T : Tensor n W F),
    Fintype.card W = r ∧ T (base n) = 1 ∧ Full T ∧ disjointRank T = r ∧
    essentialRank T = c ∧ borderRank T = c ∧
    (∀ z, ∃ U, (∀ p, clear p → U p = T p) ∧ (flat U z).rank = r) ∧
    (∀ U, (∀ p, clear p → U p = T p) → ∃ z, c ≤ (flat U z).rank) ∧
    (∃ U, (∀ p, clear p → U p = T p) ∧ ∀ z, (flat U z).rank ≤ c) ∧
    Simultaneous T c ∧ (∀ t, Simultaneous T t → c ≤ t)

set_option maxHeartbeats 600000 in
theorem Block.flat_prices {r c : ℕ} (b : Block F n r c) : FlatPrices F n r c := by
  obtain ⟨Y,J,fY,dY,fJ,dJ,T,pos,w,j,one,box,price,D,inv⟩ := b
  have full : Full T := ⟨by simp [one],(show disjointRank T ≤ r from Nat.find_min' _ box).trans_eq w.symm⟩
  have lower := border_obstruction (border_spec T) pos ⟨D,inv⟩
  rw [j] at lower
  have le := Nat.le_of_mul_le_mul_left lower (by positivity)
  have up : essentialRank T ≤ c := Nat.find_min' _ price
  refine ⟨Y,fY,dY,T,w,one,full,full.eq.trans w,le_antisymm up (le.trans (border_le T)),
    le_antisymm ((border_le T).trans up) le,?_,?_,?_,simultaneous_upper price,?_⟩
  · intro z; simpa only [w] using separate full z
  · intro U hu
    have same : minor pos U = minor pos T := by
      have pe : project (RingHom.id _) U = project (RingHom.id _) T := by
        funext p; simp only [project,hu _ p.1.property]
      rw [minor,minor,pe]
    obtain ⟨z,_,max⟩ := exists_max_image univ (fun z => (flat U z).rank) univ_nonempty
    have bound := common_bound pos U (flat U z).rank (fun y => max y (mem_univ y))
    have min := rank_mul_le_left (minor pos T) D
    rw [inv,rank_one,j] at min
    rw [same] at bound
    exact ⟨z,Nat.le_of_mul_le_mul_left (min.trans bound) (by positivity)⟩
  · obtain ⟨v,e⟩ := price
    exact ⟨completion v,fun p hp => Matrix.ext fun u v => (e p hp u v).symm,completion_rank v⟩
  · intro t ht
    have bound := simultaneous_lower ht pos ⟨D,inv⟩
    rw [j] at bound
    exact Nat.le_of_mul_le_mul_left bound (by positivity)

/-- One completion may be chosen separately for each split, but in a common
completion the largest split rank has the exact binary-sum price. The same
price is necessary after projecting the simultaneous locus and closing it. -/
theorem flattenings (F : Type*) [Field F] {k r : ℕ} (hk : 0 < k) {S : Finset ℕ}
    (h : ∑ a ∈ S, 2^a = r) : ∃ n : Fin k → ℕ, FlatPrices F n r (exactCost k S) := by
  obtain ⟨n,b⟩ := digit_blocks F hk S
  rw [h] at b
  exact ⟨n,b.flat_prices⟩

end Anchor.Multi
end
