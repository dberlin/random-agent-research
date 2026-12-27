module

public import RankSystem
public import RankAdjust

@[expose] public section
noncomputable section
namespace PartitionRank.Chart.System
open Classical Finset MvPolynomial

variable {k : ℕ} {J X F : Type*} [Field F] [Fintype X]
variable (E : System k J X F) (B : Fin k → Block J X)

def witness {R : Type*} [CommRing R] (φ : F →+* R) (z : Fin k → X → R) :=
  ∏ i, ((B i).mat (E.M φ z i)).det

theorem natural_witness {R S : Type*} [CommRing R] [CommRing S]
    (φ : F →+* R) (z : Fin k → X → R) (ψ : R →+* S) :
    ψ (E.witness B φ z) = E.witness B (ψ.comp φ) (fun i x => ψ (z i x)) := by
  simp only [witness,map_prod,Block.natural_mat,E.natural]

private theorem entry_degree (z : Fin k → X → MvPolynomial X F) (t : Fin k)
    (hz : ∀ i x, (z i x).totalDegree ≤ if i = t then 1 else 0)
    (i : Fin k) (j : J) (x : X) : (E.M C z i j x).totalDegree ≤ 1 := by
  unfold M
  split
  next =>
    apply totalDegree_finsetSum_le
    intro y _
    split
    next =>
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C,zero_add]
      apply (totalDegree_finsetProd _ _).trans
      apply (sum_le_sum (fun l _ => hz l (y l))).trans
      rw [sum_ite_eq']
      split <;> simp
    next => simp
  next => simp

theorem degree_witness (z : Fin k → X → MvPolynomial X F) (t : Fin k)
    (hz : ∀ i x, (z i x).totalDegree ≤ if i = t then 1 else 0) :
    (E.witness B C z).totalDegree ≤ ∑ i, (B i).n := by
  unfold witness
  apply (totalDegree_finsetProd _ _).trans
  apply sum_le_sum
  intro i _
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro e _
  apply (totalDegree_mul _ _).trans
  have hs : ((↑(Equiv.Perm.sign e) : ℤ) : MvPolynomial X F).totalDegree = 0 := by
    rw [← map_intCast (C : F →+* MvPolynomial X F),totalDegree_C]
  rw [hs,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  simpa [Block.mat] using sum_le_sum (s := univ) (fun l _ => E.entry_degree z t hz i
    ((B i).u (e l)) ((B i).v l))

abbrev Supported (A : Fin k → Set X) (z : Fin k → X → F) :=
  ∀ i x, x ∉ A i → z i x = 0

variable [Fintype J]

theorem sparse (A : Fin k → Set X) (z : Fin k → X → F) (hz : Supported A z)
    (sol : E.Solves (RingHom.id F) z) (ne : E.witness B (RingHom.id F) z ≠ 0)
    (s : Finset (Fin k)) :
    ∃ w : Fin k → X → F, Supported A w ∧ E.Solves (RingHom.id F) w ∧
      E.witness B (RingHom.id F) w ≠ 0 ∧ ∀ t ∈ s,
        ∃ P : Finset X, P.card ≤ Fintype.card J + ∑ i, (B i).n ∧ ∀ x, x ∉ P → w t x = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨z,hz,sol,ne,by simp⟩
  | insert t s ht ih =>
    obtain ⟨w,hw,hsol,hne,small⟩ := ih
    let f (y : X → F) := E.witness B (RingHom.id F) (Function.update w t y)
    have symbolic (L : (X → F) →ₗ[F] X → F) :
        ∃ p : MvPolynomial X F, p.totalDegree ≤ ∑ i, (B i).n ∧ ∀ y, eval y p = f (L y) := by
      let W := Function.update (fun i x => (C (w i x) : MvPolynomial X F)) t (Thin.linear L)
      have hW (i : Fin k) (x : X) : (W i x).totalDegree ≤ if i = t then 1 else 0 := by
        by_cases e : i = t
        · simpa [W,e] using Thin.degree_linear L x
        · simp [W,e]
      refine ⟨_,E.degree_witness B W t hW,?_⟩
      intro y
      have h : (fun i x => eval y (W i x)) = Function.update w t (L y) := by
        funext i x
        by_cases e : i = t <;> simp [W,e,Thin.eval_linear]
      have he : (eval y).comp (C : F →+* MvPolynomial X F) = RingHom.id F := by ext; simp
      rw [E.natural_witness,h,he]
    obtain ⟨ha,hb⟩ := E.kernel w t hsol
    obtain ⟨v,P,card,off,supp,kernel,good⟩ := Thin.kernel_point _ _ (A t) (w t)
      (hw t) ha f (by simpa [f] using hne) _ symbolic
    refine ⟨Function.update w t v,?_,hb v kernel,good,?_⟩
    · intro i x h
      by_cases e : i = t
      · subst i; rw [Function.update_self]; exact supp x h
      · rw [Function.update_of_ne e]; exact hw i x h
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · rw [Function.update_self]
        exact ⟨P,card.trans (Nat.add_le_add (card_filter_le _ _) le_rfl),off⟩
      · rw [Function.update_of_ne (show i ≠ t by rintro rfl; contradiction)]
        exact small i hi

end PartitionRank.Chart.System
end
