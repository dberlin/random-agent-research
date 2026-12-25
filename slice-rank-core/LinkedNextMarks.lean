module
public import LinkedNextEmbed
public import LinkedFirstMarks
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Linked.Next
open Classical Finset PrimaryBuild
attribute [local instance] axisEq
variable {k : ℕ} {J F : Type} [Field F] (base : Out k J)

abbrev Star (k : ℕ) := Fresh k ⊕ Fresh k ⊕ Fin (t k)

def markerCuts : Star k → Cut I := Sum.elim (fun _ => single a o (by intro eq; cases eq))
  (Sum.elim (fun _ => single b o (by intro eq; cases eq)) (fun _ => single c o (by intro eq; cases eq)))

def marker (F : Type) [Field F] (J : Type) : Star k → (∀ i, X k J i) → F :=
  Sum.elim (fun r x => if x a = .inr r then 1 else 0)
    (Sum.elim (fun r x => if x b = .inr r then 1 else 0)
      (fun r x => if x c = .inr r then 1 else 0))

theorem marker_count (k : ℕ) : Fintype.card (Star k) = 5*t k := by
  simp only [Star,Fresh,Fintype.card_sum,Fintype.card_fin]; omega

theorem marker_fixed : Fixed markerCuts (marker (k := k) F J) := by
  rintro (r|r|r) x y eq
  · simp only [marker,Sum.elim_inl,eq a (mem_singleton_self _)]
  · simp only [marker,Sum.elim_inr,Sum.elim_inl,eq b (mem_singleton_self _)]
  · simp only [marker,Sum.elim_inr,eq c (mem_singleton_self _)]

theorem marker_early (u : Star k) : (markerCuts u).fixed ⊆ univ.erase o := by
  rcases u with _|_|_ <;> simp [markerCuts,single,a,b,c,o]

theorem marker_off (u : Star k) (z : E k) (y : ∀ i, Old k i) :
    marker F J u (viewAt (oldIn base) (lastLetter z) y) = 0 := by
  rcases u with _|_|_ <;> simp [marker,viewAt,oldIn,a,b,c,h]

theorem marker_off_aux (u : Star k) (z : E k) (y : ∀ i, Aux k i) :
    marker F J u (viewAt (auxIn base) (lastLetter z) y) = 0 := by
  rcases u with _|_|_ <;> simp [marker,viewAt,auxIn,a,b,c,h]

theorem marker_gen (L : Labels k) (pos : 0 < t k)
    (p : {p // ¬ (L.guard base pos).good p}) (r : Fin (t k)) :
    Gen markerCuts (marker F J) (point (univ.erase o) F ((L.guard base pos).mark p r)) := by
  rcases L.fresh base pos p r with ⟨x,hx⟩|hc
  · refine gen_point (.inl x) (marker_early _) ?_
    funext y
    simp only [marker,markerCuts,Sum.elim_inl,single,point,mem_singleton,forall_eq,hx]
  · refine gen_point (.inr (.inr r)) (marker_early _) ?_
    funext y
    simp only [marker,markerCuts,Sum.elim_inr,single,point,mem_singleton,forall_eq,hc]

abbrev Slots (k : ℕ) := Fin (12*t k+1) ⊕ Star k

theorem length (hk : 2 ≤ k) : Fintype.card (Slots k) = 17*t k+1 ∧
    Fintype.card (Slots k) < 18*t k := by
  rw [Fintype.card_sum,Fintype.card_fin,marker_count]
  have : 4 ≤ t k := Nat.mul_le_mul hk hk
  omega

/-- Every marked point lies in the enlarged system. The fixed generators are
still annihilated with arbitrary multipliers, even outside both pure sectors. -/
theorem marked (F : Type) [Field F] (hk : 2 ≤ k) (L : Labels k) (pos : 0 < t k) :
    let G := L.guard base pos
    ∃ (cuts : Slots k → Cut I) (R : P k → (∀ i, X k J i) → F),
      (∀ j, o ∉ (cuts j).fixed) ∧ (∀ s, Dep (univ.erase o) (R s)) ∧ G.Rich R ∧
      (∀ s x, ¬ G.good (x a,x b) → R s x = 0) ∧
      ∀ r, ∃ g, Fixed cuts g ∧ (∀ s, s ≠ r → Gen cuts g (R s)) ∧
        (∀ p l, Gen cuts g (point (univ.erase o) F (G.mark p l))) ∧ ¬ Gen cuts g (R r) := by
  intro G
  let : NeZero k := ⟨by omega⟩
  let : NeZero (2*k) := ⟨by omega⟩
  let : NeZero (t k*k) := ⟨(Nat.mul_pos pos (by omega)).ne'⟩
  obtain ⟨cuts,R,early,sys,link,span,supp⟩ := second base F hk L pos
  refine ⟨Sum.elim cuts markerCuts,extended base R,?_,sys.1,span,supp,fun r => ?_⟩
  · rintro (j|j)
    · exact early j
    · exact fun mem => (mem_erase.mp (marker_early j mem)).1 rfl
  · obtain ⟨g,dg,others,all,no⟩ := link.adjoin (marker_fixed (F := F) (J := J))
      (marker_off base) (marker_off_aux base) r
    exact ⟨g,dg,others,fun p l => all _ (marker_gen base L pos p l),no⟩

#check marker_count
#print axioms marker_count
#check length
#print axioms length
#check marked
#print axioms marked
end SliceCore.Block.Joint.TwoList.Linked.Next
