import HilbertCount
import HilbertProduct
import HilbertLead
import MatchLower

noncomputable section
namespace SliceCore.Block.Rectangular.MonomialCover.Design
open Classical Finset MvPolynomial HilbertSeries Guard

variable {r t b m : ℕ} {U G D F : Type} [Field F] (P : Design r t U G D)
    [Fintype U] [Fintype D]

private abbrev V (r t : ℕ) (U D : Type) := Fin r × Input r t U D

private def guards (hr : 3 ≤ r) : Set (Finset (V r t U D)) :=
  {e | ∃ d z, e = vertices fun i => (i, P.left hr (.inr (d,.inl z)) i)}

private def priority (B : Finset (V r t U D)) (x : V r t U D) : ℕ :=
  match x.2 with
  | .inl _ => 1
  | .inr (d,_) => if light (· ∈ B) d then 2 else 0

/-- The complement of any standard support pays the entire price. In a
light gadget, hitting a killed private tuple also forces the matching term
itself to vanish. This is needed to charge at most one miss per gadget. -/
private theorem standard_price (hr : 3 ≤ r) (ht : 1 ≤ t) (priced : P.Priced b)
    (I : Ideal (MvPolynomial (V r t U D) F))
    (rows : ∀ z, P.rowPoly hr (Function.Embedding.refl _) z ∈ I)
    (B : Finset (V r t U D)) (guard : ∀ e ∈ P.guards hr, ∃ v ∈ e, v ∈ B)
    {a : V r t U D →₀ ℕ}
    (stuck : ¬ Reduces (I ⊔ coordinateIdeal F B) (Drops (priority B)) a) :
    b + fee r t D ≤ a.supportᶜ.card := by
  let Q := I ⊔ coordinateIdeal F B
  have base : I ≤ Q := le_sup_left
  have zero (v) (hv : v ∈ B) : X v ∈ Q :=
    (show coordinateIdeal F B ≤ Q from le_sup_right)
      (Ideal.subset_span (Set.mem_image_of_mem X hv))
  have kills (v) (hv : v ∈ B) : v ∈ a.supportᶜ := by
    have h := missing stuck (reduce_zero Q (priority B) (e := {v}) (by simpa using zero v hv))
    simpa using h
  let aux (d : D) (e : Tuple r t) (i : Fin r) : V r t U D := (i,.inr (d,.inl (.x i (e i))))
  let edge (x : Fin r → U) (i : Fin r) : V r t U D := (i,.inl (x i))
  have ia (d e) : Function.Injective (aux d e) := fun _ _ h => congrArg Prod.fst h
  have ie (x) : Function.Injective (edge x) := fun _ _ h => congrArg Prod.fst h
  have rel (d e x) (h : P.edge d e = some x) :
      (∏ i, X (aux d e i)) + (∏ i, X (edge x i)) ∈ Q := by
    apply base
    simpa [rowPoly,left,right,h,aux,edge] using rows (.inr (d,.inr e))
  refine P.pay_rows hr ht priced (· ∈ B) a.supportᶜ ?_ kills ?_ ?_ ?_
  · intro d z
    obtain ⟨v,hv,h⟩ := guard _ ⟨d,z,rfl⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact ⟨i,h⟩
  · intro z hz
    apply missing_point stuck (u := fun i => (i,P.left hr z i)) (fun _ _ h => congrArg Prod.fst h)
    exact base (by simpa [rowPoly,hz] using rows z)
  · intro d e x h low
    apply missing_pair stuck (ia d e) (ie x) _ (rel d e x h)
    simp [priority,edge,aux,low]
    omega
  · intro d e x h miss
    have low : light (· ∈ B) d := by
      by_contra high
      have alt := missing_pair stuck (ie x) (ia d e) (by simp [priority,edge,aux,high]; omega)
        (by rw [add_comm]; exact rel d e x h)
      exact alt.elim fun i hi => miss i hi
    refine ⟨low,fun i hi => ?_⟩
    have killed : (∏ j, X (aux d e j)) ∈ Q :=
      Q.mem_of_dvd (dvd_prod_of_mem _ (mem_univ i)) (zero _ hi)
    have first : (∏ j, X (edge x j)) ∈ Q := by
      simpa using Q.sub_mem (rel d e x h) killed
    exact (missing_point stuck (ie x) first).elim fun j hj => miss j hj

/-- The alternative Hilbert-series proof of the matching lower bound.
The homogeneous generators come from a decomposition, not the row ideal. -/
theorem lower_hilbert (hr : 3 ≤ r) (ht : 1 ≤ t) (priced : P.Priced b)
    (f : Fin m → MvPolynomial (Fin r × Input r t U D) F) (k : Fin m → ℕ)
    (hk : ∀ i, 1 ≤ k i) (hf : ∀ i, (f i).IsHomogeneous (k i))
    (rows : ∀ z, P.rowPoly hr (Function.Embedding.refl _) z ∈ Ideal.span (Set.range f)) :
    b + fee r t D ≤ m := by
  let I := Ideal.span (Set.range f)
  let L := (univ.filter fun B : Finset (V r t U D) =>
    ∀ e ∈ P.guards hr, ∃ v ∈ e, v ∈ B).toList
  have prod : (L.map (coordinateIdeal F)).prod ≤ I := by
    apply product_le I (P.guards hr)
    · rintro _ ⟨d,z,rfl⟩
      rw [vertex_prod (fun _ _ h => congrArg Prod.fst h)]
      simpa [rowPoly,right] using rows (.inr (d,.inl z))
    · intro B h
      exact mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨K,inst,δ,C,mem,upper⟩ := filtration I L prod
  have cap : b + fee r t D ≤ Fintype.card (V r t U D) := by
    let i : Fin r := ⟨0,by omega⟩
    rw [← card_univ]
    exact P.pay_rows hr ht priced (fun _ => True) univ (fun _ _ => ⟨i,trivial⟩)
      (fun _ _ => mem_univ _) (fun _ _ => ⟨i,mem_univ _⟩) (fun _ _ _ _ _ => ⟨i,mem_univ _⟩)
      (fun _ _ _ _ miss => (miss i (mem_univ _)).elim)
  refine count_pieces f k hk hf cap δ _ upper ?_
  intro j d
  apply dim_le_of_reduction _ _ _ _ (Drops.wf (priority (C j)))
  intro a _ large
  by_contra stuck
  have paid := P.standard_price hr ht priced I rows (C j)
    (mem_filter.mp (mem_toList.mp (mem j))).2 stuck
  rw [card_compl] at paid
  have := card_le_univ a.support
  omega

#check lower_hilbert
#print axioms lower_hilbert
end SliceCore.Block.Rectangular.MonomialCover.Design
