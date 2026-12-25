module

public import MatchDesign
public import MatchPrime

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.MonomialCover.Design
open Classical Finset Guard MvPolynomial

variable {r t b m : ℕ} {U G D V F : Type} [Field F] (P : Design r t U G D)

/-- The auxiliary monomial comes first; a point row has no second monomial. -/
def rowPoly (hr : 3 ≤ r) (ι : Fin r × Input r t U D ↪ V) (z : Label r t G D) :
    MvPolynomial V F :=
  (∏ i, X (ι (i, P.left hr z i))) +
    ((P.right z).map (fun x => ∏ i, X (ι (i, x i)))).getD 0

/-- Extending primes to a polynomial ring preserves strict chains. -/
private theorem height_coeff {R T : Type} [CommRing R]
    (Q : Ideal (MvPolynomial T R)) [Q.IsPrime] :
    (Q.comap C).height ≤ Q.height := by
  let extend (p : PrimeSpectrum R) : PrimeSpectrum (MvPolynomial T R) :=
    ⟨p.asIdeal.map C, by
      have ker : RingHom.ker (Ideal.Quotient.mk p.asIdeal) = p.asIdeal := by
        ext
        exact Ideal.Quotient.eq_zero_iff_mem
      rw [← show RingHom.ker (MvPolynomial.map (σ := T) (Ideal.Quotient.mk p.asIdeal)) =
        p.asIdeal.map C by rw [MvPolynomial.ker_map, ker]]
      exact RingHom.ker_isPrime _⟩
  have mono : StrictMono extend := by
    intro p q h
    apply (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp
    change p.asIdeal.map C < q.asIdeal.map C
    have lt := (PrimeSpectrum.asIdeal_lt_asIdeal p q).mpr h
    refine lt_of_le_not_ge (Ideal.map_mono lt.le) ?_
    intro rev
    apply lt.not_ge
    intro x hx
    have hh : (C x : MvPolynomial T R) ∈ p.asIdeal.map C :=
      rev (Ideal.mem_map_of_mem _ hx)
    simpa using mem_map_C_iff.mp hh 0
  let p : PrimeSpectrum R := ⟨Q.comap C, Ideal.comap_isPrime _ _⟩
  have h := Order.height_le_height_apply_of_strictMono extend mono p
  rw [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at h
  exact h.trans (Ideal.height_mono Ideal.map_comap_le)

/-- Contract to the actual input coordinates, even for an infinite ambient alphabet. -/
private theorem restrict_inputs {W : Type} (ι : W ↪ V)
    (Q : Ideal (MvPolynomial V F)) (hp : Q.IsPrime) :
    ∃ f : MvPolynomial W F →+* MvPolynomial V F,
      (∀ w, f (X w) = X (ι w)) ∧ (Q.comap f).height ≤ Q.height := by
  let T := (Set.range ι)ᶜ
  let e : T ⊕ W ≃ V := (Equiv.sumComm T W).trans
    ((Equiv.sumCongr (Equiv.ofInjective ι ι.injective) (Equiv.refl T)).trans
      (Equiv.Set.sumCompl (Set.range ι)))
  let g := ((sumAlgEquiv F T W).symm.trans (renameEquiv F e)).toRingEquiv
  refine ⟨g.toRingHom.comp C, ?_, ?_⟩
  · intro w
    change renameEquiv F e ((sumAlgEquiv F T W).symm (C (X w))) = _
    rw [sumAlgEquiv_symm_C_X, renameEquiv_apply, rename_X]
    rfl
  · exact (height_coeff (Q.comap g)).trans (g.height_comap Q).le

private abbrev Slot (r t : ℕ) := Fin r × Private r t

/-- Ignore off-axis atoms and charge every filler to the non-X endpoint. -/
private def debit (hr : 3 ≤ r) : Slot r t → Guard.V r t 0
  | (i, .inl u) => if i = Example.site hr u then .inl u else .inr (fun _ => none, Fin.last r)
  | (_, .inr z) => .inl z.val.2

private def xslot (i : Fin r) (j : Fin t) : Slot r t := (i, .inl (.x i j))

private theorem debit_x (hr : 3 ≤ r) (S : Finset (Slot r t)) (i : Fin r) (j : Fin t) :
    Sum.inl (.x i j) ∈ S.image (debit hr) ↔ xslot i j ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨k,u⟩,hk,eq⟩ := mem_image.mp h
    rcases u with u | ⟨⟨u,v⟩,hpair⟩
    · simp only [debit] at eq
      split at eq
      · rename_i he
        cases Sum.inl.inj eq
        subst k
        exact hk
      contradiction
    · cases hpair <;> simp [debit] at eq
  intro h
  exact mem_image.mpr ⟨_, h, by simp [xslot, debit, Example.site]⟩

private def protects (hr : 3 ≤ r) (S : Finset (Slot r t)) :=
  ∀ z : Example.Link r t 0, ∃ i, (i, Example.vertex hr (.inr (.inl z)) i) ∈ S

private theorem debit_pair {hr : 3 ≤ r} {S : Finset (Slot r t)} (h : protects hr S)
    {u v : Atom r t 0} (p : Pair u v) :
    Sum.inl u ∈ S.image (debit hr) ∨ Sum.inl v ∈ S.image (debit hr) := by
  obtain ⟨i,hi⟩ := h ⟨(u,v),p⟩
  simp only [Example.vertex] at hi
  split at hi
  · rename_i he
    exact Or.inl (mem_image.mpr ⟨_,hi,by simp [debit, he]⟩)
  split at hi
  · rename_i he
    exact Or.inr (mem_image.mpr ⟨_,hi,by simp [debit, he]⟩)
  exact Or.inr (mem_image.mpr ⟨_,hi,rfl⟩)

private theorem pay_all {hr : 3 ≤ r} (ht : 1 ≤ t) {S : Finset (Slot r t)}
    (h : protects hr S) (all : ∀ e : Tuple r t, ∃ i, xslot i (e i) ∈ S) :
    r * (2*t-1) + 1 ≤ S.card := by
  have cost : Costs (S.image (debit hr)) := by
    refine ⟨?_,fun p => debit_pair h p,fun j => Fin.elim0 j⟩
    intro e
    obtain ⟨i,hi⟩ := all e
    exact Or.inl ⟨i,(debit_x hr S i _).mpr hi⟩
  exact (cost.lower ht).trans card_image_le

private def exchange : Guard.V r t 0 → Guard.V r t 0
  | .inl (.x i j) => .inl (.b i j)
  | .inl (.b i j) => .inl (.x i j)
  | a => a

/-- Two distinct missed tuples fill a whole B list. Interchanging X and B
preserves the pair constraints, so the full guard lower bound then applies. -/
private theorem unique_miss {hr : 3 ≤ r} (ht : 1 ≤ t) {S : Finset (Slot r t)}
    (h : protects hr S) (cheap : S.card ≤ r * (2*t-1)) {e f : Tuple r t}
    (he : ∀ i, xslot i (e i) ∉ S) (hf : ∀ i, xslot i (f i) ∉ S) : e = f := by
  by_contra ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  let A := S.image (debit hr)
  have full (j : Fin t) : Sum.inl (.b i j) ∈ A := by
    by_cases hj : e i = j
    · exact (debit_pair h (.xb i (f i) j (hj ▸ hi.symm))).resolve_left
        (fun hx => hf i ((debit_x hr S i _).mp hx))
    exact (debit_pair h (.xb i (e i) j hj)).resolve_left
      (fun hx => he i ((debit_x hr S i _).mp hx))
  have cost : Costs (A.image exchange) := by
    refine ⟨fun g => Or.inl ⟨i,mem_image_of_mem exchange (full (g i))⟩,?_,fun j => Fin.elim0 j⟩
    intro u v p
    cases p with
    | ab k j =>
      exact (debit_pair h (.xa k j)).symm.imp (mem_image_of_mem exchange) (mem_image_of_mem exchange)
    | xa k j =>
      exact (debit_pair h (.ab k j)).symm.imp (mem_image_of_mem exchange) (mem_image_of_mem exchange)
    | xb k j l hj =>
      exact (debit_pair h (.xb k l j hj.symm)).symm.imp
        (mem_image_of_mem exchange) (mem_image_of_mem exchange)
  have bad : r * (2*t-1) + 1 ≤ r * (2*t-1) :=
    (cost.lower ht).trans (card_image_le.trans (card_image_le.trans cheap))
  exact Nat.not_succ_le_self _ bad

private abbrev Coord (r t : ℕ) (U D : Type) := Fin r × Input r t U D

private def core (x : Fin r × U) : Coord r t U D := (x.1, .inl x.2)

private def room (d : D) (x : Slot r t) : Coord r t U D := (x.1, .inr (d,x.2))

variable [Fintype D]

/-- The effective vertices and all the separate private alphabets spend
disjoint portions of a common coordinate budget. -/
private theorem count_paid (C : Finset (Coord r t U D)) (A : Finset (Fin r × U))
    (B : D → Finset (Slot r t))
    (hA : ∀ x ∈ A, core x ∈ C) (hB : ∀ d x, x ∈ B d → room d x ∈ C)
    (base : b ≤ A.card) (privateCost : ∀ d, r * (2*t-1) + 1 ≤ (B d).card) :
    b + fee r t D ≤ C.card := by
  let a := A.image (core (t := t) (D := D))
  let s (d : D) := (B d).image (room (U := U) d)
  have sub : a ∪ univ.biUnion s ⊆ C := by
    intro y hy
    rcases mem_union.mp hy with h | h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact hA x hx
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact hB d x hx
  have sep : Disjoint a (univ.biUnion s) := by
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp hz
    obtain ⟨z,_,eq⟩ := mem_image.mp hd
    simp [core, room] at eq
  have pairwise : (↑(univ : Finset D) : Set D).PairwiseDisjoint s := by
    intro d _ d' _ ne
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    obtain ⟨z,_,eq⟩ := mem_image.mp hz
    exact ne (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj eq).2)).1.symm
  apply le_trans _ (card_le_card sub)
  rw [card_union_of_disjoint sep,card_biUnion pairwise]
  apply Nat.add_le_add
  · unfold a
    rw [card_image_of_injective _ (by rintro ⟨i,x⟩ ⟨j,y⟩; simp [core])]
    exact base
  have each (d : D) : r * (2*t-1) + 1 ≤ (s d).card := by
    unfold s
    rw [card_image_of_injective _ (by rintro ⟨i,x⟩ ⟨j,y⟩; simp [room])]
    exact privateCost d
  simpa [fee] using sum_le_sum (s := univ) (fun d _ => each d)

private abbrev Active (P : Design r t U G D) :=
  {a : D × Tuple r t × (Fin r → U) // P.edge a.1 a.2.1 = some a.2.2}

variable [Fintype U]

def light (Z : Fin r × Input r t U D → Prop) (d : D) : Prop :=
  (univ.filter (fun y : Fin r × Private r t => Z (y.1,.inr (d,y.2)))).card ≤ r * (2*t-1)

/-- Common combinatorial step. Z records the initially killed variables;
C also pays for the designated terms, by height or by leading monomials. -/
theorem pay_rows (hr : 3 ≤ r) (ht : 1 ≤ t) (priced : P.Priced b)
    (dead : Fin r × Input r t U D → Prop) (C : Finset (Fin r × Input r t U D))
    (guard : ∀ d z, ∃ i, dead (i,P.left hr (.inr (d,.inl z)) i))
    (killed : ∀ v, dead v → v ∈ C)
    (point : ∀ z, P.right z = none → ∃ i, (i,P.left hr z i) ∈ C)
    (hit : ∀ d e x, P.edge d e = some x → light dead d →
      ∃ i, (i,.inr (d,.inl (.x i (e i)))) ∈ C)
    (miss : ∀ d e x, P.edge d e = some x → (∀ i, (i,.inl (x i)) ∉ C) →
      light dead d ∧ ∀ i, ¬ dead (i,.inr (d,.inl (.x i (e i))))) :
    b + fee r t D ≤ C.card := by
  let Z (d : D) := univ.filter (fun y : Slot r t => dead (room d y))
  have protectedZ (d : D) : protects hr (Z d) := by
    intro z
    obtain ⟨i,hi⟩ := guard d z
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let cheap := light dead
  let A := univ.filter (fun x : Fin r × U => core x ∈ C)
  let B (d : D) := univ.filter (fun y : Slot r t => room d y ∈ C)
  have unpaid (d : D) (e : Tuple r t) (h : P.Miss A d e) :
      cheap d ∧ ∀ i, xslot i (e i) ∉ Z d := by
    obtain ⟨x,hx,no⟩ := h
    obtain ⟨low,live⟩ := miss d e x hx (fun i hi => no ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
    exact ⟨low,fun i hi => live i (mem_filter.mp hi).2⟩
  have meets : P.Meets A := by
    intro d e f he hf
    obtain ⟨low,live⟩ := unpaid d e he
    exact unique_miss ht (protectedZ d) low live (unpaid d f hf).2
  have base : b ≤ A.card := by
    apply priced.lower A meets
    intro z
    obtain ⟨i,hi⟩ := point (.inl z) rfl
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have privateCost (d) : r * (2*t-1) + 1 ≤ (B d).card := by
    have sub : Z d ⊆ B d := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,killed _ (mem_filter.mp hx).2⟩
    by_cases low : cheap d
    · have prot : protects hr (B d) := by
        intro z
        obtain ⟨i,hi⟩ := protectedZ d z
        exact ⟨i,sub hi⟩
      apply pay_all ht prot
      intro e
      cases he : P.edge d e with
      | none =>
        obtain ⟨i,hi⟩ := point (.inr (d,.inr e)) (by simp [right, he])
        exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
      | some x =>
        obtain ⟨i,hi⟩ := hit d e x he low
        exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    exact le_trans (Nat.lt_of_not_ge low) (card_le_card sub)
  exact count_paid C A B (fun _ h => (mem_filter.mp h).2)
    (fun _ _ h => (mem_filter.mp h).2) base privateCost

private theorem lower_inputs (hr : 3 ≤ r) (ht : 1 ≤ t) (priced : P.Priced b)
    {Q : Ideal (MvPolynomial (Coord r t U D) F)} (hp : Q.IsPrime) (height : Q.height ≤ m)
    (rows : ∀ z, P.rowPoly hr (Function.Embedding.refl _) z ∈ Q) :
    b + fee r t D ≤ m := by
  have point (z) (hz : P.right z = none) : ∃ i, X (i, P.left hr z i) ∈ Q := by
    have row : (∏ i, X (i, P.left hr z i)) ∈ Q := by
      simpa [rowPoly,hz] using rows z
    obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp row
    exact ⟨i,hi⟩
  let cheap := light (fun v : Coord r t U D => X v ∈ Q)
  let E (a : P.Active) (i : Fin r) : Coord r t U D := core (i,a.val.2.2 i)
  let L (a : P.Active) (i : Fin r) : Coord r t U D := room a.val.1 (xslot i (a.val.2.1 i))
  have rel (a : P.Active) : (∏ i, X (E a i)) + (∏ i, X (L a i)) ∈ Q := by
    rw [add_comm]
    simpa [rowPoly, left, right, a.property, E, L, room, core, xslot] using
      rows (.inr (a.val.1,.inr a.val.2.1))
  have splitL (a a' : P.Active) (h : cheap a.val.1) (h' : ¬cheap a'.val.1)
      (i j) : L a i ≠ L a' j := by
    intro eq
    have eqd : a.val.1 = a'.val.1 := (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj eq).2)).1
    exact h' (eqd ▸ h)
  let : Nonempty (Fin r) := ⟨⟨0,by omega⟩⟩
  obtain ⟨C,bound,killed,hit,miss⟩ := price_matching hp height E L (fun a => cheap a.val.1)
    (fun _ _ _ h => congrArg Prod.fst h) (fun _ _ _ h => congrArg Prod.fst h)
    (by intros; simp [E,L,core,room]) splitL rel
  refine (P.pay_rows hr ht priced (fun v => X v ∈ Q) C
    (fun d z => point (.inr (d,.inl z)) rfl) killed ?_ ?_ ?_).trans bound
  · intro z hz
    obtain ⟨i,hi⟩ := point z hz
    exact ⟨i,killed _ hi⟩
  · exact fun d e x h => hit ⟨(d,e,x),h⟩
  · exact fun d e x h => miss ⟨(d,e,x),h⟩

/-- A prime containing all rows pays the base price and one full fee for
each private gadget, with no assumption on the other ambient variables. -/
theorem lower_height (hr : 3 ≤ r) (ht : 1 ≤ t) (priced : P.Priced b)
    (ι : Fin r × Input r t U D ↪ V) {Q : Ideal (MvPolynomial V F)}
    (hp : Q.IsPrime) (height : Q.height ≤ m) (rows : ∀ z, P.rowPoly hr ι z ∈ Q) :
    b + fee r t D ≤ m := by
  obtain ⟨f,hf,cost⟩ := restrict_inputs ι Q hp
  apply P.lower_inputs hr ht priced (Ideal.comap_isPrime f Q) (cost.trans height)
  intro z
  rw [Ideal.mem_comap]
  cases hz : P.right z <;>
    simpa [rowPoly, hz, map_prod, hf] using rows z

#check rowPoly
#check lower_height
#print axioms lower_height
end SliceCore.Block.Rectangular.MonomialCover.Design
