module

public import MonomialCoverHeight

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.MonomialCover
open Classical MvPolynomial Finset

variable {V F : Type} [Field F] {m : ℕ} {P : Ideal (MvPolynomial V F)}

/-- Free just `x` over the quotient domain. Evaluation at its old value
recovers the original prime; the linear relation witnesses strictness. -/
private theorem release_one (hp : P.IsPrime) (x : V) (a b : MvPolynomial V F)
    (ha : x ∉ a.vars) (hb : x ∉ b.vars) (live : a ∉ P) (rel : X x * a + b ∈ P) :
    ∃ Q : Ideal (MvPolynomial V F), Q.IsPrime ∧ Q < P ∧
      ∀ f ∈ P, x ∉ f.vars → f ∈ Q := by
  let q := Ideal.Quotient.mk P
  let c := Polynomial.C.comp q
  let t (y : V) := if y = x then Polynomial.X else c (X y)
  let φ := eval₂Hom (c.comp C) t
  have onX (y : V) : φ (X y) = t y := by simp [φ]
  have restrict (f : MvPolynomial V F) (hf : x ∉ f.vars) : φ f = c f := by
    have eq : eval₂Hom (c.comp C) (fun y => c (X y)) = c :=
      MvPolynomial.ringHom_ext (by simp) (by simp)
    refine (eval₂Hom_congr' rfl ?_ rfl).trans (DFunLike.congr_fun eq f)
    intro y hy _
    exact ite_eq_right (show y ≠ x from fun h => hf (h ▸ hy))
  have back : (Polynomial.evalRingHom (q (X x))).comp φ = q := by
    apply MvPolynomial.ringHom_ext
    · simp [φ, c]
    · intro y
      by_cases h : y = x <;> simp [onX, t, h, c]
  refine ⟨RingHom.ker φ, RingHom.ker_isPrime _, lt_of_le_not_ge ?_ ?_, ?_⟩
  · intro f hf
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q f = 0
    rw [← DFunLike.congr_fun back f, RingHom.comp_apply, RingHom.mem_ker.mp hf, map_zero]
  · intro ge
    have eq := RingHom.mem_ker.mp (ge rel)
    rw [map_add, map_mul, onX, restrict a ha, restrict b hb] at eq
    apply live
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have zb : q b = 0 := by simpa [t, c] using congrArg (Polynomial.eval 0) eq
    simpa [t, c, zb] using congrArg (Polynomial.eval 1) eq
  · intro f hf hx
    rw [RingHom.mem_ker, restrict f hx]
    have hq : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
    simp [c, hq]

/-- An independent family of linear equations costs one strict prime step
per solved variable. All relations avoiding these variables survive. -/
theorem release_linear (hp : P.IsPrime) (S : Finset V)
    (rel : ∀ x ∈ S, ∃ a b : MvPolynomial V F, Disjoint S a.vars ∧ Disjoint S b.vars ∧
      a ∉ P ∧ X x * a + b ∈ P) :
    ∃ Q : Ideal (MvPolynomial V F), Q.IsPrime ∧ Q ≤ P ∧
      (∀ f ∈ P, Disjoint S f.vars → f ∈ Q) ∧ Q.height + S.card ≤ P.height := by
  induction S using Finset.induction_on generalizing P with
  | empty => exact ⟨P, hp, le_rfl, fun _ h _ => h, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨a,b,ha,hb,live,h⟩ := rel x (mem_insert_self _ _)
    obtain ⟨Q,hq,lt,keep⟩ := release_one hp x a b
      (disjoint_left.mp ha (mem_insert_self _ _))
      (disjoint_left.mp hb (mem_insert_self _ _)) live h
    have sub := subset_insert x S
    have rest : ∀ y ∈ S, ∃ a b : MvPolynomial V F, Disjoint S a.vars ∧ Disjoint S b.vars ∧
        a ∉ Q ∧ X y * a + b ∈ Q := by
      intro y hy
      obtain ⟨u,v,hu,hv,lu,eq⟩ := rel y (sub hy)
      refine ⟨u,v,hu.mono_left sub,hv.mono_left sub,fun h => lu (lt.le h),keep _ eq ?_⟩
      intro mem
      rcases mem_union.mp (vars_add_subset _ _ mem) with hm | hm
      · rcases mem_union.mp (vars_mul _ _ hm) with hX | hU
        · rw [vars_X, mem_singleton] at hX
          exact hx (hX.symm ▸ hy)
        exact disjoint_left.mp hu (mem_insert_self _ _) hU
      exact disjoint_left.mp hv (mem_insert_self _ _) hm
    obtain ⟨R,hr,le,stay,cost⟩ := ih hq rest
    refine ⟨R,hr,le.trans lt.le,fun f hf d => stay _ (keep _ hf
      (disjoint_left.mp d (mem_insert_self _ _))) (d.mono_left sub),?_⟩
    rw [card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact (add_le_add_left cost 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime lt)

private theorem linear_height (hp : P.IsPrime) (Z S : Finset V)
    (killed : ∀ x ∈ Z, X x ∈ P) (live : ∀ x ∈ S, X x ∉ P)
    (rel : ∀ x ∈ S, ∃ a b : MvPolynomial V F, Disjoint S a.vars ∧ Disjoint S b.vars ∧
      a ∉ P ∧ X x * a + b ∈ P) : (Z.card : ℕ∞) + S.card ≤ P.height := by
  obtain ⟨Q,hq,_,keep,cost⟩ := release_linear hp S rel
  have hz : ∀ z ∈ Z, X z ∈ Q := by
    intro z h
    apply keep _ (killed z h)
    rw [vars_X, disjoint_singleton_right]
    exact fun hz => live z hz (killed z h)
  obtain ⟨R,_,_,_,bound⟩ := release_linear hq Z fun z h =>
    ⟨1,0,by simp,by simp,Q.notMem_of_isUnit isUnit_one,by simpa using hz z h⟩
  have low : (Z.card : ℕ∞) ≤ Q.height := le_trans le_add_self bound
  exact (add_le_add_left low (S.card : ℕ∞)).trans cost

/-- Count the variables killed by `P` and an additional distinct set of
surviving variables with linear relations over the other coordinates. -/
theorem price_linear (hp : P.IsPrime) (height : P.height ≤ m) (Z S : Finset V)
    (killed : ∀ x ∈ Z, X x ∈ P) (live : ∀ x ∈ S, X x ∉ P)
    (rel : ∀ x ∈ S, ∃ a b : MvPolynomial V F, Disjoint S a.vars ∧ Disjoint S b.vars ∧
      a ∉ P ∧ X x * a + b ∈ P) : Z.card + S.card ≤ m := by
  exact_mod_cast (linear_height hp Z S killed live rel).trans height

private theorem vars_product (F : Type) [Field F] (L : Finset V) :
    (∏ x ∈ L, (X x : MvPolynomial V F)).vars ⊆ L := by
  intro x hx
  obtain ⟨y,hy,he⟩ := mem_biUnion.mp (vars_prod _ hx)
  rw [vars_X, mem_singleton] at he
  exact he.symm ▸ hy

variable {ι κ : Type} [Finite V]

/-- Among surviving leading monomials take an inclusion-minimal hitting set.
Each selected variable has a private monomial yielding a linear relation. -/
private theorem linear_cover (hp : P.IsPrime)
    (L : ι → Finset V) (B : ι → MvPolynomial V F)
    (nonempty : ∀ i, (L i).Nonempty)
    (row : ∀ i, (∏ x ∈ L i, X x) + B i ∈ P)
    (sep : ∀ i j, Disjoint (L i) (B j).vars) :
    ∃ S : Finset V, (∀ i, ∃ x ∈ L i, X x ∈ P ∨ x ∈ S) ∧
      (∀ x ∈ S, ∃ i, x ∈ L i) ∧ (∀ x ∈ S, X x ∉ P) ∧
      ∀ x ∈ S, ∃ a b : MvPolynomial V F, Disjoint S a.vars ∧ Disjoint S b.vars ∧
        a ∉ P ∧ X x * a + b ∈ P := by
  let := Fintype.ofFinite V
  let good (S : Finset V) := ∀ i, ∃ x ∈ L i, X x ∈ P ∨ x ∈ S
  let candidates := univ.filter good
  have exists_good : candidates.Nonempty := by
    refine ⟨univ,mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩⟩
    obtain ⟨x,hx⟩ := nonempty i
    exact ⟨x,hx,Or.inr (mem_univ _)⟩
  obtain ⟨S,hs,minimal⟩ := exists_min_image candidates card exists_good
  have hit := (mem_filter.mp hs).2
  have witness (x) (hx : x ∈ S) :
      ∃ i, x ∈ L i ∧ (∀ y ∈ L i, X y ∉ P) ∧ Disjoint S ((L i).erase x) := by
    have bad : ¬good (S.erase x) := by
      intro h
      exact (card_erase_lt_of_mem hx).not_ge
        (minimal _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    obtain ⟨i,hi⟩ := not_forall.mp bad
    have sole (y) (hy : y ∈ L i) : X y ∉ P ∧ y ∉ S.erase x :=
      not_or.mp fun h => hi ⟨y,hy,h⟩
    obtain ⟨y,hy,paid⟩ := hit i
    have eq : y = x := by
      by_contra ne
      exact (sole y hy).2 (mem_erase.mpr ⟨ne,paid.resolve_left (sole y hy).1⟩)
    refine ⟨i,eq ▸ hy,fun z hz => (sole z hz).1,disjoint_left.mpr ?_⟩
    intro z hz hm
    obtain ⟨ne,hz'⟩ := mem_erase.mp hm
    exact (sole z hz').2 (mem_erase.mpr ⟨ne,hz⟩)
  have sub (x) (hx : x ∈ S) : ∃ i, x ∈ L i := by
    obtain ⟨i,hi,_⟩ := witness x hx
    exact ⟨i,hi⟩
  refine ⟨S,hit,sub,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,live,_⟩ := witness x hx
    exact live x hi
  intro x hx
  obtain ⟨i,hi,live,privateHit⟩ := witness x hx
  refine ⟨∏ y ∈ (L i).erase x, X y,B i,privateHit.mono_right (vars_product F _),?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro y hy
    obtain ⟨j,hj⟩ := sub y hy
    exact disjoint_left.mp (sep j i) hj
  · intro h
    obtain ⟨y,hy,hp'⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact live y (mem_erase.mp hy).2 hp'
  · rw [mul_prod_erase _ _ hi]
    exact row i

/-- Two levels of leading products, without a Hilbert series. The first
level can have arbitrary tails in the second level's variables. Releasing
its private variables leaves every second-level equation intact. The one
cover returned also contains every coordinate killed by the original prime. -/
theorem price_two_stage (hp : P.IsPrime) (height : P.height ≤ m)
    (L : ι → Finset V) (B : ι → MvPolynomial V F)
    (M : κ → Finset V) (D : κ → MvPolynomial V F)
    (neL : ∀ i, (L i).Nonempty) (neM : ∀ j, (M j).Nonempty)
    (rowL : ∀ i, (∏ x ∈ L i, X x) + B i ∈ P)
    (rowM : ∀ j, (∏ x ∈ M j, X x) + D j ∈ P)
    (lb : ∀ i j, Disjoint (L i) (B j).vars)
    (lm : ∀ i j, Disjoint (L i) (M j))
    (ld : ∀ i j, Disjoint (L i) (D j).vars)
    (md : ∀ i j, Disjoint (M i) (D j).vars) :
    ∃ C : Finset V, C.card ≤ m ∧ (∀ x, X x ∈ P → x ∈ C) ∧
      (∀ i, ∃ x ∈ L i, x ∈ C) ∧ (∀ j, ∃ x ∈ M j, x ∈ C) := by
  let := Fintype.ofFinite V
  obtain ⟨S,hitS,sub,live,rel⟩ := linear_cover hp L B neL rowL lb
  obtain ⟨Q,hq,le,keep,cost⟩ := release_linear hp S rel
  have later (j) : (∏ x ∈ M j, X x) + D j ∈ Q := by
    apply keep _ (rowM j)
    apply disjoint_left.mpr
    intro x hx h
    obtain ⟨i,hi⟩ := sub x hx
    rcases mem_union.mp (vars_add_subset _ _ h) with hm | hd
    · exact disjoint_left.mp (lm i j) hi (vars_product F _ hm)
    exact disjoint_left.mp (ld i j) hi hd
  obtain ⟨T,hitT,_,liveT,relT⟩ := linear_cover hq M D neM later md
  let Z := univ.filter (fun x : V => X x ∈ P)
  have killed (x) (hx : x ∈ Z) : X x ∈ Q := by
    have h := (mem_filter.mp hx).2
    apply keep _ h
    rw [vars_X, disjoint_singleton_right]
    exact fun hs => live x hs h
  have bound : Z.card + T.card + S.card ≤ m := by
    have h := linear_height hq Z T killed liveT relT
    exact_mod_cast (add_le_add_left h (S.card : ℕ∞)).trans (cost.trans height)
  have pay (x) (hx : X x ∈ P) : x ∈ Z ∪ T ∪ S :=
    mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hx⟩))
  refine ⟨Z ∪ T ∪ S,(card_union_le _ _).trans
    ((Nat.add_le_add_right (card_union_le _ _) _).trans bound),pay,?_,?_⟩
  · intro i
    obtain ⟨x,hx,h⟩ := hitS i
    exact ⟨x,hx,h.elim (pay x) (mem_union_right _)⟩
  · intro j
    obtain ⟨x,hx,h⟩ := hitT j
    exact ⟨x,hx,h.elim (fun hq => pay x (le hq)) (fun ht => mem_union_left _ (mem_union_right _ ht))⟩

/-- Orient every row of a minimum-cost gadget (`first`) towards its
auxiliary tuple, and every row of the other gadgets towards its matching
edge. Any missed matching edge must come from a minimum-cost gadget with
an auxiliary tuple having no coordinate killed by `P`. -/
theorem price_matching {J : Type} [Fintype J] [Nonempty J]
    (hp : P.IsPrime) (height : P.height ≤ m)
    (edge aux : ι → J → V) (first : ι → Prop)
    (injEdge : ∀ i, Function.Injective (edge i))
    (injAux : ∀ i, Function.Injective (aux i))
    (sep : ∀ i j a b, aux i a ≠ edge j b)
    (splitAux : ∀ i j, first i → ¬first j → ∀ a b, aux i a ≠ aux j b)
    (row : ∀ i, (∏ a, X (edge i a)) + (∏ a, X (aux i a)) ∈ P) :
    ∃ C : Finset V, C.card ≤ m ∧ (∀ x, X x ∈ P → x ∈ C) ∧
      (∀ i, first i → ∃ a, aux i a ∈ C) ∧
      ∀ i, (∀ a, edge i a ∉ C) → first i ∧ ∀ a, X (aux i a) ∉ P := by
  let L (i : {i // first i}) := univ.image (aux i.val)
  let M (i : {i // ¬first i}) := univ.image (edge i.val)
  let B (i : {i // first i}) := ∏ a, (X (edge i.val a) : MvPolynomial V F)
  let D (i : {i // ¬first i}) := ∏ a, (X (aux i.val a) : MvPolynomial V F)
  have disj (f g : J → V) (h : ∀ a b, f a ≠ g b) :
      Disjoint (univ.image f) (univ.image g) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,he⟩ := mem_image.mp hy
    exact h a b he.symm
  have vars (f : J → V) (hf : Function.Injective f) :
      (∏ a, (X (f a) : MvPolynomial V F)).vars ⊆ univ.image f := by
    have h := vars_product F (univ.image f)
    rw [prod_image hf.injOn] at h
    exact h
  have rowL (i) : (∏ x ∈ L i, X x) + B i ∈ P := by
    unfold L
    rw [prod_image (injAux i.val).injOn, add_comm]
    exact row i.val
  have rowM (i) : (∏ x ∈ M i, X x) + D i ∈ P := by
    unfold M
    rw [prod_image (injEdge i.val).injOn]
    exact row i.val
  obtain ⟨C,bound,killed,hitL,hitM⟩ := price_two_stage hp height L B M D
    (fun i => univ_nonempty.image _) (fun i => univ_nonempty.image _) rowL rowM
    (fun i j => (disj _ _ (sep i.val j.val)).mono_right (vars _ (injEdge _)))
    (fun i j => disj _ _ (sep i.val j.val))
    (fun i j => (disj _ _ (splitAux _ _ i.property j.property)).mono_right (vars _ (injAux _)))
    (fun i j => (disj _ _ (sep j.val i.val)).symm.mono_right (vars _ (injAux _)))
  refine ⟨C,bound,killed,?_,?_⟩
  · intro i hi
    obtain ⟨x,hx,hc⟩ := hitL ⟨i,hi⟩
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact ⟨a,hc⟩
  intro i miss
  constructor
  · by_contra hi
    obtain ⟨x,hx,hc⟩ := hitM ⟨i,hi⟩
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact miss a hc
  intro a ha
  have mem : (∏ b, X (aux i b)) ∈ P := Ideal.IsPrime.prod_mem_iff.mpr ⟨a,mem_univ _,ha⟩
  have he : (∏ b, X (edge i b)) ∈ P := by simpa using P.sub_mem (row i) mem
  obtain ⟨b,_,hb⟩ := Ideal.IsPrime.prod_mem_iff.mp he
  exact miss b (killed _ hb)

#check release_linear
#print axioms release_linear
#check price_linear
#print axioms price_linear
#check price_two_stage
#print axioms price_two_stage
#check price_matching
#print axioms price_matching
end SliceCore.Block.Rectangular.MonomialCover
