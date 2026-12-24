module

public import JointGround

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.TwoCuts
open Classical Module Submodule JointKernel

def isolate (j : Fin 3) : Pattern (Fin 3) where
  parts := {{j}, Finset.univ.erase j}
  nonempty := by
    intro B h
    rcases Finset.mem_insert.mp h with rfl | h
    · simp
    · rw [Finset.mem_singleton.mp h]
      obtain ⟨i,hi⟩ := exists_ne j
      exact ⟨i,by simp [hi]⟩
  unique := by
    intro i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h : i = j
    · subst i
      refine ⟨{j}, ⟨Or.inl rfl,by simp⟩, ?_⟩
      rintro B ⟨rfl | rfl,mem⟩ <;> simp_all
    · refine ⟨Finset.univ.erase j, ⟨Or.inr rfl,by simp [h]⟩, ?_⟩
      rintro B ⟨rfl | rfl,mem⟩ <;> simp_all

/-- Only `X | YZ` and `XY | Z` are available. -/
def family : Set (Pattern (Fin 3)) := {isolate 0, isolate 2}

theorem available : family.Nonempty := ⟨isolate 0, Or.inl rfl⟩

private theorem fin_eq : (fun a b : Fin 3 => propDecidable (a = b)) = instDecidableEqFin 3 :=
  Subsingleton.elim _ _

theorem first : Allowed family 0 := by
  refine ⟨isolate 0, Or.inl rfl, ?_⟩
  rw [fin_eq]
  rfl

theorem pair_parts : (isolate 2).parts = {{0,1}, (Finset.univ.erase 0).erase 1} := by
  change ({{2}, Finset.univ.erase 2} : Finset (Finset (Fin 3))) = _
  decide

variable {F : Type} [Field F] {X : Fin 3 → Type}

def table (g : X 2 → X 0 → X 1 → F) (x : ∀ i, X i) := g (x 2) (x 0) (x 1)

private def point (base : ∀ i, X i) (z : X 2) (a : X 0) (b : X 1) : ∀ i, X i :=
  Function.update (Function.update (Function.update base 2 z) 0 a) 1 b

private theorem point_at (base : ∀ i, X i) (z : X 2) (a : X 0) (b : X 1) :
    point base z a b 0 = a ∧ point base z a b 1 = b ∧ point base z a b 2 = z := by
  simp [point]

/-- Every rival pays separately for its singleton space and the pair
space that remains after quotienting. The same two spaces serve every row. -/
theorem competitor (base : ∀ i, X i) (g : X 2 → X 0 → X 1 → F) {l : ℕ}
    (d : Supplied family (table (X := X) g) l) [∀ i, Fintype (X i)] :
    ∃ (U : Submodule F (X 0 → F)) (G : Submodule F (X 0 → X 1 → F)),
      finrank F U + finrank F G ≤ l ∧ span F (Set.range g) ≤ G ⊔ cylinders U ⊥ := by
  let P (i : Fin l) := d.pat i = isolate 0
  let u (i : Subtype P) := singleGen 0 (d.f i) base
  let v (i : {i // ¬P i}) := pairGen 0 1 (d.pat i) (d.f i) base
  let U := span F (Set.range u)
  let G := span F (Set.range v)
  refine ⟨U,G,?_,span_le.mpr ?_⟩
  · have count : Fintype.card (Subtype P) + Fintype.card {i // ¬P i} = l := by
      rw [Fintype.card_subtype_compl P, Nat.add_sub_of_le (Fintype.card_subtype_le P),
        Fintype.card_fin]
    exact (Nat.add_le_add (finrank_range_le_card u) (finrank_range_le_card v)).trans_eq count
  rintro _ ⟨z,rfl⟩
  let M (i : Fin l) (a : X 0) (b : X 1) := ∏ B ∈ (d.pat i).parts, d.f i B (point base z a b)
  have sum : g z = ∑ i, M i := by
    funext a b
    obtain ⟨x,y,w⟩ := point_at base z a b
    simpa only [table, x,y,w,M,Finset.sum_apply] using d.eq (point base z a b)
  rw [sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h : P i
  · obtain ⟨c,dep,eq⟩ := extract_single 0 (d.pat i)
      (by rw [show d.pat i = _ from h, fin_eq]; rfl) (d.f i) (d.dep i) base
    refine mem_sup_right (mem_sup_left ((mem_iInf _).mpr fun b => ?_))
    change (fun a => M i a b) ∈ U
    have factor : (fun a => M i a b) = c (point base z (base 0) b) • u ⟨i,h⟩ := by
      funext a
      have same : c (point base z a b) = c (point base z (base 0) b) := by
        apply dep
        intro j hj
        by_cases jb : j = 1
        · subst j; simp [point]
        simp [point,jb,hj]
      exact (eq _).trans (by rw [(point_at base z a b).1, same, mul_comm]; rfl)
    rw [factor]
    exact U.smul_mem _ (subset_span (Set.mem_range_self _))
  · have cut : d.pat i = isolate 2 := (show d.pat i = isolate 0 ∨ d.pat i = isolate 2 from d.ok i).resolve_left h
    have shape : PairShape 0 1 (d.pat i) := .inl (by rw [fin_eq, cut, pair_parts])
    obtain ⟨c,dep,eq⟩ := (extract_pair (by decide : (0 : Fin 3) ≠ 1) _ (d.ok i) shape (d.f i) (d.dep i) base).2
    have factor : M i = c (Function.update base 2 z) • v ⟨i,h⟩ := by
      funext a b
      have same : c (point base z a b) = c (Function.update base 2 z) := by
        apply dep
        intro j h₀ h₁
        simp [point,h₀,h₁]
      obtain ⟨x,y,_⟩ := point_at base z a b
      exact (eq _).trans (by rw [x,y,same,mul_comm]; rfl)
    rw [factor]
    exact mem_sup_left (G.smul_mem _ (subset_span (Set.mem_range_self _)))

variable [∀ i, Fintype (X i)]

/-- Exact rank threshold for arbitrary rows, with no independence premise. -/
theorem price_iff (base : ∀ i, X i) (g : X 2 → X 0 → X 1 → F) (e : ℕ) :
    let W := span F (Set.range g)
    finrank F W ≤ rank available (table (X := X) g) + e ↔
      ∀ U : Submodule F (X 0 → F),
        finrank F (W ⊓ cylinders U ⊥ : Submodule F (X 0 → X 1 → F)) ≤ finrank F U + e := by
  intro W
  constructor
  · intro near U
    let b := finBasis F W
    let v (i : Fin (finrank F W)) := (b i).val
    have same : span F (Set.range v) = W := by
      change span F (Set.range (W.subtype ∘ b)) = W
      rw [Set.range_comp, ← map_span, b.span_eq, Submodule.map_top, range_subtype]
    obtain ⟨J,inst,u,_,cover,size⟩ := Joint.exchange_generators v (cylinders U ⊥)
    rw [same] at cover
    rw [same, Fintype.card_fin] at size
    have form (i : J) : PairForm (X := X) family 0 1 ((v ∘ u) i) :=
      .inl ⟨isolate 2, Or.inr rfl, by rw [fin_eq, pair_parts]⟩
    have rival := admits_fibres (X := X) (by decide : (0 : Fin 3) ≠ 1) _ form U ⊥
      (.inr first) (.inl rfl) (fun x => x 2) (fun x y h => h 2 (by decide) (by decide)) g
      (fun z => cover (subset_span (Set.mem_range_self z)))
    have upper := rank_le available rival
    rw [finrank_bot] at upper
    unfold table at near
    omega
  · intro price
    obtain ⟨d⟩ := admits_iff_supplied.mp (ranked available (table (X := X) g))
    obtain ⟨U,G,cost,cover⟩ := competitor base g d
    let C : Submodule F (X 0 → X 1 → F) := cylinders U ⊥
    have dim := Submodule.finrank_mono (show W ⊔ C ≤ G ⊔ C from sup_le cover le_sup_right)
    have hw := W.finrank_sup_add_finrank_inf_eq C
    have hg := G.finrank_sup_add_finrank_inf_eq C
    have cap : finrank F (W ⊓ C : Submodule F (X 0 → X 1 → F)) ≤ finrank F U + e := price U
    omega

#check competitor
#print axioms competitor
#check price_iff
#print axioms price_iff
end SliceCore.Block.Rectangular.TwoCuts
