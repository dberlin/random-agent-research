module

public import JointTwoCuts
public import JointNecessity

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.TwoCuts
open Classical Module Submodule JointKernel

variable {F : Type} [Field F] {X : Fin 3 → Type} {m : ℕ}

/-- The singled-out pair factors are exactly the supplied matrices. The
injection allows spare zero rows, in particular for the empty list. -/
theorem basis_list (z : Fin m ↪ X 2) (v : Fin m → X 0 → X 1 → F) :
    ∃ (g : X 2 → X 0 → X 1 → F) (d : Supplied family (table (X := X) g) m),
      span F (Set.range g) = span F (Set.range v) ∧
      (∀ i, d.pat i = isolate 2) ∧
      ∀ base, Set.range (d.pairs 0 1 base) = Set.range v := by
  let g (t : X 2) := ∑ i, if t = z i then v i else 0
  let f (i : Fin m) (B : Finset (Fin 3)) (x : ∀ j, X j) :=
    if 2 ∈ B then (if x 2 = z i then (1 : F) else 0) else v i (x 0) (x 1)
  have parts : (isolate 2).parts = {{0,1},{2}} := by rw [pair_parts]; decide
  have dep (i : Fin m) (B : Finset (Fin 3)) (hb : B ∈ (isolate 2).parts)
      (x y : ∀ j, X j) (h : ∀ j ∈ B, x j = y j) : f i B x = f i B y := by
    rw [parts, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · simp [f,h 0 (by simp),h 1 (by simp)]
    · simp [f,h 2 (by simp)]
  have eq (x : ∀ i, X i) : table (X := X) g x = ∑ i, ∏ B ∈ (isolate 2).parts, f i B x := by
    simp only [table, g, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    have diff : ({0,1} : Finset (Fin 3)) ≠ {2} := by decide
    by_cases h : x 2 = z i <;> simp [parts,diff,f,h]
  let d : Supplied family (table (X := X) g) m :=
    ⟨fun _ => isolate 2, fun _ => Or.inr rfl, f, dep, eq⟩
  refine ⟨g,d,?_,fun _ => rfl,?_⟩
  · apply le_antisymm <;> apply span_le.mpr
    · rintro _ ⟨t,rfl⟩
      exact Submodule.sum_mem _ fun i _ => by
        split
        · exact subset_span (Set.mem_range_self _)
        · exact zero_mem _
    · rintro _ ⟨i,rfl⟩
      apply subset_span
      refine ⟨z i,?_⟩
      simp [g,z.injective.eq_iff]
  intro base
  have all (i : Fin m) : d.pair 0 1 i := by
    left
    rw [show d.pat i = isolate 2 from rfl, pair_parts,
      show (fun a b : Fin 3 => propDecidable (a = b)) = instDecidableEqFin 3 from Subsingleton.elim _ _]
  have val (i : Subtype (d.pair 0 1)) : d.pairs 0 1 base i = v i.val := by
    funext a b
    change pairGen 0 1 (isolate 2) (f i.val) base a b = _
    have drop : (isolate 2).parts.erase ((Finset.univ.erase 0).erase 1) = {{0,1}} := by
      rw [parts]; decide
    unfold pairGen
    rw [show (fun a b : Fin 3 => propDecidable (a = b)) = instDecidableEqFin 3 from
      Subsingleton.elim _ _, drop, Finset.prod_singleton]
    simp [f]
  exact Set.ext fun t => ⟨fun ⟨i,h⟩ => ⟨i.val,(val i).symm.trans h⟩,
    fun ⟨i,h⟩ => ⟨⟨i,all i⟩,(val _).trans h⟩⟩

/-- No quotient choice with zero singleton kernels can reduce the number
of column tests. This concerns a fixed supplied list, not other optima. -/
theorem strip_tests {A B : Type} [Fintype A] (W : Submodule F (A → B → F))
    (P : Module.End F (A → F)) (Q : Module.End F (B → F))
    (hp : LinearMap.ker P = ⊥) (hq : LinearMap.ker Q = ⊥) (t : ℕ) :
    HasTests (W.map (strip P Q)) 0 t ↔ HasTests W 0 t := by
  have same : strip P Q = compressPair P Q := by
    apply LinearMap.ext
    intro M
    funext i j
    exact (congrFun (colOutput_compressPair P Q (LinearMap.proj j) M) i).symm
  rw [same]
  have ip := LinearMap.ker_eq_bot.mp hp
  have iq := LinearMap.ker_eq_bot.mp hq
  constructor
  · rintro ⟨r,c,det⟩
    have inj : Function.Injective (compressPair P Q) := by
      intro M N h
      funext i j
      refine congrFun (iq (show Q (M i) = Q (N i) from ?_)) j
      funext y
      refine congrFun (ip (show P (fun x => Q (M x) y) = P (fun x => Q (N x) y) from ?_)) i
      rw [← same] at h
      exact funext fun x => congrFun (congrFun h x) y
    exact ⟨_,_,detects_of_compressPair W P Q r c inj.injOn det⟩
  · rintro ⟨r,c,det⟩
    obtain ⟨L,hL⟩ := Q.exists_leftInverse_of_injective hq
    let c' := fun j => (c j).comp L
    have pull (j) : c j = (c' j).comp Q := by
      ext x
      exact congrArg (c j) (DFunLike.congr_fun hL x).symm
    exact ⟨r,c',(restricted_detection W P Q r c r c' det (fun j => Fin.elim0 j)
      pull (fun _ => iq.injOn) (fun _ => ip.injOn)).1⟩

variable [∀ i, Fintype (X i)]

theorem singleton_upper (g : X 2 → X 0 → X 1 → F) :
    rank available (table (X := X) g) ≤ Fintype.card (X 0) := by
  let v : Empty → X 0 → X 1 → F := Empty.elim
  have h := admits_fibres (X := X) (R := family) (by decide : (0 : Fin 3) ≠ 1) v
    (fun i => i.elim) ⊤ ⊥ (.inr first) (.inl rfl) (fun x => x 2)
    (fun x y same => same 2 (by decide) (by decide)) g
    (fun _ => mem_sup_right (mem_sup_left ((mem_iInf _).mpr fun _ => mem_top)))
  have bound := rank_le available h
  rw [Fintype.card_empty, zero_add, finrank_top, finrank_pi, finrank_bot, add_zero] at bound
  exact bound

#check basis_list
#print axioms basis_list
#check strip_tests
#print axioms strip_tests
#check singleton_upper
#print axioms singleton_upper
end SliceCore.Block.Rectangular.TwoCuts
