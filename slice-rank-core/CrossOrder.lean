module

public import CrossBasis
public import CrossOpen

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Cross
open Classical Module Block Block.TensorBasis
variable {K : Type} [Field K] {m n p q : ℕ}

/-- The first component of the order is symmetric in the three levels. -/
def crossWeight (i : Grid m n p) : ℕ := 4^i.1.val + 4^i.2.1.val + 4^i.2.2.val

/-- Taking the range retains the inherited linear order and a finite enumeration. -/
abbrev WeightedKey (m n p : ℕ) :=
  ↥(Set.range fun i : Grid m n p => toLex (crossWeight i, key i))

def weightedKey : Grid m n p ≃ WeightedKey m n p :=
  Equiv.ofInjective _ fun _ _ h => key.injective (congrArg (fun x => (ofLex x).2) h)

private theorem weighted_lt_iff {i j : Grid m n p} :
    weightedKey i < weightedKey j ↔ crossWeight i < crossWeight j ∨
      crossWeight i = crossWeight j ∧ (i.1 < j.1 ∨ i.1 = j.1 ∧
        (i.2.1 < j.2.1 ∨ i.2.1 = j.2.1 ∧ i.2.2 < j.2.2)) := by
  change toLex (crossWeight i,toLex (i.1,toLex i.2)) <
    toLex (crossWeight j,toLex (j.1,toLex j.2)) ↔ _
  simp only [Prod.Lex.toLex_lt_toLex]

theorem weightedKey_lt {i j : Grid m n p} (h : crossWeight i < crossWeight j) :
    weightedKey i < weightedKey j := weighted_lt_iff.mpr (.inl h)

/-- Simultaneously exchange the specified levels along all three axes. -/
def swapLevels (u v t : Grid m n p) : Grid m n p :=
  (Equiv.swap u.1 v.1 t.1,Equiv.swap u.2.1 v.2.1 t.2.1,Equiv.swap u.2.2 v.2.2 t.2.2)

private theorem swap_bound {a b : Fin m} (h : a ≤ b) (i : Fin m) :
    4^(Equiv.swap a b i).val + 4^a.val ≤ 4^i.val + 4^b.val := by
  have le : 4^a.val ≤ 4^b.val := Nat.pow_le_pow_right (by decide) h
  rw [Equiv.swap_apply_def]
  split_ifs with h₁ h₂ <;> subst_vars <;> omega

private theorem swap_smaller {a b i : Fin m} (h : a ≤ b) (lt : i < a) :
    Equiv.swap a b i < b := by
  rw [Equiv.swap_apply_of_ne_of_ne lt.ne (lt.trans_le h).ne]
  exact lt.trans_le h

/-- The increase in weight under a swap is largest at the lower endpoint.
The lexicographic tie-breaker also sends earlier entries to earlier entries. -/
private theorem swap_early {u v t : Grid m n p} (h : u ≤ v)
    (ht : weightedKey t < weightedKey u) : weightedKey (swapLevels u v t) < weightedKey v := by
  have bound : crossWeight (swapLevels u v t) + crossWeight u ≤ crossWeight t + crossWeight v := by
    have x := swap_bound h.1 t.1
    have y := swap_bound h.2.1 t.2.1
    have z := swap_bound h.2.2 t.2.2
    unfold crossWeight swapLevels
    dsimp only
    omega
  rw [weighted_lt_iff] at ht ⊢
  rcases ht with lt | ⟨eq,lex⟩
  · exact .inl (by omega)
  by_cases lt : crossWeight (swapLevels u v t) < crossWeight v
  · exact .inl lt
  refine .inr ⟨by omega,?_⟩
  dsimp only [swapLevels]
  rcases lex with l | ⟨e,l | ⟨d,l⟩⟩
  · exact .inl (swap_smaller h.1 l)
  · exact .inr ⟨by rw [e,Equiv.swap_apply_left],.inl (swap_smaller h.2.1 l)⟩
  · exact .inr ⟨by rw [e,Equiv.swap_apply_left],.inr
      ⟨by rw [d,Equiv.swap_apply_left],swap_smaller h.2.2 l⟩⟩

variable {S U : Submodule K (Grid m n p → K)} {D : Type} [Fintype D]

omit [Fintype D] in
private theorem read_sum (V : Submodule K (Grid m n p → K)) (f : D → Grid m n p) :
    finrank K (V.map (LinearMap.funLeft K K f)) +
      finrank K (V ⊓ (LinearMap.funLeft K K f).ker : Submodule K (Grid m n p → K)) =
        finrank K V := by
  have h := ((LinearMap.funLeft K K f).comp V.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, V.range_subtype, LinearMap.ker_comp,
    ← V.finrank_map_subtype_eq, Submodule.map_comap_eq, V.range_subtype] at h
  exact h

private theorem raw_swap (best : Best U) (u v : Grid m n p) (f : D → Grid m n p) :
    finrank K (U.map (LinearMap.funLeft K K (swapLevels u v ∘ f))) =
      finrank K (U.map (LinearMap.funLeft K K f)) := by
  have le (g : D → Grid m n p) :
      finrank K (U.map (LinearMap.funLeft K K (swapLevels u v ∘ g))) ≤
        finrank K (U.map (LinearMap.funLeft K K g)) :=
    best D g (LinearMap.funLeft K K (Equiv.swap u.1 v.1))
      (LinearMap.funLeft K K (Equiv.swap u.2.1 v.2.1))
      (LinearMap.funLeft K K (Equiv.swap u.2.2 v.2.2))
  have rev := le (swapLevels u v ∘ f)
  have inv : swapLevels u v ∘ (swapLevels u v ∘ f) = f := by
    funext d
    simp [swapLevels]
  rw [inv] at rev
  exact le_antisymm (le f) rev

private theorem swap_keep {a : ℕ} (k : Fin a ↪o Fin m) (u v i : Fin a) :
    Equiv.swap (k u) (k v) (k i) = k (Equiv.swap u v i) := by
  simp only [Equiv.swap_apply_def,k.injective.eq_iff,apply_ite k]

/-- Every list of quotient readings has invariant rank. Adjoin the discarded
slab before swapping raw rows; its zero condition is invariant, so the
resulting two kernels can be compared inside the same corrected system. -/
theorem quotient_swap_rank (H : Presentation S U q) (sub : S ≤ U) (best : Best U)
    (A : AxisCut H.X) (B : AxisCut H.Y) (C : AxisCut H.Z)
    (u v : Grid A.size B.size C.size) (f : D → Grid A.size B.size C.size) :
    finrank K ((U.map (tripleMap A.out B.out C.out)).map
      (LinearMap.funLeft K K (swapLevels u v ∘ f))) =
    finrank K ((U.map (tripleMap A.out B.out C.out)).map (LinearMap.funLeft K K f)) := by
  let k (i : Grid A.size B.size C.size) : Grid m n p := (A.keep i.1,B.keep i.2.1,C.keep i.2.2)
  let τ := swapLevels (k u) (k v)
  have commute (i) : τ (k i) = k (swapLevels u v i) := by
    simp only [τ,k,swapLevels,swap_keep]
  have inv (i) : τ (τ i) = i := by simp [τ,swapLevels]
  let P (t : Grid m n p) := ¬ (t.1 ∈ Set.range A.keep ∧ t.2.1 ∈ Set.range B.keep ∧
    t.2.2 ∈ Set.range C.keep)
  have off (i) (hi : P i) : P (τ i) := by
    rintro ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩
    have eq : k (x,y,z) = τ i := by simp only [k,hx,hy,hz]
    have e := commute (x,y,z)
    rw [eq,inv] at e
    apply hi
    rw [e]
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩⟩
  let a : Subtype P ⊕ D → Grid m n p := Sum.elim Subtype.val (k ∘ f)
  let V := U.map (tripleMap A.out B.out C.out)
  let E := tripleMap A.ext B.ext C.ext
  let W := V.map E
  have ker (σ : Grid m n p → Grid m n p) (fix : ∀ i, P i → P (σ i))
      (undo : ∀ i, σ (σ i) = i) :
      U ⊓ (LinearMap.funLeft K K (σ ∘ a)).ker =
        W ⊓ (LinearMap.funLeft K K (σ ∘ k ∘ f)).ker := by
    ext T
    simp only [Submodule.mem_inf,LinearMap.mem_ker]
    rw [show T ∈ W ↔ T ∈ U ∧ ∀ t, P t → T t = 0 from mem_corrected H A B C sub T]
    constructor
    · rintro ⟨hT,hz⟩
      refine ⟨⟨hT,fun i hi => ?_⟩,funext fun d => congrFun hz (.inr d)⟩
      have e : T (σ (σ i)) = 0 := congrFun hz (.inl ⟨_,fix i hi⟩)
      rwa [undo] at e
    · rintro ⟨⟨hT,hp⟩,hz⟩
      refine ⟨hT,funext ?_⟩
      rintro (i | d)
      · exact hp _ (fix _ i.property)
      · exact congrFun hz d
  have u₁ := read_sum U (τ ∘ a)
  have u₀ := read_sum U a
  have w₁ := read_sum W (τ ∘ k ∘ f)
  have w₀ := read_sum W (k ∘ f)
  have k₀ : U ⊓ (LinearMap.funLeft K K a).ker = W ⊓ (LinearMap.funLeft K K (k ∘ f)).ker :=
    ker id (fun _ h => h) (fun _ => rfl)
  rw [k₀] at u₀
  rw [ker τ off inv,show finrank K (U.map (LinearMap.funLeft K K (τ ∘ a))) =
    finrank K (U.map (LinearMap.funLeft K K a)) from raw_swap best _ _ a] at u₁
  have eq : finrank K (W.map (LinearMap.funLeft K K (τ ∘ k ∘ f))) =
      finrank K (W.map (LinearMap.funLeft K K (k ∘ f))) := by omega
  have read (g : D → Grid A.size B.size C.size) :
      W.map (LinearMap.funLeft K K (k ∘ g)) = V.map (LinearMap.funLeft K K g) := by
    unfold W
    rw [← Submodule.map_comp]
    congr 1
    exact LinearMap.ext fun T => funext fun d => tripleMap_ext_keep A B C T _ _ _
  rw [show τ ∘ k ∘ f = k ∘ swapLevels u v ∘ f from funext fun d => commute (f d),
    read,read] at eq
  exact eq

omit [Fintype D] in
private theorem read_jump (V : Submodule K (Grid m n p → K)) (f : D → Grid m n p)
    (i : Grid m n p) :
    finrank K (V.map (LinearMap.funLeft K K f)) <
      finrank K (V.map (LinearMap.funLeft K K (fun d : Option D => d.elim i f))) ↔
    ∃ T ∈ V, T i ≠ 0 ∧ ∀ d, T (f d) = 0 := by
  let g : Option D → Grid m n p := fun d => d.elim i f
  let L := LinearMap.funLeft K K f
  let R := LinearMap.funLeft K K g
  have left := read_sum V f
  have right := read_sum V g
  have sub : V ⊓ R.ker ≤ V ⊓ L.ker := by
    rintro T ⟨hT,hz⟩
    change R T = 0 at hz
    exact ⟨hT,LinearMap.mem_ker.mpr (funext fun d => congrFun hz (some d))⟩
  change finrank K (V.map L) < finrank K (V.map R) ↔ _
  constructor
  · intro h
    by_contra! bad
    have rev : V ⊓ L.ker ≤ V ⊓ R.ker := by
      rintro T ⟨hT,hz⟩
      change L T = 0 at hz
      refine ⟨hT,LinearMap.mem_ker.mpr (funext ?_)⟩
      rintro (_ | d)
      · change T i = 0
        by_contra hn
        obtain ⟨d,hd⟩ := bad T hT hn
        exact hd (congrFun hz d)
      · exact congrFun hz d
    have := Submodule.finrank_mono rev
    unfold L R at *
    omega
  · rintro ⟨T,hT,hit,hz⟩
    have strict : V ⊓ R.ker < V ⊓ L.ker := by
      refine lt_of_le_not_ge sub fun h => ?_
      have e := (h (show T ∈ V ⊓ L.ker from ⟨hT,LinearMap.mem_ker.mpr (funext hz)⟩)).2
      exact hit (congrFun (LinearMap.mem_ker.mp e) none)
    have := Submodule.finrank_lt_finrank_of_lt strict
    unfold L R at *
    omega

/-- The quotient has downward-closed leading entries for the weighted order. -/
theorem lower_leads (H : Presentation S U q) (sub : S ≤ U) (best : Best U)
    (A : AxisCut H.X) (B : AxisCut H.Y) (C : AxisCut H.Z) :
    IsLowerSet (Leads weightedKey (U.map (tripleMap A.out B.out C.out))) := by
  intro v u le pivot
  let V := U.map (tripleMap A.out B.out C.out)
  let I := WeightedKey A.size B.size C.size
  let f : {j : I // j < weightedKey u} → Grid A.size B.size C.size :=
    fun j => weightedKey.symm j.val
  let τ := swapLevels u v
  have at_u : τ u = v := by simp [τ,swapLevels]
  obtain ⟨T,hit,hz⟩ := mem_probePivots.mp pivot
  change T.val (weightedKey.symm (weightedKey v)) ≠ 0 at hit
  rw [Equiv.symm_apply_apply] at hit
  have jump := (read_jump V (τ ∘ f) (τ u)).mpr (by
    refine ⟨T.val,T.property,by rwa [at_u],fun d => ?_⟩
    have earlier : weightedKey (f d) < weightedKey u := by
      simpa only [f,Equiv.apply_symm_apply] using d.property
    have zero := hz _ (swap_early le earlier)
    change T.val (weightedKey.symm (weightedKey (τ (f d)))) = 0 at zero
    rwa [Equiv.symm_apply_apply] at zero)
  let g : Option {j : I // j < weightedKey u} → Grid A.size B.size C.size := fun d => d.elim u f
  have eq : (fun d : Option {j : I // j < weightedKey u} => d.elim (τ u) (τ ∘ f)) =
      τ ∘ g := by funext d; cases d <;> rfl
  rw [eq] at jump
  have ranks := fun {D : Type} [Fintype D] (a : D → Grid A.size B.size C.size) =>
    quotient_swap_rank H sub best A B C u v a
  unfold V τ at jump
  rw [ranks f,ranks g] at jump
  obtain ⟨W,hW,hw,zero⟩ := (read_jump V f u).mp jump
  refine mem_probePivots.mpr ⟨⟨W,hW⟩,?_,fun j hj => zero ⟨j,hj⟩⟩
  change W (weightedKey.symm (weightedKey u)) ≠ 0
  rwa [Equiv.symm_apply_apply]

#check weightedKey
#print axioms weightedKey
#check quotient_swap_rank
#print axioms quotient_swap_rank
#check weightedKey_lt
#print axioms weightedKey_lt
#check lower_leads
#print axioms lower_leads
end SliceCore.Corner.Cross
