module

public import TripleError
public import CornerLocateOpen

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Cross
open Classical Module Block Block.TensorBasis Locate

variable {K : Type} [Field K] {m n p q : ℕ}

def restrict (s : Finset (Grid m n p)) : (Grid m n p → K) →ₗ[K] (↥s → K) :=
  LinearMap.funLeft K K Subtype.val

/-- The raw augmented system maximizes each physical entry rank under further
changes on the last axis. -/
def RawMax (U : Submodule K (Grid m n p → K)) : Prop :=
  ∀ (s : Finset (Grid m n p)) (M : Module.End K (Fin p → K)),
    finrank K (U.map ((restrict s).comp (tripleMap .id .id M))) ≤
      finrank K (U.map (restrict s))

private theorem rank_sum {E F : Type} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [AddCommGroup F] [Module K F]
    (V : Submodule K E) (L : E →ₗ[K] F) :
    finrank K (V.map L) + finrank K (V ⊓ L.ker : Submodule K E) = finrank K V := by
  have h := (L.comp V.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, V.range_subtype, LinearMap.ker_comp,
    ← V.finrank_map_subtype_eq, Submodule.map_comap_eq, V.range_subtype] at h
  exact h

variable {S U : Submodule K (Grid m n p → K)}

/-- Adjoin a fixed set of slab entries to the requested entries. The kernels
of these two combined readings are exactly the kernels on the slab-zero part. -/
private theorem max_read (best : RawMax U) (V : Submodule K (Grid m n p → K))
    (P : Grid m n p → Prop) (mem : ∀ T, T ∈ V ↔ T ∈ U ∧ ∀ t, P t → T t = 0)
    {R : Type} [Fintype R] (a : R → Grid m n p) (M : Module.End K (Fin p → K))
    (fixed : ∀ T, (∀ t, P t → tripleMap .id .id M T t = 0) ↔ (∀ t, P t → T t = 0)) :
    finrank K (V.map ((LinearMap.funLeft K K a).comp (tripleMap .id .id M))) ≤
      finrank K (V.map (LinearMap.funLeft K K a)) := by
  let s := Finset.univ.filter fun t => P t ∨ t ∈ Set.range a
  let L := LinearMap.funLeft K K a
  have ker (F : Module.End K (Grid m n p → K))
      (h : ∀ T, (∀ t, P t → F T t = 0) ↔ (∀ t, P t → T t = 0)) :
      U ⊓ ((restrict s).comp F).ker = V ⊓ (L.comp F).ker := by
    ext T
    simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.comp_apply, mem]
    constructor
    · rintro ⟨hu, hz⟩
      have z (t) (ht : P t ∨ t ∈ Set.range a) : F T t = 0 :=
        congrFun hz ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
      exact ⟨⟨hu,(h T).mp fun t ht => z t (.inl ht)⟩,
        funext fun r => z _ (.inr ⟨r,rfl⟩)⟩
    · rintro ⟨⟨hu,hp⟩,ha⟩
      refine ⟨hu,funext fun t => ?_⟩
      rcases (Finset.mem_filter.mp t.property).2 with ht | ⟨r,hr⟩
      · exact (h T).mpr hp t.val ht
      change F T t.val = 0
      rw [← hr]
      exact congrFun ha r
  let G := tripleMap (m := m) (n := n) .id .id M
  have u₁ := rank_sum U ((restrict s).comp G)
  have u₀ := rank_sum U (restrict s)
  have v₁ := rank_sum V (L.comp G)
  have v₀ := rank_sum V L
  have k₀ : U ⊓ (restrict s).ker = V ⊓ L.ker := ker .id (fun _ => Iff.rfl)
  rw [k₀] at u₀
  rw [ker G fixed] at u₁
  have le : finrank K (U.map ((restrict s).comp G)) ≤ finrank K (U.map (restrict s)) := best s M
  change finrank K (V.map (L.comp G)) ≤ finrank K (V.map L)
  omega

section
variable (H : Presentation S U q) (A : AxisCut H.X) (B : AxisCut H.Y) (C : AxisCut H.Z)

private def slab (t : Grid m n p) : Prop :=
  ¬ (t.1 ∈ Set.range A.keep ∧ t.2.1 ∈ Set.range B.keep ∧ t.2.2 ∈ Set.range C.keep)

/-- The corrected system is the part of the original system vanishing on the
three discarded slabs, even when the kept coordinates are not consecutive. -/
theorem mem_corrected (sub : S ≤ U) (T : Grid m n p → K) :
    T ∈ (U.map (tripleMap A.out B.out C.out)).map (tripleMap A.ext B.ext C.ext) ↔
      T ∈ U ∧ ∀ t, ¬ (t.1 ∈ Set.range A.keep ∧ t.2.1 ∈ Set.range B.keep ∧
        t.2.2 ∈ Set.range C.keep) → T t = 0 := by
  constructor
  · rintro ⟨_,⟨T,hT,rfl⟩,rfl⟩
    refine ⟨?_,tripleMap_ext_off A B C _⟩
    simpa only [sub_sub_cancel] using U.sub_mem hT (sub (H.correction A B C T))
  · rintro ⟨hT,hz⟩
    let f : Grid A.size B.size C.size → K := fun t => T (A.keep t.1,B.keep t.2.1,C.keep t.2.2)
    have e : tripleMap A.ext B.ext C.ext f = T := by
      funext t
      by_cases ht : slab H A B C t
      · exact (tripleMap_ext_off A B C f t ht).trans (hz t ht).symm
      unfold slab at ht
      obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩ := not_not.mp ht
      have et : t = (A.keep i,B.keep j,C.keep k) := by rw [hi,hj,hk]
      rw [et]
      exact tripleMap_ext_keep A B C f i j k
    exact ⟨f,⟨T,hT,by rw [← e,tripleMap_out_ext]⟩,e⟩

variable {R : Type} [Fintype R]

/-- Mix only the indicated kept coordinates and leave the rest alone. -/
private theorem lift_rows (k : R ↪ Fin C.size) (D : Matrix R R K)
    (inj : Function.Injective D.mulVecLin) :
    ∃ M : Module.End K (Fin p → K),
      (∀ v r, M v (C.keep (k r)) = D.mulVec (fun s => v (C.keep (k s))) r) ∧
      ∀ T, (∀ t, slab H A B C t → tripleMap .id .id M T t = 0) ↔
        ∀ t, slab H A B C t → T t = 0 := by
  let e (r : R) := C.keep (k r)
  have he : Function.Injective e := C.keep.injective.comp k.injective
  let row (r : R) := (LinearMap.proj r).comp (D.mulVecLin.comp (LinearMap.funLeft K K e))
  let M : Module.End K (Fin p → K) := LinearMap.pi (Function.extend e row LinearMap.proj)
  have at_e (v : Fin p → K) (r : R) : M v (e r) = D.mulVec (fun s => v (e s)) r := by
    rw [show M v (e r) = Function.extend e row LinearMap.proj (e r) v from rfl,
      he.extend_apply]
    rfl
  have away (v : Fin p → K) (u : Fin p) (hu : u ∉ Set.range e) : M v u = v u := by
    rw [show M v u = Function.extend e row LinearMap.proj u v from rfl,
      Function.extend_apply' _ _ _ hu]
    rfl
  refine ⟨M,at_e,fun T => ?_⟩
  have all (t) (ht : slab H A B C t) (h : t.2.2 ∈ Set.range e) (u : Fin p) :
      slab H A B C (t.1,t.2.1,u) := by
    obtain ⟨r,hr⟩ := h
    exact fun a => ht ⟨a.1,a.2.1,k r,hr⟩
  constructor
  · intro hz t ht
    let v := fun u => T (t.1,t.2.1,u)
    by_cases h : t.2.2 ∈ Set.range e
    · have zero : M v = 0 := funext fun u => hz _ (all t ht h u)
      have h' : (fun s => v (e s)) = 0 := by
        apply inj
        rw [map_zero]
        exact funext fun r => (at_e v r).symm.trans (congrFun zero (e r))
      obtain ⟨r,hr⟩ := h
      change v t.2.2 = 0
      rw [← hr]
      exact congrFun h' r
    exact (away v _ h).symm.trans (hz t ht)
  · intro hz t ht
    let v := fun u => T (t.1,t.2.1,u)
    change M v t.2.2 = 0
    by_cases h : t.2.2 ∈ Set.range e
    · have zero : v = 0 := funext fun u => hz _ (all t ht h u)
      rw [zero,map_zero,Pi.zero_apply]
    exact (away v _ h).trans (hz t ht)
end

variable {D R L X Y : Type} [Fintype D] [Fintype R] [Fintype L] [Fintype X] [Fintype Y]

private def mixed (c : R) (T : D → R → L → K) (N : Matrix R R K) :
    Matrix ({r : R // r ≠ c} × L) D K :=
  Matrix.of fun t d => N.mulVec (fun r => T d r t.2) t.1.val

open MvPolynomial in
/-- A singular mixture cannot do better than every invertible one: maximize
the physical rank and the rank of the mixing matrix simultaneously. -/
private theorem nonsingular [Infinite K] (c : R) (T : D → R → L → K) (N : Matrix R R K) :
    ∃ W : Matrix R R K, Function.Injective W.mulVecLin ∧
      (mixed c T N).rank ≤ (mixed c T W).rank := by
  let _ : Infinite (⊤ : Subfield K) := Infinite.of_injective
    (fun x : K => (⟨x,by simp⟩ : (⊤ : Subfield K))) (fun _ _ h => congrArg Subtype.val h)
  let I : Bool → Type
    | true => R
    | false => {r : R // r ≠ c} × L
  let J : Bool → Type
    | true => R
    | false => D
  let _ : ∀ b, Fintype (I b) := fun b => by cases b <;> simp only [I] <;> infer_instance
  let _ : ∀ b, Fintype (J b) := fun b => by cases b <;> simp only [J] <;> infer_instance
  let P : ∀ b, Matrix (I b) (J b) (MvPolynomial (R × R) K)
    | true => Matrix.of fun (r s : R) => MvPolynomial.X (r,s)
    | false => Matrix.of fun (t : {r : R // r ≠ c} × L) (d : D) =>
        ∑ s, MvPolynomial.X (t.1.val,s) * C (T d s t.2)
  obtain ⟨x,h⟩ := generic_grid (⊤ : Subfield K) P
  let W : Matrix R R K := Matrix.of fun r s => x (r,s)
  have test (A : Matrix R R K) :
      (P false).map (eval fun i => A i.1 i.2) = mixed c T A := by
    ext t d
    simp [P,mixed,Matrix.mulVec,dotProduct]
  refine ⟨W,?_,?_⟩
  · have le : (1 : Matrix R R K).rank ≤ W.rank := by
      have eq (A : Matrix R R K) : (P true).map (eval fun i => A i.1 i.2) = A := by
        ext r s; simp [P]
      rw [← eq 1,← eq W]
      exact h true _
    rw [Matrix.rank_one] at le
    apply LinearMap.injective_iff_surjective.mpr
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi]
    exact le_antisymm (Matrix.rank_le_card_width W) le
  rw [← test N,← test W]
  exact h false _

private theorem read_rank {a b d : ℕ}
    (T : D → Grid a b d → K) (V : Submodule K (Grid a b d → K))
    (span : Submodule.span K (Set.range T) = V)
    {E : Type} (F : (Grid a b d → K) →ₗ[K] (E → K)) (N : Matrix E D K)
    (eq : ∀ e j, F (T j) e = N e j) :
    finrank K (V.map F) = N.rank := by
  rw [← span,Submodule.map_span,← Set.range_comp,N.rank_eq_finrank_span_cols]
  have h : F ∘ T = N.col := funext fun j => funext fun e => eq e j
  rw [h]

/-- The quotient off-corner rank is maximal for arbitrary low readings and
any list of distinct kept high levels. Initial segments are a special case. -/
theorem maxOff_quotient [Infinite K] {z : ℕ} (H : Presentation S U q)
    (sub : S ≤ U) (best : RawMax U) (A : AxisCut H.X) (B : AxisCut H.Y) (C : AxisCut H.Z)
    (i : X → Fin A.size) (j : Y → Fin B.size) (k : Fin z ↪ Fin C.size)
    (c : Rect (fun _ : Unit => z)) (T : D → Grid A.size B.size C.size → K)
    (span : Submodule.span K (Set.range T) = U.map (tripleMap A.out B.out C.out)) :
    MaxOff c (fun d r (l : X × Y) => T d (i l.1,j l.2,k (r ()))) := by
  intro N
  let R := Rect (fun _ : Unit => z)
  let e : R ↪ Fin C.size := (Equiv.funUnique Unit (Fin z)).toEmbedding.trans k
  let Q (d : D) (r : R) (l : X × Y) := T d (i l.1,j l.2,e r)
  obtain ⟨W,hinj,le⟩ := nonsingular c Q (act N)
  have off : offRows c Q N = mixed c Q (act N) := by
    ext t d
    unfold offRows mixed
    simp only [Matrix.of_apply,Matrix.mulVec,dotProduct]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  change (offRows c Q N).rank ≤ (entries c Q).rank
  rw [off]
  refine le.trans ?_
  obtain ⟨M,hM,hfix⟩ := lift_rows H A B C e W hinj
  let a (t : {r : R // r ≠ c} × X × Y) : Grid m n p :=
    (A.keep (i t.2.1),B.keep (j t.2.2),C.keep (e t.1.val))
  let E := tripleMap A.ext B.ext C.ext
  let G := tripleMap (m := m) (n := n) .id .id M
  let L := LinearMap.funLeft K K a
  let V := U.map (tripleMap A.out B.out C.out)
  have bound := max_read best (V.map E) (slab H A B C) (mem_corrected H A B C sub) a M hfix
  change finrank K ((V.map E).map (L.comp G)) ≤ finrank K ((V.map E).map L) at bound
  rw [← Submodule.map_comp E (L.comp G),← Submodule.map_comp E L] at bound
  have left : finrank K (V.map ((L.comp G).comp E)) = (mixed c Q W).rank := by
    apply read_rank T V span
    intro t d
    change M (fun u => E (T d) (A.keep (i t.2.1),B.keep (j t.2.2),u))
      (C.keep (e t.1.val)) = _
    rw [hM]
    simp only [E,tripleMap_ext_keep]
    rfl
  have right : finrank K (V.map (L.comp E)) = (entries c Q).rank := by
    apply read_rank T V span
    exact fun t d => tripleMap_ext_keep A B C (T d) _ _ _
  rw [left,right] at bound
  exact bound

#check mem_corrected
#print axioms mem_corrected
#check maxOff_quotient
#print axioms maxOff_quotient
end SliceCore.Corner.Cross
