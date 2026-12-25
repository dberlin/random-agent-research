module

public import CornerLocateOrder

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Locate
open Classical Finset Module MvPolynomial Block Block.Joint

variable {K W P E : Type} [Field K] [AddCommGroup W] [Module K W]
  {m n t b : ℕ} {I : Finset (Fin m)}

/-- A normal separator in generic coordinates. The last field is ordinary
row-rank maximality simultaneously on all off-corner regions. -/
structure Certified (G : System (univ : Finset (Fin m)) (Fin n) K t)
    (f : Table (Fin m) (Fin n) K) : Prop where
  kill : KillsProper G f
  supp : ∀ x, f x ≠ 0 → x ∈ pivots G (sorted m n)
  columns : ∃ (d : ℕ) (T : Fin d → Table (Fin m) (Fin n) K), Box.Presents T G.space ∧
    ∀ {I : Finset (Fin m)} (B : Box I (Fin n)), MaxOff B.c (B.rows T)

theorem map_columns {U : Submodule K (Table (Fin m) (Fin n) K)} {d : ℕ}
    (T : Basis (Fin d) K U) (L : Table (Fin m) (Fin n) K →ₗ[K] Table (Fin m) (Fin n) K) :
    Box.Presents (fun i => L (T i).val) (U.map L) := by
  have eq (a : Fin d → K) (x) : L (∑ i, a i • T i : U).val x = ∑ i, L (T i).val x * a i := by
    change L (U.subtype (∑ i, a i • T i)) x = _
    simp [mul_comm]
  intro g
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨T.repr ⟨u,hu⟩,fun x => by rw [← eq,T.sum_repr]⟩
  · rintro ⟨a,ha⟩
    exact ⟨_,(∑ i, a i • T i : U).property,funext fun x => (eq a x).trans (ha x).symm⟩

/-- A common physical basis and normal separators for a finite family of
actual failed membership tests. The added target is a single fully fixed
line in each augmented system, not a fresh generator on each high slice. -/
theorem generic_separators {A : Type} [Finite A] (F : Subfield K) [Infinite F]
    {r : A → ℕ} (G : ∀ a, System (univ : Finset (Fin m)) (Fin n) K (r a))
    (u : A → Table (Fin m) (Fin n) K) (fail : ∀ a, u a ∉ (G a).space) :
    ∃ (x : Parameters m n → K) (P : Sketch (univ : Finset (Fin m)) (Fin n) K),
      (∀ p, x p ∈ F) ∧ P.act univ = axisChange x ∧ Function.Injective (P.act univ) ∧
      ∀ a, ∃ f : Table (Fin m) (Fin n) K,
        Certified ((P.image (G a)).pencil (P.act univ (u a)) (on_univ _)) f ∧
        (∀ v ∈ (P.image (G a)).space, (∑ z, f z * v z) = 0) ∧
        (∑ z, f z * P.act univ (u a) z) = 1 := by
  let U a := ((G a).pencil (u a) (on_univ _)).space
  let T a := Module.finBasis K (U a)
  obtain ⟨x,base,inj,best⟩ := generic_boxes F (D := fun a => Fin (finrank K (U a)))
    (fun a i => (T a i).val)
  obtain ⟨P,act⟩ := basis_sketch x
  rw [← act] at inj
  refine ⟨x,P,base,act,inj,fun a => ?_⟩
  let H := P.image (G a)
  let v := P.act univ (u a)
  let A' := H.pencil v (on_univ _)
  have out : v ∉ H.space := by
    rw [show H.space = (G a).space.map (P.act univ) from (space_image inj (G a)).symm]
    rintro ⟨w,hw,e⟩
    exact fail a (inj e ▸ hw)
  have pencil : A'.space = H.space ⊔ Submodule.span K {v} := pencil_space H v
  have sub : H.space ≤ A'.space := pencil.symm ▸ le_sup_left
  have mem : v ∈ A'.space := by
    rw [pencil]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨f,kill,supp,zero,one⟩ := separator A' (sorted m n) sub (pencil_proper H v) v mem out
  refine ⟨f,⟨kill,supp,_,fun i => axisChange x (T a i).val,?_,(best a).2⟩,zero,one⟩
  have im : (U a).map (axisChange x) = A'.space := by
    rw [← act]
    exact augmented_image inj (G a) (u a)
  rw [← im]
  exact map_columns (T a) _

variable {G : System (univ : Finset (Fin m)) (Fin n) K t} {f : Table (Fin m) (Fin n) K}

/-- For an actual supported fibre strictly below its high sides, the open
family and all its physical nonlocal multipliers exist without any low test
or rank assumption. -/
theorem Certified.lifts (h : Certified G f) (outside : ∃ a, a ∉ I)
    (z : Col I (Fin n)) (size : ∀ i, b ≤ (z i).val + 1)
    (nz : ∃ x, f (combine I x z) ≠ 0)
    (small : ∀ x, f (combine I x z) ≠ 0 → ∀ a : ↥I, (x a).val + 1 < b) (a : Fin n) :
    let B := initialBox I z b
    ∃ q : MvPolynomial (Var B.side) K, q ≠ 0 ∧ ∀ v, eval v q ≠ 0 →
      ∃ (w : ↥B.low → K) (u : Fin t → Table (Fin m) (Fin n) K),
        w ∉ B.localSpace G a LinearMap.id ∧ (∀ j, On (G.D j) (u j)) ∧ ∀ r,
          (∏ i, v ⟨i,r i⟩) • w - ∑ j : Remote G I, B.remote G LinearMap.id j (u j) r ∈
            B.localSpace G a LinearMap.id := by
  intro B
  obtain ⟨_,T,pres,best⟩ := h.columns
  obtain ⟨l,fac⟩ := initial_factor f z small
  obtain ⟨x,hx⟩ := nz
  apply B.locate T pres (best B) outside h.kill h.supp (initial_earlier z size) _ fac a
  exact ⟨⟨x,mem_filter.mpr ⟨mem_univ _,small x hx⟩⟩,by simpa [B,Box.point,initial_corner] using hx⟩

/-- The height bound for the same physical fibre after any admissible low
projection. Only density and low cut ranks remain as test hypotheses. -/
theorem Certified.height [Infinite K] [FiniteDimensional K W] (cert : Certified G f)
    (outside : ∃ a, a ∉ I) (z : Col I (Fin n)) (size : ∀ i, b ≤ (z i).val + 1)
    (nz : ∃ x, f (combine I x z) ≠ 0)
    (small : ∀ x, f (combine I x z) ≠ 0 → ∀ a : ↥I, (x a).val + 1 < b)
    (Q : (↥(initialBox I z b).low → K) →ₗ[K] W) (l : Dual K W)
    (fac : (initialBox I z b).Factors f Q l) (a : Fin n) {h g R : ℕ}
    (order : Fin h ⊕ Fin g ≃ Remote G I) (ns : ∀ i, ¬Box.Splits I (G.D (order (.inr i))))
    (test : W →ₗ[K] MvPolynomial P K) (S : E → W)
    (sp : Submodule.span K (Set.range S) = (initialBox I z b).localSpace G a Q)
    (dense : ∀ w ∉ (initialBox I z b).localSpace G a Q, DenseExtra test S w)
    (rank : ∀ i p, ((initialBox I z b).testCut Q test (G.D (order (.inl i))) p).rank ≤ R) :
    b ≤ h * R + g := by
  obtain ⟨_,T,pres,best⟩ := cert.columns
  obtain ⟨x,hx⟩ := nz
  let B := initialBox I z b
  apply B.height T pres (best B) outside cert.kill cert.supp (initial_earlier z size) _
    fac a size order ns test S sp dense rank
  exact ⟨⟨x,mem_filter.mpr ⟨mem_univ _,small x hx⟩⟩,by simpa [B,Box.point,initial_corner] using hx⟩

#check generic_separators
#print axioms generic_separators
#check Certified.lifts
#print axioms Certified.lifts
#check Certified.height
#print axioms Certified.height
end SliceCore.Corner.Locate
