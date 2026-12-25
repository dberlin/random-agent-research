module
public import LinkedFirstStep
public import OrbitRowsTransport
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Linked
open Classical Finset PrimaryBuild
variable {I P F K : Type} {X Y Z : I → Type} {A J : Finset I} {d : I} {n l : ℕ}
    [Fintype I] [Field F] [Fintype K]

/-- Exactness on the span of the primary basis, without any claim about
mixed-sector coordinates or the rest of the ambient kernel. -/
theorem exact_on_span {R : P → (∀ i, X i) → F} {s : P} {c : K → Cut I}
    {g : K → (∀ i, X i) → F} {φ : ((∀ i, X i) → F) →ₗ[F] F}
    (other : ∀ p, p ≠ s → Gen c g (R p)) (kill : ∀ u, Free c u → φ (eval g u) = 0)
    (one : φ (R s) = 1) {f : (∀ i, X i) → F} (hf : f ∈ Submodule.span F (Set.range R)) :
    Gen c g f ↔ φ f = 0 := by
  refine ⟨fun ⟨u,du,h⟩ => h.symm ▸ kill u du,fun zero => ?_⟩
  let M := OrbitRows.generated (fun k => (c k).fixed) g
  let L : ((∀ i, X i) → F) →ₗ[F] ((∀ i, X i) → F) := LinearMap.id - φ.smulRight (R s)
  have le : Submodule.span F (Set.range R) ≤ M.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    change R p - φ (R p) • R s ∈ M
    by_cases h : p = s
    · simp [h,one]
    · have gen := other p h
      obtain ⟨u,du,eq⟩ := other p h
      have z : φ (R p) = 0 := by rw [eq,kill _ du]
      rw [z,zero_smul,sub_zero]; exact gen
  have mem : f - φ f • R s ∈ M := le hf
  rw [zero,zero_smul,sub_zero] at mem; exact mem

variable [∀ i, Nonempty (Y i)] [∀ i, Nonempty (Z i)]

/-- Before any batches are used, the link realizes precisely the kernel on
the two pure sectors. The empty batch type records the stage before D. -/
theorem pure_link {R : P → (∀ i, Y i) → F} {s : P} {c : Fin n → Cut I} {b : Fin l → Cut I}
    {g : Fin n → (∀ i, Y i) → F} {h : Fin l → (∀ i, Z i) → F}
    {φ : ((∀ i, Y i) → F) →ₗ[F] F} {ψ : ((∀ i, Z i) → F) →ₗ[F] F}
    {normal : (∀ i, Z i) → F} {e : ∀ i, Y i → X i} {a : ∀ i, Z i → X i}
    (hd : d ∉ A) (ne : A.Nonempty) (ie : ∀ i ∈ A, Function.Injective (e i))
    (ia : ∀ i ∈ A, Function.Injective (a i)) (sep : ∀ i ∈ A, ∀ y w, e i y ≠ a i w)
    (same : ∀ i, i ∉ A → ∀ y w, e i y = a i w) (z : X d)
    (ec : ∀ k, (c k).fixed ⊆ A) (eb : ∀ k, (b k).fixed ⊆ A)
    (dg : Fixed c g) (dh : Fixed b h) (kg : ∀ u, Free c u → φ (eval g u) = 0)
    (kh : ∀ u, Free b u → ψ (eval h u) = 0) (other : ∀ p, p ≠ s → Gen c g (R p))
    (ker : ∀ v, Dep A v → ψ v = 0 → Gen b h v)
    (dr : Dep A (R s)) (one : φ (R s) = 1) (dn : Dep A normal) (hn : ψ normal = 1)
    {u : (∀ i, Y i) → F} {v : (∀ i, Z i) → F} (du : Dep A u) (dv : Dep A v)
    (hu : u ∈ Submodule.span F (Set.range R)) :
    let C : Cut I := ⟨A,ne,d,hd⟩
    let L := Sum.elim c (Sum.elim b (Sum.elim (fun _ : Unit => C) (fun _ : Empty => C)))
    let G := Sum.elim (copied e c g) (Sum.elim (copied a b h)
      (Sum.elim (fun _ : Unit => link e a A (R s) normal) (fun _ : Empty => 0)))
    Gen L G (copy e A u + copy a A v) ↔ φ u + ψ v = 0 := by
  intro C L G
  constructor
  · rintro ⟨m,dm,eq⟩
    have kill : detect e a z φ ψ (R s) (eval G m) = 0 :=
      kill_all hd ie ia sep same ne z dr dn hn ec eb dg dh kg kh
        (B := fun _ : Empty => 0) (fun i => i.elim) (C := C) (D := C) rfl _ dm
    have left : restrictAt e z (copy e A u + copy a A v) = u := by
      funext y
      change copy e A u (viewAt e z y) + copy a A v (viewAt e z y) = u y
      rw [on_copy hd ie z du,off_copy hd (fun i hi w t => (sep i hi t w).symm) z (Subset.refl A) ne,add_zero]
    have right : restrictAt a z (copy e A u + copy a A v) = v := by
      funext y
      change copy e A u (viewAt a z y) + copy a A v (viewAt a z y) = v y
      rw [off_copy hd sep z (Subset.refl A) ne,on_copy hd ia z dv,zero_add]
    rwa [← eq,detect_apply,left,right,one,one_mul] at kill
  · intro zero
    let t := φ u
    have old : Gen c g (u - t • R s) := by
      apply (exact_on_span other kg one (Submodule.sub_mem _ hu
        (Submodule.smul_mem _ t (Submodule.subset_span ⟨s,rfl⟩)))).mpr
      rw [map_sub,map_smul,one,smul_eq_mul,mul_one,sub_self]
    have aux : Gen b h (v + t • normal) := by
      apply ker
      · intro p q same'
        simp only [Pi.add_apply,Pi.smul_apply,dv _ _ same',dn _ _ same']
      · rw [map_add,map_smul,hn,smul_eq_mul,mul_one,add_comm]; exact zero
    have old' : Gen L G (copy e A (u - t • R s)) := by
      have w := old.lift hd ec e (fun _ => 1)
      simp only [mul_one] at w
      exact w.left _ _
    have aux' : Gen L G (copy a A (v + t • normal)) := by
      have w := aux.lift hd eb a (fun _ => 1)
      simp only [mul_one] at w
      exact (w.left _ _).right _ _
    have bridge : Gen L G (fun x => link e a A (R s) normal x * t) :=
      Gen.single (c := L) (g := G) (.inr (.inr (.inl ()))) (f := fun _ => t) (fun _ _ _ => rfl)
    convert (old'.add aux').add bridge using 1
    funext x
    simp only [Pi.add_apply,link,copy,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    split_ifs <;> ring

#check pure_link
#print axioms pure_link
#check exact_on_span
#print axioms exact_on_span
end SliceCore.Block.Joint.TwoList.Linked
