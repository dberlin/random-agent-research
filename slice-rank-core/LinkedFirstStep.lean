module
public import PrimaryStepInduction
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Linked
open Classical Finset PrimaryBuild

variable {I P F K : Type} {X Y Z : I → Type} {A J : Finset I} {d : I} {n l t r : ℕ}
  {c : Fin n → Cut I} {b : Fin l → Cut I} [Fintype I] [Field F] [Fintype K]

/-- The primary rows need not be point masses. Normalize each separating form
at its own row; its kernel on their span is exactly the generated part. -/
def PrimaryOn (A : Finset I) (F : Type) [Field F] (c : Fin n → Cut I)
    (R : P → (∀ i, X i) → F) :=
  (∀ s, Dep A (R s)) ∧ ∀ s, ∃ (g : Fin n → (∀ i, X i) → F) (φ : ((∀ i, X i) → F) →ₗ[F] F),
    Fixed c g ∧ (∀ u, u ≠ s → Gen c g (R u)) ∧
    (∀ u, Free c u → φ (eval g u) = 0) ∧ φ (R s) = 1

theorem gen_number {L : K → Cut I} {g : K → (∀ i, X i) → F} {f : (∀ i, X i) → F}
    (size : Fintype.card K = n) (h : Gen L g f) :
    Gen (number L size) (g ∘ (Fintype.equivFinOfCardEq size).symm) f := by
  obtain ⟨u,du,rfl⟩ := h
  refine ⟨u ∘ (Fintype.equivFinOfCardEq size).symm,fun _ => du _,?_⟩
  funext x
  exact Fintype.sum_equiv (Fintype.equivFinOfCardEq size) _ _ fun i => by simp

theorem kill_number {L : K → Cut I} {g : K → (∀ i, X i) → F} {φ : ((∀ i, X i) → F) →ₗ[F] F}
    (size : Fintype.card K = n) (h : ∀ u, Free L u → φ (eval g u) = 0)
    (u) (du : Free (number L size) u) : φ (eval (g ∘ (Fintype.equivFinOfCardEq size).symm) u) = 0 := by
  let e := Fintype.equivFinOfCardEq size
  have eq : eval (g ∘ e.symm) u = eval g (u ∘ e) := by
    funext x
    exact Fintype.sum_equiv e.symm _ _ fun i => by simp
  rw [eq]; apply h
  intro k; simpa [number,e] using du (e k)

variable [∀ i, Nonempty (Y i)] [∀ i, Nonempty (Z i)]

def rows (A : Finset I) (R : P → (∀ i, Y i) → F) (e : ∀ i, Y i → X i)
    (letter : Fin (t*r+1) ↪ X d) (p : P × Fin (t*r+1)) (x : ∀ i, X i) :=
  copy e A (R p.1) x * (if x d = letter p.2 then 1 else 0)

theorem span_step {R : P → (∀ i, Y i) → F} {e : ∀ i, Y i → X i}
    (ie : ∀ i ∈ A, Function.Injective (e i)) (letter : Fin (t*r+1) ↪ X d)
    {y : ∀ i, Y i} (hy : point A F y ∈ Submodule.span F (Set.range R))
    {x : ∀ i, X i} (hx : ∀ i ∈ A, x i = e i (y i)) {z : Fin (t*r+1)} (hz : x d = letter z) :
    point (insert d A) F x ∈ Submodule.span F (Set.range (rows A R e letter)) := by
  let L : ((∀ i, Y i) → F) →ₗ[F] ((∀ i, X i) → F) := {
    toFun := fun f v => copy e A f v * (if v d = letter z then 1 else 0)
    map_add' := by
      intros; funext; simp only [Pi.add_apply,copy]; split <;> simp only [add_mul,zero_mul,add_zero]
    map_smul' := by
      intros; funext; simp only [Pi.smul_apply,smul_eq_mul,copy,RingHom.id_apply]
      split <;> simp only [mul_assoc,zero_mul,mul_zero] }
  rw [point_copy ie hx,hz]
  exact (show Submodule.span F (Set.range R) ≤
      (Submodule.span F (Set.range (rows A R e letter))).comap L by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact Submodule.subset_span ⟨(p,z),rfl⟩) hy

/-- The same fixed list with just the full-prefix link replaced generates all
rows. The separator vanishes on every table zero on the two sector views. -/
def LinkedOn (A : Finset I) (R : P → (∀ i, Y i) → F) (e : ∀ i, Y i → X i)
    (a : ∀ i, Z i → X i) (letter : Fin (t*r+1) ↪ X d) (L : Fin n → Cut I) :=
  ∀ s : P × Fin (t*r+1), ∃ (g h : Fin n → (∀ i, X i) → F) (φ : ((∀ i, X i) → F) →ₗ[F] F),
    Fixed L g ∧ (∀ p, p ≠ s → Gen L g (rows A R e letter p)) ∧
    (∀ u, Free L u → φ (eval g u) = 0) ∧ φ (rows A R e letter s) = 1 ∧
    (∀ f, restrictAt e (letter s.2) f = 0 → restrictAt a (letter s.2) f = 0 → φ f = 0) ∧
    Fixed L h ∧ (∀ p, Gen L h (rows A R e letter p)) ∧
    ∃ j normal, (L j).fixed = A ∧ g j = link e a A (R s.1) normal ∧
      h j = copy e A (R s.1) ∧ ∀ i, i ≠ j → h i = g i

variable {R : P → (∀ i, Y i) → F}

theorem step (old : PrimaryOn A F c R) (aux : Auxiliary Z A J F b r)
    (ec : ∀ k, (c k).fixed ⊆ A) (eb : ∀ k, (b k).fixed ⊆ A)
    (ne : A.Nonempty) (hd : d ∉ A) (hJ : J ⊆ A) (fresh : ∃ i, i ∉ insert d A)
    (hr : 0 < r) (e : ∀ i, Y i → X i) (a : ∀ i, Z i → X i)
    (ie : ∀ i ∈ A, Function.Injective (e i)) (ia : ∀ i ∈ A, Function.Injective (a i))
    (sep : ∀ i ∈ A, ∀ y w, e i y ≠ a i w) (same : ∀ i, i ∉ A → ∀ y w, e i y = a i w)
    (letter : Fin (t*r+1) ↪ X d) :
    PrimaryOn (insert d A) F (Primary.stepCuts c b t ne hd hJ fresh) (rows A R e letter) ∧
    LinkedOn A R e a letter (Primary.stepCuts c b t ne hd hJ fresh) := by
  obtain ⟨h,ψ,w,v,dh,kh,ker,dw,dv,pair⟩ := aux
  let j₀ : Fin r := ⟨0,hr⟩
  let normal (z : ∀ i, Z i) := w j₀ z * v j₀ z
  have dn : Dep A normal := dep_pair hJ dw dv j₀ j₀
  have hn : ψ normal = 1 := (pair j₀ j₀).trans (ite_eq_left rfl)
  let C := Primary.stepList c b t ne hd hJ fresh
  suffices strong : LinkedOn A R e a letter (Primary.stepCuts c b t ne hd hJ fresh) by
    refine ⟨⟨?_,?_⟩,strong⟩
    · intro s x y eq
      unfold rows
      rw [dep_copy e (old.1 s.1) x y (fun i hi => eq i (mem_insert_of_mem hi)),eq d (mem_insert_self _ _)]
    · intro s
      obtain ⟨g,_,φ,dg,other,kill,one,_⟩ := strong s
      exact ⟨g,φ,dg,other,kill,one⟩
  rintro ⟨s,p₀⟩
  obtain ⟨g,φ,dg,other,kg,one⟩ := old.2 s
  have dr := old.1 s
  let B (k : Fin t) := batch a J w (weight letter p₀ k)
  let G (f : (∀ i, X i) → F) : Primary.Slots n l t → (∀ i, X i) → F :=
    Sum.elim (copied e c g) (Sum.elim (copied a b h) (Sum.elim (fun _ => f) B))
  let bridge := link e a A (R s) normal
  let plain := copy e A (R s)
  let num := Fintype.equivFinOfCardEq (Primary.slot_card (n := n) (l := l) (t := t))
  have fixed (f) (df : Dep A f) : Fixed C (G f) := by
    rintro (k | k | _ | k)
    · exact dep_copy e (dg k)
    · exact dep_copy a (dh k)
    · exact df
    · exact dep_batch a dw (weight letter p₀ k)
  have other' (f) (s') (hs : s' ≠ s) (p') : Gen C (G f) (rows A R e letter (s',p')) :=
    ((other s' hs).lift hd ec e (fun z => if z = letter p' then 1 else 0)).left _ _
  have dl (u : X d → F) : Dep (univ \ A) (fun x : ∀ i, X i => u (x d)) :=
    fun _ _ he => congrArg u (he d (mem_sdiff.mpr ⟨mem_univ _,hd⟩))
  have db : Dep A bridge := fun x y hxy =>
    congrArg₂ (· - ·) (dep_copy e dr x y hxy) (dep_copy a dn x y hxy)
  refine ⟨G bridge ∘ num.symm,G plain ∘ num.symm,detect e a (letter p₀) φ ψ (R s),
    fun _ => fixed bridge db _,?_,?_,?_,?_,fun _ => fixed plain (dep_copy e dr) _,?_,?_⟩
  · rintro ⟨s',p'⟩ neq
    apply gen_number (L := C) Primary.slot_card
    by_cases hs : s' = s
    · subst s'
      have different : p' ≠ p₀ := fun eq => neq (by rw [eq])
      obtain ⟨m,hm⟩ := Fin.exists_succAbove_eq different
      obtain ⟨⟨k,j⟩,hkj⟩ := finProdFinEquiv.surjective m
      subst m p'
      let u : X d → F := weight letter p₀ k j
      have kernel (f) (df : Dep A f) (zero : ψ f = 0) (l' : X d → F) :
          Gen C (G bridge) (fun x => copy a A f x * l' (x d)) := by
        have gen : Gen b h f := ker f df zero
        exact ((gen.lift hd eb a l').left _ _).right _ _
      have slot (l') (du : Dep (univ \ insert d J) l') :
          Gen C (G bridge) (fun x => B k x * l' x) :=
        Gen.single (c := C) (g := G bridge) (.inr (.inr (.inr k))) du
      have transfer := gen_batch hd hJ dn hn dw dv pair kernel (weight letter p₀ k) slot j
      have gen : Gen C (G bridge) (fun x => bridge x * u (x d)) :=
        Gen.single (c := C) (g := G bridge) (.inr (.inr (.inl ()))) (dl u)
      have eq : (fun x => bridge x * u (x d)) + (fun x => copy a A normal x * u (x d)) =
          (fun x => copy e A (R s) x * u (x d)) := by
        funext x; simp only [Pi.add_apply,bridge,link,sub_mul,sub_add_cancel]
      change Gen C (G bridge) (fun x => copy e A (R s) x * u (x d))
      rw [← eq]; exact gen.add transfer
    · exact other' bridge _ hs _
  · have zero (k : Fin t) (x : ∀ i, X i) (hz : x d = letter p₀) : B k x = 0 := by
      unfold B batch
      exact sum_eq_zero fun i _ => by rw [hz,weight_omit,mul_zero]
    exact kill_number (L := C) Primary.slot_card (kill_all hd ie ia sep same ne (letter p₀)
      dr dn hn ec eb dg dh kg kh zero (C := ⟨A,ne,d,hd⟩) (D := Primary.batchCut hJ fresh) rfl)
  · let f := rows A R e letter (s,p₀)
    have old' : restrictAt e (letter p₀) f = R s := by
      funext y
      change copy e A (R s) (viewAt e (letter p₀) y) * (if viewAt e (letter p₀) y d = letter p₀ then 1 else 0) = _
      rw [on_copy hd ie _ dr]; simp [viewAt]
    have aux' : restrictAt a (letter p₀) f = 0 := by
      funext y
      exact mul_eq_zero_of_left (off_copy hd sep _ (Subset.refl A) ne (R s) y) _
    rw [detect_apply (letter p₀) f,old',aux',one,map_zero,mul_zero,add_zero]
  · intro f he ha
    rw [detect_apply,he,ha,map_zero,map_zero,mul_zero,add_zero]
  · rintro ⟨s',p'⟩
    apply gen_number (L := C) Primary.slot_card
    by_cases hs : s' = s
    · subst s'
      exact Gen.single (c := C) (g := G plain) (.inr (.inr (.inl ())))
        (dl (fun z => if z = letter p' then 1 else 0))
    · exact other' plain _ hs _
  · let j : Primary.Slots n l t := .inr (.inr (.inl ()))
    refine ⟨num j,normal,?_,?_,?_,?_⟩
    · change (C (num.symm (num j))).fixed = A
      rw [num.symm_apply_apply]; rfl
    · rw [Function.comp_apply,num.symm_apply_apply]; rfl
    · rw [Function.comp_apply,num.symm_apply_apply]; rfl
    · intro i hi
      have ne' : num.symm i ≠ j := fun eq => hi ((num.apply_symm_apply i).symm.trans (congrArg num eq))
      simp only [Function.comp_apply]
      rcases h' : num.symm i with _ | _ | _ | _
      · rfl
      · rfl
      · exact (ne' h').elim
      · rfl

#check step
#print axioms step
#check span_step
#print axioms span_step
end SliceCore.Block.Joint.TwoList.Linked
