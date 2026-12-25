module

public import PrimaryStepTools

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.PrimaryBuild
open Classical Finset

variable {I F K : Type} {X Y Z : I → Type} {A B J : Finset I} {d : I}
  [Field F] [∀ i, Nonempty (Y i)]
  {e : ∀ i, Y i → X i} {a : ∀ i, Z i → X i} {f : (∀ i, Y i) → F}

def back (e : ∀ i, Y i → X i) (x : ∀ i, X i) (i : I) := Function.invFun (e i) (x i)

def copy (e : ∀ i, Y i → X i) (B : Finset I) (f : (∀ i, Y i) → F) (x : ∀ i, X i) :=
  if ∀ i ∈ B, x i ∈ Set.range (e i) then f (back e x) else 0

theorem dep_copy (e : ∀ i, Y i → X i) (hf : Dep B f) : Dep B (copy e B f) := by
  intro x y h
  have same : (∀ i ∈ B, x i ∈ Set.range (e i)) ↔ ∀ i ∈ B, y i ∈ Set.range (e i) :=
    forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]
  have eq := hf (back e x) (back e y) (fun i hi => congrArg (Function.invFun (e i)) (h i hi))
  simp only [copy,same,eq]

theorem copy_mul (h : B ⊆ A) (e : ∀ i, Y i → X i) (f g : (∀ i, Y i) → F) (x : ∀ i, X i) :
    copy e B f x * copy e (A \ B) g x = copy e A (fun y => f y * g y) x := by
  have iff : (∀ i ∈ A, x i ∈ Set.range (e i)) ↔ (∀ i ∈ B, x i ∈ Set.range (e i)) ∧
      (∀ i ∈ A \ B, x i ∈ Set.range (e i)) := by
    refine ⟨fun t => ⟨fun i hi => t i (h hi),fun i hi => t i (mem_sdiff.mp hi).1⟩,?_⟩
    rintro ⟨u,v⟩ i hi
    by_cases b : i ∈ B
    · exact u i b
    · exact v i (mem_sdiff.mpr ⟨hi,b⟩)
  by_cases hit : ∀ i ∈ B, x i ∈ Set.range (e i)
  · simp only [copy,iff,ite_and,ite_eq_left hit,mul_ite,mul_zero]
  · simp only [copy,iff,hit,false_and,ite_false,zero_mul]

def viewAt (e : ∀ i, Y i → X i) (z : X d) (y : ∀ i, Y i) :=
  Function.update (fun i => e i (y i)) d z

omit [∀ i, Nonempty (Y i)] in
theorem view_eq (hd : d ∉ A) (e : ∀ i, Y i → X i) (z : X d) (y : ∀ i, Y i) (i) (hi : i ∈ A) :
    viewAt e z y i = e i (y i) := Function.update_of_ne (show i ≠ d from fun h => hd (h ▸ hi)) _ _

def restrictAt (e : ∀ i, Y i → X i) (z : X d) : ((∀ i, X i) → F) →ₗ[F] ((∀ i, Y i) → F) where
  toFun f y := f (viewAt e z y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem on_copy (hd : d ∉ A) (inj : ∀ i ∈ A, Function.Injective (e i)) (z : X d)
    (dep : Dep A f) (y : ∀ i, Y i) : copy e A f (viewAt e z y) = f y := by
  have hit : ∀ i ∈ A, viewAt e z y i ∈ Set.range (e i) :=
    fun i hi => ⟨_, (view_eq hd e z y i hi).symm⟩
  rw [copy,ite_eq_left hit]
  apply dep
  intro i hi
  rw [back,view_eq hd e z y i hi]
  exact Function.leftInverse_invFun (inj i hi) _

theorem off_copy (hd : d ∉ A) (sep : ∀ i ∈ A, ∀ y w, e i y ≠ a i w) (z : X d)
    (h : B ⊆ A) (ne : B.Nonempty) (f : (∀ i, Y i) → F) (w : ∀ i, Z i) :
    copy e B f (viewAt a z w) = 0 := by
  apply ite_eq_right
  intro hit
  obtain ⟨i,hi⟩ := ne
  obtain ⟨y,hy⟩ := hit i hi
  exact sep i (h hi) _ _ (hy.trans (view_eq hd a z w i (h hi)))

variable [Fintype I] [Fintype K] {c : K → Cut I} {g : K → (∀ i, Y i) → F}

def copied (e : ∀ i, Y i → X i) (c : K → Cut I) (g : K → (∀ i, Y i) → F) (k : K) :=
  copy e (c k).fixed (g k)

theorem Gen.lift (hd : d ∉ A) (early : ∀ k, (c k).fixed ⊆ A)
    (e : ∀ i, Y i → X i) (w : X d → F) (hf : Gen c g f) :
    Gen c (copied e c g) (fun x => copy e A f x * w (x d)) := by
  obtain ⟨u,du,rfl⟩ := hf
  let v (k) (x : ∀ i, X i) := copy e (A \ (c k).fixed) (u k) x * w (x d)
  refine ⟨v,?_,?_⟩
  · intro k x y same
    have ed := same d (mem_sdiff.mpr ⟨mem_univ _,fun h => hd (early k h)⟩)
    have iff : (∀ i ∈ A \ (c k).fixed, x i ∈ Set.range (e i)) ↔
        ∀ i ∈ A \ (c k).fixed, y i ∈ Set.range (e i) :=
      forall_congr' fun i => forall_congr' fun hi => by
        rw [same i (mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩)]
    have eq := du k (back e x) (back e y) (fun i hi => congrArg (Function.invFun (e i)) (same i hi))
    simp only [v,copy,ed,iff,eq]
    split <;> simp_all only
  · funext x
    change _ = ∑ k, copied e c g k x * v k x
    simp only [copied,v,← mul_assoc,copy_mul (early _),← sum_mul]
    by_cases hit : ∀ i ∈ A, x i ∈ Set.range (e i)
    · simp only [copy,ite_eq_left hit,eval]
    · simp only [copy,ite_eq_right hit,sum_const_zero]

omit [∀ i, Nonempty (Y i)] [Field F] [Fintype K] in
theorem view_free (e : ∀ i, Y i → X i) (z : X d) {u : K → (∀ i, X i) → F}
    (hu : Free c u) : Free c (fun k y => u k (viewAt e z y)) := by
  intro k x y same
  apply hu
  intro i hi
  by_cases h : i = d
  · subst i; simp [viewAt]
  · simp only [viewAt,Function.update_of_ne h,same i hi]

omit [Fintype I] in
theorem restrict_copied (hd : d ∉ A) (inj : ∀ i ∈ A, Function.Injective (e i)) (z : X d)
    (early : ∀ k, (c k).fixed ⊆ A) (dg : Fixed c g) (u : K → (∀ i, X i) → F) :
    restrictAt e z (eval (copied e c g) u) = eval g (fun k y => u k (viewAt e z y)) := by
  funext y
  refine sum_congr rfl fun k _ => ?_
  have ok : d ∉ (c k).fixed := fun h => hd (early k h)
  exact congrArg (· * u k (viewAt e z y)) (on_copy ok (fun i h => inj i (early k h)) z (dg k) y)

omit [Fintype I] in
theorem restrict_other (hd : d ∉ A) (sep : ∀ i ∈ A, ∀ y w, e i y ≠ a i w) (z : X d)
    (early : ∀ k, (c k).fixed ⊆ A) (g : K → (∀ i, Y i) → F) (u : K → (∀ i, X i) → F) :
    restrictAt a z (eval (copied e c g) u) = 0 := by
  funext y
  refine sum_eq_zero fun k _ => ?_
  exact mul_eq_zero_of_left (off_copy hd sep z (early k) (c k).ne (g k) y) _

theorem point_copy (inj : ∀ i ∈ A, Function.Injective (e i))
    {p : ∀ i, Y i} {q : ∀ i, X i} (hq : ∀ i ∈ A, q i = e i (p i)) :
    point (insert d A) F q = fun x => copy e A (point A F p) x * (if x d = q d then 1 else 0) := by
  funext x
  have iff : (∀ i ∈ insert d A, x i = q i) ↔ x d = q d ∧ ∀ i ∈ A, x i = e i (p i) := by
    rw [forall_mem_insert]
    exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => by rw [hq i hi]
  by_cases hit : ∀ i ∈ A, x i ∈ Set.range (e i)
  · have eq : (∀ i ∈ A, back e x i = p i) ↔ ∀ i ∈ A, x i = e i (p i) := by
      refine forall_congr' fun i => forall_congr' fun hi => ?_
      rw [← (inj i hi).eq_iff (a := back e x i),show e i (back e x i) = x i from
        Function.invFun_eq (hit i hi)]
    simp only [copy,ite_eq_left hit,point,iff,eq,mul_ite,mul_one,mul_zero,ite_and]
  · have no : ¬ ∀ i ∈ A, x i = e i (p i) := fun h => hit fun i hi => ⟨_,(h i hi).symm⟩
    simp only [copy,ite_eq_right hit,point,iff,no,and_false,ite_false,zero_mul]

end SliceCore.Block.Joint.TwoList.PrimaryBuild
