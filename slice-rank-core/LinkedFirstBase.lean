module
public import LinkedFirstStep
public import FourPattern
public import AuxiliaryPencilFinish
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Linked
open Classical Finset PrimaryBuild
variable {I F : Type} [Fintype I] [Field F] {a b c : I} {k t : ℕ}

section Three
variable {Y : I → Type} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)

omit [Fintype I] in
include ab ac bc in
private theorem schedule : ∃ L : FullPair.Slots t k → Cut I,
    (∀ j, (L j).fixed ⊆ {c,b,a}) ∧
    (∀ i, (L (.inl i)).fixed = {a}) ∧ (∀ i, (L (.inr (.inl i))).fixed = {b}) ∧
    (∀ i, (L (.inr (.inr (.inl i)))).fixed = {a,b}) ∧
    (∀ i, (L (.inr (.inr (.inr i)))).fixed = {a,c}) := by
  refine ⟨Sum.elim (fun _ => single a b ab) (Sum.elim (fun _ => single b a ab.symm)
    (Sum.elim (fun _ => ⟨{a,b},by simp,c,by simp [ac.symm,bc.symm]⟩)
      (fun _ => ⟨{a,c},by simp,b,by simp [ab.symm,bc]⟩))),?_,fun _ => rfl,fun _ => rfl,
    fun _ => rfl,fun _ => rfl⟩
  rintro (_|_|_|_) <;> simp [single,Finset.subset_iff]

variable [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]

/-- On an arbitrary ambient set of axes, use the same frame basis on the
three active axes. Sampling dummy axes recovers the actual FourList equation. -/
theorem base (F : Type) [Field F] (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (hk : 2 ≤ k)
    (ha : Fintype.card (Y a) = k*k+k) (hb : Fintype.card (Y b) = k*k+k)
    (hc : Fintype.card (Y c) = k*k*k+1) :
    ∃ (cuts : Fin (4*(k*k)-1) → Cut I) (R : Y a × Y b × Y c → (∀ i, Y i) → F),
      (∀ j, (cuts j).fixed ⊆ {c,b,a}) ∧ PrimaryOn {c,b,a} F cuts R ∧
      ∀ y, point {c,b,a} F y ∈ Submodule.span F (Set.range R) := by
  have kp : 0 < k := by omega
  have kt := Nat.mul_pos kp kp
  obtain ⟨R,P,z,iso⟩ := FullPair.isolated_rows (F := F) (X := Y a) (Y := Y b) (Z := Y c)
    kp (by omega) (by omega)
  let lift : (Y a × Y b × Y c → F) →ₗ[F] ((∀ i, Y i) → F) := {
    toFun := fun f x => f (x a,x b,x c)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  let y₀ : ∀ i, Y i := Classical.arbitrary _
  let put (x : Y a) (y : Y b) (w : Y c) :=
    Function.update (Function.update (Function.update y₀ a x) b y) c w
  have pa (x y w) : put x y w a = x := by simp [put,ac,ab]
  have pb (x y w) : put x y w b = y := by simp [put,bc]
  have pc (x y w) : put x y w c = w := by simp [put]
  let read : ((∀ i, Y i) → F) →ₗ[F] (Y a × Y b × Y c → F) := {
    toFun := fun f p => f (put p.1 p.2.1 p.2.2)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have back (f) : read (lift f) = f := by
    funext p; change f (put _ _ _ a,put _ _ _ b,put _ _ _ c) = f p
    rw [pa,pb,pc]
  obtain ⟨L,early,A,B,C,D⟩ := schedule (t := k*k) (k := k) ab ac bc
  have size : Fintype.card (FullPair.Slots (k*k) k) = 4*(k*k)-1 := by
    simp only [FullPair.Slots,Fintype.card_sum,Fintype.card_fin]; omega
  refine ⟨number L size,fun i => lift (R i),number_early size early,⟨?_,?_⟩,?_⟩
  · intro i x y eq
    change R i (x a,x b,x c) = R i (y a,y b,y c)
    rw [eq a (by simp),eq b (by simp),eq c (by simp)]
  · intro i
    obtain ⟨H,cover⟩ := (P i).hyperplane (z i) kp ha hb hc
    have rest (j) (ne : j ≠ i) := cover (R j) ((iso i j).trans (ite_eq_right ne.symm))
    obtain ⟨φ,nz,kill⟩ := H.annihilator kp ha.ge hb.ge (by omega)
    have nonzero : φ (R i) ≠ 0 := by
      intro zero
      apply nz; apply R.ext; intro j
      by_cases eq : j = i
      · subst j; exact zero
      · exact kill _ (rest j eq)
    let g : FullPair.Slots (k*k) k → (∀ i, Y i) → F := Sum.elim
      (fun j p => H.left j (p a)) (Sum.elim (fun j p => H.right j (p b))
        (Sum.elim (fun j p => H.pair j (p a) (p b)) (fun j p => H.mixed j (p a) (p c))))
    have dg : Fixed L g := by
      rintro (j|j|j|j) x y eq <;> simp only [A,B,C,D] at eq <;>
        simp only [g,Sum.elim_inl,Sum.elim_inr] <;> congr 1 <;> apply eq <;> simp
    let χ := (φ (R i))⁻¹ • φ.comp read
    refine ⟨g ∘ (Fintype.equivFinOfCardEq size).symm,χ,fun _ => dg _,?_,?_,?_⟩
    · intro j ne
      obtain ⟨u,v,w,l,eq⟩ := rest j ne
      apply gen_number (L := L) size
      refine ⟨Sum.elim (fun m p => u m (p b) (p c)) (Sum.elim (fun m p => v m (p a) (p c))
        (Sum.elim (fun m p => w m (p c)) (fun m p => l m (p b)))),?_,?_⟩
      · rintro (m|m|m|m) x y h <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> congr 1 <;>
          apply h <;> simp [Cut.rest,A,B,C,D,ab,bc,ab.symm,ac.symm,bc.symm]
      · funext x
        change R j (x a,x b,x c) = _
        simpa only [eval,FullPair.Slots,Fintype.sum_sum_type,g,Sum.elim_inl,Sum.elim_inr,add_assoc]
          using eq (x a) (x b) (x c)
    · apply kill_number (L := L) size
      intro u du
      have gen : H.Generates (read (eval g u)) := by
        refine ⟨fun m y w => u (.inl m) (put (y₀ a) y w),
          fun m x w => u (.inr (.inl m)) (put x (y₀ b) w),
          fun m w => u (.inr (.inr (.inl m))) (put (y₀ a) (y₀ b) w),
          fun m y => u (.inr (.inr (.inr m))) (put (y₀ a) y (y₀ c)),?_⟩
        intro x y w
        change eval g u (put x y w) = _
        simp only [eval,g,FullPair.Slots,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,pa,pb,pc,add_assoc]
        refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_))
        all_goals
          apply sum_congr rfl
          intro m _
          apply congrArg (_ * ·); apply du
          intro j hj
          simp only [Cut.rest,A,B,C,D,mem_sdiff,mem_insert,mem_singleton,not_or] at hj
          by_cases ja : j = a
          · subst j; grind
          by_cases jb : j = b
          · subst j; grind
          by_cases jc : j = c
          · subst j; grind
          simp [put,ja,jb,jc]
      simp only [χ,LinearMap.smul_apply,LinearMap.comp_apply,kill _ gen,smul_zero]
    · simp [χ,back,nonzero]
  · intro y
    let f (p : Y a × Y b × Y c) : F := if p.2.2 = y c ∧ p.2.1 = y b ∧ p.1 = y a then 1 else 0
    have eq : point {c,b,a} F y = lift f := by
      funext x; change point {c,b,a} F y x = f (x a,x b,x c)
      simp [point,f]
    rw [eq]
    have mem : f ∈ Submodule.span F (Set.range R) := by rw [R.span_eq]; trivial
    exact (show Submodule.span F (Set.range R) ≤
        (Submodule.span F (Set.range (fun i => lift (R i)))).comap lift by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩; exact Submodule.subset_span ⟨j,rfl⟩) mem
end Three

open AuxPencil in
theorem pencil (F : Type) [Field F] {Z : I → Type} [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ht : 0 < t)
    (ha : Fintype.card (Z a) = 2) (hb : Fintype.card (Z b) = t+1) (hc : Fintype.card (Z c) = t) :
    ∃ cuts : Fin (2*t+1) → Cut I, (∀ j, (cuts j).fixed ⊆ {c,b,a}) ∧ Auxiliary Z {c,b,a} {c} F cuts t := by
  let U : Axes Z {a} c b (Fin t) (Fin (t+1)) := {
    fresh := by simp [ac.symm]
    other := by simp [ab.symm]
    ne := bc
    left := Fintype.equivFinOfCardEq hc
    right := Fintype.equivFinOfCardEq hb }
  let P := initial F (Classical.arbitrary (Tuple Z))
    (Fintype.equivOfCardEq (α := Z a) (β := Unit × Bool) (by simp [ha]))
  let N := Unit × Fin (t-1)
  let M := Unit × (Unit ⊕ Unit ⊕ Fin t)
  let Q := AuxPencil.pair P U ht (N := N) (M := M)
    ⟨fun x => (x,()),fun _ _ h => congrArg Prod.fst h⟩
    ⟨fun x => (x,()),fun _ _ h => congrArg Prod.fst h⟩
  have h := finish (r := t) Q (Fintype.equivOfCardEq (by simp))
  have split : ({c,b,a} : Finset I) \ {b,a} = {c} := by
    ext j; by_cases e : j = c <;> simp [e,ac.symm,bc.symm]
  rw [split] at h
  have sz : Fintype.card (Empty ⊕ N ⊕ M) = 2*t+1 := by simp [N,M]; omega
  rw [← sz]
  exact ⟨_,fun _ => Q.early _,h⟩

#check base
#print axioms base
#check pencil
#print axioms pencil
end SliceCore.Block.Joint.TwoList.Linked
