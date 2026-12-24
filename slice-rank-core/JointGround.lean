module

public import JointTight
public import JointAffine
public import JointSupplied
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module Submodule
namespace JointKernel

variable {F V Z J : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z] [Fintype J]

/-- Either take one test per remaining dimension, or halve the excess
while spending one unit of the remaining slack. -/
private def Fits (d e k : ℕ) := d ≤ k ∨ (e ≤ k ∧ 2^(e+1) + d ≤ 2^(k+1) + e)

private theorem next_test (T : J → V →ₗ[F] Z) (e k : ℕ) (price : Price T e)
    (joint : ∀ v, (∀ j, T j v = 0) → v = 0) (dim : 0 < finrank F V)
    (budget : Fits (finrank F V) e (k+1)) :
    ∃ S ∈ span F (Set.range T), ∃ b, Fits (finrank F (LinearMap.ker S)) b k ∧
      ∀ (U : Submodule F V) (B : Submodule F Z), U ≤ LinearMap.ker S →
        (∀ j, U.map (T j) ≤ B) → finrank F U ≤ finrank F B + b := by
  unfold Fits at budget ⊢
  by_cases small : finrank F V ≤ k+1
  · have nt : Nontrivial V := (finrank_pos_iff_of_free F V).mp dim
    obtain ⟨v,nz⟩ := exists_ne (0 : V)
    obtain ⟨j,hj⟩ := not_forall.mp (mt (joint v) nz)
    have lt : LinearMap.ker (T j) < ⊤ := lt_of_le_not_ge le_top fun h =>
      hj (LinearMap.mem_ker.mp (h (by trivial)))
    have drop := Submodule.finrank_lt_finrank_of_lt lt
    rw [finrank_top] at drop
    exact ⟨T j,subset_span ⟨j,rfl⟩,e,.inl (by omega),fun U B _ => price U B⟩
  obtain ⟨le,cap⟩ := budget.resolve_left small
  rw [pow_succ 2 (k+1)] at cap
  by_cases zero : e = 0
  · subst e
    obtain ⟨y,hy⟩ := cube_half T none 0 price joint (fun _ => rfl) dim
    refine ⟨binarySum T none y,?_,0,.inr ⟨Nat.zero_le _,by norm_num at cap ⊢; omega⟩,
      fun U B _ => price U B⟩
    apply Submodule.sum_mem
    intro j _
    split
    · exact subset_span ⟨j,rfl⟩
    · exact zero_mem _
  have pos := Nat.pos_of_ne_zero zero
  have big : e < finrank F V := by omega
  obtain ⟨v,nz,avoid⟩ := tight_witness T e price pos big
  obtain ⟨S,hs,hit,drop⟩ := affine_half T e price joint big v nz pos
  refine ⟨S,hs,e-1,.inr ⟨by omega,?_⟩,fun U B hu sub => avoid U B sub
    (fun h => hit (LinearMap.mem_ker.mp (hu h)))⟩
  rw [Nat.sub_add_cancel pos]
  rw [pow_succ 2 e] at cap
  omega

private theorem separate (T : J → V →ₗ[F] Z) (e k : ℕ) (price : Price T e)
    (joint : ∀ v, (∀ j, T j v = 0) → v = 0) (budget : Fits (finrank F V) e k) :
    ∃ A : Fin k → V →ₗ[F] Z, (∀ i, A i ∈ span F (Set.range T)) ∧
      ∀ v, (∀ i, A i v = 0) → v = 0 := by
  induction k generalizing V e with
  | zero =>
    have d : finrank F V = 0 := by
      rcases budget with h | ⟨h,b⟩
      · omega
      · rw [Nat.eq_zero_of_le_zero h] at b
        norm_num at b
        omega
    have : Subsingleton V := (finrank_eq_zero_iff_of_free F V).mp d
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun _ _ => Subsingleton.elim _ _⟩
  | succ k ih =>
    by_cases zero : finrank F V = 0
    · have : Subsingleton V := (finrank_eq_zero_iff_of_free F V).mp zero
      exact ⟨0,fun _ => zero_mem _,fun _ _ => Subsingleton.elim _ _⟩
    obtain ⟨S,hs,b,cap,cheap⟩ := next_test T e k price joint (Nat.pos_of_ne_zero zero) budget
    let K := LinearMap.ker S
    let R : (V →ₗ[F] Z) →ₗ[F] (K →ₗ[F] Z) := {
      toFun := fun L => L.comp K.subtype
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    have localPrice : Price (R ∘ T) b := by
      intro U B sub
      rw [← Submodule.finrank_map_subtype_eq K U]
      apply cheap _ B
      · rintro _ ⟨v,_,rfl⟩
        exact v.property
      · rintro j _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
        exact sub j ⟨v,hv,rfl⟩
    obtain ⟨A,hA,det⟩ := ih (R ∘ T) b localPrice
      (fun v van => Subtype.ext (joint v.val van)) cap
    have lift (i : Fin k) : ∃ L ∈ span F (Set.range T), R L = A i := by
      change A i ∈ (span F (Set.range T)).map R
      rw [Submodule.map_span, ← Set.range_comp]
      exact hA i
    choose L hL eq using lift
    refine ⟨Fin.cons S L,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hs
      | succ j => simpa only [Fin.cons_succ] using hL j
    · intro v hv
      let w : K := ⟨v, LinearMap.mem_ker.mpr (by simpa only [Fin.cons_zero] using hv 0)⟩
      have h : w = 0 := by
        apply det
        intro i
        rw [← eq i]
        exact (show L i v = 0 by simpa only [Fin.cons_succ] using hv i.succ)
      exact congrArg Subtype.val h

/-- The sharp universal ground-field count, capped by the dimension. -/
def groundCount (d e : ℕ) := if d ≤ e then d else Nat.log 2 (2^(e+1) + (d-e) - 1)

private theorem count_fits (d e : ℕ) : Fits d e (groundCount d e) := by
  unfold groundCount Fits
  split
  · exact .inl le_rfl
  · rename_i h
    right
    let n := 2^(e+1) + (d-e) - 1
    have ge : 2^(e+1) ≤ n := by unfold n; omega
    have bigger := Nat.log_mono_right (b := 2) ge
    rw [Nat.log_pow (by decide)] at bigger
    have upper := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
    change e ≤ Nat.log 2 n ∧ 2^(e+1) + d ≤ 2^(Nat.log 2 n + 1) + e
    have eq : n + e + 1 = 2^(e+1) + d := by
      have : 0 < (2:ℕ)^e := pow_pos (by decide) e
      unfold n
      omega
    omega

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem sharp_ground_columns (W : Submodule F (X → Y → F)) (e : ℕ)
    (price : ∀ U : Submodule F (X → F),
      finrank F (W ⊓ cylinders U ⊥ : Submodule F (X → Y → F)) ≤ finrank F U + e) :
    HasTests W 0 (groundCount (finrank F W) e) := by
  let C : Dual F (Y → F) →ₗ[F] (W →ₗ[F] (X → F)) := {
    toFun := fun c => (colOutput c).comp W.subtype
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let T : Y → W →ₗ[F] (X → F) := fun y => C (LinearMap.proj y)
  have cost : Price T e := by
    intro U B sub
    rw [← Submodule.finrank_map_subtype_eq W U]
    refine le_trans (Submodule.finrank_mono ?_) (price B)
    rintro _ ⟨M,hM,rfl⟩
    refine ⟨M.property,mem_sup_left ((mem_iInf _).mpr fun y => ?_)⟩
    exact sub y ⟨M,hM,rfl⟩
  have joint (M : W) (h : ∀ j, T j M = 0) : M = 0 := by
    exact Subtype.ext (funext fun x => funext fun y => congrFun (h y) x)
  obtain ⟨A,hA,det⟩ := separate T e _ cost joint (count_fits _ e)
  have sub : span F (Set.range T) ≤ LinearMap.range C := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨LinearMap.proj j,rfl⟩
  choose c hc using fun i => LinearMap.mem_range.mp (sub (hA i))
  refine ⟨Fin.elim0,c,fun M hm _ van => ?_⟩
  have z : (⟨M,hm⟩ : W) = 0 := det _ fun i => by rw [← hc i]; exact van i
  exact congrArg Subtype.val z

#check sharp_ground_columns
#print axioms sharp_ground_columns
end JointKernel

open JointKernel
namespace Rectangular
variable {A F : Type} [Field F] [Fintype A] [Nonempty A] {X : A → Type}
  [∀ i, Fintype (X i)] {R : Set (Pattern A)} {p q r : A} {T : (∀ i, X i) → F} {l : ℕ}

/-- No infinite field, change of scalars, or additional optimality premise. -/
theorem Supplied.ground_tests (d : Supplied R T l) (ne : p ≠ q) (rp : r ≠ p) (rq : r ≠ q)
    (x₀ : ∀ i, X i) (hr : R.Nonempty) (e : ℕ) (near : l ≤ rank hr T + e) (left : Allowed R p) :
    ∃ (P : Module.End F (X p → F)) (Q : Module.End F (X q → F)),
      LinearMap.ker P = span F (Set.range (d.singles p x₀)) ∧
      LinearMap.ker Q = span F (Set.range (d.singles q x₀)) ∧
      LinearMap.ker (strip P Q) = cylinders (LinearMap.ker P) (LinearMap.ker Q) ∧
      let W := span F (Set.range (strip P Q ∘ d.pairs p q x₀))
      HasTests W 0 (groundCount (finrank F W) e) := by
  obtain ⟨P,Q,hp,hq,hk,b⟩ := d.quotient_tests ne rp rq x₀ hr e near
  refine ⟨P,Q,hp,hq,hk,sharp_ground_columns _ e ?_⟩
  intro U
  simpa only [finrank_bot, Nat.add_zero] using b.price U ⊥ (.inr left) (.inl rfl)

#check Supplied.ground_tests
#print axioms Supplied.ground_tests
end Rectangular
end SliceCore.Block
