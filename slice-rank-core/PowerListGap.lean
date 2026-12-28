module

public import PowerListPackEnergy
public import PowerContractGap
public import PowerPartialSurvivor

/-! Comparison on the packed tensor. The list map is the pullback
along the chosen members, not an isomorphism of list spaces. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.ListPack
open Classical Finset Module TwoFlags

universe u
variable {I F : Type*} [Field F] {H Q : Type u} {X Y Z : I → Type u}

/-- Pull back the list along `f` and act linearly on each active side. -/
def axisMap (f : Q → H) (L : ∀ i, (X i → F) →ₗ[F] (Y i → F)) :
    ∀ j, (Axes H X j → F) →ₗ[F] (Axes Q Y j → F)
  | none => LinearMap.funLeft F F f
  | some i => L i

variable [Fintype I] [Fintype H] [Fintype Q] [∀ i, Fintype (X i)]
  [∀ i, Fintype (Y i)] [∀ i, Fintype (Z i)]

omit [∀ i, Fintype (Y i)] in
private theorem act_sum [inst : Fintype (∀ i, X i)]
    (L : ∀ i, (X i → F) →ₗ[F] (Y i → F)) (T : (∀ i, X i) → F) (y : ∀ i, Y i) :
    act L T y = ∑ x, T x * ∏ i, L i (Pi.basisFun F (X i) (x i)) (y i) := by
  rw [Subsingleton.elim inst Pi.instFintype]
  rfl

omit [Fintype Q] [∀ i, Fintype (Y i)] in
theorem act_pack (T : H → (∀ i, X i) → F) (f : Q → H)
    (L : ∀ i, (X i → F) →ₗ[F] (Y i → F)) :
    act (axisMap f L) (pack T) = pack (fun q => act L (T (f q))) := by
  funext e
  let p := f (e none)
  rw [act_sum, ← (Equiv.piOptionEquivProd (β := Axes H X)).symm.sum_comp,
    Fintype.sum_prod_type, sum_eq_single p]
  · change _ = act L (T p) (fun i => e (some i))
    rw [act_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.prod_option]
    change T p x * (Pi.basisFun F H p p * _) = _
    rw [Pi.basisFun_apply,Pi.single_eq_same,one_mul]
    rfl
  · intro q _ ne
    refine sum_eq_zero fun x _ => ?_
    rw [Fintype.prod_option]
    change T q x * (Pi.basisFun F H q p * _) = _
    rw [Pi.basisFun_apply,Pi.single_eq_of_ne ne.symm,zero_mul,mul_zero]
  · intro notin
    exact (notin (mem_univ _)).elim

variable {s α A B : ℝ} {T : H → (∀ i, X i) → F} {D : Q → (∀ i, Z i) → F}
  {a : ∀ j, Basis (Axes H X j) F (Axes H X j → F)} {w : ∀ j, Axes H X j → ℝ}
  {d : ∀ j, Basis (Axes Q Z j) F (Axes Q Z j → F)} {z : ∀ j, Axes Q Z j → ℝ}
  {b : ∀ j, Basis (Axes Q Y j) F (Axes Q Y j → F)} {u v : ∀ j, Axes Q Y j → ℝ}
  {L : ∀ i, (X i → F) →ₗ[F] (Y i → F)} {N : ∀ i, (Z i → F) →ₗ[F] (Y i → F)}

/-- The packed gap compares the old and reference covers on the same
core list. Dropping the list contribution costs nothing by convexity. -/
theorem active_gap (hs : 1 < s) (hα : 0 < α)
    (old : Simultaneous a (fun _ : Unit => pack T) w)
    (ref : Simultaneous d (fun _ : Unit => pack D) z) (f : Q → H)
    (common : ∀ q, act L (T (f q)) = act N (D q))
    (left : Along (axisMap f L) a w b u) (right : Along (axisMap id N) d z b v)
    (upper : pathEnergy s (multiplier α) w ≤ A) (price : pathEnergy s (multiplier α) z ≤ A)
    (lower : B ≤ weighted s α (fun q => act L (T (f q)))) :
    (∑ i, ∑ x, (1:ℝ) * gap s (u (some i) x) (v (some i) x)) ≤ A-B := by
  have eq : act (axisMap f L) (pack T) = act (axisMap (id : Q → Q) N) (pack D) := by
    rw [act_pack,act_pack]
    exact congrArg pack (funext common)
  have bound := comparison_gap (B := B) hs (multiplier_pos hα) old ref id (fun _ => eq)
    left right upper price (by
      change B ≤ energy s (multiplier α) (fun _ : Unit => act (axisMap f L) (pack T))
      rw [act_pack]
      exact lower)
  rw [Fintype.sum_option] at bound
  refine le_trans (le_add_of_nonneg_left ?_) bound
  exact sum_nonneg fun x _ => mul_nonneg (multiplier_pos hα none).le
    (gap_nonneg hs ((left none).nonneg x) ((right none).nonneg x))

#check act_pack
#print axioms act_pack
#check active_gap
#print axioms active_gap
end SliceCore.TensorTransport.Power.ListPack
