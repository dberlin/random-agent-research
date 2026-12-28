module

public import PowerLinearCut
public import PowerColourStep

/-! The linear cut in Theorem 32. The level used for interpolation is
`1/(4d)` throughout, not the exponent-dependent `threshold s d`. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset Module TwoFlags PivotSchedule

variable {I F K : Type*} [Fintype I] [Nonempty I] [Field F] [Fintype K] {s A : ℝ}

/-- Compare only the common members, but trim the cover of the entire
family. The reference weights assembled from different colours need not
cover the family. -/
theorem linear_family_contraction {R P Q : Type*} {X W : I → Type*} {Y Z : K → I → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (W i)] [∀ k i, Fintype (Z k i)] [∀ k i, Fintype (Y k i)]
    {ρ : I → ℝ} {B : ℝ} {T : R → (∀ i, X i) → F}
    {D : ∀ k, Q → (∀ i, Z k i) → F} {d : ∀ k i, Basis (Z k i) F (Z k i → F)}
    {z : ∀ k i, Z k i → ℝ}
    (hs : 1 < s) (hs' : s ≤ 2) (hr : ∀ i, 0 < ρ i)
    (upper : energy s ρ T ≤ A) (ref : ∀ k, Simultaneous (d k) (D k) (z k))
    (reference : ∀ k, pathEnergy s ρ (z k) ≤ A)
    (c : I → K) (f : K → Q → R) (L : ∀ k i, (X i → F) →ₗ[F] (Y k i → F))
    (N : ∀ k i, (Z k i → F) →ₗ[F] (Y k i → F))
    (common : ∀ k q, act (L k) (T (f k q)) = act (N k) (D k q))
    (lower : ∀ k, B ≤ energy s ρ (fun q => act (L k) (T (f k q))))
    (fixed : ∀ i, Function.Bijective (L (c i) i))
    (M : ∀ i, (X i → F) →ₗ[F] (W i → F)) (g : P → R)
    (kill : ∀ i, ((levelSpan F (d (c i) i) (z (c i) i) (1/(4*Fintype.card I : ℝ))).map
      (N (c i) i)).comap (L (c i) i) ≤ LinearMap.ker (M i)) :
    energy s ρ (fun p => act M (T (g p))) ≤ payment s * Fintype.card K * (A-B) := by
  obtain ⟨a,w,opt,_⟩ := exists_optimum hs (fun i => (hr i).le) T
  rw [opt.energy_eq] at upper
  choose b u v left right using fun k i => exists_common_transport (Pi.basisFun F (Y k i))
    (L k i ∘ a i) (w i) (N k i ∘ d k i) (z k i)
  let e := fun i => LinearEquiv.ofBijective (L (c i) i) (fixed i)
  let p := fun i => (b (c i) i).map (e i).symm
  let U := fun i => u (c i) i
  let V := fun i => v (c i) i
  have hp (i : I) : Transport (a i) (w i) (p i) (U i) := by
    refine ⟨(left (c i) i).nonneg,fun t ht => ?_⟩
    have back : (e i).symm.toLinearMap ∘ (L (c i) i ∘ a i) = a i :=
      funext fun j => (e i).symm_apply_apply (a i j)
    change levelSpan F ((e i).symm.toLinearMap ∘ b (c i) i) (u (c i) i) t = _
    rw [← map_levelSpan,(left (c i) i).span_eq t ht,map_levelSpan,back]
  have low (i : I) (j : Y (c i) i) (alive : M i (p i j) ≠ 0) :
      V i j ≤ 1/(4*Fintype.card I : ℝ) := by
    by_contra! high
    apply alive
    apply LinearMap.mem_ker.mp
    apply kill i
    have eq : L (c i) i (p i j) = b (c i) i j := (e i).apply_symm_apply _
    rw [Submodule.mem_comap,eq,map_levelSpan]
    exact ((right (c i) i).mem_iff (by positivity) j).mpr high.le
  have cover (r : R) : Covers p (T r) U 1 := (opt.cover.covers r).changeBasis hp
  have hv : 0 ≤ V := fun i => (right (c i) i).nonneg
  rw [mul_assoc]
  refine (full_linear_survivor hs hs' hr (fun i => (hp i).nonneg) hv cover M g low).trans
    (mul_le_mul_of_nonneg_left ?_ (payment_pos hs).le)
  let G := fun k i => ∑ j, ρ i*gap s (u k i j) (v k i j)
  exact diagonal_gap c G (fun k i => sum_nonneg fun j _ => mul_nonneg (hr i).le
    (gap_nonneg hs ((left k i).nonneg j) ((right k i).nonneg j)))
    (fun k => comparison_gap hs hr opt.cover (ref k) (f k) (common k) (left k) (right k)
      upper (reference k) (lower k))

section Boxes
variable {X : I → Type*} {C Z D : ∀ i, Finset (X i)}

def linearHigh (c : I → K) (C D : ∀ i, Finset (X i))
    (d : ∀ k i, Basis (↥(patch c C D k i)) F (↥(patch c C D k i) → F))
    (z : ∀ k i, patch c C D k i → ℝ) :=
  ownSpace c C D (fun k i => levelSpan F (d k i) (z k i) (1/(4*Fintype.card I : ℝ)))

omit [Fintype K] in
/-- The marginal identity strengthens the colour-by-colour dimension charge. -/
theorem linear_high_total (hs : 1 < s) (c : I → K) (T : (∀ i, X i) → F)
    (d : ∀ k i, Basis (↥(patch c C D k i)) F (↥(patch c C D k i) → F))
    (z : ∀ k i, patch c C D k i → ℝ)
    (opt : ∀ k, Optimum s (fun _ => 1) (box T (patch c C D k)) (d k) (z k))
    (price : ∀ k, boxEnergy s T (patch c C D k) ≤ A) :
    ((∑ i, finrank F (linearHigh c C D d z i) : ℕ) : ℝ) ≤
      Fintype.card I * (4*Fintype.card I : ℝ)^(s-1) * A := by
  refine linear_pivot_price hs (fun i => d (c i) i) (fun i => z (c i) i)
    (fun i => LinearMap.funLeft F F (own c C D i)) (fun i => (opt (c i)).cover.1 i) ?_
  intro i
  have marg := (opt (c i)).axis_sum hs i
  simp only [one_mul] at marg
  exact marg.trans_le ((opt (c i)).energy_eq.symm.trans_le (price (c i)))

theorem linear_patch_contraction {W : I → Type*} [∀ i, Fintype (W i)]
    (hs : 1 < s) (hs' : s ≤ 2) (c : I → K) (T : (∀ i, X i) → F)
    (d : ∀ k i, Basis (↥(patch c C D k i)) F (↥(patch c C D k i) → F))
    (z : ∀ k i, patch c C D k i → ℝ)
    (opt : ∀ k, Optimum s (fun _ => 1) (box T (patch c C D k)) (d k) (z k))
    (price : ∀ k, boxEnergy s T (patch c C D k) ≤ A)
    (core : (1-colourTolerance s (Fintype.card K))*A ≤ boxEnergy s T C)
    (upper : boxEnergy s T Z ≤ A) (inc : ∀ i, C i ⊆ Z i)
    (q : ∀ i, Z i → D i) (hq : ∀ i x, (q i x).val = x.val)
    (M : ∀ i, (↥(Z i) → F) →ₗ[F] (W i → F))
    (kill : ∀ i, (linearHigh c C D d z i).map (LinearMap.funLeft F F (q i)) ≤ LinearMap.ker (M i)) :
    energy s (fun _ => 1) (fun _ : Unit => act M (box T Z ())) ≤ A/2 := by
  let Y := fun k i => ↥(patch c C Z k i)
  have sub (i : I) : Z i ⊆ D i := by
    intro x hx
    simpa only [hq] using (q i ⟨x,hx⟩).property
  let L := fun k i => LinearMap.funLeft F F (pick (patch_sub c inc k) i)
  let N := fun k i => LinearMap.funLeft F F (pick (patch_mono c C sub k) i)
  have common (k : K) (r : Unit) : act (L k) (box T Z r) = act (N k) (box T (patch c C D k) r) :=
    (patch_action T (patch_sub c inc k)).trans (patch_action T (patch_mono c C sub k)).symm
  have lower (k : K) : (1-colourTolerance s (Fintype.card K))*A ≤
      energy s (fun _ => 1) (fun r : Unit => act (L k) (box T Z r)) := by
    have eq : (fun r : Unit => act (L k) (box T Z r)) = box T (patch c C Z k) :=
      funext fun _ => patch_action T (patch_sub c inc k)
    rw [eq]
    exact core.trans (box_mono hs T (core_patch c inc k))
  have ref (k : K) : pathEnergy s (fun _ => 1) (z k) ≤ A := (opt k).energy_eq.symm.trans_le (price k)
  have : Nonempty K := Nonempty.map c inferInstance
  refine (linear_family_contraction (Y:=Y) (T:=box T Z) (D:=fun k => box T (patch c C D k))
    hs hs' (fun _ => zero_lt_one) upper (fun k => (opt k).cover) ref c (fun _ => id) L N common lower
    (fixed_projection F c inc) M id (fun i => patch_kernel c inc sub
      (fun k j => levelSpan F (d k j) (z k j) (1/(4*Fintype.card I : ℝ))) q hq i (M i) (kill i))).trans_eq ?_
  rw [← half_cost hs (by positivity : 0 < (Fintype.card K : ℝ)) A]
  ring
end Boxes

/-- Choose a single linear-cut interpolation plan before taking the maximum
on the residual sides. Its high spaces are the actual optimal reference flags. -/
theorem linear_colour_step {I K L F : Type} [Fintype I] [Nonempty I] [Fintype K] [Field F]
    {X : I → Type} [∀ i, Fintype (X i)] {R : I → I → Prop} {a : ℝ}
    (ha : 1 ≤ a) (symm : ∀ {i j}, R i j → R j i) (irr : ∀ i, ¬ R i i)
    (c : I → K) (proper : ∀ i j, R i j → c i ≠ c j) (label : ∀ i, X i → L)
    (T : (∀ i, X i) → F) :
    let s := 1+1/a
    let n := (Fintype.card I : ℝ)
    let A := testMaximum s R label T
    let b := ⌊8*a^2*(2*n)^s*Fintype.card K*A⌋₊
    ∃ (C : ∀ i, Finset (X i)) (V : ∀ i, Submodule F (↥(side R label C i) → F)) (p : Plan R label C V),
      Admissible R label C ∧ (∀ i, (C i).card ≤ b) ∧
      ((∑ i, (p.piv i).card : ℕ) : ℝ) ≤ n*(4*n)^(s-1)*A ∧
      testMaximum s R (fun i (x : p.finalSide i) => label i x.val) (p.residual T) ≤ A/2 := by
  intro s n A b
  have : Nonempty K := Nonempty.map c inferInstance
  have hc : 1 ≤ (Fintype.card K : ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card K from Fintype.card_pos)
  have ap : 0 < a := by linarith
  have hs : 1 < s := lt_add_of_pos_right _ (one_div_pos.mpr ap)
  have hs' : s ≤ 2 := by unfold s; linarith only [(div_le_one ap).mpr ha]
  obtain ⟨C,adm,small,core⟩ := maximizing_core ha hc R label T
  let D := side R label C
  choose d z opt _ using fun k => exists_optimum hs (fun _ => zero_le_one) (box T (patch c C D k))
  have price (k : K) : boxEnergy s T (patch c C D k) ≤ A :=
    box_le_maximum s T (patch_admissible (R:=R) symm adm c proper k)
  let V := linearHigh c C D d z
  obtain ⟨p⟩ := plan_exists (R:=R) (label:=label) (C:=C) (F:=F) symm irr V
  refine ⟨C,V,p,adm,small,(Nat.cast_le.mpr p.size).trans (linear_high_total hs c T d z opt price),?_⟩
  apply residual_maximum (R:=R) hs symm adm p T
  intro Y Z hz inc q hq M kill
  exact linear_patch_contraction hs hs' c T d z opt price core (box_le_maximum s T hz) inc q hq M kill

#print axioms linear_family_contraction
#print axioms linear_high_total
#print axioms linear_patch_contraction
#check linear_colour_step
#print axioms linear_colour_step
end SliceCore.TensorTransport.Power
