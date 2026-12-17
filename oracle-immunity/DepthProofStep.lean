module
public import DepthProofRoot
public import DepthProofReduce

@[expose] public section
noncomputable section
namespace Oracle.PH.Depth
open Finset
open scoped Classical

variable {ι κ Ω : Type}

def join (x : ι → κ → Ω) : ι × κ → Ω := fun u => x u.1 u.2

def zeros (x : ι × κ → Bool) (i : ι) : Bool := if ∀ j, x (i,j) = false then true else false

theorem Thin.constant {w : ℕ} (hw : 0 < w) (r d : ℕ) (b a : Bool) :
    Thin w r d b (fun _ : ι → Bool => a) := by
  induction d generalizing b with
  | zero => exact fun _ he => ⟨∅,by simp,fun _ _ => he⟩
  | succ d ih =>
    exact ⟨1,hw,fun _ _ => a,fun _ => ih _,fun _ => by simp⟩

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Ω]
    {τ : ℝ} {m j : ℕ} {L : Law Ω}

theorem grouping (p : ι × κ → Ω → ℝ) (f : (ι × κ → Ω) → ℝ) :
    ∑ z, wt p z * f z = ∑ u : ι → κ → Ω, wt (fun i => wt (fun j => p (i,j))) u * f (join u) := by
  apply Fintype.sum_equiv (Equiv.curry ι κ Ω)
  intro x
  unfold wt
  rw [Fintype.prod_prod_type]; rfl

theorem integrate_kernel (t : ι → κ → ℝ) (τ : ℝ) (f : TestFn (ι × κ)) (T : TestFn ι) :
    performance (join t) f (fun x => T (zeros x)) =
    ∑ x, wt (fun i => kernel τ (t i)) x * performance (fun i => residual τ (x i))
      (fun z => f (expose x z)) T := by
  unfold performance prior
  rw [grouping]
  change (∑ u, wt (fun i => prior (t i)) u * ind (f (join u) = T (zeros (join u)))) = _
  rw [disintegrate _ (fun i => kernel τ (t i)) (fun _ => fun s => coin (residual τ s))
    (fun _ s b => value s b) (fun i => kernel_split τ (t i))]
  apply sum_congr rfl
  intro x _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro z _
  rw [← mul_assoc,← mul_assoc]
  by_cases hw : wt (fun i => kernel τ (t i)) x * wt (fun i => coin (residual τ (x i))) z = 0
  · rw [hw,zero_mul,zero_mul]
  have he : zeros (expose x z) = z := by
    funext i
    have hp : kernel τ (t i) (x i) * coin (residual τ (x i)) (z i) ≠ 0 := by
      intro hn
      apply hw
      unfold wt; rw [← prod_mul_distrib]
      exact prod_eq_zero (mem_univ i) hn
    have e := exposed_blank _ _ hp
    unfold zeros expose
    simp only [e]; simp
  change _ * ind (f (expose x z) = T (zeros (expose x z))) = _
  rw [he]

theorem integrate_lift (h : Small τ) (g : Good L τ m j)
    (F : (ι → (Fin (midWidth m) → Ω) × Cell (Fin (midWidth m))) → TestFn ι) (T : TestFn ι) :
    score (liftLaw h g) F T =
      ∑ u : ι → Fin (midWidth m) → Ω, wt (fun _ => wt (fun _ => L.p)) u *
        ∑ x : Rest ι (Fin (midWidth m)), wt (fun i => kernel τ (fun j => L.bias (u i j))) x *
          performance (fun i => residual τ (x i)) (F (fun i => (u i,x i))) T := by
  unfold score
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow ι
    (fun _ => Fin (midWidth m) → Ω) (fun _ => Cell (Fin (midWidth m))))
  intro v
  simp only [liftLaw,wt,prod_mul_distrib,mul_assoc,Equiv.arrowProdEquivProdArrow_apply]

theorem step_bound {w d r : ℕ} {side : Bool} (h : Small τ) (g : Good L τ m j)
    (hw : 0 < w) (hr : r*τ ≤ 1/4)
    (f : (ι × Fin (midWidth m) → Ω) → TestFn (ι × Fin (midWidth m)))
    (hf : ∀ u, Thin w r (d+1) (!side) (f u)) (T : TestFn ι)
    (B : ℝ) (H : ∀ F, (∀ u, Thin w r d (!side) (F u)) → score (liftLaw h g) F T ≤ B) :
    score L f (fun x => T (zeros x)) ≤ B + (w:ℝ)^(d+1) * δ (r+1) := by
  let K := Fin (midWidth m)
  let G (u : ι → K → Ω) (x : Rest ι K) := fun z => f (join u) (expose x z)
  let F (v : ι → (K → Ω) × Cell K) :=
    let a := G (fun i => (v i).1) (fun i => (v i).2)
    if Thin w r d (!side) a then a else fun _ => false
  have hF (u) : Thin w r d (!side) (F u) := by
    unfold F; dsimp only; split
    · assumption
    · exact Thin.constant hw _ _ _ _
  refine le_trans ?_ (add_le_add (H F hF) le_rfl)
  rw [integrate_lift]
  unfold score
  rw [grouping]
  have hn : ∑ u : ι → K → Ω, wt (fun _ => wt (fun _ => L.p)) u = 1 :=
    norm _ (fun _ => norm _ (fun _ => L.total))
  conv_rhs => rhs; rw [← one_mul ((w:ℝ)^(d+1) * δ (r+1)),← hn, sum_mul]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro u _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (pos _ (fun _ => pos _ (fun _ => L.nonneg)) _)
  let t (i : ι) (j : K) := L.bias (u i j)
  change performance (join t) _ _ ≤ _
  rw [integrate_kernel t τ]
  refine le_trans ?_ (add_le_add le_rfl (projected_layer h (fun i => g.block (u i)) hr (hf (join u))))
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (pos _ (fun i => kernel_pos h (g.block (u i))) _)
  have hs : Sparse τ (fun i => residual τ (x i)) := by
    constructor
    · intro i; unfold residual; split; exact h.lo.le; exact ind_pos _
    · intro i; unfold residual; split
      · exact Or.inl le_rfl
      · unfold ind; split; exact Or.inr rfl; exact Or.inl h.lo.le
  change performance _ (G u x) T ≤ performance _ (F (fun i => (u i,x i))) T +
    ind (¬Thin w r d (!side) (G u x))
  by_cases he : Thin w r d (!side) (G u x)
  · simp only [F,ite_eq_left he,ind_no (not_not.mpr he),add_zero,le_refl]
  · rw [ind_yes he]
    exact (performance_cap h hs _ _).trans (le_add_of_nonneg_left (performance_pos h hs _ _))

#print axioms step_bound
end Oracle.PH.Depth
end
