module

public import JointPivot
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule MvPolynomial
open scoped MonomialOrder nonZeroDivisors

variable {k σ I : Type} [Field k] (m : MonomialOrder σ)

/-- Take one coefficient in every coordinate, above which the entire polynomial
vector vanishes. Clearing denominators is implicit in the choice of the vector. -/
def tops (S : Submodule (FractionRing (MvPolynomial σ k))
    (I → FractionRing (MvPolynomial σ k))) : Set (I → k) :=
  {v | ∃ (p : I → MvPolynomial σ k) (d : σ →₀ ℕ),
    (fun i => algebraMap (MvPolynomial σ k) _ (p i)) ∈ S ∧
    (∀ i, m.degree (p i) ≼[m] d) ∧ (∀ i, (p i).coeff d = v i)}

def initialSpace (S : Submodule (FractionRing (MvPolynomial σ k))
    (I → FractionRing (MvPolynomial σ k))) := span k (tops m S)

theorem tops_mono : Monotone (tops (k := k) (I := I) m) := by
  rintro S T h v ⟨p,d,hp,hd,hv⟩
  exact ⟨p,d,h hp,hd,hv⟩

private theorem tops_vanish (S : Submodule (FractionRing (MvPolynomial σ k))
    (I → FractionRing (MvPolynomial σ k))) (i : I) (h : ∀ w ∈ S, w i = 0) :
    ∀ v ∈ tops m S, v i = 0 := by
  rintro v ⟨p,d,hp,_,hv⟩
  have hz : p i = 0 := IsFractionRing.injective (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))
    ((h _ hp).trans (map_zero _).symm)
  rw [← hv, hz]
  rfl

private theorem tops_pivot [Fintype I] (S : Submodule (FractionRing (MvPolynomial σ k))
    (I → FractionRing (MvPolynomial σ k))) (ne : S ≠ ⊥) :
    ∃ i, (∃ w ∈ S, w i ≠ 0) ∧ (∃ v ∈ tops m S, v i ≠ 0) := by
  let R := MvPolynomial σ k
  let F := FractionRing R
  obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) w
  choose p hp using fun i => show ∃ a : R, algebraMap R F a = (b : R) • w i from hb i
  have eq : (fun i => algebraMap R F (p i)) = algebraMap R F b.val • w := by
    funext i
    rw [hp, Algebra.smul_def, Pi.smul_apply, smul_eq_mul]
  have nz : algebraMap R F b.val ≠ 0 := fun h => nonZeroDivisors.coe_ne_zero b
    (IsFractionRing.injective R F (h.trans (map_zero _).symm))
  let A := Finset.univ.filter fun i => p i ≠ 0
  have ha : A.Nonempty := by
    by_contra! empty
    apply smul_ne_zero nz nw
    rw [← eq]
    funext i
    have : p i = 0 := by
      by_contra hi
      exact (Finset.ne_empty_of_mem (show i ∈ A from Finset.mem_filter.mpr
        ⟨Finset.mem_univ i,hi⟩)) empty
    rw [this, map_zero, Pi.zero_apply]
  obtain ⟨i, hi, hmax⟩ := A.exists_max_image (fun j => m.toSyn (m.degree (p j))) ha
  have pi := (Finset.mem_filter.mp hi).2
  have mem : (fun j => algebraMap R F (p j)) ∈ S := eq.symm ▸ S.smul_mem _ hw
  refine ⟨i, ⟨_, mem, fun h => pi (IsFractionRing.injective R F (h.trans (map_zero _).symm))⟩,
    (fun j => (p j).coeff (m.degree (p i))), ⟨p, _, mem, ?_, fun _ => rfl⟩,
    m.coeff_degree_ne_zero_iff.mpr pi⟩
  intro j
  by_cases hj : p j = 0
  · rw [hj, m.degree_zero]; exact m.toSyn_monotone bot_le
  exact hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

/-- Cross-multiplication clears a pivot exactly, even if the leading
coefficients cancel. The product bound uses the same monomial on both sides. -/
private theorem tops_cancel (S : Submodule (FractionRing (MvPolynomial σ k))
    (I → FractionRing (MvPolynomial σ k))) (i : I) :
    ∀ u ∈ tops m S, ∀ v ∈ tops m S,
      u i • v - v i • u ∈ tops m (S ⊓ LinearMap.ker (LinearMap.proj i)) := by
  rintro u ⟨p,a,hp,dp,cp⟩ v ⟨q,b,hq,dq,cq⟩
  let e := algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))
  refine ⟨fun j => p i * q j - p j * q i, a+b, ⟨?_, ?_⟩, ?_, ?_⟩
  · have h := S.sub_mem (S.smul_mem (e (p i)) hq) (S.smul_mem (e (q i)) hp)
    have eq : (fun j => e (p i * q j - p j * q i)) =
        e (p i) • (fun j => e (q j)) - e (q i) • (fun j => e (p j)) := by
      funext j
      simp only [map_sub, map_mul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    exact eq.symm ▸ h
  · change e (p i * q i - p i * q i) = 0
    rw [sub_self, map_zero]
  · have bound (r s : I) : m.degree (p r * q s) ≼[m] a+b := by
      refine m.degree_mul_le.trans ?_
      rw [map_add, map_add]
      exact add_le_add (dp r) (dq s)
    exact fun j => m.degree_sub_le.trans (sup_le (bound i j) (bound j i))
  · intro j
    simp only [coeff_sub, m.coeff_mul_of_add_of_degree_le (dp i) (dq j),
      m.coeff_mul_of_add_of_degree_le (dp j) (dq i), cp, cq, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Specialization preserves dimension over any base field, without
requiring a point at which any prescribed denominator survives. -/
theorem finrank_initialSpace [Fintype I] (S : Submodule (FractionRing (MvPolynomial σ k))
    (I → FractionRing (MvPolynomial σ k))) :
    finrank k (initialSpace m S) = finrank (FractionRing (MvPolynomial σ k)) S := by
  unfold initialSpace
  refine finrank_initial (F := FractionRing (MvPolynomial σ k)) (k := k) (I := I)
    (tops m) (tops_mono m) ?_ (tops_pivot m) (tops_vanish m) (tops_cancel m) S
  intro v hv
  funext i
  exact tops_vanish m ⊥ i (fun w hw => congrFun (show w = 0 from hw) i) v hv

#check finrank_initialSpace
#print axioms finrank_initialSpace
end SliceCore.Block.JointKernel
