module

public import RankChartError
public import RankReturn

@[expose] public section
noncomputable section
namespace PartitionRank.Chart
open Classical Finset MvPolynomial Contract GraphWitness

variable {k : ℕ} {J X F I : Type*} [Field F]

def mask (A : I → Set X) : MvPolynomial (I × X) F →+* MvPolynomial (I × X) F :=
  eval₂Hom C fun u => if u.2 ∈ A u.1 then MvPolynomial.X u else 0

theorem mask_zero (A : I → Set X) (p : MvPolynomial (I × X) F) :
    eval 0 (mask A p) = eval 0 p := by
  have h : (eval (0 : I × X → F)).comp (mask A) = eval 0 := by
    ext a <;> simp [mask,apply_ite]
  exact DFunLike.congr_fun h p

theorem mask_deriv (A : I → Set X) (u : I × X) (hu : u.2 ∈ A u.1)
    (p : MvPolynomial (I × X) F) : mask A (pderiv u p) = pderiv u (mask A p) := by
  have var (v : I × X) : mask A (pderiv u (MvPolynomial.X v : MvPolynomial (I × X) F)) =
      pderiv u (mask A (MvPolynomial.X v)) := by
    by_cases h : v = u
    · subst v; simp [mask,hu]
    · by_cases hv : v.2 ∈ A v.1 <;> simp [mask,hv,pderiv_X,h]
  induction p using MvPolynomial.induction_on with
  | C => simp [mask]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p v hp => rw [pderiv_mul,map_add,map_mul,map_mul,hp,var,map_mul,pderiv_mul]

theorem mask_mixed (A : I → Set X) (x : I → X) (hx : Accepts A x)
    (s : List I) (p : MvPolynomial (I × X) F) :
    mask A ((polynomialDirections I X F).mixed s x p) =
      (polynomialDirections I X F).mixed s x (mask A p) := by
  induction s generalizing p with
  | nil => rfl
  | cons i s ih =>
    rw [Directions.mixed,Directions.mixed,ih]
    exact congrArg ((polynomialDirections I X F).mixed s x) (mask_deriv A (i,x i) (hx i) p)

variable [Fintype X] [Fintype J] {E : System k J X F} {allow : (Fin k → Set X) → Prop}
variable (G : Frame E allow) {z : Fin k → X → P k X F}

/-- One ground point preserves *every* active row on the chosen box.
No substitution involving any other box is needed. -/
theorem Frame.specialize_rows [Infinite F] (hz : G.At MvPolynomial.C free z)
    (D : (Slot (Fin k) → X) → F) (A : Axis k → Set X)
    (ok : allow (fun i => G.C i ∪ A (some i))) :
    ∃ v, E.Solves (RingHom.id F) v ∧ System.Supported (fun i => G.C i ∪ A (some i)) v ∧
      ∀ x, Accepts A x → row D z x ≠ 0 → matrix (RingHom.id F) v D (x none) (x none) ≠ 0 := by
  let d := E.witness G.B MvPolynomial.C z
  let f (a : X) := mask A (entry D z a)
  let s := univ.filter fun a => f a ≠ 0
  have nz : mask A d ≠ 0 := by
    intro h
    have bad := congrArg (eval (0 : Axis k × X → F)) h
    have e : (eval (0 : Axis k × X → F)).comp MvPolynomial.C = RingHom.id F := by ext; simp
    unfold d at bad
    rw [mask_zero,map_zero,E.natural_witness,e,G.at_zero hz] at bad
    exact (prod_ne_zero_iff.mpr (fun i _ => G.unit i)) bad
  have nzs : ∏ i ∈ s, f i ≠ 0 := prod_ne_zero_iff.mpr fun _ h => (mem_filter.mp h).2
  obtain ⟨a,ha⟩ := regularPoint (mul_ne_zero nz nzs)
  rw [map_mul,map_prod,mul_ne_zero_iff,prod_ne_zero_iff] at ha
  let ψ := (eval a).comp (mask A)
  have ec : ψ.comp (MvPolynomial.C : F →+* P k X F) = RingHom.id F := by ext; simp [ψ,mask]
  let v (i : Fin k) (x : X) := ψ (z i x)
  have ne : E.witness G.B (RingHom.id F) v ≠ 0 := by
    have h : ψ (E.witness G.B MvPolynomial.C z) ≠ 0 := ha.1
    rw [E.natural_witness,ec] at h
    exact h
  have atv := G.natural hz ψ
  rw [ec] at atv
  have supp : System.Supported (fun i => G.C i ∪ A (some i))
      (fun i x => ψ (free i x)) := by
    intro i x hx
    have h : x ∉ A (some i) := fun hm => hx (Or.inr hm)
    simp [ψ,free,mask,h]
  refine ⟨v,G.solves_at atv _ ok (fun _ _ h => Or.inl h) supp ne,
    G.stays atv _ (fun _ _ h => Or.inl h) supp,?_⟩
  intro x hx hr
  have hf : x none ∈ s := by
    refine mem_filter.mpr ⟨mem_univ _,fun h => hr ?_⟩
    unfold row
    rw [← mask_zero A,mask_mixed A x hx,show mask A (entry D z (x none)) = 0 from h,
      Directions.mixed_zero,map_zero]
  have h : ψ (entry D z (x none)) ≠ 0 := ha.2 _ hf
  have c (u : F) : ψ (MvPolynomial.C u) = u := DFunLike.congr_fun ec u
  simp only [entry,map_sum,map_mul,map_prod,c] at h
  intro he
  apply h
  refine Eq.trans ?_ he
  exact sum_congr Center.univ_eq fun _ _ => rfl

end PartitionRank.Chart
end
