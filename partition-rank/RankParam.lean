module

public import RankFirst
public import RankPrepare

@[expose] public section
noncomputable section
namespace PartitionRank.Center
open Classical Finset Probe Contract MvPolynomial

variable {X J σ F K : Type*} [Field F] [Field K] {k : ℕ}

abbrev Params (k : ℕ) (J σ : Type*) := σ ⊕ (Fin k × J)

private theorem extend (ψ : F →+* K) (S : Type*) :
    ∃ φ : RatFamily S F →+* RatFamily S K,
      (∀ b, φ (const b) = const (ψ b)) ∧ (∀ i : S, φ (indet i) = indet i) := by
  let e := (algebraMap (MvPolynomial S K) (RatFamily S K)).comp
    (MvPolynomial.map ψ : MvPolynomial S F →+* MvPolynomial S K)
  have inj : Function.Injective e := (IsFractionRing.injective _ _).comp (map_injective ψ ψ.injective)
  refine ⟨IsFractionRing.lift inj,?_,?_⟩
  · intro b; simp [const,liftPoly,IsFractionRing.lift_algebraMap,e]
  · intro i; simp [indet,liftPoly,IsFractionRing.lift_algebraMap,e]

variable [Fintype J] [Fintype X]

abbrev Family (k : ℕ) (J σ X F : Type*) [Field F] :=
  MvPolynomial (Params k J σ) (RatFamily (Vars k J X) F)

def line (i : Fin k) (x : X) : Family k J σ X F :=
  C (center i x) + ∑ j : J, MvPolynomial.X (Sum.inr (i,j)) * C (column i j x)

def promote (k : ℕ) (J X : Type*) (p : MvPolynomial σ F) : Family k J σ X F :=
  rename Sum.inl (MvPolynomial.map (embed k J X F) p)

def family (J : Type*) [Fintype J] (T : (Slot (Fin k) → X) → MvPolynomial σ F)
    (a b : X) : Family k J σ X F :=
  ∑ y : Fin k → X, promote k J X (T (put a b y)) * ∏ i, line i (y i)

omit [Fintype X] in
private theorem degree_line (i : Fin k) (x : X) :
    (line i x : Family k J σ X F).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  refine max_le (by simp) (totalDegree_finsetSum_le ?_)
  intro j _
  exact (totalDegree_mul _ _).trans (by simp)

theorem degree (T : (Slot (Fin k) → X) → MvPolynomial σ F) (b : ℕ)
    (hd : ∀ x, (T x).totalDegree ≤ b) (i j : X) :
    (family J T i j).totalDegree ≤ b+k := by
  unfold family
  apply totalDegree_finsetSum_le
  intro y _
  apply (totalDegree_mul _ _).trans
  apply Nat.add_le_add
  · apply (totalDegree_rename_le _ _).trans
    apply le_trans _ (hd (put i j y))
    unfold totalDegree
    apply Finset.sup_mono
    intro a ha
    rw [MvPolynomial.mem_support_iff] at ha ⊢
    intro e
    exact ha (by rw [MvPolynomial.coeff_map,e,map_zero])
  · apply (totalDegree_finsetProd _ _).trans
    simpa using sum_le_sum (s := univ) (fun t _ => degree_line (J := J) (σ := σ) (F := F) t (y t))

/-- The universal small-parameter family is evaluated only after the probe
was chosen. The center and column variables are in its coefficient field. -/
theorem realize (T : (Slot (Fin k) → X) → MvPolynomial σ F)
    (ψ : MvPolynomial σ F →+* K) (v : Fin k → J → RatFamily (Vars k J X) K) :
    ∃ φ : Family k J σ X F →+* RatFamily (Vars k J X) K,
      ∀ a b, φ (family J T a b) = matrix (embed k J X K) (probe v) (ψ ∘ T) a b := by
  obtain ⟨e,hc,hx⟩ := extend (ψ.comp C) (Vars k J X)
  let u := Sum.elim (fun i => embed k J X K (ψ (MvPolynomial.X i)))
    (fun j : Fin k × J => v j.1 j.2)
  let φ : Family k J σ X F →+* RatFamily (Vars k J X) K := eval₂Hom e u
  have hl (i : Fin k) (x : X) : φ (line i x) = probe v i x := by
    simp [line,probe,φ,center,column,hx,u]
  have hp (p : MvPolynomial σ F) : φ (promote k J X p) = embed k J X K (ψ p) := by
    induction p using MvPolynomial.induction_on with
    | C b =>
      change φ (rename Sum.inl (MvPolynomial.map _ (C b))) = _
      rw [map_C,rename_C]
      exact (eval₂Hom_C _ _ _).trans (hc b)
    | add p q h g =>
      unfold promote at *
      rw [map_add,map_add,map_add,h,g,map_add,map_add]
    | mul_X p i h =>
      unfold promote at *
      rw [map_mul,map_mul,map_mul,h,map_mul,map_mul,map_X,rename_X]
      simp [φ,u]
  refine ⟨φ,fun a b => ?_⟩
  simp only [family,map_sum,map_mul,map_prod,hp,hl,matrix,Function.comp_apply]
  exact sum_congr univ_eq (fun _ _ => rfl)

end PartitionRank.Center
end
