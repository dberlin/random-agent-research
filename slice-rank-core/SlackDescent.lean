module

public import SlackProtectProfile
public import JointLeading

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical Module Submodule JointKernel

variable {F E σ V B D I J : Type} [Field F] [Field E] {X : I → Type} {s : I} {q e l : ℕ}

/-- Independent indeterminates, never specialized to elements of a witness field. -/
abbrev ProbeField (σ F : Type) [Field F] := FractionRing (MvPolynomial σ F)

def probeEmbedding (σ : Type) (g : F →+* E) : ProbeField σ F →+* ProbeField σ E :=
  IsFractionRing.map (MvPolynomial.map_injective (σ := σ) g g.injective)

theorem probeEmbedding_poly (g : F →+* E) (p : MvPolynomial σ F) :
    probeEmbedding σ g (algebraMap _ (ProbeField σ F) p) =
      algebraMap _ (ProbeField σ E) (MvPolynomial.map g p) := by
  unfold probeEmbedding IsFractionRing.map
  rw [IsLocalization.map_eq]

theorem probeEmbedding_const (σ : Type) (g : F →+* E) (c : F) :
    probeEmbedding σ g (algebraMap F (ProbeField σ F) c) =
      algebraMap E (ProbeField σ E) (g c) := by
  rw [IsScalarTower.algebraMap_apply F (MvPolynomial σ F) (ProbeField σ F),
    IsScalarTower.algebraMap_apply E (MvPolynomial σ E) (ProbeField σ E),
    probeEmbedding_poly, MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]

/-- One ground space works for every constant vector orthogonal to the symbolic
kernel, even when the field containing that vector varies. -/
theorem symbolic_kernel_descent [Fintype V] [Fintype B]
    (A : (V → ProbeField σ F) →ₗ[ProbeField σ F] (B → ProbeField σ F)) :
    ∃ W : Submodule F (V → F), finrank F ((V → F) ⧸ W) ≤ Fintype.card B ∧
      ∀ a ∈ W, ∀ (E : Type) [Field E] (g : F →+* E) (y : V → E),
        (∀ b ∈ LinearMap.ker A, (fun v => probeEmbedding σ g (b v)) ⬝ᵥ
          (fun v => algebraMap E (ProbeField σ E) (y v)) = 0) →
        (fun v => g (a v)) ⬝ᵥ y = 0 := by
  obtain ⟨_,_⟩ := exists_wellFoundedGT σ
  let m : MonomialOrder σ := MonomialOrder.lex
  let W := initialSpace m (LinearMap.ker A)
  refine ⟨W,?_,?_⟩
  · have dim := W.finrank_quotient_add_finrank
    have rank := A.finrank_range_add_finrank_ker
    have bound := (LinearMap.range A).finrank_le
    rw [finrank_pi, show finrank F W = finrank (ProbeField σ F) (LinearMap.ker A) from
      finrank_initialSpace m (LinearMap.ker A)] at dim
    rw [finrank_pi] at rank bound
    omega
  intro a ha E _ g y orth
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨p,d,hp,_,cp⟩ := ha
    have van := orth _ hp
    rw [dotProduct_comm] at van ⊢
    have eq : ∑ v, MvPolynomial.C (y v) * MvPolynomial.map g (p v) = 0 := by
      apply IsFractionRing.injective (MvPolynomial σ E) (ProbeField σ E)
      simpa only [dotProduct, probeEmbedding_poly, map_sum, map_mul, map_zero,
        IsScalarTower.algebraMap_apply E (MvPolynomial σ E) (ProbeField σ E),
        MvPolynomial.algebraMap_eq] using van
    simpa [dotProduct, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_map, cp] using congrArg (fun z : MvPolynomial σ E => z.coeff d) eq
  | zero => simp
  | add a b _ _ ha hb =>
    rw [show (fun v => g ((a+b) v)) = (fun v => g (a v)) + fun v => g (b v) by
      ext; simp, add_dotProduct, ha, hb, zero_add]
  | smul c a _ ha =>
    rw [show (fun v => g ((c • a) v)) = g c • (fun v => g (a v)) by
      ext; simp, smul_dotProduct, ha, smul_zero]

/-- Only the linear representation of a row is extended. -/
def RowSystem.toField (G : RowSystem X F s l) (g : F →+* E) : RowSystem X E s l where
  block := G.block
  contains := G.contains
  gen j x := g (G.gen j x)
  dep j x y h := congrArg g (G.dep j x y h)

theorem RowSystem.toField_mem (G : RowSystem X F s l) (g : F →+* E)
    {T : (∀ i, X i) → F} (h : T ∈ G.space) :
    (fun x => g (T x)) ∈ (G.toField g).space := by
  obtain ⟨u,hu,rfl⟩ := h
  refine ⟨fun j x => g (u j x), fun j x y h => congrArg g (hu j x y h), ?_⟩
  funext x
  simp only [toField, Finset.sum_apply, Pi.mul_apply, map_sum, map_mul]

/-- Separation after applying one linear map forces every profile to
annihilate the joint kernel of the probed rows. -/
private theorem annihilate [Fintype V] [Fintype J] (P : (B → E) →ₗ[E] (D → E))
    (S : Submodule E (B → E)) (H : B → E) (sep : P H ∉ S.map P)
    (R : J → V → B → E) (c : J → E) (y b : V → E)
    (mem : ∀ v, (∑ j, c j • R j v) - y v • H ∈ S)
    (van : ∀ j, ∑ v, b v • P (R j v) = 0) : b ⬝ᵥ y = 0 := by
  have sub : (∑ v, b v • P ((∑ j, c j • R j v) - y v • H)) ∈ S.map P :=
    (S.map P).sum_mem fun v _ => (S.map P).smul_mem _ (mem_map_of_mem (mem v))
  have z : (∑ v, b v • P (∑ j, c j • R j v)) = 0 := by
    simp only [map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by
      simp_rw [smul_comm (b _) (c j), ← Finset.smul_sum, van, smul_zero]
  simp only [map_sub, smul_sub, Finset.sum_sub_distrib, z, zero_sub, map_smul,
    smul_smul, ← Finset.sum_smul] at sub
  by_contra ne
  exact sep (((S.map P).smul_mem_iff ne).mp ((S.map P).neg_mem_iff.mp sub))

variable [Fintype I] [∀ i, Fintype (X i)]

/-- One matrix for all fields and systems. The price and nonmembership
hypotheses are imposed only in `E`, before adjoining any variables. -/
def SymbolicProbe (P : Matrix D (∀ i, X i) (ProbeField σ F)) (s : I) (q e : ℕ) : Prop :=
  ∀ (E : Type) [Field E] (g : F →+* E) (l : ℕ), l < q →
    ∀ G : RowSystem X E s l, G.Qualifies e → ∀ H : (∀ i, X i) → E,
      (∀ x v, H (Function.update x s v) = H x) → H ∉ G.space →
      let i := algebraMap E (ProbeField σ E)
      let L := (P.map (probeEmbedding σ g)).mulVecLin
      L (fun x => i (H x)) ∉ (G.toField i).space.map L

/-- Theorem 24, simultaneous transfer: one common symbolic probe costs
exactly one copy of its output budget per original table. -/
theorem profileBound_of_symbolicProbe [Fintype J] [Fintype D]
    (U : J → (∀ i, X i) → F) {P : Matrix D (∀ i, X i) (ProbeField σ F)}
    (h : SymbolicProbe P s q e) : ProfileBound U s q e (Fintype.card J * Fintype.card D) := by
  let K := ProbeField σ F
  let A : Matrix (J × D) (X s) K := Matrix.of fun jd v =>
    P.mulVec (fun x => algebraMap F K (U jd.1 (Function.update x s v))) jd.2
  obtain ⟨W,dim,descend⟩ := symbolic_kernel_descent A.mulVecLin
  rw [Fintype.card_prod] at dim
  refine ⟨W,dim,?_⟩
  intro a ha E _ g c l hl G hg H dep out y mem
  apply descend a ha E g y
  intro b hb
  let i := algebraMap E (ProbeField σ E)
  let L := (P.map (probeEmbedding σ g)).mulVecLin
  let R (j : J) (v : X s) := fun x => i (g (U j (Function.update x s v)))
  apply annihilate L (G.toField i).space _ (h E g l hl G hg H dep out) R (fun j => i (c j))
  · intro v
    convert G.toField_mem i (mem v) using 1
    funext x
    simp only [R, i, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, map_sum, map_sub,
      map_mul]
  · intro j
    funext d
    have eq := congrArg (probeEmbedding σ g) (congrFun (LinearMap.mem_ker.mp hb) (j,d))
    simpa only [A, K, L, R, i, Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.of_apply,
      Matrix.map_apply, dotProduct, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_sum, map_mul, map_zero, probeEmbedding_const, mul_comm] using eq

#check symbolic_kernel_descent
#print axioms symbolic_kernel_descent
#check SymbolicProbe
#check profileBound_of_symbolicProbe
#print axioms profileBound_of_symbolicProbe
end SliceCore.Block.Rectangular.Slack
