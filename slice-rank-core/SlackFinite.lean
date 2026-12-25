module

public import SlackDescent
public import SlackExtend
public import Descent

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical Module Submodule
variable {I J F : Type} [Fintype I] [Fintype J] [Field F]

/-- The probe may depend on the whole finite list. Prices and failures are
required only over the individual witness fields. -/
def FiniteProbe (X : I → Type) [∀ i, Fintype (X i)] (s : I) (q e b : ℕ) : Prop :=
  ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)]
    (K : Type) [Field K] [Infinite K] (f : ∀ j, E j →+* K),
    (∀ j, HasJointLifts (f j)) → ∀ (B : Subfield K) [Infinite B] (l : J → ℕ),
    (∀ j, l j < q) → ∀ G : ∀ j, RowSystem X (E j) s (l j),
    (∀ j, (G j).Qualifies e) → ∀ H : ∀ j, (∀ i, X i) → E j,
    (∀ j x v, H j (Function.update x s v) = H j x) → (∀ j, H j ∉ (G j).space) →
    ∃ (D : Type) (_ : Fintype D) (P : ((∀ i, X i) → K) →ₗ[K] (D → K)),
      Fintype.card D ≤ b ∧
      (∀ j, P (fun x => f j (H j x)) ∉ ((G j).toField (f j)).space.map P) ∧
      ∀ T, (∀ x, T x ∈ B) → ∀ d, P T d ∈ B

#check FiniteProbe
#print axioms FiniteProbe

variable {X : I → Type} [∀ i, Fintype (X i)] {s : I} {q e b : ℕ}

/-- The scalar functional is part of the witness, and can vary with it. -/
private def Extracted (U : J → (∀ i, X i) → F) (s : I) (q e : ℕ) (w : X s → F) : Prop :=
  ∃ (E : Type) (_ : Field E) (g : F →+* E) (c : J → E) (l : ℕ) (_ : l < q)
    (G : RowSystem X E s l) (H : (∀ i, X i) → E) (y : X s → E) (p : E →+ F),
    G.Qualifies e ∧ (∀ x v, H (Function.update x s v) = H x) ∧ H ∉ G.space ∧
    (∀ v, (fun x => ∑ j, c j * g (U j (Function.update x s v))) - y v • H ∈ G.space) ∧
    (∀ a x, p (g a * x) = a * p x) ∧ ∀ v, p (y v) = w v

private theorem extract {V K A D Z : Type} [Field K] [Fintype V] [Fintype Z]
    (P : (A → K) →ₗ[K] (D → K)) (S : Submodule K (A → K)) (H : A → K)
    (out : P H ∉ S.map P) (h : F →+* K) (B : Subfield K)
    (base : ∀ x, h x ∈ B) (d : K →+ K) (comm : ∀ b ∈ B, ∀ x, d (b * x) = b * d x)
    (T : J → V → A → K) (c : J → K) (y : V → K)
    (mem : ∀ v, (∑ j, c j • T j v) - y v • H ∈ S)
    (r : Z → V → F) (z : Z) (dual : ∀ w, ∑ v, h (r w v) * d (y v) = if z = w then 1 else 0)
    (a : Z → K) (inside : ∀ w, a w ∈ B)
    (zero : ∀ j, ∑ w, a w • P (∑ v, h (r w v) • T j v) = 0) : a z = 0 := by
  let M := S.map P
  let R (w : Z) (j : J) := P (∑ v, h (r w v) • T j v)
  let u (w : Z) := ∑ v, h (r w v) * y v
  have row (w : Z) : (∑ j, c j • R w j) - u w • P H ∈ M := by
    have eq := mem_map_of_mem (f := P) (S.sum_mem (t := Finset.univ) fun v _ =>
      S.smul_mem (h (r w v)) (mem v))
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul, map_sub,
      map_sum, map_smul] at eq
    simp only [R, u, map_sum, map_smul, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset J))]
    simpa only [mul_comm (c _) (h _)] using eq
  have hsum := M.sum_mem (t := Finset.univ) fun w _ => M.smul_mem (a w) (row w)
  have hz : ∑ w, a w • (∑ j, c j • R w j) = 0 := by
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by
      simpa only [R, Finset.smul_sum, smul_comm (c j), smul_zero] using
        congrArg (c j • ·) (zero j)
  simp only [smul_sub, Finset.sum_sub_distrib, hz, zero_sub, smul_smul,
    ← Finset.sum_smul] at hsum
  have eq : ∑ w, a w * u w = 0 := by
    by_contra ne
    exact out ((M.smul_mem_iff ne).mp (M.neg_mem_iff.mp hsum))
  have eval (w : Z) : d (u w) = if z = w then 1 else 0 := by
    simp only [u, map_sum, comm _ (base _), dual]
  have de := congrArg d eq
  rw [map_sum, map_zero] at de
  simpa only [comm _ (inside _), eval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] using de

private theorem extracted_card {Z : Type} [Fintype Z] (U : J → (∀ i, X i) → F)
    (probe : FiniteProbe X s q e b) (w : Z → X s → F) (li : LinearIndependent F w)
    (wit : ∀ z, Extracted U s q e (w z)) : Fintype.card Z ≤ Fintype.card J * b := by
  obtain ⟨r, dual⟩ := factor_dual _ li
  unfold Extracted at wit
  choose E inst g c l len G H y p qual dep out mem lin val using wit
  let _ : ∀ z, Field (E z) := inst
  obtain ⟨K, _, _, h, f, agree, lifts⟩ := amalgam_joint E g
  choose t back mul using fun z => retract_field (f z)
  let d (z : Z) := h.toAddMonoidHom.comp ((p z).comp (t z))
  have he (z : Z) (a : F) : f z (g z a) = h a := DFunLike.congr_fun (agree z) a
  have hd (z : Z) (a : F) (x : K) : d z (h a * x) = h a * d z x := by
    change h (p z (t z (h a * x))) = h a * h (p z (t z x))
    rw [← he z a, mul, lin, map_mul, he]
  obtain ⟨L, _, i, B, inf, D, base, comm, ext⟩ := scalar_tower h d hd
  let _ : Infinite L := Infinite.of_injective i i.injective
  let k := i.comp h
  let f' (z : Z) := i.comp (f z)
  obtain ⟨A, _, P, size, keep, inside⟩ :=
    probe Z E L f' (fun z => (lifts z).comp i) B l len G qual H dep out
  let T (j : J) (v : X s) := fun x => k (U j (Function.update x s v))
  let R (u : Z) (j : J) := ∑ v, k (r u v) • T j v
  have ground (u : Z) (j : J) (x : ∀ i, X i) : R u j x ∈ B := by
    simp only [R, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact B.sum_mem fun v _ => B.mul_mem (base _) (base _)
  apply subfield_capacity B size (fun u j => P (R u j))
    (fun u j => inside _ (ground u j))
  intro a ha hz z
  refine extract P _ _ (keep z) k B base (D z) (comm z) T
    (fun j => f' z (c z j)) (fun v => f' z (y z v)) ?_ r z ?_ a ha hz
  · intro v
    convert (G z).toField_mem (f' z) (mem z v) using 1
    funext x
    simp only [T, k, f', RingHom.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, map_sub, map_sum, map_mul, he]
  · intro u
    have eval (v : X s) : d z (f z (y z v)) = h (w z v) := by
      change h (p z (t z (f z (y z v)))) = _
      rw [back, val]
    simp only [f', RingHom.comp_apply, ext, eval]
    by_cases eq : z = u <;>
      simpa [k, eq] using congrArg (fun x => i (h x)) (dual z u)

/-- A finite independent family of extracted profiles suffices for all
extension-field profiles, with one copy of the probe budget per table. -/
theorem profileBound_of_finiteProbe (U : J → (∀ i, X i) → F)
    (probe : FiniteProbe X s q e b) : ProfileBound U s q e (Fintype.card J * b) := by
  obtain ⟨Z, sub, spans, li⟩ := exists_linearIndependent F {w | Extracted U s q e w}
  let _ : Finite Z := li.finite
  let _ : Fintype Z := Fintype.ofFinite Z
  have cap := extracted_card U probe _ li (fun z => sub z.property)
  let A := (Matrix.of fun z : Z => z.val).mulVecLin
  refine ⟨LinearMap.ker A, ?_, ?_⟩
  · have dim := (LinearMap.ker A).finrank_quotient_add_finrank
    have rank := A.finrank_range_add_finrank_ker
    have bound := (LinearMap.range A).finrank_le
    rw [finrank_pi] at bound
    exact (Nat.add_right_cancel (dim.trans rank.symm)).le.trans (bound.trans cap)
  intro a ha E _ g c l len G qual H dep out y mem
  by_contra ne
  let u := (fun v => g (a v)) ⬝ᵥ y
  obtain ⟨r, back, mul⟩ := retract_field g
  let p : E →+ F :=
    { toFun := fun x => r (x * u⁻¹)
      map_zero' := by simp
      map_add' := by intros; simp [add_mul] }
  have lin (t : F) (x : E) : p (g t * x) = t * p x := by
    change r (g t * x * u⁻¹) = t * r (x * u⁻¹)
    rw [mul_assoc, mul]
  have one : p u = 1 := by
    change r (u * u⁻¹) = 1
    rw [mul_inv_cancel₀ ne, ← map_one g, back]
  have member : (fun v => p (y v)) ∈ span F Z := by
    rw [spans]
    exact subset_span ⟨E, inferInstance, g, c, l, len, G, H, y, p, qual, dep, out, mem, lin,
      fun _ => rfl⟩
  have van : ∀ w ∈ span F Z, a ⬝ᵥ w = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rw [dotProduct_comm]
      exact congrFun (LinearMap.mem_ker.mp ha) ⟨w,hw⟩
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, zero_add]
    | smul t x _ hx => rw [dotProduct_smul, hx, smul_zero]
  apply (zero_ne_one : (0 : F) ≠ 1)
  rw [← one]
  unfold u
  rw [dotProduct, map_sum]
  simp only [lin]
  exact (van _ member).symm

#check profileBound_of_finiteProbe
#print axioms profileBound_of_finiteProbe
end SliceCore.Block.Rectangular.Slack
