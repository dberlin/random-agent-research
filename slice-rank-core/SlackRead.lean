module

public import JointRestoreAxis
public import SlackInteriorSplit

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical Finset Module Joint

variable {m n N q : ℕ} {K X Y X' Y' : Type} [Field K]
  {Z : Fin m → Type} (a : (Bool ⊕ Fin m) ≃ Fin n)

abbrev Scan (N : ℕ) (K X : Type) [Field K] := (Fin N → K) →ₗ[K] (X → K)

/-- A product reading in a specified orientation, with possibly different
alphabets on all high axes. No choice of singleton complements occurs here. -/
def readout (P : Scan N K X) (Q : Scan N K Y) (S : ∀ i, Scan N K (Z i)) :
    Table (Fin n) (Fin N) K →ₗ[K] (X → Y → (∀ i, Z i) → K) :=
  ∑ z : Positions n N, (LinearMap.proj z).smulRight (fun x y h =>
    P (Pi.single (z (a (.inl false))) 1) x * Q (Pi.single (z (a (.inl true))) 1) y *
      ∏ i, S i (Pi.single (z (a (.inr i))) 1) (h i))

theorem readout_base (B : Subfield K) (P : Scan N K X) (Q : Scan N K Y)
    (S : ∀ i, Scan N K (Z i))
    (p : ∀ v, (∀ j, v j ∈ B) → ∀ x, P v x ∈ B)
    (r : ∀ v, (∀ j, v j ∈ B) → ∀ y, Q v y ∈ B)
    (s : ∀ i v, (∀ j, v j ∈ B) → ∀ z, S i v z ∈ B)
    (T : Table (Fin n) (Fin N) K) (base : ∀ z, T z ∈ B) (x : X) (y : Y) (h : ∀ i, Z i) :
    readout a P Q S T x y h ∈ B := by
  have unit (i j : Fin N) : (Pi.single i (1 : K) : Fin N → K) j ∈ B := by
    simp only [Pi.single_apply]; split <;> simp
  simp only [readout, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact B.sum_mem fun z _ => B.mul_mem (base z) (B.mul_mem (B.mul_mem
    (p _ (unit _) _) (r _ (unit _) _)) (B.prod_mem fun i _ => s i _ (unit _) _))

private theorem prod_axes (u : Fin n → K) :
    ∏ i, u i = u (a (.inl false)) * u (a (.inl true)) * ∏ j, u (a (.inr j)) := by
  rw [← Equiv.prod_comp a u, Fintype.prod_sum_type, Fintype.prod_bool]
  rw [mul_comm (u (a (.inl true)))]

private theorem delta_sum (d : Dual K (Fin N → K)) (v : Fin N → K) :
    (∑ j, d (Pi.single j 1) * v j) = d v := by
  have h : (∑ j, v j • (Pi.single j 1 : Fin N → K)) = v := by
    funext i; simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [← h, map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem readout_pure (P : Scan N K X) (Q : Scan N K Y) (S : ∀ i, Scan N K (Z i))
    (u : Fin n → Fin N → K) (x : X) (y : Y) (h : ∀ i, Z i) :
    readout a P Q S (pureTable u) x y h =
      P (u (a (.inl false))) x * Q (u (a (.inl true))) y * ∏ i, S i (u (a (.inr i))) (h i) := by
  let d : Bool ⊕ Fin m → Dual K (Fin N → K) := Sum.elim
    (fun b => if b then (LinearMap.proj y).comp Q else (LinearMap.proj x).comp P)
    (fun i => (LinearMap.proj (h i)).comp (S i))
  let w (i : Fin n) := d (a.symm i)
  have prod (v : Fin n → Fin N → K) :
      (∏ i, w i (v i)) = P (v (a (.inl false))) x * Q (v (a (.inl true))) y *
        ∏ i, S i (v (a (.inr i))) (h i) := by
    rw [prod_axes a]
    simp [w,d]
  rw [← prod u]
  simp only [readout, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  conv_rhs => enter [2,i]; rw [← delta_sum (w i)]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [prod_mul_distrib,prod (fun i => Pi.single (z i) 1),mul_comm]
  rfl

/-- Extensionality on pure tensors by the coordinate basis. -/
theorem pure_ext {V : Type} [AddCommGroup V] [Module K V]
    {P Q : Table (Fin n) (Fin N) K →ₗ[K] V}
    (eq : ∀ u, P (pureTable u) = Q (pureTable u)) : P = Q := by
  apply LinearMap.ext
  intro T
  have delta (z : Positions n N) :
      (Pi.single z (1 : K)) = pureTable (fun i => Pi.single (z i) 1) := by
    funext y
    by_cases h : y = z
    · subst y; simp [pureTable]
    rw [Pi.single_eq_of_ne h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    symm
    exact prod_eq_zero (mem_univ i) (Pi.single_eq_of_ne hi _)
  have expand : T = ∑ z, T z • (Pi.single z 1 : Table (Fin n) (Fin N) K) := by
    funext z; simp [Finset.sum_apply,Pi.single_apply]
  rw [expand,map_sum,map_sum]
  exact sum_congr rfl fun z _ => by rw [map_smul,map_smul,delta,eq]

/-- The singleton quotient acts separately on all the test rows. -/
theorem readout_comp (P : Scan N K X) (Q : Scan N K Y) (S : ∀ i, Scan N K (Z i))
    (U : Module.End K (Table (Fin n) (Fin N) K)) (A : Fin n → Module.End K (Fin N → K))
    (pure : ∀ u, U (pureTable u) = pureTable (fun i => A i (u i))) :
    (readout a P Q S).comp U = readout a (P.comp (A (a (.inl false))))
      (Q.comp (A (a (.inl true)))) (fun i => (S i).comp (A (a (.inr i)))) := by
  apply pure_ext
  intro u
  funext x y h
  rw [LinearMap.comp_apply,pure,readout_pure,readout_pure]
  rfl

#check readout_base
#print axioms readout_base
#check readout_pure
#print axioms readout_pure
#check readout_comp
#print axioms readout_comp
end SliceCore.Block.Rectangular.Slack
