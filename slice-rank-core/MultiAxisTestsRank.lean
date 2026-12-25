module

public import GenericGrid
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fintype.Pi

@[expose] public section
noncomputable section
namespace SliceCore.Block.MultiAxis
open Classical Module Finset

variable {F I Y V : Type} [Field F] [AddCommGroup V] [Module F V]

/-- Vectors invisible on a collection of blocks. -/
def silent (R : I → V →ₗ[F] (Y → F)) (s : Set I) : Submodule F V :=
  ⨅ i ∈ s, LinearMap.ker (R i)

theorem mem_silent {R : I → V →ₗ[F] (Y → F)} {s : Set I} {v : V} :
    v ∈ silent R s ↔ ∀ i ∈ s, R i v = 0 := by
  simp [silent, Submodule.mem_iInf]

def residual (R : I → V →ₗ[F] (Y → F)) (i : I) :=
  (silent R {i}ᶜ).map (R i)

variable [FiniteDimensional F V] [Fintype I]

/-- Disjointly supported conditional images fit simultaneously in the image.
At symmetric ranks every one of them therefore gets at most an equal share. -/
theorem symmetric_width (R : I → V →ₗ[F] (Y → F)) (i : I)
    (symm : ∀ j, finrank F (silent R {i}ᶜ) ≤ finrank F (silent R {j}ᶜ)) :
    Fintype.card I * finrank F (residual R i) ≤ finrank F (LinearMap.range (LinearMap.pi R)) := by
  have step (s : Finset I) (j : I) (hj : j ∉ s) :
      finrank F (silent R (↑(insert j s) : Set I)) + finrank F (residual R i) ≤
        finrank F (silent R (↑s : Set I)) := by
    have eq (t : Set I) (k : I) : silent R (insert k t) = silent R t ⊓ LinearMap.ker (R k) := by
      ext v
      simp only [mem_silent, Set.forall_mem_insert, Submodule.mem_inf, LinearMap.mem_ker, and_comm]
    have dim (k : I) (U : Submodule F V) :
        finrank F (U.map (R k)) + finrank F (U ⊓ LinearMap.ker (R k) : Submodule F V) =
          finrank F U := by
      have h := ((R k).domRestrict U).finrank_range_add_finrank_ker
      rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
        ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
      exact h
    have same (k : I) : silent R {k}ᶜ ⊓ LinearMap.ker (R k) = silent R Set.univ := by
      rw [← eq, show insert k ({k}ᶜ : Set I) = Set.univ by ext; simp; tauto]
    have di := dim i (silent R {i}ᶜ)
    have dj := dim j (silent R {j}ᶜ)
    rw [same] at di dj
    have le : silent R {j}ᶜ ≤ silent R (↑s : Set I) := by
      intro v hv
      exact mem_silent.mpr fun k hk => mem_silent.mp hv k (show k ≠ j from fun e => hj (e ▸ hk))
    have comp := Submodule.finrank_mono (Submodule.map_mono (f := R j) le)
    have ds := dim j (silent R (↑s : Set I))
    rw [Finset.coe_insert, eq]
    unfold residual
    have := symm j
    omega
  have count (s : Finset I) : finrank F (silent R (↑s : Set I)) + #s * finrank F (residual R i) ≤
      finrank F V := by
    induction s using Finset.induction_on with
    | empty => simpa using (silent R (↑(∅ : Finset I) : Set I)).finrank_le
    | @insert j s hj ih =>
      have := step s j hj
      rw [card_insert_of_notMem hj, Nat.add_mul, one_mul]
      omega
  have all : silent R Set.univ = LinearMap.ker (LinearMap.pi R) := by
    ext v
    simp [mem_silent, LinearMap.mem_ker, funext_iff]
  have c := count univ
  rw [coe_univ, card_univ, all] at c
  have := (LinearMap.pi R).finrank_range_add_finrank_ker
  omega

#check symmetric_width
#print axioms symmetric_width
section Grid
variable {P N σ : Type} [Fintype N]

def nullRows (R : P → Dual F (N → F)) (s : Set P) : Submodule F (N → F) :=
  ⨅ p ∈ s, LinearMap.ker (R p)

omit [Fintype N] in
theorem mem_nullRows {R : P → Dual F (N → F)} {s : Set P} {v : N → F} :
    v ∈ nullRows R s ↔ ∀ p ∈ s, R p v = 0 := by
  simp [nullRows, Submodule.mem_iInf]

def Best (T : (σ → F) → P → Dual F (N → F)) (x : σ → F) : Prop :=
  ∀ s : Set P, ∀ y, finrank F (nullRows (T x) s) ≤ finrank F (nullRows (T y) s)

theorem best_exists [Infinite F] [Fintype P] (T : (σ → F) → P → Dual F (N → F))
    (M : Matrix P N (MvPolynomial σ F))
    (rep : ∀ x p v, T x p v = ∑ n, MvPolynomial.eval x (M p n) * v n) :
    ∃ x, Best T x := by
  have : Infinite (⊤ : Subfield F) :=
    Set.infinite_coe_iff.mpr (show ((⊤ : Subfield F) : Set F).Infinite from Set.infinite_univ)
  let A (s : Set P) := M.submatrix (fun p : s => p.val) id
  obtain ⟨z, hz⟩ := generic_grid (⊤ : Subfield F) A
  let x : σ → F := fun a => z a
  refine ⟨x, fun s y => ?_⟩
  have dim (u : σ → F) :
      ((A s).map (MvPolynomial.eval u)).rank + finrank F (nullRows (T u) s) =
        finrank F (N → F) := by
    let B := ((A s).map (MvPolynomial.eval u)).mulVecLin
    have ker : nullRows (T u) s = LinearMap.ker B := by
      ext v
      rw [mem_nullRows, LinearMap.mem_ker]
      simp_rw [rep]
      exact ⟨fun h => funext fun p => h p p.property, fun h p hp => congrFun h ⟨p,hp⟩⟩
    rw [ker]
    exact B.finrank_range_add_finrank_ker
  have h : ((A s).map (MvPolynomial.eval y)).rank ≤ ((A s).map (MvPolynomial.eval x)).rank :=
    hz s y
  have := dim x
  have := dim y
  omega

def blocks (R : P → Dual F (N → F)) (p : I → Y → P) (i : I) : (N → F) →ₗ[F] (Y → F) :=
  LinearMap.pi fun t => R (p i t)

theorem Best.width {T : (σ → F) → P → Dual F (N → F)} {x : σ → F}
    (best : Best T x) (p : I → Y → P) (i : I)
    (swap : ∀ j, ∃ y, ∀ k ≠ j, ∃ l ≠ i, ∀ t, T y (p l t) = T x (p k t)) :
    Fintype.card I * finrank F (residual (blocks (T x) p) i) ≤
      finrank F (LinearMap.range (LinearMap.pi (blocks (T x) p))) := by
  refine symmetric_width _ _ fun j => ?_
  obtain ⟨y, hy⟩ := swap j
  let s := {a | ∃ k, k ≠ i ∧ ∃ t, p k t = a}
  have ker (u : σ → F) : nullRows (T u) s = silent (blocks (T u) p) {i}ᶜ := by
    ext v
    rw [mem_nullRows, mem_silent]
    constructor
    · exact fun h k hk => funext fun t => h _ ⟨k, hk, t, rfl⟩
    · rintro h _ ⟨k, hk, t, rfl⟩
      exact congrFun (h k hk) t
  have h := best s y
  rw [ker, ker] at h
  apply h.trans
  apply Submodule.finrank_mono
  intro v hv
  refine mem_silent.mpr fun k hk => funext fun t => ?_
  obtain ⟨l, hl, eq⟩ := hy k hk
  have zero : T y (p l t) v = 0 := congrFun (mem_silent.mp hv _ hl) t
  rwa [eq] at zero

#check best_exists
#print axioms best_exists
#check Best.width
#print axioms Best.width
end Grid
end SliceCore.Block.MultiAxis
