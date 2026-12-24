module

public import Orbit
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section
namespace GeodesicConsensus.Reference
open Finset Equiv
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
private theorem reindex (T : Finset (Perm I)) (τ : Perm I)
    (front : ∀ σ ∈ T, τ.trans σ ∈ T) (back : ∀ σ ∈ T, τ.symm.trans σ ∈ T)
    (g : Perm I → ℝ) : ∑ σ ∈ T, g (τ.trans σ) = ∑ σ ∈ T, g σ := by
  refine sum_bij (fun σ _ => τ.trans σ) front ?_ ?_ (fun _ _ => rfl)
  · intro σ _ ρ _ eq
    ext i
    simpa using congrArg (fun e : Perm I => e (τ.symm i)) eq
  · intro σ hs
    exact ⟨_, back σ hs, by ext; simp⟩

def atVertex (Y y : Word I) := univ.filter fun σ : Perm I => Y ∘ σ = y

abbrev Sites (y : Word I) (b : Bool) := {i // y i = b}

def splitWord (s y : Word I) (b : Bool) : Word (Sites y b) := fun i => s i.val

private def liftPerm (y : Word I) (b : Bool) (ρ : Perm (Sites y b)) : Perm I :=
  ρ.extendDomain (p := fun i => y i = b) (Equiv.refl _)

private theorem stable (Y y : Word I) (b : Bool) (ρ : Perm (Sites y b))
    (σ : Perm I) (h : σ ∈ atVertex Y y) : (liftPerm y b ρ).trans σ ∈ atVertex Y y := by
  have eq := (mem_filter.mp h).2
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  change (Y ∘ σ) ∘ liftPerm y b ρ = y
  rw [eq]
  funext i
  change y (ρ.extendDomain (p := fun j => y j = b) (Equiv.refl _) i) = y i
  by_cases hi : y i = b
  · rw [ρ.extendDomain_apply_subtype (p := fun j => y j = b) (Equiv.refl _) hi]
    exact (ρ ⟨i,hi⟩).property.trans hi.symm
  · rw [ρ.extendDomain_apply_not_subtype (p := fun j => y j = b) (Equiv.refl _) hi]

/-- Relabel a fixed stage of the experiment uniformly. Conditional on the
    physical vertex, its class of colour b sees a uniform fixed-size split
    by the original ones, with the size computed in the original template. -/
theorem uniform_split (S Y y : Word I) (b : Bool) (g : Word (Sites y b) → ℝ) :
    ∑ σ ∈ atVertex Y y, g (splitWord (S ∘ σ) y b) =
      (atVertex Y y).card * layerMean (ones (splitWord S Y b)) g := by
  let T := atVertex Y y
  let f := fun σ : Perm I => splitWord (S ∘ σ) y b
  have weight (σ : Perm I) (h : σ ∈ T) : ones (f σ) = ones (splitWord S Y b) := by
    have eq := (mem_filter.mp h).2
    let u : Sites y b ≃ Sites Y b := σ.subtypeEquiv fun i => by
      change y i = b ↔ (Y ∘ σ) i = b
      rw [eq]
    exact Equiv.sum_comp u (fun i => (S i.val).toNat)
  have inv (ρ : Perm (Sites y b)) : ∑ σ ∈ T, g (f σ ∘ ρ) = ∑ σ ∈ T, g (f σ) := by
    have eq (σ : Perm I) : f σ ∘ ρ = f ((liftPerm y b ρ).trans σ) := by
      funext i
      apply congrArg (S ∘ σ)
      exact (ρ.extendDomain_apply_image (p := fun j => y j = b) (Equiv.refl _) i).symm
    simp_rw [eq]
    exact reindex T _ (stable Y y b ρ) (stable Y y b ρ.symm) (fun σ => g (f σ))
  have pos : (0 : ℝ) < Fintype.card (Perm (Sites y b)) := by positivity
  apply mul_left_cancel₀ pos.ne'
  calc
    _ = ∑ ρ : Perm (Sites y b), ∑ σ ∈ T, g (f σ ∘ ρ) := by simp_rw [inv]; simp [T, f]
    _ = ∑ σ ∈ T, orbitSum g (f σ) := by rw [sum_comm]; rfl
    _ = ∑ _σ ∈ T, (Fintype.card (Perm (Sites y b)) : ℝ) * layerMean (ones (splitWord S Y b)) g :=
      sum_congr rfl fun σ h => orbit_identity g (weight σ h)
    _ = _ := by simp [T, mul_left_comm]

def joint (S Y s y : Word I) := univ.filter fun σ : Perm I => S ∘ σ = s ∧ Y ∘ σ = y

def candidates (s y : Word I) (a b : Bool) := univ.filter fun i => s i = a ∧ y i = b

omit [Fintype I] in
private theorem swap_word (s : Word I) (i k : I) (h : s i = s k) : s ∘ swap i k = s := by
  funext j
  by_cases a : j = i
  · subst j; simpa using h.symm
  by_cases b : j = k
  · subst j; simpa using h
  exact congrArg s (swap_apply_of_ne_of_ne a b)

/-- Mark either the previous or next template site. Given both words,
    its physical location is uniform on the corresponding joint class. -/
theorem uniform_site (S Y s y : Word I) (j : I) (g : I → ℝ) :
    let C := candidates s y (S j) (Y j)
    let T := joint S Y s y
    (C.card : ℝ) * (∑ σ ∈ T, g (σ.symm j)) = T.card * ∑ i ∈ C, g i := by
  intro C T
  have loc (σ : Perm I) (hs : σ ∈ T) : σ.symm j ∈ C := by
    obtain ⟨_,rfl,rfl⟩ := mem_filter.mp hs
    simp [C,candidates]
  let mass (i : I) := ∑ σ ∈ T, if σ i = j then (1 : ℝ) else 0
  have same (i : I) (hi : i ∈ C) (k : I) (hk : k ∈ C) : mass k = mass i := by
    obtain ⟨_,si,yi⟩ := mem_filter.mp hi
    obtain ⟨_,sk,yk⟩ := mem_filter.mp hk
    have keep (σ : Perm I) (hs : σ ∈ T) : (swap i k).trans σ ∈ T := by
      obtain ⟨_,hs',hy'⟩ := mem_filter.mp hs
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change (S ∘ σ) ∘ swap i k = s ∧ (Y ∘ σ) ∘ swap i k = y
      rw [hs',hy']
      exact ⟨swap_word s i k (si.trans sk.symm),swap_word y i k (yi.trans yk.symm)⟩
    simpa [mass] using reindex T (swap i k) keep (by simpa using keep)
      (fun σ => if σ i = j then (1 : ℝ) else 0)
  have total (i : I) (hi : i ∈ C) : (C.card : ℝ) * mass i = T.card := by
    calc
      _ = ∑ k ∈ C, mass k := by rw [← nsmul_eq_mul, ← sum_const]; exact sum_congr rfl fun k hk => (same i hi k hk).symm
      _ = ∑ _σ ∈ T, (1 : ℝ) := by
        unfold mass; rw [sum_comm]
        refine sum_congr rfl fun σ hs => ?_
        simp only [← Equiv.eq_symm_apply, sum_ite_eq', ite_eq_left (loc σ hs)]
      _ = _ := by simp
  have expand : (∑ σ ∈ T, g (σ.symm j)) = ∑ i ∈ C, mass i * g i := by
    unfold mass; simp only [sum_mul, ite_mul, one_mul, zero_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun σ hs => ?_
    simp only [← Equiv.eq_symm_apply, sum_ite_eq', ite_eq_left (loc σ hs)]
  rw [expand, mul_sum, mul_sum]
  exact sum_congr rfl fun i hi => by rw [← mul_assoc, total i hi]

end
end GeodesicConsensus.Reference
