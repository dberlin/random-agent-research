module

public import Proxy

@[expose] public section
noncomputable section
namespace SliceCore.Proxy
open Classical

variable {I J V F : Type} [Field F] [Fintype V]

private theorem cut_at (s : I) (a b : V → F) (T : (I → V) → F) (x : I → V) :
    along s (cut a b) T x = T x - b (x s) * ∑ v, a v * T (Function.update x s v) := by
  change T (Function.update x s (x s)) - (∑ v, a v * T (Function.update x s v)) * b (x s) = _
  rw [Function.update_eq_self, mul_comm]

private theorem along_cut_comm {i s : I} (ne : i ≠ s) (L : (V → F) →ₗ[F] (V → F))
    (a b : V → F) (T : (I → V) → F) :
    along i L (along s (cut a b) T) = along s (cut a b) (along i L T) := by
  funext x
  have fibre : (fun w => along s (cut a b) T (Function.update x i w)) =
      (fun w => T (Function.update x i w)) -
        b (x s) • ∑ v, a v • (fun w => T (Function.update (Function.update x s v) i w)) := by
    funext w
    simp only [cut_at, Function.update_of_ne ne.symm, Function.update_comm ne,
      Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [cut_at, along, fibre, map_sub, map_smul, map_sum]
  simp only [map_smul, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    along, Function.update_of_ne ne]

/-- Cutting in the lifted direction of one letter allows that letter to be erased
from the physical decoder without changing the other axes' decoders. -/
theorem decoder_step {W : I → Submodule F (V → F)} {U : J → (I → V) → F}
    {S : I → Finset V} (dec : Decodes W U S)
    (s : I) (u : V) (hu : u ∈ S s) (a : V → F) (one : a u = 1)
    (supp : ∀ v, v ∉ S s → a v = 0) :
    ∃ b : V → F, (∀ v ∈ S s, v ≠ u → b v = 0) ∧
      Decodes W (fun j => along s (cut a b) (U j)) (Function.update S s ((S s).erase u)) := by
  obtain ⟨D, inside, fixed⟩ := dec s
  let b := D.lift (Pi.single u 1)
  have off (v : V) (hv : v ∈ S s) (ne : v ≠ u) : b v = 0 := by
    simp [b, D.section_eq _ v hv, ne]
  refine ⟨b, off, fun i => ?_⟩
  by_cases e : i = s
  · subst i
    rw [Function.update_self]
    let L := (cut a b).comp D.lift
    have kill : L (Pi.single u 1) = 0 := by
      have ab : a ⬝ᵥ b = 1 := by
        rw [dotProduct, Finset.sum_eq_single u]
        · simp [b, D.section_eq _ u hu, one]
        · intro v _ ne
          by_cases hv : v ∈ S s
          · rw [off v hv ne, mul_zero]
          · rw [supp v hv, zero_mul]
        · simp
      change b - (a ⬝ᵥ b) • b = 0
      rw [ab, one_smul, sub_self]
    have localize (y z : V → F) (eq : ∀ v ∈ (S s).erase u, y v = z v) : L y = L z := by
      have lift : D.lift y = D.lift (z + (y u - z u) • Pi.single u 1) := by
        apply D.localize
        intro v hv
        by_cases ne : v = u
        · subst v; simp
        · simp [ne, eq v (Finset.mem_erase.mpr ⟨ne, hv⟩)]
      calc
        L y = L (z + (y u - z u) • Pi.single u 1) := congrArg (cut a b) lift
        _ = L z := by rw [map_add, map_smul, kill, smul_zero, add_zero]
    have sec (y : V → F) (v : V) (hv : v ∈ (S s).erase u) : L y v = y v := by
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hv
      change D.lift y v - (a ⬝ᵥ D.lift y) * b v = y v
      rw [off v mem ne, mul_zero, sub_zero, D.section_eq y v mem]
    have mem (y : V → F) : L y ∈ W s :=
      (W s).sub_mem (inside y) ((W s).smul_mem _ (inside (Pi.single u 1)))
    refine ⟨⟨L, localize, sec⟩, mem, fun j => ?_⟩
    funext x
    have lift : D.lift (fun v => U j (Function.update x s v)) =
        (fun v => U j (Function.update x s v)) := by
      funext v
      simpa only [along, Function.update_idem, Function.update_self] using
        congrFun (fixed j) (Function.update x s v)
    have eq : L (fun v => along s (cut a b) (U j) (Function.update x s v)) =
        L (fun v => U j (Function.update x s v)) := by
      apply localize
      intro v hv
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hv
      rw [cut_at, Function.update_self, off v mem ne, zero_mul, sub_zero]
    exact congrFun (eq.trans (congrArg (cut a b) lift)) (x s)
  · rw [Function.update_of_ne e]
    obtain ⟨E, mem, keep⟩ := dec i
    refine ⟨E, mem, fun j => ?_⟩
    rw [along_cut_comm e, keep j]

#print axioms decoder_step
end SliceCore.Proxy
