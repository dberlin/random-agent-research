module

public import Thm6S_Dir

/-!
# Theorem 12: a subspace avoiding a small bad set

"Intersect `T` with kernels of that many independent uniform linear equations
[...] A union bound gives a choice excluding every nonzero bad vector."

`Thm12.exists_avoid`: if `Bad ⊆ Vec p` does not contain `0` and has fewer than
`2 ^ r` elements, there is an injective linear map `A : Vec d → Vec p` with
`p ≤ d + r` whose image misses `Bad`.  (Count the tuples of `r` linear
functionals: a fixed nonzero vector is killed by a fraction `2^(-r)` of them.)
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset Matrix Module
open scoped Classical

noncomputable section

namespace Thm12

open Thm6S

/-- The functionals `L` evaluated at `v`. -/
def evalL {p r : ℕ} (v : Vec p) : (Fin r → Vec p) →+ (Fin r → ZMod 2) where
  toFun L i := L i ⬝ᵥ v
  map_zero' := by funext i; simp
  map_add' L L' := by funext i; simp [add_dotProduct]

theorem evalL_surj {p r : ℕ} (v : Vec p) (hv : v ≠ 0) :
    Function.Surjective (evalL (r := r) v) := by
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have ha1 : v a = 1 := (zmod2_cases (v a)).resolve_left ha
  intro t
  refine ⟨fun i => t i • Pi.single a 1, ?_⟩
  funext i
  simp [evalL, smul_dotProduct, single_dotProduct, ha1]

theorem card_kill {p r : ℕ} (v : Vec p) (hv : v ≠ 0) :
    (univ.filter fun L : Fin r → Vec p => evalL v L = 0).card * 2 ^ r = 2 ^ (p * r) := by
  have h := card_preimage_surj (evalL (r := r) v) (evalL_surj v hv) {0}
  simp only [mem_singleton, card_singleton, mul_one, Fintype.card_fun, Fintype.card_fin,
    ZMod.card] at h
  rw [h, ← pow_mul]

/-- **A subspace avoiding a small bad set.** -/
theorem exists_avoid {p r : ℕ} (Bad : Finset (Vec p)) (h0 : (0 : Vec p) ∉ Bad)
    (hcard : Bad.card < 2 ^ r) :
    ∃ (d : ℕ) (A : Vec d →ₗ[ZMod 2] Vec p), Function.Injective A ∧ p ≤ d + r ∧
      ∀ c, A c ∉ Bad := by
  -- a tuple of functionals killing no bad vector
  have hex : ∃ L : Fin r → Vec p, ∀ v ∈ Bad, evalL v L ≠ 0 := by
    by_contra hne
    push Not at hne
    have hsub : (univ : Finset (Fin r → Vec p)) ⊆
        Bad.biUnion fun v => univ.filter fun L => evalL v L = 0 := by
      intro L _
      obtain ⟨v, hv, hL⟩ := hne L
      exact mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨mem_univ _, hL⟩⟩
    have hu : (univ : Finset (Fin r → Vec p)).card = 2 ^ (p * r) := by
      rw [card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        ZMod.card, ← pow_mul]
    have h1 := card_le_card hsub
    rw [hu] at h1
    have h2 := card_biUnion_le (s := Bad) (t := fun v => univ.filter fun L : Fin r → Vec p =>
      evalL v L = 0)
    have h3 : (∑ v ∈ Bad, (univ.filter fun L : Fin r → Vec p => evalL v L = 0).card) * 2 ^ r =
        Bad.card * 2 ^ (p * r) := by
      rw [sum_mul, sum_congr rfl fun v hv => card_kill v (fun h => h0 (h ▸ hv)), sum_const,
        smul_eq_mul]
    have h4 : 2 ^ (p * r) * 2 ^ r ≤ Bad.card * 2 ^ (p * r) := by
      rw [← h3]
      exact Nat.mul_le_mul_right _ (h1.trans h2)
    have h5 : Bad.card * 2 ^ (p * r) < 2 ^ r * 2 ^ (p * r) :=
      Nat.mul_lt_mul_of_pos_right hcard (by positivity)
    rw [Nat.mul_comm (2 ^ r)] at h5
    omega
  obtain ⟨L, hL⟩ := hex
  set Φ : Vec p →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    { toFun := fun v i => L i ⬝ᵥ v
      map_add' := fun u v => by funext i; simp [dotProduct_add]
      map_smul' := fun c v => by funext i; simp [dotProduct_smul] } with hΦ
  set K := LinearMap.ker Φ with hK
  set d := finrank (ZMod 2) K with hd
  have hrank : p ≤ d + r := by
    have h1 : finrank (ZMod 2) (LinearMap.range Φ) + finrank (ZMod 2) K =
        finrank (ZMod 2) (Vec p) := LinearMap.finrank_range_add_finrank_ker Φ
    have h2 : finrank (ZMod 2) (LinearMap.range Φ) ≤ r := by
      have := Submodule.finrank_le (LinearMap.range Φ)
      simpa using this
    have h3 : finrank (ZMod 2) (Vec p) = p := by simp
    omega
  set e : Vec d ≃ₗ[ZMod 2] K := LinearEquiv.ofFinrankEq _ _ (by simp [hd])
  refine ⟨d, K.subtype.comp e.toLinearMap, ?_, hrank, fun c hc => ?_⟩
  · intro c c' h
    exact e.injective (Subtype.ext h)
  · have hmem : (e c : Vec p) ∈ K := (e c).2
    have hz : Φ (e c) = 0 := LinearMap.mem_ker.mp hmem
    apply hL _ hc
    funext i
    exact congrFun hz i

end Thm12

end

end SelectiveLookup
