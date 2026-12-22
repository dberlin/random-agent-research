import Mathlib
import S4Word

/-!
# Lemma 5: the semilinear description of `S4`

The points `0, 1, 2, 3` stand for the elements `0, 1, ω, ω²` of the field with four elements;
the element `α + β ω` (`α, β ∈ F₂`) is the point `α + 2 β`.  Addition, multiplication and the
Frobenius map are given by their tables (`fadd`, `fmul`); `fmul_assoc`, `fadd_assoc`, … check
that the tables are those of a field, with `ω² = ω + 1`.

For `u ∈ F₄`, `c ∈ ZMod 3` and `s ∈ ZMod 2` the map `γ u c s : z ↦ u + ω^c z^(2^s)` is the
permutation `gam (u, c, s)`.  Lemma 5 is the conjunction of

* `gam_bijective`: the `24` maps are distinct and are all of `S4`;
* `gam_mul`: the composition law;
* `gam_translations`: the translations `γ u 0 0` form the Klein four-group `V4`;
* `gam_rr`, `gam_TT`, `gam_vv`, `TT_sq`, `TT_rot_TT`: `r = γ 0 1 0 = (1 2 3)`, `T = γ 0 0 1 = (2 3)`,
  `v = γ 1 0 0 = (0 1)(2 3)`, `T² = 1` and `T r^c T = r^(-c)`;
* `piBit_eq_fpi`: `B(g) = π(g(0))` with `π(α + β ω) = α`.

All are finite checks, decided by the kernel.
-/

namespace DepthThree

/-- Addition in `F₄` (`x + y` is the bitwise exclusive or of the two-bit codes). -/
def fadd : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

/-- Multiplication in `F₄`, with `0, 1, 2, 3 = 0, 1, ω, ω²`. -/
def fmul : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 0, 0, 0], ![0, 1, 2, 3], ![0, 2, 3, 1], ![0, 3, 1, 2]]

theorem fadd_assoc : ∀ x y z : Fin 4, fadd (fadd x y) z = fadd x (fadd y z) := by decide
theorem fadd_comm : ∀ x y : Fin 4, fadd x y = fadd y x := by decide
theorem fmul_assoc : ∀ x y z : Fin 4, fmul (fmul x y) z = fmul x (fmul y z) := by decide
theorem fmul_comm : ∀ x y : Fin 4, fmul x y = fmul y x := by decide
theorem fmul_fadd : ∀ x y z : Fin 4, fmul x (fadd y z) = fadd (fmul x y) (fmul x z) := by decide
theorem fadd_zero : ∀ x : Fin 4, fadd x 0 = x := by decide
theorem fmul_one : ∀ x : Fin 4, fmul x 1 = x := by decide
theorem fadd_neg : ∀ x : Fin 4, ∃ y, fadd x y = 0 := by decide
theorem fmul_inv : ∀ x : Fin 4, x ≠ 0 → ∃ y, fmul x y = 1 := by decide
/-- `ω² = ω + 1`. -/
theorem omega_sq : fmul 2 2 = fadd 2 1 := by decide

/-- `ω ^ c`. -/
def wpow (c : ZMod 3) : Fin 4 := ![1, 2, 3] c

/-- `z ^ (2 ^ s)`: the identity for `s = 0` and the Frobenius map `z ↦ z²` for `s = 1`. -/
def frobPow (s : ZMod 2) (z : Fin 4) : Fin 4 := if s = 0 then z else fmul z z

theorem wpow_add : ∀ c c' : ZMod 3, wpow (c + c') = fmul (wpow c) (wpow c') := by decide

/-- The map `γ u c s : z ↦ u + ω^c z^(2^s)`. -/
def gfun (p : Fin 4 × ZMod 3 × ZMod 2) (z : Fin 4) : Fin 4 :=
  fadd p.1 (fmul (wpow p.2.1) (frobPow p.2.2 z))

/-- The inverse of a map of `Fin 4`, found by search. -/
def finv (f : Fin 4 → Fin 4) (y : Fin 4) : Fin 4 :=
  if f 0 = y then 0 else if f 1 = y then 1 else if f 2 = y then 2 else 3

theorem finv_gfun : ∀ p z, finv (gfun p) (gfun p z) = z := by decide +kernel
theorem gfun_finv : ∀ p y, gfun p (finv (gfun p) y) = y := by decide +kernel

/-- The permutation `γ u c s` of `F₄ = {0, 1, 2, 3}`. -/
def gam (p : Fin 4 × ZMod 3 × ZMod 2) : S4 where
  toFun := gfun p
  invFun := finv (gfun p)
  left_inv := finv_gfun p
  right_inv := gfun_finv p

/-- The sign `(-1)^s` acting on `ZMod 3`. -/
def sgn3 (s : ZMod 2) (c : ZMod 3) : ZMod 3 := if s = 0 then c else -c

/-- The `24` maps `γ u c s` are distinct permutations, and every permutation of the four points
is one of them. -/
theorem gam_bijective : Function.Bijective gam := by decide +kernel

/-- The composition law: `γ u c s ∘ γ u' c' s' = γ (u + ω^c u'^(2^s)) (c + (-1)^s c') (s + s')`. -/
theorem gam_mul : ∀ u u' : Fin 4, ∀ c c' : ZMod 3, ∀ s s' : ZMod 2,
    gam (u, c, s) * gam (u', c', s') =
      gam (fadd u (fmul (wpow c) (frobPow s u')), c + sgn3 s c', s + s') := by
  decide +kernel

/-- The translations `γ u 0 0` form the Klein four-group. -/
theorem gam_translations : Finset.image (fun u => gam (u, 0, 0)) Finset.univ = V4 := by
  decide +kernel

theorem gam_rr : gam (0, 1, 0) = rr := by decide +kernel
theorem gam_TT : gam (0, 0, 1) = TT := by decide +kernel
theorem gam_vv : gam (1, 0, 0) = vv := by decide +kernel
/-- `r` is the three-cycle `(1 2 3)`. -/
theorem rr_eq : rr = Equiv.swap 1 2 * Equiv.swap 2 3 ∧ rr 1 = 2 ∧ rr 2 = 3 ∧ rr 3 = 1 ∧ rr 0 = 0 := by
  decide
theorem TT_sq : TT * TT = 1 := by decide
theorem TT_rot_TT : ∀ c : ZMod 3, TT * rot c * TT = rot (-c) := by decide +kernel

/-- `π(α + β ω) = α`. -/
def fpi (x : Fin 4) : ZMod 2 := (x.val % 2 : ℕ)

theorem fpi_add : ∀ x y : Fin 4, fpi (fadd x y) = fpi x + fpi y := by decide

/-- `B(g) = π(g(0))`. -/
theorem piBit_eq_fpi : ∀ g : S4, piBit g = decide (fpi (g 0) = 1) := by decide +kernel

end DepthThree

#print axioms DepthThree.gam_bijective
#print axioms DepthThree.gam_mul
#print axioms DepthThree.gam_translations
#print axioms DepthThree.piBit_eq_fpi
