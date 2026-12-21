import Mathlib
import OneS4Upper

/-!
# Words over `S4`

The group `S4` acts on the four points `0, 1, 2, 3`, which stand for the elements
`0, 1, ω, ω²` of the field with four elements.  `rr` is multiplication by `ω`, `TT` is the
Frobenius map and `vv` is the translation by `1`.  This file contains the group identities used
by the lower bound: the conjunction block, the lookup gate, the sum over `F₃^b` that turns a
vector of trits into one translation, and the choice of a prefix and a suffix for an arbitrary
predicate that is not constant on a coset of the Klein four-group.
-/

namespace DepthThree

/-- Multiplication by `ω`: the three-cycle `1 → 2 → 3 → 1`. -/
def rr : S4 := Equiv.swap 1 2 * Equiv.swap 2 3

/-- The Frobenius map `z ↦ z²`: the transposition of `2` and `3`. -/
def TT : S4 := Equiv.swap 2 3

/-- The translation `z ↦ z + 1`: the double transposition `(0 1)(2 3)`. -/
def vv : S4 := Equiv.swap 0 1 * Equiv.swap 2 3

/-- The Klein four-group. -/
def V4 : Finset S4 :=
  {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2}

/-- `rot c` is multiplication by `ω ^ c`. -/
def rot (c : ZMod 3) : S4 := rr ^ c.val

/-- `tpow b` is `TT` if `b` holds and the identity otherwise. -/
def tpow (b : Bool) : S4 := if b then TT else 1

/-- A bit as an element of `ZMod 3`. -/
def ind (b : Bool) : ZMod 3 := if b then 1 else 0

/-- The translation by `ω ^ c`. -/
def kv (c : ZMod 3) : S4 := rot c * vv * rot (-c)

theorem rot_zero : rot 0 = 1 := by decide

set_option maxRecDepth 100000 in
theorem rot_add : ∀ a b : ZMod 3, rot (a + b) = rot a * rot b := by decide +kernel

set_option maxRecDepth 100000 in
/-- One step of the conjunction block. -/
theorem and_step : ∀ (c : ZMod 3) (b : Bool),
    rot (-c) * tpow b * rot c * tpow b = rot (c * ind b) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The lookup gate. -/
theorem gate_step : ∀ (e : Bool) (y : ZMod 3),
    tpow e * rot y * tpow e * rot (-y) = rot (ind e * y) := by decide +kernel

theorem kv_zero : kv 0 = vv := by decide

/-! ### The translations as an additive group -/

/-- The translation by `a + b ω`, for `(a, b) ∈ F₂²`. -/
def emb (x : ZMod 2 × ZMod 2) : S4 :=
  (if x.1 = 1 then kv 0 else 1) * (if x.2 = 1 then kv 1 else 1)

/-- `ω ^ c` in the basis `1, ω`. -/
def tK (c : ZMod 3) : ZMod 2 × ZMod 2 :=
  if c = 0 then (1, 0) else if c = 1 then (0, 1) else (1, 1)

theorem emb_zero : emb 0 = 1 := by decide

set_option maxRecDepth 100000 in
theorem emb_add : ∀ x y : ZMod 2 × ZMod 2, emb (x + y) = emb x * emb y := by decide +kernel

set_option maxRecDepth 100000 in
theorem kv_eq_emb : ∀ c : ZMod 3, kv c = emb (tK c) := by decide +kernel

theorem tK_shift : ∀ c u : ZMod 3, c ≠ 0 → tK u + tK (u + c) + tK (u + c + c) = 0 := by decide

theorem K_add_self : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide

theorem prod_map_emb {α : Type} (L : List α) (g : α → ZMod 2 × ZMod 2) :
    (L.map (fun a => emb (g a))).prod = emb (L.map g).sum := by
  induction L with
  | nil => simp [emb_zero]
  | cons a L ih => simp [ih, emb_add]

theorem K_odd_nsmul (x : ZMod 2 × ZMod 2) (n : ℕ) (hn : Odd n) : n • x = x := by
  obtain ⟨t, rfl⟩ := hn
  rw [add_smul, one_smul, mul_smul, two_smul, K_add_self, zero_add]

/-- The sum of `ω ^ (a · z)` over all `a ∈ F₃^b` is `1` if `z = 0` and `0` otherwise. -/
theorem sum_tK {b : ℕ} (z : Fin b → ZMod 3) :
    ∑ a : Fin b → ZMod 3, tK (∑ i, a i * z i) = if z = 0 then tK 0 else 0 := by
  classical
  by_cases hz : z = 0
  · subst hz
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Finset.sum_const, ite_true]
    refine K_odd_nsmul _ _ ?_
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact Odd.pow (by decide)
  · rw [if_neg hz]
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hz (funext hcon)
    set S := ∑ a : Fin b → ZMod 3, tK (∑ i, a i * z i) with hS
    have hshift : ∀ e : Fin b → ZMod 3,
        ∑ a : Fin b → ZMod 3, tK (∑ j, (a + e) j * z j) = S := by
      intro e
      exact Fintype.sum_equiv (Equiv.addRight e) _ _ (fun a => rfl)
    have hdot : ∀ (a : Fin b → ZMod 3) (c : ZMod 3),
        ∑ j, (a + Pi.single i c : Fin b → ZMod 3) j * z j = ∑ j, a j * z j + c * z i := by
      intro a c
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_apply, hj]
      · simp
    have h1 : ∑ a : Fin b → ZMod 3, tK (∑ j, a j * z j + z i) = S := by
      rw [← hshift (Pi.single i 1)]
      exact Finset.sum_congr rfl (fun a _ => by rw [hdot, one_mul])
    have h2 : ∑ a : Fin b → ZMod 3, tK (∑ j, a j * z j + z i + z i) = S := by
      rw [← hshift (Pi.single i 2)]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [hdot, add_assoc]
      congr 2
      ring
    have h3 : S + S + S = 0 := by
      have h4 : ∑ a : Fin b → ZMod 3, (tK (∑ j, a j * z j) + tK (∑ j, a j * z j + z i) +
          tK (∑ j, a j * z j + z i + z i)) = S + S + S := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2]
      rw [← h4]
      exact Finset.sum_eq_zero (fun a _ => tK_shift _ _ hi)
    rw [K_add_self, zero_add] at h3
    exact h3

/-- **The translation word.**  The ordered product, over all `a ∈ F₃^b`, of the translations by
`ω ^ (a · z)` is the translation by `1` if `z = 0` and the identity otherwise. -/
theorem prod_kv {b : ℕ} (z : Fin b → ZMod 3) :
    (((Finset.univ : Finset (Fin b → ZMod 3)).toList).map
      (fun a => kv (∑ i, a i * z i))).prod = if z = 0 then vv else 1 := by
  simp only [kv_eq_emb]
  rw [prod_map_emb, Finset.sum_map_toList, sum_tK]
  split_ifs
  · rw [← kv_eq_emb, kv_zero]
  · exact emb_zero

/-! ### Prefix and suffix -/

set_option maxRecDepth 100000 in
theorem V4_conj : ∀ k : S4, k ∈ V4 → k ≠ 1 → ∃ l : S4, l * vv * l⁻¹ = k := by decide +kernel

set_option maxRecDepth 100000 in
theorem V4_sq : ∀ k : S4, k ∈ V4 → k * k = 1 := by decide +kernel

/-- **Orientation.**  If `f` is not constant on a coset of the Klein four-group then for either
value `ν` there are `l` and `s` with `f (l s) = ν` and `f (l v s) = ¬ ν`. -/
theorem orient (f : S4 → Bool) (g k : S4) (hk : k ∈ V4) (hne : f g ≠ f (g * k)) (ν : Bool) :
    ∃ l s : S4, f (l * s) = ν ∧ f (l * vv * s) = !ν := by
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact hne (by rw [mul_one])
  obtain ⟨l₀, hl₀⟩ := V4_conj k hk hk1
  by_cases hg : f g = ν
  · refine ⟨g * l₀, l₀⁻¹, by simpa using hg, ?_⟩
    have e : g * l₀ * vv * l₀⁻¹ = g * k := by rw [← hl₀]; group
    rw [e]
    cases hν : ν <;> cases h1 : f g <;> cases h2 : f (g * k) <;> simp_all
  · refine ⟨g * k * l₀, l₀⁻¹, ?_, ?_⟩
    · have e : g * k * l₀ * l₀⁻¹ = g * k := by group
      rw [e]
      cases hν : ν <;> cases h1 : f g <;> cases h2 : f (g * k) <;> simp_all
    · have e : g * k * l₀ * vv * l₀⁻¹ = g * (k * k) := by rw [← hl₀]; group
      rw [e, V4_sq k hk, mul_one]
      cases hν : ν <;> cases h1 : f g <;> simp_all

theorem vv_mem_V4 : vv ∈ V4 := by decide

theorem piBit_vv : piBit 1 ≠ piBit (1 * vv) := by decide

end DepthThree
