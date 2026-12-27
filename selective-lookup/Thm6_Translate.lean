module

public import Thm6_Core

/-!
# Theorem 6: from translates to affine pieces

The rest of "From translates to paths". Let `S` be a set of `m = min(a, H)`
free address bits and let `T` (`Net.kerSet`) be the set of address strings
supported on `S` on which all gates of the equations vanish; `|T| ≥ 2^(m - t)`
for `t` equations (`Net.card_kerSet_ge`). An affine piece (`Net.dom`) is
invariant under adding elements of `T`, so its bias is an average of the
biases over the translates of any nonempty `E ⊆ T`. Hence the property
`Net.Star` (for every `S` and every list of gates there is `E ⊆ T` all of whose
translates have small bias) gives `Net.AffSep` (`Net.affSep_of_star`), and
`products_of_star : StarExists → ProductsExist`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm6

variable {b B : ℕ}

/-- Bitwise sum of two address strings. -/
def xorAddr (x v : Fin B → Word b) : Fin B → Word b := fun i j => xor (x i j) (v i j)

theorem xorAddr_xorAddr (x v : Fin B → Word b) : xorAddr (xorAddr x v) v = x := by
  funext i j
  simp [xorAddr]

namespace Net

variable (N : Net b B)

theorem val_xorAddr {l : ℕ} (hl : l ≤ 3) (i : ℕ) (x v : Fin B → Word b) :
    N.val (zeroTable, xorAddr x v) l i =
      xor (N.val (zeroTable, x) l i) (N.val (zeroTable, v) l i) := by
  have e : ((zeroTable, xorAddr x v) : LookupInput b B) =
      xorInput (zeroTable, x) (zeroTable, v) := by
    unfold xorInput
    refine Prod.ext ?_ rfl
    funext u
    simp [zeroTable]
  rw [e, N.val_xorInput _ _ l hl i]

/-- The address strings supported on `S` on which all the gates `gs` (of the
linear layers) vanish. -/
def kerSet (S : Finset (Fin B × Fin b)) (gs : List (ℕ × ℕ)) : Finset (Fin B → Word b) :=
  univ.filter fun v => (∀ p : Fin B × Fin b, p ∉ S → v p.1 p.2 = false) ∧
    ∀ g ∈ gs, N.val (zeroTable, v) g.1 g.2 = false

/-- `|T| ≥ 2^(|S| - number of gates)`. -/
theorem card_kerSet_ge (S : Finset (Fin B × Fin b)) (gs : List (ℕ × ℕ))
    (hgs : ∀ g ∈ gs, g.1 ≤ 3) : 2 ^ S.card ≤ 2 ^ gs.length * (N.kerSet S gs).card := by
  set W : Finset (Fin B → Word b) :=
    univ.filter fun v => ∀ p : Fin B × Fin b, p ∉ S → v p.1 p.2 = false with hW
  have hWcard : 2 ^ S.card ≤ W.card := by
    rw [← card_powerset]
    refine card_le_card_of_injOn (fun A => fun i j => decide ((i, j) ∈ A)) ?_ ?_
    · intro A hA
      have hA' : A ⊆ S := mem_powerset.mp hA
      simp only [hW, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      intro p hp
      simpa using fun h => hp (hA' h)
    · intro A _ A' _ h
      ext p
      have := congrFun (congrFun h p.1) p.2
      simpa using this
  set Φ : (Fin B → Word b) → (Fin gs.length → Bool) :=
    fun v j => N.val (zeroTable, v) (gs.get j).1 (gs.get j).2 with hΦ
  have hfib : ∀ c ∈ W.image Φ, (W.filter fun v => Φ v = c).card ≤ (N.kerSet S gs).card := by
    intro c hc
    obtain ⟨v₀, hv₀, rfl⟩ := mem_image.mp hc
    have hv₀' : ∀ p : Fin B × Fin b, p ∉ S → v₀ p.1 p.2 = false := (mem_filter.mp hv₀).2
    refine card_le_card_of_injOn (fun v => xorAddr v v₀) ?_ ?_
    · intro v hv
      obtain ⟨hvW, hvΦ⟩ := mem_filter.mp hv
      have hv' : ∀ p : Fin B × Fin b, p ∉ S → v p.1 p.2 = false := (mem_filter.mp hvW).2
      simp only [kerSet, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      refine ⟨fun p hp => by simp [xorAddr, hv' p hp, hv₀' p hp], fun g hg => ?_⟩
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hg
      rw [N.val_xorAddr (hgs _ (List.get_mem _ _))]
      have := congrFun hvΦ j
      simp only [hΦ] at this
      rw [this]
      simp
    · intro v _ v' _ h
      have h' : xorAddr (xorAddr v v₀) v₀ = xorAddr (xorAddr v' v₀) v₀ := congrArg (xorAddr · v₀) h
      rwa [xorAddr_xorAddr, xorAddr_xorAddr] at h'
  have h1 := card_le_mul_card_image (f := Φ) W _ hfib
  have h2 : (W.image Φ).card ≤ 2 ^ gs.length := by
    refine (card_le_univ _).trans (le_of_eq ?_)
    simp
  calc 2 ^ S.card ≤ W.card := hWcard
    _ ≤ (N.kerSet S gs).card * (W.image Φ).card := h1
    _ ≤ (N.kerSet S gs).card * 2 ^ gs.length := Nat.mul_le_mul_left _ h2
    _ = 2 ^ gs.length * (N.kerSet S gs).card := Nat.mul_comm _ _

/-- For every set `S` of at most `H` address bits and every list of at most
`|S|/2` address gates of the linear layers, with `T` the corresponding
`kerSet` and `d = min(⌊log |T|⌋, d₁) ≥ x₀ + B_k ℓ_k`, there is a nonempty
`E ⊆ T` such that every nonzero table has bias at most `2^(-c_k (d - x₀))` on
every translate of `E`. (In the proof `E` is a subspace of dimension `d`.) -/
def Star (k : ℕ) (Bk ck : ℝ) : Prop :=
  ∀ (S : Finset (Fin B × Fin b)) (gs : List (ℕ × ℕ)), S.card ≤ capH b →
    2 * gs.length ≤ S.card →
    (∀ g ∈ gs, g.1 ≤ 3 ∧ g.2 < N.width g.1 ∧ N.AddrDep g.1 g.2) →
    ∀ d : ℕ, d = min (Nat.log 2 (N.kerSet S gs).card) (d1 k b) →
    x0 k b + Bk * ell k b ≤ d →
    ∃ E : Finset (Fin B → Word b), E ⊆ N.kerSet S gs ∧ E.Nonempty ∧
      ∀ y : Word b → Bool, y ≠ zeroTable → ∀ x : Fin B → Word b,
        |∑ v ∈ E, tableSign (N.val (y, xorAddr x v) 5 0)| ≤
          (2 : ℝ) ^ (-(ck * ((d : ℝ) - x0 k b))) * E.card

/-- **From translates to affine pieces.** -/
theorem affSep_of_star {k : ℕ} {Bk ck : ℝ} (hck : 0 ≤ ck) (hStar : N.Star k Bk ck)
    (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (t : ℕ)
    (h1 : 2 * (t : ℝ) ≤ mOf b free.card)
    (h2 : x0 k b + Bk * ell k b ≤ min ((mOf b free.card : ℝ) - t) (d1 k b)) :
    N.AffSep free pin t
      ((2 : ℝ) ^ (-(ck * (min ((mOf b free.card : ℝ) - t) (d1 k b) - x0 k b)))) := by
  intro es hes hlen y hy
  set m := mOf b free.card with hm
  have h1' : 2 * t ≤ m := by exact_mod_cast h1
  obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq (show m ≤ free.card from min_le_left _ _)
  set gs : List (ℕ × ℕ) := es.map fun e => (e.1, e.2.1) with hgs
  have hgslen : gs.length = es.length := by simp [hgs]
  have hgsok : ∀ g ∈ gs, g.1 ≤ 3 ∧ g.2 < N.width g.1 ∧ N.AddrDep g.1 g.2 := by
    intro g hg
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    exact hes e he
  have hcount := N.card_kerSet_ge S gs fun g hg => (hgsok g hg).1
  have hpow : 2 ^ (m - t) ≤ (N.kerSet S gs).card := by
    have hle : gs.length ≤ m := by omega
    have e : 2 ^ S.card = 2 ^ gs.length * 2 ^ (m - gs.length) := by
      rw [← pow_add, hScard, Nat.add_sub_cancel' hle]
    rw [e] at hcount
    have := Nat.le_of_mul_le_mul_left hcount (by positivity)
    exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans this
  have hp : m - t ≤ Nat.log 2 (N.kerSet S gs).card := Nat.le_log_of_pow_le (by norm_num) hpow
  set d := min (Nat.log 2 (N.kerSet S gs).card) (d1 k b) with hd
  have hdge : min ((m : ℝ) - t) (d1 k b) ≤ (d : ℝ) := by
    rw [hd, Nat.cast_min]
    refine min_le_min ?_ le_rfl
    have : ((m - t : ℕ) : ℝ) ≤ (Nat.log 2 (N.kerSet S gs).card : ℝ) := by exact_mod_cast hp
    rwa [Nat.cast_sub (by omega)] at this
  obtain ⟨E, hET, hEne, hE⟩ := hStar S gs (by rw [hScard]; exact min_le_right _ _)
    (by omega) hgsok d rfl (h2.trans hdge)
  set f : (Fin B → Word b) → ℝ := fun x => tableSign (N.val (y, x) 5 0) with hf
  set D := N.dom free pin es with hD
  have hclosed : ∀ v ∈ E, ∀ x ∈ D, xorAddr x v ∈ D := by
    intro v hv x hx
    obtain ⟨hvS, hvg⟩ := (mem_filter.mp (hET hv)).2
    obtain ⟨hxc, hxe⟩ := mem_filter.mp hx
    have hxc' : ∀ p : Fin B × Fin b, p ∉ free → x p.1 p.2 = pin p.1 p.2 := (mem_filter.mp hxc).2
    simp only [hD, dom, cube, mem_filter, mem_univ, true_and]
    refine ⟨fun p hp => ?_, fun e he => ?_⟩
    · have : v p.1 p.2 = false := hvS p fun h => hp (hSsub h)
      simp [xorAddr, this, hxc' p hp]
    · rw [N.val_xorAddr (hes e he).1, hxe e he,
        hvg (e.1, e.2.1) (List.mem_map.mpr ⟨e, he, rfl⟩)]
      simp
  have hshift : ∀ v ∈ E, ∑ x ∈ D, f (xorAddr x v) = ∑ x ∈ D, f x := by
    intro v hv
    exact sum_nbij' (fun x => xorAddr x v) (fun x => xorAddr x v) (hclosed v hv) (hclosed v hv)
      (fun x _ => xorAddr_xorAddr x v) (fun x _ => xorAddr_xorAddr x v) (fun x _ => rfl)
  set τd : ℝ := (2 : ℝ) ^ (-(ck * ((d : ℝ) - x0 k b))) with hτd
  have hEpos : (0 : ℝ) < E.card := by exact_mod_cast hEne.card_pos
  have hmul : (E.card : ℝ) * ∑ x ∈ D, f x = ∑ x ∈ D, ∑ v ∈ E, f (xorAddr x v) := by
    rw [sum_comm, sum_congr rfl hshift, sum_const, nsmul_eq_mul]
  have habs : (E.card : ℝ) * |∑ x ∈ D, f x| ≤ (D.card : ℝ) * (τd * E.card) := by
    rw [← abs_of_pos hEpos, ← abs_mul, abs_of_pos hEpos, hmul]
    calc |∑ x ∈ D, ∑ v ∈ E, f (xorAddr x v)| ≤ ∑ x ∈ D, |∑ v ∈ E, f (xorAddr x v)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ D, τd * E.card := sum_le_sum fun x _ => hE y hy x
      _ = (D.card : ℝ) * (τd * E.card) := by rw [sum_const, nsmul_eq_mul]
  have hbound : |∑ x ∈ D, f x| ≤ τd * D.card := by
    have : (E.card : ℝ) * |∑ x ∈ D, f x| ≤ (E.card : ℝ) * (τd * D.card) := by
      calc (E.card : ℝ) * |∑ x ∈ D, f x| ≤ (D.card : ℝ) * (τd * E.card) := habs
        _ = (E.card : ℝ) * (τd * D.card) := by ring
    exact le_of_mul_le_mul_left this hEpos
  refine hbound.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [hτd]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have : ck * (min ((m : ℝ) - t) (d1 k b) - x0 k b) ≤ ck * ((d : ℝ) - x0 k b) :=
    mul_le_mul_of_nonneg_left (by linarith) hck
  linarith

end Net

/-- **What remains of the products**: above every good base there is a layer
of ANDs such that the resulting net has the property `Net.Star`. -/
def StarExists : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ CR : ℝ, 0 < CR → ∃ Bk > (0 : ℝ), ∃ ck > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀,
    ∀ (B : ℕ) (N : Net b B) (rows1 rows2 coefs : List ℕ), GoodBase N rows1 rows2 coefs CR →
      ∃ (w4 : ℕ) (s4 : ℕ → List ℕ), w4 ≤ 2 ^ k * coefs.length ∧
        (∀ i < w4, ∃ c ∈ coefs, ∃ rest : List ℕ, s4 i = c :: rest ∧ rest.length ≤ k ∧
          ∀ s ∈ rest, s ∈ rows1 ∨ s ∈ rows2) ∧
        (N.withAnds w4 s4).Star k Bk ck

theorem products_of_star (h : StarExists) : ProductsExist := by
  intro k hk CR hCR
  obtain ⟨Bk, hBk, ck, hck, b₀, hb₀⟩ := h k hk CR hCR
  refine ⟨Bk, hBk, ck, hck, b₀, fun b hb B N rows1 rows2 coefs hG => ?_⟩
  obtain ⟨w4, s4, hw4, hs4, hstar⟩ := hb₀ b hb B N rows1 rows2 coefs hG
  exact ⟨w4, s4, hw4, hs4, fun free pin t h1 h2 =>
    (N.withAnds w4 s4).affSep_of_star hck.le hstar free pin t h1 h2⟩

end Thm6

end

end SelectiveLookup
