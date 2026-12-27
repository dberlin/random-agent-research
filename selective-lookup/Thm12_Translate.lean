module

public import Thm12_Reduce
public import Thm6_Translate

/-!
# Theorem 12: from translates to affine pieces

Let `S` be a set of `m` free address bits and let `T` (`Net5.kerSet`) be the
set of address strings supported on `S` on which all gates of the equations
vanish; `|T| ≥ 2^(m - t)` for `t` equations (`Net5.card_kerSet_ge`). An affine
piece (`Net5.dom`) is invariant under adding elements of `T`, so its bias is
an average of the biases over the translates of any nonempty `E ⊆ T`
(`Net5.affSep_of_star`).
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

open Thm6 (xorAddr xorAddr_xorAddr)

variable {b B : ℕ}

namespace Net5

variable (N : Net5 b B)

theorem val_xorAddr {l : ℕ} (hl : l ≤ 2) (i : ℕ) (x v : Fin B → Word b) :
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
    (hgs : ∀ g ∈ gs, g.1 ≤ 2) : 2 ^ S.card ≤ 2 ^ gs.length * (N.kerSet S gs).card := by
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

/-- **From translates to affine pieces.** If for every set `S` of `m` free
address bits and every list of at most `t` address gates there is a nonempty
subset `E` of the corresponding kernel all of whose translates have bias at
most `τ`, then every affine piece cut out by at most `t` equations has bias at
most `τ`. -/
theorem affSep_of_star (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (t t₀ m : ℕ)
    (τ : ℝ) (_hτ : 0 ≤ τ) (hm : m ≤ free.card)
    (hstar : ∀ (S : Finset (Fin B × Fin b)) (gs : List (ℕ × ℕ)), S ⊆ free → S.card = m →
      gs.length ≤ t → (∀ g ∈ gs, g.1 ≤ 2 ∧ g.2 < N.width g.1 ∧ N.AddrDep g.1 g.2) →
      ∃ E : Finset (Fin B → Word b), E ⊆ N.kerSet S gs ∧ E.Nonempty ∧
        ∀ y : Word b → Bool, t₀ ≤ wtT y → ∀ x : Fin B → Word b,
          |∑ v ∈ E, tableSign (N.val (y, xorAddr x v) 4 0)| ≤ τ * E.card) :
    N.AffSep free pin t t₀ τ := by
  intro es hes hlen y hy
  obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hm
  set gs : List (ℕ × ℕ) := es.map fun e => (e.1, e.2.1) with hgs
  have hgslen : gs.length = es.length := by simp [hgs]
  have hgsok : ∀ g ∈ gs, g.1 ≤ 2 ∧ g.2 < N.width g.1 ∧ N.AddrDep g.1 g.2 := by
    intro g hg
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    exact hes e he
  obtain ⟨E, hET, hEne, hE⟩ := hstar S gs hSsub hScard (by omega) hgsok
  set f : (Fin B → Word b) → ℝ := fun x => tableSign (N.val (y, x) 4 0) with hf
  set D := N.dom free pin es with hD
  have hclosed : ∀ v ∈ E, ∀ x ∈ D, xorAddr x v ∈ D := by
    intro v hv x hx
    obtain ⟨hvS, hvg⟩ := (mem_filter.mp (hET hv)).2
    obtain ⟨hxc, hxe⟩ := mem_filter.mp hx
    have hxc' : ∀ p : Fin B × Fin b, p ∉ free → x p.1 p.2 = pin p.1 p.2 := (mem_filter.mp hxc).2
    simp only [hD, dom, Thm6.cube, mem_filter, mem_univ, true_and]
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
  have hEpos : (0 : ℝ) < E.card := by exact_mod_cast hEne.card_pos
  have hmul : (E.card : ℝ) * ∑ x ∈ D, f x = ∑ x ∈ D, ∑ v ∈ E, f (xorAddr x v) := by
    rw [sum_comm, sum_congr rfl hshift, sum_const, nsmul_eq_mul]
  have habs : (E.card : ℝ) * |∑ x ∈ D, f x| ≤ (D.card : ℝ) * (τ * E.card) := by
    rw [← abs_of_pos hEpos, ← abs_mul, abs_of_pos hEpos, hmul]
    calc |∑ x ∈ D, ∑ v ∈ E, f (xorAddr x v)| ≤ ∑ x ∈ D, |∑ v ∈ E, f (xorAddr x v)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ D, τ * E.card := sum_le_sum fun x _ => hE y hy x
      _ = (D.card : ℝ) * (τ * E.card) := by rw [sum_const, nsmul_eq_mul]
  have : (E.card : ℝ) * |∑ x ∈ D, f x| ≤ (E.card : ℝ) * (τ * D.card) := by
    calc (E.card : ℝ) * |∑ x ∈ D, f x| ≤ (D.card : ℝ) * (τ * E.card) := habs
      _ = (E.card : ℝ) * (τ * D.card) := by ring
  exact le_of_mul_le_mul_left this hEpos

end Net5

end Thm12

end

end SelectiveLookup
