module

public import FanData
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! A regular fan obstruction by four successive facet reflections. No
formula for dihedral angle or assumption about the sum of turns is needed. -/

namespace SphericalCovering.IsCompleteFan

open Module Finset
open scoped RealInnerProductSpace

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  {B : I → Basis (Fin n) ℝ E} {a t : ℝ}

private theorem sum_coord (b : Basis (Fin n) ℝ E) (j : Fin n) :
    b.equivFun (∑ k, b k) j = 1 := by
  simp only [map_sum, Finset.sum_apply, Basis.equivFun_self, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private theorem sum_interior (b : Basis (Fin n) ℝ E) : (∑ k, b k) ∈ basisInterior b :=
  fun j => by rw [sum_coord]; exact zero_lt_one

/-- Approach the relative interior of the facet opposite `i` from outside
chamber `c`. Finiteness lets us choose a chamber containing the limiting
facet sum as well as a point strictly across the facet. -/
theorem facet_neighbor [Finite I] (hf : IsCompleteFan B) (hface : FanFaceToFace B)
    (c : I) (i : Fin n) : ∃ d : I, c ≠ d ∧ ∀ j, j ≠ i → ∃ k, B d k = B c j := by
  let m := (∑ k, B c k) - B c i
  have hm (j : Fin n) : (B c).equivFun m j = 1 - if i = j then 1 else 0 := by
    unfold m
    rw [map_sub, Pi.sub_apply, sum_coord, Basis.equivFun_self]
  obtain ⟨s, hs⟩ := (eventually_ray B (-(B c i)) m).exists
  obtain ⟨d, hd⟩ := hf.complete (-(B c i) + s • m)
  refine ⟨d, ?_, fun j hj => hface c d m ?_ (fun k => hs d k (hd k)) j ?_⟩
  · rintro rfl
    have h := hd i
    rw [map_add, map_neg, map_smul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, hm, Basis.equivFun_self, ite_eq_left rfl] at h
    norm_num at h
  · intro k
    rw [hm]
    split <;> norm_num
  · rw [hm, ite_eq_right (Ne.symm hj), sub_zero]
    exact zero_lt_one

/-- A neighboring basis consists of the common facet and one new vertex. -/
private theorem neighbor_sum (hf : IsCompleteFan B) {c d : I} (hcd : c ≠ d) (i : Fin n)
    (hshare : ∀ j, j ≠ i → ∃ k, B d k = B c j) :
    ∃ l, B d l ≠ B c i ∧ (∑ k, B d k) = (∑ k, B c k) - B c i + B d l ∧
      ∀ j, j ≠ i → ∃ k, k ≠ l ∧ B d k = B c j := by
  classical
  let s := (univ.erase i).image (B c)
  let u := univ.image (B d)
  have hs : s.card = n - 1 := by
    unfold s
    rw [card_image_of_injective _ (B c).injective,
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have hu : u.card = n := by
    unfold u
    rw [card_image_of_injective _ (B d).injective, card_univ, Fintype.card_fin]
  have hsu : s ⊆ u := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    obtain ⟨k, hk⟩ := hshare j (mem_erase.mp hj).1
    exact mem_image.mpr ⟨k, mem_univ k, hk⟩
  have hn : 0 < n := i.pos
  obtain ⟨z, hz, hzs⟩ := exists_mem_notMem_of_card_lt_card
    (show s.card < u.card by omega)
  obtain ⟨l, _, rfl⟩ := mem_image.mp hz
  have he : insert (B d l) s = u := by
    refine eq_of_subset_of_card_le (insert_subset (mem_image.mpr ⟨l, mem_univ _, rfl⟩) hsu) ?_
    rw [card_insert_of_notMem hzs]
    omega
  have hsum : (∑ k, B d k) = (∑ k, B c k) - B c i + B d l := by
    have h := congrArg (fun f : Finset E => ∑ x ∈ f, x) he
    rw [sum_insert hzs] at h
    unfold s u at h
    rw [sum_image (B c).injective.injOn, sum_image (B d).injective.injOn,
      sum_erase_eq_sub (mem_univ i), add_comm] at h
    exact h.symm
  refine ⟨l, ?_, hsum, ?_⟩
  · intro heq
    rw [heq, sub_add_cancel] at hsum
    have h := sum_interior (B d)
    rw [hsum] at h
    exact Set.disjoint_left.mp (hf.disjoint hcd) (sum_interior (B c)) h
  · intro j hj
    obtain ⟨k, hk⟩ := hshare j hj
    refine ⟨k, ?_, hk⟩
    rintro rfl
    exact hzs (mem_image.mpr ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, hk.symm⟩)

private theorem inner_off_facet {b : Basis (Fin n) ℝ E} {i : Fin n} {w : E}
    (hw : ∀ j, j ≠ i → ⟪w, b j⟫ = 0) (x : E) :
    ⟪w, x⟫ = b.equivFun x i * ⟪w, b i⟫ := by
  calc
    _ = ⟪w, ∑ j, b.equivFun x j • b j⟫ := by rw [Basis.sum_equivFun]
    _ = _ := by
      rw [inner_sum, sum_eq_single_of_mem i (mem_univ _), real_inner_smul_right]
      intro j _ hj
      rw [real_inner_smul_right, hw j hj, mul_zero]

/-- Two different unit completions of a fixed regular facet are reflections
of each other. Their sum is a known multiple of the facet sum. -/
private theorem reflection {b : Basis (Fin n) ℝ E} {z : E} {i : Fin n}
    (hg : ∀ j k, ⟪b j, b k⟫ = if j = k then 1 else a)
    (hz : z ≠ b i) (hzz : ⟪z, z⟫ = 1) (hzi : ∀ j, j ≠ i → ⟪z, b j⟫ = a)
    (ht : t * (1 + ((n : ℝ) - 2) * a) = 2 * a) :
    z = t • ((∑ k, b k) - b i) - b i := by
  let m := (∑ k, b k) - b i
  let d := z - b i
  let e := z + b i - t • m
  have hd (j : Fin n) (hj : j ≠ i) : ⟪d, b j⟫ = 0 := by
    unfold d
    rw [inner_sub_left, hzi j hj, hg, ite_eq_right (Ne.symm hj), sub_self]
  have hdi : ⟪d, b i⟫ ≠ 0 := by
    intro h
    have he := inner_off_facet hd d
    rw [h, mul_zero, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at he
    exact hz (sub_eq_zero.mp he)
  have hdm : ⟪d, m⟫ = 0 := by
    rw [inner_off_facet hd]
    unfold m
    rw [map_sub, Pi.sub_apply, sum_coord, Basis.equivFun_self, ite_eq_left rfl, sub_self, zero_mul]
  have hde : ⟪d, e⟫ = 0 := by
    unfold e
    rw [inner_sub_right, real_inner_smul_right, hdm, mul_zero, sub_zero]
    unfold d
    rw [inner_sub_left, inner_add_right, inner_add_right, hzz, hg, ite_eq_left rfl,
      real_inner_comm z (b i), add_comm 1, sub_self]
  rw [inner_off_facet hd] at hde
  have hei := (mul_eq_zero.mp hde).resolve_right hdi
  have he (j : Fin n) (hj : j ≠ i) : ⟪e, b j⟫ = 0 := by
    have hm : ⟪m, b j⟫ = 1 + ((n : ℝ) - 2) * a := by
      have hg' (k : Fin n) : ⟪b k, b j⟫ = (if k = j then 1 - a else 0) + a := by
        rw [hg]; split <;> ring
      unfold m
      rw [inner_sub_left, sum_inner, hg i j, ite_eq_right (Ne.symm hj)]
      simp only [hg', sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    unfold e
    rw [inner_sub_left, inner_add_left, hzi j hj, hg, ite_eq_right (Ne.symm hj),
      real_inner_smul_left, hm, ht]
    ring
  have hee := inner_off_facet he e
  rw [hei, zero_mul, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hee
  exact eq_sub_iff_add_eq.mpr (sub_eq_zero.mp hee)

/-- `R` is the sum of the shared ridge sites; `x,y` are the two other
generators of the chamber, in an order fixing the next wall to cross. -/
private def Sector (B : I → Basis (Fin n) ℝ E) (R x y : E) : Prop :=
  ∃ c i j, i ≠ j ∧ B c i = x ∧ B c j = y ∧ (∑ k, B c k) = R + x + y

private theorem advance [Finite I] (hf : IsCompleteFan B) (hface : FanFaceToFace B)
    (hg : ∀ c i j, ⟪B c i, B c j⟫ = if i = j then 1 else a)
    (ht : t * (1 + ((n : ℝ) - 2) * a) = 2 * a)
    {R x y : E} (hs : Sector B R x y) : Sector B R y (t • (R + y) - x) := by
  obtain ⟨c, i, j, hij, rfl, rfl, hsum⟩ := hs
  obtain ⟨d, hcd, hsh⟩ := hf.facet_neighbor hface c i
  obtain ⟨l, hl, htotal, hrest⟩ := hf.neighbor_sum hcd i hsh
  obtain ⟨k, hkl, hk⟩ := hrest j hij.symm
  have hz (r : Fin n) (hr : r ≠ i) : ⟪B d l, B c r⟫ = a := by
    obtain ⟨s, hsl, he⟩ := hrest r hr
    rw [← he, hg, ite_eq_right (Ne.symm hsl)]
  have he := reflection (hg c) hl (by rw [hg, ite_eq_left rfl]) hz ht
  have hm : (∑ k, B c k) - B c i = R + B c j := by rw [hsum]; abel
  rw [hm] at he htotal
  exact ⟨d, k, l, hkl, hk, he, by rw [htotal, he]⟩

/-- The sum of the generators after four crossings, expressed in the
original basis. -/
private theorem fourth_sum (R x y : E) (t : ℝ) :
    let z := t • (R + y) - x
    let w := t • (R + z) - y
    let u := t • (R + w) - z
    let v := t • (R + u) - w
    R + u + v = (1 + 2*t^3 + t^4) • R + (1 + 2*t - t^2 - t^3) • x +
      (1 - 2*t - 3*t^2 + t^3 + t^4) • y := by
  dsimp only
  module

private theorem overlap {b : Basis (Fin n) ℝ E} {i j : Fin n} (hij : i ≠ j)
    {p q r : ℝ} (hp : 0 < p) (hq : 1 < q) (hr : 0 < r) :
    let R := (∑ k, b k) - b i - b j
    let s := p • R + q • b i + r • b j
    s ∈ basisInterior b ∧ s ≠ ∑ k, b k := by
  intro R s
  have hc (k : Fin n) : b.equivFun s k =
      p * (1 - (if i = k then 1 else 0) - (if j = k then 1 else 0)) +
        q * (if i = k then 1 else 0) + r * (if j = k then 1 else 0) := by
    unfold s R
    simp only [map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, sum_coord, Basis.equivFun_self]
  have hi : b.equivFun s i = q := by rw [hc]; simp [Ne.symm hij]
  constructor
  · intro k
    by_cases hki : k = i
    · rw [hki, hi]; exact zero_lt_one.trans hq
    by_cases hkj : k = j
    · rw [hkj, hc]; simpa [hij] using hr
    rw [hc]
    simpa [Ne.symm hki, Ne.symm hkj] using hp
  · intro he
    rw [he, sum_coord] at hi
    exact hq.ne hi

/-- A finite complete face-to-face fan cannot consist solely of regular
positive-Gram chambers. Four crossings force the new chamber sum to be
strictly inside the first chamber, but different from its generator sum. -/
theorem regular_impossible [Finite I] (hf : IsCompleteFan B) (hface : FanFaceToFace B)
    (hn : 41 ≤ n) (ha : 0 < a)
    (hg : ∀ c i j, ⟪B c i, B c j⟫ = if i = j then 1 else a) : False := by
  have hn' : (41 : ℝ) ≤ n := by exact_mod_cast hn
  let t := 2*a / (1 + ((n : ℝ) - 2) * a)
  have hd : 20*a < 1 + ((n : ℝ) - 2) * a := by nlinarith
  have hd' : 0 < 1 + ((n : ℝ) - 2) * a := by linarith
  have ht : t * (1 + ((n : ℝ) - 2) * a) = 2*a := div_mul_cancel₀ _ hd'.ne'
  have hp : 0 < t := div_pos (by positivity) hd'
  have hu : t < 1/10 := (div_lt_iff₀ hd').mpr (by linarith)
  have hq : 1 < 1 + 2*t - t^2 - t^3 := by
    have h : 0 < 2 - t - t^2 := by nlinarith
    nlinarith only [mul_pos hp h]
  have hr : 0 < 1 - 2*t - 3*t^2 + t^3 + t^4 := by
    have h : 0 < 1 - 2*t - 3*t^2 := by nlinarith
    exact add_pos (add_pos h (by positivity)) (by positivity)
  obtain ⟨c, _⟩ := hf.complete 0
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have h' := congrArg Fin.val h; exact Nat.zero_ne_one h'
  let R := (∑ k, B c k) - B c i - B c j
  have h0 : Sector B R (B c i) (B c j) := ⟨c, i, j, hij, rfl, rfl, by unfold R; abel⟩
  have step := fun {x y : E} (h : Sector B R x y) => hf.advance hface hg ht h
  obtain ⟨d, _, _, _, _, _, he⟩ := step (step (step (step h0)))
  have he' := he.trans (fourth_sum R (B c i) (B c j) t)
  have h := overlap (b := B c) hij (show 0 < 1 + 2*t^3 + t^4 by positivity) hq hr
  change (1 + 2*t^3 + t^4) • R + (1 + 2*t - t^2 - t^3) • B c i +
    (1 - 2*t - 3*t^2 + t^3 + t^4) • B c j ∈ basisInterior (B c) ∧ _ ≠ ∑ k, B c k at h
  rw [← he'] at h
  have hcd : c ≠ d := by rintro rfl; exact h.2 rfl
  exact Set.disjoint_left.mp (hf.disjoint hcd) h.1 (sum_interior (B d))

end SphericalCovering.IsCompleteFan
