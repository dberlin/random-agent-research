module

public import Thm6_Dimension

/-!
# Actual separated ANDs and their restrictions

The pins after fixing addresses are a linear table row and the coordinates
of an affine address map. If its linear part has rank `r`, the address
product is a Boolean function of `r` linear bits. This gives the degree
drop on a stuck branch without expanding the top-degree determinant.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm6.AffineXor

open Finset Module Thm6S
open scoped Classical

noncomputable section

variable {a M k z m r d : ℕ}

/-- One index per physical AND, including repeated terms of the XOR. -/
structure AndLayer (a M k : ℕ) where
  size : ℕ
  row : Fin size → (Vec M →ₗ[ZMod 2] ZMod 2)
  addr : Fin size → (Vec a →ᵃ[ZMod 2] Vec k)

namespace AndLayer

def withRow (B : Vec M →ₗ[ZMod 2] ZMod 2) (A : Vec a →ᵃ[ZMod 2] Vec r)
    (f : Vec r → ZMod 2) (hr : r ≤ d) : Gate a M d where
  arity := r + 1
  bound := Nat.succ_le_succ hr
  pin := Fin.cons (B.comp (LinearMap.snd (ZMod 2) (Vec a) (Vec M))).toAffineMap
    (fun j => (LinearMap.proj j).toAffineMap.comp
      (A.comp (LinearMap.fst (ZMod 2) (Vec a) (Vec M)).toAffineMap))
  truth := fun u => u 0 * f (Fin.tail u)

private theorem withRow_bit (B : Vec M →ₗ[ZMod 2] ZMod 2) (A : Vec a →ᵃ[ZMod 2] Vec r)
    (f : Vec r → ZMod 2) (hr : r ≤ d) (x : Vec a) (y : Vec M) :
    (withRow B A f hr).bit x y = B y * f (A x) := by
  rfl

variable (C : AndLayer a M k)

/-- The ordinary bounded-arity network, without any change of gate indices. -/
def network : Network a M k where
  size := C.size
  gate i := withRow (C.row i) (C.addr i) (fun u => ∏ j, u j) le_rfl

theorem gate_bit (i : Fin C.size) (x : Vec a) (y : Vec M) :
    (C.network.gate i).bit x y = C.row i y * ∏ j, C.addr i x j :=
  rfl

theorem gate_one (i : Fin C.size) (x : Vec a) (y : Vec M) :
    (C.network.gate i).bit x y = 1 ↔ C.addr i x = 1 ∧ C.row i y = 1 := by
  rw [C.gate_bit]
  constructor
  · intro h
    constructor
    · funext j
      refine (zmod2_cases _).resolve_left fun hj => ?_
      rw [prod_eq_zero (mem_univ j) hj, mul_zero] at h
      exact zero_ne_one h
    · refine (zmod2_cases _).resolve_left fun hy => ?_
      rw [hy, zero_mul] at h
      exact zero_ne_one h
  · rintro ⟨hx, hy⟩
    simp [hx, hy]

/-- The rank of the address map counts all the pins needed to reconstruct
its value. The translation is built into the Boolean truth table. -/
private theorem compress (A : Vec z →ᵃ[ZMod 2] Vec k) (B : Vec m →ₗ[ZMod 2] ZMod 2)
    (h : ¬ Function.Surjective A.linear) :
    ∃ G : Gate z m (k - 1), ∀ x y, G.bit x y = B y * ∏ j, A x j := by
  let U := LinearMap.range A.linear
  let r := finrank (ZMod 2) U
  have hr : r < k := by
    have hU : U ≠ ⊤ := fun e => h (LinearMap.range_eq_top.mp e)
    simpa only [Module.finrank_fin_fun] using U.finrank_lt hU
  let e : U ≃ₗ[ZMod 2] Vec r := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fin_fun])
  let P := e.toLinearMap.comp A.linear.rangeRestrict
  let f := fun u : Vec r => ∏ j, ((e.symm u : Vec k) + A 0) j
  refine ⟨withRow B P.toAffineMap f (Nat.le_sub_one_of_lt hr), fun x y => ?_⟩
  rw [withRow_bit]
  have he : (e.symm (P x) : Vec k) = A.linear x := by
    change (e.symm (e (A.linear.rangeRestrict x)) : Vec k) = _
    rw [e.symm_apply_apply]
    rfl
  have ha : A.linear x + A 0 = A x := by
    simpa only [vadd_eq_add, add_zero] using (A.map_vadd 0 x).symm
  change B y * (∏ j, ((e.symm (P x) : Vec k) + A 0) j) = _
  rw [he, ha]

private theorem short_gate (i : Fin C.size) (D : Vec z →ᵃ[ZMod 2] Vec a)
    (T : Vec m →ₗ[ZMod 2] Vec M)
    (h : Function.Surjective ((C.row i).comp T) →
      ¬ Function.Surjective ((C.addr i).comp D).linear) :
    ∃ G : Gate z m (k - 1), ∀ x y, G.bit x y = (C.network.gate i).bit (D x) (T y) := by
  simp only [C.gate_bit]
  by_cases hb : Function.Surjective ((C.row i).comp T)
  · exact compress ((C.addr i).comp D) ((C.row i).comp T) (h hb)
  · have hz (y : Vec m) : C.row i (T y) = 0 := by
      refine (zmod2_cases _).resolve_right fun hy => hb ?_
      intro b
      rcases zmod2_cases b with rfl | rfl
      · exact ⟨0, map_zero _⟩
      · exact ⟨y, hy⟩
    refine ⟨⟨0, Nat.zero_le _, Fin.elim0, fun _ => 0⟩, fun x y => ?_⟩
    rw [hz, zero_mul]
    rfl

/-- If no fresh table row has all `k` independent address parts, on the
space of differences the entire XOR admits gates of arity at most `k`. -/
theorem stuck_network (D : Vec z →ᵃ[ZMod 2] Vec a) (T : Vec m →ₗ[ZMod 2] Vec M)
    (h : ∀ i, Function.Surjective ((C.row i).comp T) →
      ¬ Function.Surjective ((C.addr i).comp D).linear) :
    ∃ N : Network z m (k - 1), ∀ x y, N.bit x y = C.network.bit (D x) (T y) := by
  choose G hg using fun i => C.short_gate i D T (h i)
  refine ⟨⟨C.size, G⟩, fun x y => ?_⟩
  exact sum_congr rfl fun i _ => hg i x y

theorem bit_eq (x : Vec a) (y : Vec M) :
    C.network.bit x y = ∑ i : Fin C.size, C.row i y * ∏ j, C.addr i x j :=
  sum_congr rfl fun i _ => C.gate_bit i x y

theorem bit_add (x : Vec a) (y y' : Vec M) :
    C.network.bit x (y + y') = C.network.bit x y + C.network.bit x y' := by
  simp only [C.bit_eq, map_add, add_mul, sum_add_distrib]

/-- Count the `2^m` table differences modulo constant flips. A collision
of labels gives a single nonzero difference with constant output. -/
theorem stuck_difference (D : Vec z →ᵃ[ZMod 2] Vec a) (T : Vec m →ₗ[ZMod 2] Vec M)
    (hm : L (k - 1) z < m)
    (h : ∀ i, Function.Surjective ((C.row i).comp T) →
      ¬ Function.Surjective ((C.addr i).comp D).linear) :
    ∃ v : Vec m, v ≠ 0 ∧ ∃ b, ∀ x, C.network.bit (D x) (T v) = b := by
  obtain ⟨N, hn⟩ := C.stuck_network D T h
  obtain ⟨base, flip, label, he⟩ :=
    N.expansion (LinearMap.id (R := ZMod 2) (M := Vec z)).toAffineMap
  have hc : ¬ Function.Injective label := by
    intro hi
    have hc := Fintype.card_le_of_injective label hi
    rw [card_label, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hc
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hm).not_ge hc
  unfold Function.Injective at hc
  push Not at hc
  obtain ⟨u, v, huv, hne⟩ := hc
  refine ⟨u + v, fun hz => hne ?_, flip u + flip v, fun x => ?_⟩
  · have hv : v + v = 0 := funext fun j => CharTwo.add_self_eq_zero (v j)
    exact add_right_cancel (hz.trans hv.symm)
  · have expand (y : Vec m) :
        N.bit x y = flip y + (base x + evaluate (label y) x) := he x y
    rw [map_add, C.bit_add, ← hn, ← hn, expand, expand, huv, add_add_add_comm,
      CharTwo.add_self_eq_zero, add_zero]

/-- Separation forbids even a complementary pair of outputs. -/
theorem fresh_gate {τ : ℝ} (D : Vec z →ᵃ[ZMod 2] Vec a) (T : Vec m →ₗ[ZMod 2] Vec M)
    (hi : Function.Injective T) (hs : C.network.Separated D τ) (ht : τ < 1)
    (hm : L (k - 1) z < m) :
    ∃ i, Function.Surjective ((C.row i).comp T) ∧
      Function.Surjective ((C.addr i).comp D).linear := by
  by_contra! h
  obtain ⟨v, hv, b, hb⟩ := C.stuck_difference D T hm h
  have H := hs _ _ (hi.ne hv)
  have hz (x : Vec z) : C.network.bit (D x) (T 0) = 0 := by
    simp [C.bit_eq]
  simp only [hb, hz, add_zero, avg_const, abs_sgn] at H
  exact ht.not_ge H

#print axioms gate_one
#print axioms stuck_network
#print axioms stuck_difference
#print axioms fresh_gate

end AndLayer

end

end SelectiveLookup.Thm6.AffineXor
