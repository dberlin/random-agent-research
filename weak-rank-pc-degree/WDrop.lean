module

public import WDegree

@[expose] public section

/-! Degree descent for the inhomogeneous system, using the homogeneous
rigidity theorem. The cancellation pairs off distinct indices, so there is
no division by two. -/
namespace WeakRank
open MvPolynomial Finset
noncomputable section
variable {K : Type*} [Field K] {m r d : ℕ}

namespace Drop

private theorem cancel (c : Ix m → Ix m → Poly K m r) (f : Ix m → Poly K m r)
    (hs : ∀ a b, c a b = -c b a) (hz : ∀ a, c a a = 0) :
    ∑ a, ∑ b, c a b * f b * f a = 0 := by
  let e := Fintype.equivFin (Ix m)
  let u := fun a b => if e a < e b then c a b * f b * f a else 0
  have he (a b) : c a b * f b * f a = u a b - u b a := by
    rcases lt_trichotomy (e a) (e b) with h | h | h
    · simp [u,h,h.not_gt]
    · obtain rfl := e.injective h
      simp [u,hz]
    · simp only [u, h, h.not_gt, ↓reduceIte, zero_sub]
      rw [hs a b]; ring
  simp_rw [he,sum_sub_distrib]
  exact sub_eq_zero.mpr sum_comm

theorem lower (A : Matrix (Fin m) (Fin m) K) (q : Ix m → Poly K m r)
    (hq : ∀ a, (q a).totalDegree ≤ d)
    (hk : Koszul r d (fun a => homogeneousComponent d (q a)))
    (hr : 1 ≤ r) : NS A r (d+1) (∑ a, q a * eqn A r a.1 a.2) := by
  obtain ⟨c,hc,hsmall,hs,hz,hrepr⟩ := hk
  let f := fun a : Ix m => eqn A r a.1 a.2
  let low := fun a => q a - homogeneousComponent d (q a)
  let z := fun a => ∑ b : Ix m, c a b * C (A b.1 b.2)
  refine ⟨fun a => low a + z a,?_,?_⟩
  · intro a
    rw [add_mul]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rcases remainder (hq a) with h | h
      · simp [low,h]
      · refine (totalDegree_mul _ _).trans ?_
        rw [degree A hr]
        unfold low
        omega
    · by_cases h : d < 2
      · simp [z,fun i j => hsmall i j h]
      have hd : (z a).totalDegree ≤ d - 2 := by
        apply totalDegree_finsetSum_le
        intro b _
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C,add_zero]
        by_cases h0 : c a b = 0
        · simp [h0]
        exact ((hc a b).totalDegree h0).le
      refine (totalDegree_mul _ _).trans ?_
      rw [degree A hr]; omega
  · have he (a : Ix m) : q a * f a = (low a + z a) * f a + ∑ b, c a b * f b * f a := by
      have htop : homogeneousComponent d (q a) = (∑ b, c a b * f b) + z a := by
        refine (hrepr a).trans ?_
        unfold z
        rw [← sum_add_distrib]
        refine sum_congr rfl fun b _ => ?_
        simp [f,eqn,← mul_add]
      unfold low
      rw [htop, ← sum_mul]; ring
    change ∑ a, q a * f a = ∑ a, (low a + z a) * f a
    simp_rw [he]
    rw [sum_add_distrib, cancel c f hs hz, add_zero]

end Drop
end
end WeakRank
