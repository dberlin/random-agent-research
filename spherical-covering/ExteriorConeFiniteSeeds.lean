module

public import ExteriorConeModelCheck
public import ExteriorConeHornerSeeds

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Model
open Real Set Hermite

/-- Finite seed, row and margin tests. The seed tolerance reserves one
percent of the residual allowance for the Taylor truncations. -/
structure FiniteTest (s : Strip) (n : ℕ) (K T a x : ℝ) (v : Model) : Prop where
  seedP : (Horner.M n a x - v.p 0).norm ≤ 0.99/10^14
  seedQ : (Horner.N n a x - v.q 1).norm ≤ 0.99/10^14
  guide : (Horner.G n a x - v.g).norm ≤ 0.99/10^14
  exactP : ∀ k ≤ degree s, v.p (k+1) = T • v.q (k+1) + (√K/n) • v.y (k+1)
  rowY : ∀ k ≤ degree s, (yRow (1/n) (√K/n) a x v.p v.q v.y k - const (T^k)).norm ≤ 1/10^14
  rowQ : ∀ m < degree s, (qRow (1/n) (√K/n) T a x v.p v.q m -
    T^m • (const (√K/n) - (1/n*T) • timesX a x (const 1))).norm ≤ 1/10^14
  safe : v.Safe s n K T a x

private lemma seed_bound {p q r : Hermite} (h : Horner.Close p q)
    (hr : (q-r).norm ≤ 0.99/10^14) : (p-r).norm ≤ 1/10^14 := by
  have hp : (p-q).norm ≤ 1/10^24 := norm_le_iff.mpr
    ⟨h.1, h.2.1.trans (by norm_num), h.2.2.trans (by norm_num)⟩
  have he : p-r = p-q + (q-r) :=
    Hermite.ext (sub_add_sub_cancel p.v q.v r.v).symm
      (sub_add_sub_cancel p.b q.b r.b).symm (sub_add_sub_cancel p.d q.d r.d).symm
  rw [he]
  exact (norm_add _ _).trans ((add_le_add hp hr).trans (by norm_num))

theorem valid_of_finite {s : Strip} {n : ℕ} {K T x : ℝ} {v : Model}
    (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (-2.25:ℝ) 3.25)
    (hne : x ≠ axis n K T) (h : v.FiniteTest s n K T (axis n K T) x) :
    v.Valid s n K T (axis n K T) x :=
  ⟨⟨degree_le s, seed_bound (Horner.M_error hs hT hx hne) h.seedP,
    seed_bound (Horner.N_error hs hT hx hne) h.seedQ, h.exactP, h.rowY, h.rowQ⟩,
    seed_bound (Horner.G_error hs hT hx hne) h.guide, h.safe⟩

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Model
