module

public import PromiseAnnulusScale

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard.Annulus
open Finset
open scoped Classical

variable {G H : ℕ}

lemma taylor_cost (h : Good G) :
    tol (4*4^G) + inflation (10*G) (Fintype.card (Fin G)) ≤ 7*defect G := by
  have b : (G:ℝ)*tol G ≤ defect G := by
    rw [tol,one_div,inv_pow,← div_eq_mul_inv]
    exact plain_defect h
  have g : (1:ℝ) ≤ G := by exact_mod_cast h.pos
  have cheap (j : ℕ) (big : G ≤ j) : tol j ≤ tol G :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) big
  have z : G ≤ 4*4^G := by
    have := Nat.lt_pow_self (n:=G) (by decide : 1 < (4:ℕ))
    omega
  have head := (cheap _ z).trans ((le_mul_of_one_le_left (by unfold tol; positivity) g).trans b)
  have tail := (mul_le_mul_of_nonneg_left (cheap (10*G) (by omega)) (Nat.cast_nonneg (α:=ℝ) G)).trans b
  rw [Fintype.card_fin]
  have lg : (G:ℝ)*(3*tol (10*G)) ≤ 1/2 := by linarith only [tail,h.tiny]
  linarith only [head,tail,inflation_small (n:=G) (K:=10*G) lg]

lemma rate_bound (h : Good G) (hp : 0 < H) :
    2*(4*(tol (4*4^G)+inflation (10*G) (Fintype.card (Fin G)))+
      totalError G (4^G) (threshold H (4^G)) (radius G)) ≤ rate G := by
  unfold rate totalError
  have gd : 0 ≤ defect G := by unfold defect; positivity
  have tail := tail_cost h hp
  rw [div_eq_mul_inv (3200000 : ℝ)] at tail
  rw [div_eq_mul_inv (10000000 : ℝ)]
  linarith only [taylor_cost h,radius_cost h,tail,gd,show 0 ≤ (G:ℝ)⁻¹ by positivity]

def lowerSeries (G : ℕ) := Annular (dyadic (G:=G)) (fun _ => 1)
  (threshold G (4^G)) (8*4^G) (4^G)
  (profile (fun _ => 1) (threshold G (4^G)) (4^G)) (rate G)

def upperSeries (G : ℕ) := Annular (dyadic (G:=G)) dyadic
  (threshold 1 (4^G)) (10*4^G) (4^G)
  (profile dyadic (threshold 1 (4^G)) (4^G)) (rate G)

lemma dyadic_pos (i : Fin G) : 1 ≤ dyadic i := Nat.one_le_pow _ _ (by decide)

/-- One choice works simultaneously on the entire original real cube. -/
theorem lower_exists (h : Good G) : Nonempty (lowerSeries G) := by
  obtain ⟨N,⟨Q⟩⟩ := quadrature (fun _ : Fin G => 1) (fun _ => le_rfl) (4^G)
    (positive_cut h h.pos) h.rpos
  obtain ⟨z⟩ := from_ordinary Q (10*G)
  exact ⟨⟨z.P,z.low,z.high,z.mass,z.unit,fun t ht => (z.near t ht).trans (rate_bound h h.pos)⟩⟩

/-- Weighted support is strictly above L and no higher than 10d. -/
theorem upper_exists (h : Good G) : Nonempty (upperSeries G) := by
  obtain ⟨N,⟨Q⟩⟩ := quadrature (dyadic (G:=G)) dyadic_pos (4^G)
    (positive_cut h (show 0 < 1 by decide)) h.rpos
  obtain ⟨z⟩ := from_weighted Q dyadic_pos (weighted_room h)
  have a : 0 ≤ tol (4*4^G) := by unfold tol; positivity
  refine ⟨⟨z.P,z.low,z.high,z.mass,z.unit,fun t ht => (z.near t ht).trans ?_⟩⟩
  apply le_trans _ (rate_bound h (show 0 < 1 by decide))
  linarith only [a]

open Filter in
theorem simultaneous : ∀ᶠ G in atTop, Nonempty (lowerSeries G) ∧ Nonempty (upperSeries G) :=
  eventually_good.mono fun _ h => ⟨lower_exists h,upper_exists h⟩

end PartialComposition.PromiseGuard.Annulus
