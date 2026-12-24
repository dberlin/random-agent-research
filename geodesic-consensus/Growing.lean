module

public import InnerCube

@[expose] public section
namespace GeodesicConsensus.Growing
open Finset Real Reference
open scoped Classical
noncomputable section

private lemma sixth_le {x y : ℝ} (hy : 0 ≤ y) (h : x^6 ≤ y^6) : x ≤ y := by
  by_contra! bad
  exact h.not_gt (pow_lt_pow_left₀ bad hy (by decide : (6:ℕ) ≠ 0))

private lemma prices {R H p : ℝ} (hr : 1 ≤ R) (hh : 1 ≤ H) (hp : 1 ≤ p) :
    1 ≤ rate R H p ∧ rate R (2*H) p ≤ 2*rate R H p ∧
    (R ≤ 3*H → 2*R ≤ 6*rate R H p) := by
  have r : 0 < R := by linarith
  have h : 0 < H := by linarith
  have q : 0 < p := by linarith
  have a := rate_pos r h q
  refine ⟨sixth_le a.le ?_,sixth_le (by positivity) ?_,fun small => ?_⟩
  · rw [sixth r.le h.le q.le]
    exact (one_pow 6).le.trans (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr) (one_le_pow₀ hh)) (by linarith))
  · rw [mul_pow,sixth r.le h.le q.le,sixth r.le (by positivity) q.le]
    linarith only [show 0 ≤ R^5*H^4*p by positivity,show 0 ≤ R^5*H^5 by positivity]
  · apply sixth_le (by positivity)
    rw [mul_pow,mul_pow,sixth r.le h.le q.le]
    have v := mul_le_mul_of_nonneg_left (show R ≤ 729*H^4*(p+H) by
      have fourth : 1 ≤ H^4 := one_le_pow₀ hh
      have z := one_le_mul_of_one_le_of_one_le fourth hp
      have y := mul_le_mul_of_nonneg_right fourth h.le
      nlinarith only [z,y,small,h]) (show 0 ≤ R^5 by positivity)
    linarith only [v]

variable {K : Type} [Fintype K] [DecidableEq K] {u T H w : ℕ} {p : ℝ}

/-- Truncation at zero is natural subtraction, including starts at the poles. -/
def loss (F : Word K → Bool) (u : ℕ) (x : Word K) : ℝ := ((2*u+1-W F x : ℕ) : ℝ)

private theorem lower_half (F : Word K → Bool) (hf : Consensus F T)
    (dim : Fintype.card K = 2*T+H) (pos : 1 ≤ H) (half : 2*u ≤ Fintype.card K) (hp : 1 ≤ p) :
    (layerMean u (fun x => loss F u x ^ p)) ^ (1/p) ≤ 531 * rate (u+1) H p := by
  have hh : (1:ℝ) ≤ H := by exact_mod_cast pos
  have pp : 0 < p := by linarith
  obtain ⟨one,dbl,wide⟩ := prices (R := (u:ℝ)+1) (by simp) hh hp
  by_cases narrow : 3*H ≤ u+1
  case neg =>
    have price := wide (by exact_mod_cast (show u+1 ≤ 3*H by omega))
    refine (cap (loss F u) (w := u) (by omega) hp (C := 2*((u:ℝ)+1)) (by positivity)
      (fun _ => by unfold loss; positivity) (fun x => ?_)).trans (by linarith only [price,one])
    unfold loss; exact_mod_cast (show 2*u+1-W F x ≤ 2*(u+1) by omega)
  let I := Fin (2*u)
  let E := Fin (Fintype.card K - 2*u)
  have size : Fintype.card I = 2*u := Fintype.card_fin _
  let e : I ⊕ E ≃ K := Fintype.equivOfCardEq (by rw [Fintype.card_sum,size,Fintype.card_fin]; omega)
  obtain ⟨b,hb⟩ := layer_nonempty (J := E) (w := Fintype.card E / 2) (by omega)
  let C := 531 * rate (u+1) H p
  have cp : 0 < C := by unfold C; linarith
  suffices bound : layerMean u (fun x => loss F u x ^ p) ≤ C^p by
    have nn : 0 ≤ layerMean u (fun x => loss F u x ^ p) :=
      div_nonneg (sum_nonneg fun x _ => rpow_nonneg (by unfold loss; positivity) _) (by positivity)
    have out := rpow_le_rpow nn bound (show 0 ≤ 1/p by positivity)
    rwa [← rpow_mul cp.le,mul_one_div_cancel pp.ne',rpow_one] at out
  refine transfer e (by omega) _ (fun a => ?_)
  let g := F ∘ pack a b
  let f := fun x => loss F u (pack a (fun _ => false) x)
  have fn (x) : 0 ≤ f x := by unfold f loss; positivity
  have band := inner_band F hf dim a size b (mem_layer.mp hb) pos (by omega)
  have inner := free (j := H-1) g band (by omega) (by omega) (by omega) (by omega) hp
  rw [show u+1-H+(H-1) = u by omega] at inner
  have cost : Moments.lp g u p ≤ 530 * rate (u+1) H p := by
    have z := mono (R := ((u+1-H:ℕ):ℝ)) (H := ((2*H-2:ℕ):ℝ)+2) (by positivity)
      (by positivity) pp.le (show _ ≤ (u:ℝ)+1 by exact_mod_cast Nat.sub_le (u+1) H)
      (show _ ≤ 2*(H:ℝ) by exact_mod_cast (show 2*H-2+2 ≤ 2*H by omega))
    linarith only [inner,z,dbl]
  have point (x) (_ : x ∈ layer I u) : f x ≤ 1 + 1*(deficit g x : ℝ) := by
    have better := inside F a b x
    change W g x ≤ _ at better
    unfold f loss deficit
    rw [one_mul]; exact_mod_cast (show 2*u+1-W F (pack a (fun _ => false) x) ≤
      1+(Fintype.card I-W g x) by omega)
  have avg : (layerMean u (fun x => f x ^ p)) ^ (1/p) ≤ C := by
    refine (affine_cost u (by omega) hp f (fun x => (deficit g x : ℝ)) fn
      (fun _ => by positivity) zero_lt_one zero_lt_one (by linarith only [one] : 0 < 530 * rate (u+1) H p)
      point cost).trans ?_
    unfold C; linarith only [one]
  have nn : 0 ≤ layerMean u (fun x => f x ^ p) :=
    div_nonneg (sum_nonneg fun x _ => rpow_nonneg (fn x) _) (by positivity)
  have out := rpow_le_rpow (rpow_nonneg nn _) avg pp.le
  rw [← rpow_mul nn,one_div_mul_cancel pp.ne',rpow_one] at out
  exact out

/-- The uniform moment inequality of Theorem 4 for every physical layer. -/
theorem all_layers (F : Word K → Bool) (hf : Consensus F T)
    (dim : Fintype.card K = 2*T+H) (pos : 1 ≤ H) (hw : w ≤ Fintype.card K) (hp : 1 ≤ p) :
    let u := min w (Fintype.card K-w)
    (layerMean w (fun x => loss F u x ^ p)) ^ (1/p) ≤ 531 * rate (u+1) H p := by
  dsimp only
  by_cases low : w ≤ Fintype.card K-w
  · rw [min_eq_left low]; exact lower_half F hf dim pos (by omega) hp
  rw [min_eq_right (le_of_not_ge low)]
  let v := Fintype.card K-w
  let g := fun x => loss F v x ^ p
  obtain ⟨x,hx⟩ := layer_nonempty hw
  have wt := mem_layer.mp hx
  have other : ones (antipode x) = v := by have := ones_opposite x; unfold v; omega
  have eq : orbitSum g x = orbitSum g (antipode x) := by
    refine sum_congr rfl fun σ _ => ?_
    have a := W_reverse_le F (x ∘ σ)
    have b := W_reverse_le F (antipode (x ∘ σ))
    rw [opposite_twice] at b
    change loss F v (x ∘ σ) ^ p = loss F v (antipode (x ∘ σ)) ^ p
    unfold loss; rw [le_antisymm a b]
  rw [orbit_identity g wt,orbit_identity g other] at eq
  change (layerMean w g) ^ (1/p) ≤ _
  rw [mul_left_cancel₀ (by positivity) eq]
  exact lower_half (u := v) F hf dim pos (by unfold v; omega) hp

end
end GeodesicConsensus.Growing
