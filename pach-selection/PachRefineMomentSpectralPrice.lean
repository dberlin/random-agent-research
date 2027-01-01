module

public import PachRefineMomentSlots

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real Matrix Finset WithLp
variable {d : ℕ}

def toll (c lam : ℝ) (R : Finset (Fin d)) (q z : Vec d) (i : Fin d) :=
  log (charge lam R i (c*(q i^2*z i)))-log (z i)

structure Reserve (a : Vec d) (L R J : Finset (Fin d)) (q z : Vec d) (c lam k debt : ℝ) : Prop where
  count : R.card = L.card
  price : (∑ i, toll c lam R q z i) + k*((R \ J).card:ℝ) ≤
    (∑ i, log (charge lam L i (a i))) - (∑ i, log (z i)) + debt

lemma reserve_exists {a q z : Vec d} {c lam k : ℝ} {D : Mat d}
    (h : Deficient D c) (cp : 0 < c) (qp : ∀ i, 0 < q i) (zp : ∀ i, 0 < z i)
    (cap : ∀ i, ∑ j, D i j*(q j^2*z j) ≤ a i)
    (lp : 0 < lam) (kn : 0 ≤ k) (L J : Finset (Fin d)) :
    ∃ R, Reserve a L R J q z c lam k (k*(tailLoad D L J/c)) := by
  obtain ⟨σ,price⟩ := h.reserve (z := fun j => q j^2*z j) cp
    (fun j => mul_pos (sq_pos_of_pos (qp j)) (zp j)) cap lp kn L J
  refine ⟨L.image σ,card_image_of_injective _ σ.injective,?_⟩
  let f := fun i => log (charge lam (L.image σ) i (c*(q i^2*z i)))
  have eq : (∑ i, log (charge lam L i (c*(q (σ i)^2*z (σ i))))) = ∑ i, f i := by
    rw [← Equiv.sum_comp σ f]
    refine sum_congr rfl fun i _ => ?_
    simp [f,charge]
  rw [eq] at price
  change (∑ i, (f i-log (z i))) + _ ≤ _
  rw [sum_sub_distrib]
  linarith only [price]

lemma Reserve.combine {a q z w : Vec d} {L R J K : Finset (Fin d)} {c lam k debt G trace : ℝ}
    (h : Reserve a L R J q z c lam k debt) (dis : Disjoint R K) (floor : Vec d)
    (slot : G+(∑ i ∈ K, log (w i))-lam*trace+(∑ i ∈ remnant L (topSlots d K.card), log (floor i))-
      lam*d+(∑ i, log (charge lam L i (a i))) ≤ ∑ i, log (a i)) :
    G-lam*(trace+d)+(∑ i ∈ R, toll c lam R q z i)+(∑ i ∈ K, (toll c lam R q z i+log (w i)))+
      (∑ i ∈ remnant R K, toll c lam R q z i)+(∑ i ∈ remnant L (topSlots d K.card), log (floor i))+
      k*((R \ J).card:ℝ)-debt ≤ (∑ i, log (a i))-∑ i, log (z i) := by
  have bound := h.price
  rw [sum_three R K dis] at bound
  rw [sum_add_distrib]
  linarith only [slot,bound]

end PachSelection.Refine
