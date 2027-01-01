module

public import PachRefineMomentJensen

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Real Finset
variable {d : ℕ} {D : Mat d} {c : ℝ} {p : Equiv.Perm (Fin d) → ℝ}

def tailLoad (D : Mat d) (low J : Finset (Fin d)) := ∑ i ∈ low, ∑ j ∈ univ \ J, D i j

lemma PermLaw.tail (law : PermLaw D c p) (cp : 0 < c) (low J : Finset (Fin d)) :
    (∑ σ, p σ*((low.image σ \ J).card:ℝ)) ≤ tailLoad D low J / c := by
  let f (j : Fin d) := if j ∈ J then (0:ℝ) else 1
  have fn (j) : 0 ≤ f j := by unfold f; split <;> norm_num
  have eq (S : Finset (Fin d)) : (∑ j ∈ S, f j) = ((S \ J).card:ℝ) := by
    have e : S \ J = S.filter (fun j => j ∉ J) := by ext; simp
    rw [e]
    trans ∑ _i ∈ S.filter (fun j => j ∉ J), (1:ℝ)
    · rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ J <;> simp [f,hj]
    rw [sum_const,nsmul_eq_mul,mul_one]
  have count (σ : Equiv.Perm (Fin d)) : ((low.image σ \ J).card:ℝ) = ∑ i ∈ low, f (σ i) := by
    rw [← eq,sum_image σ.injective.injOn]
  have bound (i) : c*(∑ σ, p σ*f (σ i)) ≤ ∑ j ∈ univ \ J, D i j := by
    have s := law.dom i f fn
    have e : univ \ J = univ.filter (fun j => j ∉ J) := by ext; simp
    rw [e,sum_filter]
    simpa [f] using s
  apply (le_div_iff₀ cp).mpr
  simp only [count,Finset.mul_sum]
  rw [sum_comm,mul_comm,Finset.mul_sum]
  exact sum_le_sum fun i _ => bound i

lemma weighted_choice {ι : Type*} [Fintype ι] {w v : ι → ℝ} {a : ℝ}
    (nn : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1) (cap : (∑ i, w i*v i) ≤ a) : ∃ i, v i ≤ a := by
  by_contra! bad
  have strict := weighted_positive nn mass (fun i => sub_pos.mpr (bad i))
  simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,mass,one_mul] at strict
  exact strict.not_ge (sub_nonpos.mpr cap)

lemma Deficient.reserve (h : Deficient D c) (cp : 0 < c) {z a : Vec d} (zp : ∀ j, 0 < z j)
    (cap : ∀ i, ∑ j, D i j*z j ≤ a i) {lam k : ℝ} (lp : 0 < lam) (kn : 0 ≤ k)
    (low J : Finset (Fin d)) :
    ∃ σ : Equiv.Perm (Fin d), (∑ i, log (charge lam low i (c*z (σ i)))) +
      k*((low.image σ \ J).card:ℝ) ≤ (∑ i, log (charge lam low i (a i))) +
      k*(tailLoad D low J/c) := by
  obtain ⟨p,law⟩ := h.permutation cp
  apply weighted_choice law.nn law.mass
  rw [show (fun σ : Equiv.Perm (Fin d) => p σ*((∑ i, log (charge lam low i (c*z (σ i)))) +
      k*((low.image σ \ J).card:ℝ))) = fun σ => p σ*(∑ i, log (charge lam low i (c*z (σ i)))) +
      k*(p σ*((low.image σ \ J).card:ℝ)) from funext fun σ => by ring,
    sum_add_distrib,← Finset.mul_sum]
  exact add_le_add (law.prices cp zp cap lp low) (mul_le_mul_of_nonneg_left (law.tail cp low J) kn)

end PachSelection.Refine
