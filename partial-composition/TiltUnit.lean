module

public import TiltEntropy
public import TiltLaw

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Tilt.Homogeneous
open Real Finset

def moment (b r : ℝ) (n : ℕ) := capacity (fun _ : Fin n => 1) (fun _ => b) (r*n)

variable {b r s : ℝ}

lemma geometric (hs : s = √(1-b^2)) (eq : s^2 = 1-b^2)
    (hr : 0 < r) (hrs : r < s) (hs1 : s < 1) (n : ℕ) :
    let w : Fin n → ℝ := fun _ => 1
    let c : Fin n → ℝ := fun _ => b
    scale w c (time s r) = exp (level s r * n) ∧
    center w c (time s r) = r*n ∧ spread w c (time s r) = (r/s-r^2)*n := by
  obtain ⟨a,d,e⟩ := parameters eq hr hrs hs1
  intro w c
  simp only [scale,shift,center,spread,w,c,coordS,mul_one,← hs,a,d,e,one_mul,one_pow,
    sum_const,prod_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_comm (level s r),exp_nat_mul,mul_comm (n:ℝ) r,mul_comm (n:ℝ) (r/s-r^2)]
  exact ⟨rfl,rfl,rfl⟩

lemma unit_upper (hb : 0 < b) (hb1 : b < 1) (hs : s = √(1-b^2)) (eq : s^2 = 1-b^2)
    (hr : 0 < r) (hrs : r < s) (hs1 : s < 1) (n : ℕ) :
    moment b r n ≤ exp ((level s r + r*time s r)*n) := by
  have le := upper_capacity (w := fun _ : Fin n => 1) (b := fun _ => b) (fun _ => one_pos)
    (fun _ => by rw [abs_of_pos hb]; exact hb1.le) (time_pos hr hrs hs1).le (r*n)
  rw [(geometric hs eq hr hrs hs1 n).1,← exp_add,
    show time s r*(r*n)+level s r*n = (level s r+r*time s r)*n by ring] at le
  exact le

lemma unit_lower (hb : 0 < b) (hb1 : b < 1) (hs : s = √(1-b^2)) (eq : s^2 = 1-b^2)
    (hr : 0 < r) (hrs : r < s) (hs1 : s < 1) {ρ : ℝ} (hρ : r < ρ) {n : ℕ} (hn : 0 < n) :
    exp ((level s r + (2*r-ρ)*time s r)*n) *
      (1-π^2*((r/s-r^2)*n)/(2*((ρ-r)*n)^2)) ≤ moment b ρ n := by
  have ha : 0 < (ρ-r)*n := mul_pos (sub_pos.mpr hρ) (by positivity)
  have le := (lawtilt (w := fun _ : Fin n => 1) (b := fun _ => b) (fun _ => one_pos)
    (fun _ => hb.le) (fun _ => hb1.le) (time_pos hr hrs hs1).le ha 0).2
  obtain ⟨a,d,e⟩ := geometric hs eq hr hrs hs1 n
  rw [a,d,e,← exp_add,show r*n+(ρ-r)*n = ρ*n by ring,
    show time s r*(r*n-(ρ-r)*n)+level s r*n = (level s r+(2*r-ρ)*time s r)*n by ring] at le
  exact le

end PartialComposition.ProductLaw.Tilt.Homogeneous
