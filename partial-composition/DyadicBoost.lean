module
public import UnboundedComposition
@[expose] public section
namespace PartialComposition.Unbounded
open Round
open scoped Classical
noncomputable section

namespace Dyadic

-- At scale x = 2^n t the product x*s follows the logistic recurrence.
private def s : ℕ → ℝ → ℝ
  | 0, t => t
  | n+1, t => 2*s n t*(1-2^n*t*s n t)

private def q : ℕ → ℝ → ℝ
  | 0, t => t
  | n+1, t => q n t + s (n+1) t

private theorem parity (n : ℕ) (t : ℝ) : s n (-t) = -s n t ∧ q n (-t) = -q n t := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp only [q,s,ih.1,ih.2]; constructor <;> ring

private theorem degree {K Y : Type} {z : K → Y → ℝ} {p : Y → ℝ} {d : ℕ}
    (hp : Deg z d p) (n : ℕ) :
    Deg z ((2^(n+1)-1)*d) (fun u => s n (p u)) ∧
    Deg z ((2^(n+1)-1)*d) (fun u => q n (p u)) := by
  induction n with
  | zero => simpa [s,q] using And.intro hp hp
  | succ n ih =>
    have eq : (2^(n+1+1)-1)*d = (2^(n+1)-1)*d + (d+(2^(n+1)-1)*d) := by
      rw [← Nat.one_mul d] -- normalize the coefficients before subtraction
      simp only [← Nat.mul_assoc,← Nat.add_mul]
      congr 1
      rw [pow_succ _ (n+1)]
      have : 0 < 2^(n+1) := by positivity
      omega
    have hs : Deg z ((2^(n+1+1)-1)*d) (fun u => s (n+1) (p u)) := by
      rw [eq]; exact (ih.1.smul 2).mul ((Deg.constant 1).sub ((hp.smul (2^n)).mul ih.1))
    exact ⟨hs,(ih.2.mono (by rw [eq]; omega)).add hs⟩

private theorem bounds {t : ℝ} (a : 0 < t) (b : t ≤ 1) (n : ℕ) :
    let x := 2^n*t
    0 ≤ s n t ∧ s n t ≤ x ∧ x*s n t ≤ 1 ∧ x-x^3/3 ≤ s n t ∧
    0 ≤ q n t ∧ q n t ≤ 2*x := by
  induction n with
  | zero => simp only [s,q,pow_zero,one_mul]; exact ⟨a.le,le_rfl,by nlinarith,by linarith [pow_pos a 3],a.le,by linarith⟩
  | succ n ih =>
    simp only [pow_succ,mul_right_comm ((2:ℝ)^n) 2 t,q,s]
    set x := 2^n*t
    have xp : 0 < x := by positivity
    obtain ⟨u,v,w,l,r,h⟩ := ih
    have pos := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) u) (sub_nonneg.mpr w)
    have up : 2*s n t*(1-x*s n t) ≤ 2*x := by nlinarith [mul_nonneg xp.le (sq_nonneg (s n t))]
    exact ⟨pos,by linarith,by nlinarith [sq_nonneg (1-2*x*s n t)],
      by nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u v 2) xp.le],
      add_nonneg r pos,by linarith⟩

private theorem window {t : ℝ} (a : 0 < t) (b : t ≤ 1) (n : ℕ) (h : 1/2 ≤ 2^n*t) :
    1/3 ≤ q n t ∧ 2^n*t*q n t+1 ≤ 4*(2^n*t) := by
  obtain ⟨_,_,w,l,_,u⟩ := bounds a b n
  by_cases small : 2^n*t ≤ 1
  · have k : s n t ≤ q n t := by
      cases n with
      | zero => exact le_rfl
      | succ m => exact le_add_of_nonneg_left (bounds a b m).2.2.2.2.1
    have cube := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ 2^n*t) small 2)
      (by linarith : 0 ≤ 2^n*t)
    constructor
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left u (by linarith : 0 ≤ 2^n*t)]
  cases n with
  | zero => simp at small; exact absurd b small.not_ge
  | succ m =>
    rw [pow_succ] at small w ⊢
    obtain ⟨j,k⟩ := window a b m (by linarith)
    rw [q]; constructor
    · exact j.trans (le_add_of_nonneg_right (bounds a b (m+1)).1)
    · linarith
termination_by n

private theorem margin {t : ℝ} (a : 0 < t) (b : t ≤ 1) (n : ℕ) (h : 1/2 ≤ 2^n*t) :
    1/2 ≤ iter 5 (q n t/4) ∧ iter 5 (q n t/4) ≤ 1 := by
  obtain ⟨l,u⟩ := window a b n h
  have hi : q n t/4 ≤ 1 := by nlinarith
  have lo : 1/12 ≤ q n t/4 := by linarith
  have b1 := (step (by linarith) hi).2
  have l1 : 12/100 ≤ cubic (q n t/4) := by
    apply le_trans _ (cubic_mono (by norm_num) lo hi); norm_num [cubic]
  have b2 := (step (by linarith) b1).2
  have l2 : 17/100 ≤ cubic (cubic (q n t/4)) := by
    apply le_trans _ (cubic_mono (by norm_num) l1 b1); norm_num [cubic]
  have b3 := (step (by linarith) b2).2
  have l3 : 1/4 ≤ cubic (cubic (cubic (q n t/4))) := by
    apply le_trans _ (cubic_mono (by norm_num) l2 b2); norm_num [cubic]
  exact ⟨boost_two l3 b3,(abs_le.mp (preserves (abs_le.mpr ⟨by linarith,hi⟩) 5)).2⟩

private theorem scale {r : ℝ} (a : 0 < r) (b : r ≤ 1) : ∃ n : ℕ, 1 ≤ 2^n*r ∧ 2^n*r ≤ 2 := by
  have ex : ∃ n : ℕ, 1 ≤ 2^n*r := by
    obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (1/r) (by norm_num : (1:ℝ)<2)
    exact ⟨n,((div_lt_iff₀ a).mp h).le⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  cases e : Nat.find ex with
  | zero => simp; linarith
  | succ m =>
    have h := Nat.find_min ex (show m < Nat.find ex by omega)
    rw [pow_succ]; linarith

end Dyadic
open PartialComposition.Unbounded.Dyadic

theorem dyadic_boost {δ : ℝ} (lo : 0 ≤ δ) (hi : δ < 1) {B : Type} [Fintype B]
    (g : Promise (Cube B)) : (1-δ) * (udeg (ordinary B) g (1/3) : ℝ) ≤
      1024 * (udeg (ordinary B) g δ : ℝ) := by
  obtain ⟨n,l,u⟩ := scale (sub_pos.mpr hi) (by linarith)
  obtain ⟨p,hp,hg⟩ := udeg_spec (ordinary B) g lo
  set d := udeg (ordinary B) g δ
  have D := (iter_deg (((Dyadic.degree (hp.div 2) n).2).div 4) 5).smul (4/3)
  have bound : udeg (ordinary B) g (1/3) ≤ 3^5*((2^(n+1)-1)*d) := by
    apply udeg_le; refine ⟨D,fun z w hz => ?_⟩
    have k := abs_le.mp (hg z w hz)
    have m (t : ℝ) (a : 1-δ ≤ t) (b : t ≤ 1+δ) :=
      margin (show 0 < t/2 by linarith) (by linarith) n
        (by linarith [mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ 2^n by positivity)])
    cases w <;> simp only [sgn,Bool.false_eq_true,ite_true,ite_false,abs_le] at k ⊢
    · have j := m (-p z) (by linarith) (by linarith)
      rw [neg_div,(parity n _).2,neg_div,odd] at j
      constructor <;> linarith
    · have j := m (p z) (by linarith) (by linarith)
      constructor <;> linarith
  have h : (udeg (ordinary B) g (1/3) : ℝ) ≤ 3^5*(2^(n+1)*(d:ℝ)) := by
    exact_mod_cast bound.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right d (Nat.sub_le _ _)))
  apply (mul_le_mul_of_nonneg_left h (sub_pos.mpr hi).le).trans
  rw [pow_succ (2:ℝ)]
  linarith [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) d)]

#check dyadic_boost
#print axioms dyadic_boost
end
end PartialComposition.Unbounded
