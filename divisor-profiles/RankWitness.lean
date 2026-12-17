module
public import RankMoments
public import RankAmplify
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace DivisorProfiles
open Finset GrowingBudget Sieve
noncomputable section
variable {m b s D : ℕ} {S A B : Finset (Fin m)}

/-- Rows assign the complement of `S`, columns assign `S`. -/
def table (S : Finset (Fin m)) (f : Input m → Bool) (u : Bits Sᶜ) (v : Bits S) := f (merge S u v)

def side (S : Finset (Fin m)) (x : Input m) : Bits S := fun i => x i.val

theorem merge_side (S : Finset (Fin m)) (x : Input m) : merge S (side Sᶜ x) (side S x) = x := by
  funext i; by_cases h : i ∈ S <;> simp [merge,box,side,h]

def Z (s : ℕ) (x : Input m) : ℝ := K s x * weight (2^s) (value x)

private theorem mix_corr (h : Fits A B s) (ha : A ⊆ Sᶜ) (hb : B ⊆ S) (le : b ≤ s)
    {M : Bits Sᶜ → Bits S → ℝ} (hm : Mix b M) :
    ∑ x : Input m, Z s x * M (side Sᶜ x) (side S x) ≤ (2:ℝ)^m / 2^s := by
  induction hm with
  | pure M hr hu =>
    let F := fun x => M (side Sᶜ x) (side S x)
    have bound (x) : |F x| ≤ 1 := by rw [abs_of_nonneg (hu _ _).1]; exact (hu _ _).2
    have rank (z : Input m) : RankLE (fun u v => F (tile A B z u v)) (2^s) := by
      let l := fun u => side Sᶜ (tile A B z u (side B z))
      let r := fun v => side S (tile A B z (fun _ => side A z) v)
      have left (u v) : side Sᶜ (tile A B z u v) = l u := by
        funext i
        have e : i.val ∉ B := fun e => mem_compl.mp i.property (hb e)
        simp [l,side,tile,box,e]
      have right (u v) : side S (tile A B z u v) = r v := by
        funext i
        have e : i.val ∉ A := fun e => mem_compl.mp (ha e) i.property
        simp [r,side,tile,box,e]
      simp only [F,left,right]
      exact (hr.restrict l r).mono (Nat.pow_le_pow_right (by decide) le)
    simpa only [Z,mul_assoc,F] using (le_abs_self _).trans (weighted_test h F rank bound)
  | coin p hp _ _ ih jh =>
    simp only [mul_add,mul_left_comm (Z s _) p,mul_left_comm (Z s _) (1-p),sum_add_distrib,← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left ih hp.1,mul_le_mul_of_nonneg_left jh (sub_nonneg.mpr hp.2)]

private theorem normZ (h : Fits A B s) :
    (∑ x : Input m, |Z s x|) ≤ 7 * (2:ℝ)^m * mass (2^s) := by
  have hk (x : Input m) : K s x ≤ 1 := by
    unfold K centered
    exact sub_le_self _ (div_nonneg (sum_nonneg fun _ _ => by split <;> positivity) (by positivity))
  have hx (x : Input m) : |Z s x| ≤ 2 * weight (2^s) (value x) - Z s x := by
    have a : Z s x ≤ weight (2^s) (value x) := mul_le_of_le_one_left (weight_nonneg _ _) (hk x)
    rw [abs_le]; constructor <;> linarith [weight_nonneg (2^s) (value x)]
  have up := weighted_test h (fun _ => 1) (fun _ => (RankLE.const 1).mono (Nat.two_pow_pos _))
    (fun _ => by simp)
  simp only [mul_one] at up
  change |∑ x : Input m, Z s x| ≤ _ at up
  have he : ((↑(2^s : ℕ):ℝ))^6 ≤ (2:ℝ)^m := by
    push_cast; rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by have := h.max; omega)
  have lo : (1:ℝ) ≤ mass (2^s) := by
    have hs : (4:ℝ) ≤ s := by exact_mod_cast h.min
    linarith [mass_lower s]
  have u : (2:ℝ)^m / 2^s ≤ (2:ℝ)^m := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  have b := mean m (2^s)
  rw [pow_succ 2 m] at b
  apply (sum_le_sum (s := univ) (fun x _ => hx x)).trans
  rw [sum_sub_distrib,← mul_sum]
  linarith only [b,he,(abs_le.mp up).1,u,mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ (2:ℝ)^m)]

def PrimeTest (f : Input m → Bool) : Prop :=
  (∀ x, (value x).Prime → f x = true) ∧ (∀ x, f x = true → ¬HasSmall (2^((m+1)/6)) (value x))

private theorem support (h : Fits A B s) {f : Input m → Bool} (hf : PrimeTest f)
    (x : Input m) (hx : f x = true) : Z s x = mass (2^s)^2 := by
  have hi := h.max; have hs := h.min
  have hp (p) (hp : p ∈ bin (1024*s)) : ¬p ∣ value x := by
    obtain ⟨hr,pr⟩ := mem_filter.mp hp
    have hu := (mem_Ioc.mp hr).2
    rw [mul_comm,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ 1024*s)] at hu
    exact fun hd => hf.2 x hx ⟨p,pr.two_le,hu.trans (Nat.pow_le_pow_right (by decide) (by omega)),hd⟩
  have rough : ¬HasSmall (2^s) (value x) := by
    rintro ⟨p,hp,hu,hd⟩
    exact hf.2 x hx ⟨p,hp,hu.trans (Nat.pow_le_pow_right (by decide) (by omega)),hd⟩
  unfold Z K centered
  rw [sum_eq_zero (fun p h => ite_eq_right (hp p h)),zero_div,sub_zero,one_mul,
    weight_rough (Nat.two_pow_pos _) rough]

private theorem impossible {X G R n L : ℝ} (hx : 0 < X) (hg : 1 ≤ G) (hr : 300*L ≤ R)
    (hl : 1 ≤ L) (hng : n ≤ 4*L*G)
    (u : X ≤ 3*n*(X/R + (1/(300*L))*(7*X*G))/G^2) : False := by
  have lp : 0 < L := by linarith
  have gp : 0 < G := by linarith
  have rp : 0 < R := by linarith
  have one : X/R ≤ X*G/(300*L) := by
    apply (div_le_div_of_nonneg_left hx.le (by positivity : 0 < 300*L) hr).trans
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hx.le hg) (by positivity)
  have a : 3*n*(X/R + 1/(300*L)*(7*X*G)) ≤
      3*(4*L*G)*(X*G/(300*L) + 1/(300*L)*(7*X*G)) := by gcongr
  have ha := (le_div_iff₀ (by positivity : 0 < G^2)).mp u
  have eq : 3*(4*L*G)*(X*G/(300*L) + 1/(300*L)*(7*X*G)) = 8/25*(X*G^2) := by
    field_simp; ring
  linarith only [ha.trans (a.trans_eq eq),show 0 < X*G^2 by positivity]

/-- Correlation is tested before averaging the public coins. -/
theorem obstruction (h : Fits A B s) (ha : A ⊆ Sᶜ) (hb : B ⊆ S)
    (hd : 1 ≤ D) (hn : m+1 ≤ D*s) (hs : 300*D ≤ s)
    {f : Input m → Bool} (hf : PrimeTest f) {M : Bits Sᶜ → Bits S → ℝ}
    (hm : Mix b M) (near : Near (1/(300*(D:ℝ))) (table S f) M) : s < b := by
  by_contra! le
  let G := mass (2^s)
  let X := (2:ℝ)^m
  let L := (D:ℝ)
  let ε := 1/(300*L)
  have gt : 1 ≤ G := by
    have hs' : (4:ℝ) ≤ s := by exact_mod_cast h.min
    unfold G; linarith [mass_lower s]
  have d : 1 ≤ L := by unfold L; exact_mod_cast hd
  have lo : (2:ℝ)^s ≥ 300 * L := by
    unfold L; exact_mod_cast hs.trans (Nat.lt_two_pow_self (n := s)).le
  have hi : (m:ℝ)+1 ≤ 4 * L * G := by
    have a : (m:ℝ)+1 ≤ L*s := by unfold L; exact_mod_cast hn
    unfold G; linarith [mul_le_mul_of_nonneg_left (mass_lower s) (show 0 ≤ L by linarith)]
  let g := fun x : Input m => M (side Sᶜ x) (side S x)
  have bound (x : Input m) : Z s x * bit (f x) ≤ Z s x * g x + ε * |Z s x| := by
    have err := near (side Sᶜ x) (side S x)
    rw [table,merge_side,abs_sub_comm] at err
    rw [add_comm,← sub_le_iff_le_add,← mul_sub]
    exact (le_abs_self _).trans (by rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_right err (abs_nonneg _))
  have eq : (∑ x, Z s x * bit (f x)) = (accepted f).card * G^2 := by
    rw [← nsmul_eq_mul,← sum_const,accepted,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases e : f x = true
    · simp [e,bit,support h hf x e,G]
    · simp [e,bit]
  have cor := sum_le_sum (s := univ) (fun x _ => bound x)
  rw [eq,sum_add_distrib,← mul_sum] at cor
  have up := cor.trans (add_le_add (mix_corr h ha hb le hm)
    (mul_le_mul_of_nonneg_left (normZ h) (show 0 ≤ ε by unfold ε L; positivity)))
  have den : X ≤ 3*((m:ℝ)+1)*(accepted f).card := by
    unfold X; exact_mod_cast prime_mass (by have := h.min; have := h.max; omega) hf.1
  apply impossible (by positivity : 0 < X) gt lo d hi
  rw [le_div_iff₀ (by positivity : 0 < G^2)]
  exact (mul_le_mul_of_nonneg_right den (sq_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left up (by positivity))

#print axioms obstruction
end
end DivisorProfiles
