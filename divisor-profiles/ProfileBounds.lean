module
public import ProfileBlocks
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DivisorProfiles
open GrowingBudget Finset
noncomputable section
variable {m : ℕ}

def HasSmall (B N : ℕ) := ∃ d, 2 ≤ d ∧ d ≤ B ∧ d ∣ N

/-- The leading bit is implicit; the remaining `m` digits are ordinary
little-endian binary digits. Accept the rough inputs. -/
def rough (B : ℕ) (x : Input m) : Bool := by classical exact decide (¬ HasSmall B (value x))

def DenseSound (f : Input m → Bool) : Prop :=
  2^m ≤ 2^28 * (m+1)^2 * (accepted f).card ∧
  ∀ x, f x = true → ∀ p : ℕ, p.Prime → p ≤ (m+1)^5 → ¬p ∣ value x

private theorem grows (l : ℕ) (hl : 64 ≤ l) : (3*(5*l)) * 2^39 ≤ 2^l := by
  induction l,hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ 2 l]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    rw [mul_right_comm (3*(5*l)) (2^39) 2]
    exact Nat.mul_le_mul_right _ (by omega)

private theorem prime_budget {n l : ℕ} (hl : 64 ≤ l) (hu : n < 2^(l+1)) :
    2^(5*l) * 16 * 2^(2*l+32) + (n/(5*l)) * 2^(3*l) ≤
    (primeBin (2^(5*l-1))).card * 2^(3*l) := by
  let J := (primeBin (2^(5*l-1))).card
  have dens : 2^(5*l-1) ≤ 3*(5*l)*J := by
    simpa [Nat.sub_add_cancel (show 1 ≤ 5*l by omega)] using dyadic_density (5*l-1) (by omega)
  have up : 2^(5*l) * 16 * 2^(2*l+32) + (n/(5*l))*2^(3*l) ≤ 2^(7*l+37) := by
    have eq : 2^(5*l) * 16 * 2^(2*l+32) = 2^(7*l+36) := by
      rw [show (16:ℕ) = 2^4 by decide,← pow_add,← pow_add]; congr 1; omega
    have small : (n/(5*l))*2^(3*l) ≤ 2^(7*l+36) := by
      apply (Nat.mul_le_mul_right _ ((Nat.div_le_self n (5*l)).trans hu.le)).trans
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [eq,show 7*l+37 = 7*l+36+1 by omega,pow_succ 2 (7*l+36)]; omega
  refine up.trans ?_
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*(5*l) by omega)
  rw [← mul_assoc (3*(5*l)) (primeBin _).card]
  refine le_trans ?_ (Nat.mul_le_mul_right _ dens)
  rw [← pow_add,show 7*l+37 = 39+(7*l-2) by omega,pow_add 2 39,← mul_assoc]
  apply (Nat.mul_le_mul_right _ (grows l hl)).trans
  rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem many_profiles {f : Input m → Bool} (h : DenseSound f) (hm : 2^64 ≤ m+1)
    (j : ℕ) (hj : j+10*Nat.log 2 (m+1) ≤ m) :
    2^((m+1)/4) ≤ (restrictions univ (merge (block m j (10*Nat.log 2 (m+1)))) f).card := by
  let n := m+1
  let l := Nat.log 2 n
  let d := 5*l
  let t := n/d
  have hl : 64 ≤ l := Nat.le_log_of_pow_le (by decide) hm
  have low : 2^l ≤ n := Nat.pow_log_le_self _ (by unfold n; omega)
  have high : n < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hn := (grows l hl).trans low
  have hP (p) (hp : p ∈ primeBin (2^(d-1))) : p.Prime ∧ Odd p ∧ 2^(d-1) ≤ p ∧ p ≤ 2^d := by
    obtain ⟨hr,hp⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hr
    have h2 : 2^1 ≤ 2^(d-1) := Nat.pow_le_pow_right (by decide) (by unfold d; omega)
    rw [mul_comm,← pow_succ,Nat.sub_add_cancel (show 1 ≤ d by unfold d; omega)] at hb
    exact ⟨hp,hp.odd_of_ne_two (by omega),ha.le,hb⟩
  have mass : 2^m * 2 ≤ (accepted f).card * 2^(2*l+32) := by
    apply (Nat.mul_le_mul_right 2 h.1).trans
    rw [mul_right_comm,mul_comm _ (accepted f).card]
    apply Nat.mul_le_mul_left
    refine (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high.le 2))).trans ?_
    rw [← pow_mul,← pow_add,← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have reject (x) (hx : f x = true) (p) (hp : p ∈ primeBin (2^(d-1))) : ¬p ∣ value x := by
    apply h.2 _ hx p (hP p hp).1
    apply (hP p hp).2.2.2.trans
    rw [show d = l*5 by unfold d; ring,pow_mul]; exact Nat.pow_le_pow_left low _
  have hk : 2*d = 10*l := by unfold d; omega
  have hh := block_profiles (w := 1) hP (prime_budget hl high) (by omega) (Nat.mul_div_le n d)
    (j := j) (by unfold d l n; omega) mass reject
  rw [show 2*(5*l) = 10*l from hk] at hh
  let R := (restrictions univ (merge (block m j (10*l))) f).card
  change 2^(n/4) ≤ R
  by_contra! hR
  have lt := hh.trans_lt (Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hR (by positivity)) (by positivity))
    (by positivity))
  rw [← pow_add,← pow_add,← pow_add] at lt
  have ex := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lt
  have he : n < d*(t+1) := (Nat.div_lt_iff_lt_mul (by unfold d; omega)).mp (Nat.lt_succ_self t)
    |>.trans_eq (mul_comm _ _)
  have hat : t ≤ l*t / 64 := (Nat.le_div_iff_mul_le (by decide)).mpr (by
    rw [mul_comm]; exact Nat.mul_le_mul_right _ hl)
  have cut : (5*l-1-3*l)*t = 2*(l*t)-t := by
    rw [show 5*l-1-3*l = 2*l-1 by omega,Nat.sub_mul,one_mul,mul_assoc]
  change m < m+1-(5*l-1-3*l)*t+n/4+10*l+(2*l+32) at ex
  rw [cut] at ex
  unfold d at he; rw [mul_add,mul_assoc,mul_one] at he
  unfold n at hn ex he
  omega

theorem intervals (m k L : ℕ) : ∀ i ∈ range L, ∀ j ∈ range L, i ≠ j →
    Disjoint (block m (i*k) k) (block m (j*k) k) := by
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro a ha hb
  have h := (mem_filter.mp ha).2
  have h' := (mem_filter.mp hb).2
  rcases lt_or_gt_of_ne ne with lt|lt
  · have := Nat.mul_le_mul_right k lt; rw [Nat.succ_mul] at this; omega
  · have := Nat.mul_le_mul_right k lt; rw [Nat.succ_mul] at this; omega

theorem pay {N k : ℕ} (hk : 0 < k) (hm : 2*k ≤ m+1) (w : ℕ) (a : ℕ → ℕ)
    (h : ∀ i, (i+1)*k ≤ m → m+1 ≤ w*a i)
    (cost : ∑ i ∈ range (m/k), a i ≤ N) :
    (m+1)^2 ≤ 2*k * (w*N) := by
  let L := m/k
  have hx := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self L)
  rw [Nat.succ_mul] at hx
  have lo : m+1 ≤ 2*k*L := by rw [mul_assoc,mul_comm k L]; omega
  have up : L*(m+1) ≤ w*N := by
    rw [← card_range L,← Nat.nsmul_eq_mul,← sum_const]
    apply le_trans _ (Nat.mul_le_mul_left _ cost)
    rw [mul_sum]
    exact sum_le_sum fun i hi => h i ((Nat.le_div_iff_mul_le (by omega)).mp (mem_range.mp hi))
  rw [sq]
  exact (Nat.mul_le_mul_right _ lo).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ up)

theorem formula_of_profiles {k : ℕ} (F : Formula m) (hm : 2^64 ≤ m+1) (hk : 0 < k)
    (fit : 2*k ≤ m+1) (h : ∀ j, j+k ≤ m →
      2^((m+1)/4) ≤ (restrictions univ (merge (block m j k)) F.eval).card) :
    (m+1)^2 ≤ 40 * k * F.size := by
  apply le_trans _ (show 2*k*(20*F.size) ≤ _ by ring_nf; exact le_rfl)
  refine pay hk fit 20 (fun i => F.charge (block m (i*k) k)) ?_
    (F.accounting _ _ (intervals m k _))
  intro i hi
  rw [Nat.succ_mul] at hi
  have hh := (h _ hi).trans (F.count (merge_rows _) univ)
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  omega

theorem program_of_profiles {N k : ℕ} (P : BP m N) (hm : 2^64 ≤ m+1) (hk : 0 < k)
    (fit : 2*k ≤ m+1) (h : ∀ j, j+k ≤ m →
      2^((m+1)/4) ≤ (restrictions univ (merge (block m j k)) P.eval).card) :
    (m+1)^2 ≤ 64*k * Nat.log 2 (m+1) * N := by
  let l := Nat.log 2 (m+1)
  have hl : 64 ≤ l := Nat.le_log_of_pow_le (by decide) hm
  have hn := (grows l hl).trans (Nat.pow_log_le_self 2 (x := m+1) (by omega))
  apply le_trans _ (show 2*k*(32*l*N) ≤ 64*k*l*N by ring_nf; exact le_rfl)
  refine pay hk fit (32*l) (fun i => (P.nodes (block m (i*k) k)).card) ?_
    (P.accounting _ _ (intervals m k _))
  intro i hi
  rw [Nat.succ_mul] at hi
  let a := (P.nodes (block m (i*k) k)).card
  change m+1 ≤ 32*l*a
  by_cases ha : a ≥ m+1
  · exact ha.trans (Nat.le_mul_of_pos_left _ (by omega))
  have high : m+1 < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
  have small : a+2 ≤ 2^(2*l) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show l+2 ≤ 2*l by omega)
    rw [pow_succ 2 (l+1)] at this; omega
  have hh := ((h _ hi).trans (P.count (merge_rows _) univ)).trans
    (Nat.pow_le_pow_left small _)
  rw [← pow_mul] at hh
  have ex := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  change (m+1)/4 ≤ 2*l*(2*a+1) at ex
  rw [mul_add,mul_one,mul_assoc,mul_left_comm l 2] at ex
  rw [mul_assoc]; omega

theorem formula_lower (F : Formula m) (hm : 2^64 ≤ m+1) (h : DenseSound F.eval) :
    (m+1)^2 ≤ 400 * Nat.log 2 (m+1) * F.size := by
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hm
  have hn := (grows _ hl).trans (Nat.pow_log_le_self 2 (x := m+1) (by omega))
  rw [show 400 * Nat.log 2 (m+1) = 40 * (10 * Nat.log 2 (m+1)) by ring]
  exact formula_of_profiles F hm (by omega) (by omega) (many_profiles h hm)

theorem program_lower {N : ℕ} (P : BP m N) (hm : 2^64 ≤ m+1) (h : DenseSound P.eval) :
    (m+1)^2 ≤ 640 * (Nat.log 2 (m+1))^2 * N := by
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hm
  have hn := (grows _ hl).trans (Nat.pow_log_le_self 2 (x := m+1) (by omega))
  rw [show 640 * (Nat.log 2 (m+1))^2 = 64 * (10 * Nat.log 2 (m+1)) * Nat.log 2 (m+1) by ring]
  exact program_of_profiles P hm (by omega) (by omega) (many_profiles h hm)

theorem accepted_of_integers {f : Input m → Bool} (T : Finset ℕ)
    (h : ∀ n ∈ T, 2^m ≤ n ∧ n < 2^(m+1) ∧ ∀ x : Input m, value x = n → f x = true) :
    T.card ≤ (accepted f).card := by
  let enc := fun p : ℕ => digits m (Fin.ofNat (2^m) (p-2^m))
  have ev (n) (hn : n ∈ T) : value (enc n) = n := by
    obtain ⟨hl,hu,_⟩ := h n hn
    rw [pow_succ] at hu
    simp only [enc,value,Equiv.symm_apply_apply,Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine card_le_card_of_injOn enc (fun n hn => mem_filter.mpr ⟨mem_univ _,(h n hn).2.2 _ (ev n hn)⟩) ?_
  exact fun a ha b hb e => (ev a ha).symm.trans ((congrArg value e).trans (ev b hb))

theorem prime_mass (hm : 20 ≤ m) {f : Input m → Bool} (hf : ∀ x, (value x).Prime → f x = true) :
    2^m ≤ 3*(m+1)*(accepted f).card := by
  refine (dyadic_density m hm).trans (Nat.mul_le_mul_left _ (accepted_of_integers _ ?_))
  intro n hn
  obtain ⟨hr,hp⟩ := mem_filter.mp hn
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hr
  have hx : 2^1 < 2^m := Nat.pow_lt_pow_right (by decide) (by omega)
  refine ⟨ha.le,?_,fun x e => hf x (e.symm ▸ hp)⟩
  rw [pow_succ,mul_comm]
  exact lt_of_le_of_ne hb fun he => by
    have := hp.eq_one_or_self_of_dvd 2 (he.symm ▸ dvd_mul_right _ _)
    omega

theorem threshold (hm : 2^64 ≤ m+1) : (m+1)^5 ≤ 2^((m+1)/6) ∧ 2^((m+1)/6) < 2^m := by
  have hl : 64 ≤ Nat.log 2 (m+1) := Nat.le_log_of_pow_le (by decide) hm
  have lo := (grows _ hl).trans (Nat.pow_log_le_self 2 (x := m+1) (by omega))
  constructor
  · apply (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m+1)).le 5).trans
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem rough_prime {B : ℕ} (hb : B < 2^m) (x : Input m) (hp : (value x).Prime) :
    rough B x = true := by
  simp only [rough,decide_eq_true_eq]
  rintro ⟨d,h1,h2,h3⟩
  have := hp.eq_one_or_self_of_dvd d h3
  have low : 2^m ≤ value x := Nat.le_add_right _ _
  omega

theorem rough_dense (hm : 2^64 ≤ m+1) {B : ℕ} (hl : (m+1)^5 ≤ B) (hu : B < 2^m) :
    DenseSound (rough B (m := m)) := by
  constructor
  · refine (prime_mass (by omega : 20 ≤ m) (rough_prime hu)).trans (Nat.mul_le_mul_right _ ?_)
    nlinarith [sq_nonneg m]
  · intro x hx p hp hq hd
    simp only [rough,decide_eq_true_eq] at hx
    exact hx ⟨p,hp.two_le,hq.trans hl,hd⟩

theorem bounded_formula (F : Formula m) (hm : 2^64 ≤ m+1)
    (hf : F.eval = rough (2^((m+1)/6))) :
    (m+1)^2 ≤ 400 * Nat.log 2 (m+1) * F.size :=
  formula_lower F hm (hf.symm ▸ rough_dense hm (threshold hm).1 (threshold hm).2)

theorem bounded_program {N : ℕ} (P : BP m N) (hm : 2^64 ≤ m+1)
    (hf : P.eval = rough (2^((m+1)/6))) :
    (m+1)^2 ≤ 640 * (Nat.log 2 (m+1))^2 * N :=
  program_lower P hm (hf.symm ▸ rough_dense hm (threshold hm).1 (threshold hm).2)

#print axioms bounded_formula
#print axioms bounded_program
#print axioms many_profiles
#print axioms formula_lower
#print axioms program_lower
end
end DivisorProfiles
