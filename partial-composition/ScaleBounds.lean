module
public import ExplicitList
@[expose] public section
namespace PartialComposition.Secret.Printed
open Finset
variable {h n j : ℕ}

def start (h : ℕ) := 576+128*growth h^(h+1)

theorem large (h : ℕ) : 576 ≤ start h := by unfold start; omega

theorem growth_pos (h : ℕ) : 0<growth h := by unfold growth shares; positivity

theorem capacity (a : start h≤n) (b : j≤h) :
    128*slots h n j*blocks h*shares h ≤ n^(h+5) := by
  have l : growth h^j*(blocks h*shares h)≤growth h^(h+1) := by
    rw [pow_succ]; apply Nat.mul_le_mul (Nat.pow_le_pow_right (growth_pos h) b)
    unfold growth; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  calc
    _ = n^(h+4)*(128*(growth h^j*(blocks h*shares h))) := by unfold slots; ring
    _ ≤ n^(h+4)*n := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ l).trans (by unfold start at a; omega))
    _ = _ := by rw [← pow_succ]

theorem fits (a : start h≤n) (b : j≤h) : inputs h n j ≤ n^(h+9) := by
  have l := (large h).trans a
  cases j with
  | zero => exact (show 2≤n by omega).trans (Nat.le_self_pow (by omega) _)
  | succ j =>
    have k : slots h n j*blocks h*shares h≤n^(h+5) := by
      have v := capacity a (by omega : j≤h); rw [mul_assoc 128,mul_assoc 128] at v
      omega
    rw [inputs,← mul_assoc]
    exact (Nat.mul_le_mul_right (n^4) k).trans_eq (pow_add n (h+5) 4).symm

theorem label_size (a : start h≤n) (b : j≤h) : inputs h n j < (n^4)^(blocks h) := by
  have l := (large h).trans a
  apply (fits a b).trans_lt; rw [← pow_mul]; apply Nat.pow_lt_pow_right (by omega)
  unfold blocks; omega

theorem rows (a : start h≤n) (b : j≤h) : 128*(slots h n j*blocks h) ≤ n^(h+5) := by
  rw [← mul_assoc]; exact (Nat.le_mul_of_pos_right _ (show 0<shares h by unfold shares; omega)).trans (capacity a b)

theorem slots_fit (a : start h≤n) (b : j≤h) : slots h n j≤n^(h+9) := by
  have c := rows a b; have l := (large h).trans a
  have t := Nat.le_mul_of_pos_right (slots h n j) (by unfold blocks; omega : 0<blocks h)
  exact (show slots h n j≤n^(h+5) by omega).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem space (a : start h≤n) (b : j+1≤h) :
    slots h n j*blocks h*shares h+n^j*n*(shares h*n^4)≤slots h n (j+1) := by
  have l := (large h).trans a
  have u : n^j*n*n^4 ≤ slots h n j := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos (growth_pos h) j))
    rw [← pow_succ,← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ = slots h n j*blocks h*shares h+n^j*n*n^4*shares h := by ring
    _ ≤ slots h n j*blocks h*shares h+slots h n j*shares h := by gcongr
    _ = slots h n j*growth h := by unfold growth; ring
    _ = _ := by unfold slots; rw [pow_succ (growth h),← mul_assoc]

noncomputable def tolerance (h n : ℕ) : ℝ := ((n:ℝ)^(h+5))⁻¹

theorem small (a : start h≤n) (b : j≤h) : 128*((slots h n j*blocks h:ℕ):ℝ)*tolerance h n ≤ 1 := by
  have l : 0<n := lt_of_lt_of_le (by decide) ((large h).trans a)
  rw [tolerance,← div_eq_mul_inv,div_le_one (by positivity)]
  exact_mod_cast rows a b

theorem noise (a : start h≤n) : (((n^4:ℕ):ℝ))^2*(((n^4:ℕ):ℝ)*bias (3*n))⁻¹^shares h ≤ tolerance h n^2 := by
  have m : (576:ℝ)≤n := by exact_mod_cast (large h).trans a
  have e : (0:ℝ)<n := by linarith
  have q : ((n:ℝ)^4*bias (3*n))⁻¹ ≤ (n:ℝ)⁻¹ := by
    apply inv_anti₀ e; unfold bias; push_cast; field_simp; linarith
  push_cast
  have f : 0<bias (3*n) := by unfold bias; push_cast; positivity
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) q (shares h)) (sq_nonneg _))
  rw [tolerance,inv_pow,← pow_mul,← div_eq_mul_inv,inv_pow,← pow_mul,div_le_iff₀ (by positivity),
    inv_mul_eq_div,le_div_iff₀ (by positivity),← pow_add]
  apply pow_le_pow_right₀ (by linarith); unfold shares; omega

set_option maxHeartbeats 800000 in
theorem next_hard [NeZero n] (a : start h≤n) (b : j+1≤h) (P : Printed (inputs h n j))
    (e : P.family.Hard (slots h n j) (n^j) (1/3)) :
    (P.next (slots h n j) (blocks h) (shares h) (n^4)).family.Hard
      (slots h n (j+1)) (n^(j+1)) (1/3) := by
  let R := Fin (slots h n j); let K := Fin (blocks h); let T := Fin (shares h); let A := Fin (n^4)
  have c : j≤h := by omega
  have : Nonempty T := ⟨⟨0,by unfold shares; omega⟩⟩
  have pos : 0<n := Nat.pos_of_ne_zero (NeZero.ne _)
  have t := P.family.amplify (K:=K) (T:=T) (R:=R) (A:=A) (θ:=slots h n (j+1))
    (d:=n^j) (n:=n) (δ:=tolerance h n) (digits _ _) (injective_digits (label_size a c))
    (by simpa only [R,Fintype.card_fin] using e) (Nat.pos_of_ne_zero (NeZero.ne _))
    (by unfold tolerance; positivity)
    (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; exact small a c)
    (by rw [Fintype.card_fin,Fintype.card_fin]; exact noise a)
    (by simp only [R,K,T,A,Fintype.card_prod,Fintype.card_fin]; exact space a b)
  have eq : (fun x y : A => Classical.propDecidable (x=y))=(inferInstance : DecidableEq A) := Subsingleton.elim _ _
  rw [eq] at t
  rw [pow_succ n j]
  exact Family.remap_hard _ t (flatten (slots h n j) (blocks h) (shares h) (n^4)).toEmbedding le_rfl

theorem hard [NeZero n] (a : start h≤n) (b : j≤h) :
    (generate h n j).family.Hard (slots h n j) (n^j) (1/3) := by
  induction j with
  | zero => rw [pow_zero]; exact seed_hard (by unfold slots; rw [pow_zero,mul_one]; exact pow_pos (Nat.pos_of_ne_zero (NeZero.ne _)) _)
  | succ j ih => exact next_hard a b _ (ih (by omega))

#print axioms hard
#print axioms fits
end PartialComposition.Secret.Printed
