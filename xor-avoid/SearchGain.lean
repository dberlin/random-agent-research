module
public import Fingerprints
@[expose] public section
namespace MissingWord.Quantum.Block
open Finset
open scoped Classical
noncomputable section
variable {n j J a K : ℕ}

def depth (n K : ℕ) := Nat.log 9 (2^n/(4*K))
def stride (K : ℕ) := Nat.clog 2 (128*K)

theorem depth_bounds (p : 0<K) (l : 4*K ≤ 2^n) :
    4*K*9^depth n K ≤ 2^n ∧ 2^n < 36*K*9^depth n K ∧ depth n K ≤ n := by
  have a := Nat.pow_log_le_self 9 (Nat.ne_of_gt (Nat.div_pos l (by omega : 0<4*K)))
  have b := (Nat.div_lt_iff_lt_mul (by omega : 0<4*K)).mp
    (Nat.lt_pow_succ_log_self (by decide : 1<9) (2^n/(4*K)))
  have u : 4*K*9^depth n K ≤ 2^n := by
    rw [mul_comm]; exact (Nat.mul_le_mul_right _ a).trans (Nat.div_mul_le_self ..)
  refine ⟨u,by unfold depth; rw [pow_succ] at b; nlinarith,?_⟩
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left (by decide : 2≤9) _).trans (a.trans (Nat.div_le_self ..)))

def cost (n K j : ℕ) := (K:ℝ)*9^j/2^n+(1/64)*(1/2)^j

theorem charged (x y : Input n) (j : Fin J) (i : Wire n) (p : 0<K) (u : (hits x y).card ≤ K) :
    avg (fun s : Seed n J => prob (stride K) (marks x y s) j.val i) ≤ cost n K j.val := by
  let a := stride K
  apply (prob_mean _ x y j i).trans
  have h : 128*(K:ℝ) ≤ 2^a := by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) (128*K)
  have k : (1:ℝ) ≤ K := by exact_mod_cast p
  have t : ((hits x y).card:ℝ) ≤ K := by exact_mod_cast u
  have v : (2:ℝ)^a ≥ 18 := by linarith
  have cap : (K:ℝ)*9^j.val/2^(a*(j.val+1)) ≤ 1/128*(1/2:ℝ)^j.val := by
    have r : (9:ℝ)/2^a ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; linarith
    have s : (K:ℝ)/2^a ≤ 1/128 := by rw [div_le_iff₀ (by positivity)]; linarith
    rw [show (K:ℝ)*9^j.val/2^(a*(j.val+1)) = K/2^a*((9:ℝ)/2^a)^j.val by rw [pow_mul,pow_succ,div_pow]; ring]
    exact mul_le_mul s (pow_le_pow_left₀ (by positivity) r _) (by positivity) (by norm_num)
  have l : (0:ℝ) ≤ K*9^j.val/2^n := by positivity
  have g : (0:ℝ) ≤ (1/2:ℝ)^j.val := by positivity
  apply le_trans (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right t (show (0:ℝ)≤9^j.val by positivity)) (by positivity : 0≤(2:ℝ)^width n a j.val)) le_rfl)
  rw [cost,width,pow_add (1/2:ℝ)]; rcases min_choice n (a*(j.val+1)) with eq|eq <;> rw [eq] <;> linarith

theorem losses (q : 4*K*9^J ≤ 2^n) : ∑ j ∈ range J,cost n K j ≤ 1/6 := by
  unfold cost; simp only [sum_add_distrib,div_eq_mul_inv,← mul_sum,← sum_mul]
  have h₁ := geom_sum_mul (9:ℝ) J
  have h₂ := geom_sum_mul (1/2:ℝ) J
  have l : (4:ℝ)*K*9^J ≤ 2^n := by exact_mod_cast q
  have b : (K:ℝ)*(∑ i ∈ range J,(9:ℝ)^i)*((2:ℝ)^n)⁻¹ ≤ 1/32 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith [congrArg (fun z => z*(K:ℝ)) h₁,Nat.cast_nonneg (α := ℝ) K]
  norm_num at *; linarith [show 0≤(1/2:ℝ)^J by positivity]

theorem detected (x y : Input n) (i : Wire n) (h : x i=y i) (u : (hits x y).card ≤ K)
    (p : 0<K) (l : j≤J) :
    (9:ℝ)^j*(1-3*∑ t ∈ range j,cost n K t) ≤
      avg (fun s : Seed n J => (state (stride K) (marks x y s) j i)^2) := by
  induction j with
  | zero => simp only [start,pow_zero,sum_range_zero,mul_zero,sub_zero,one_mul,one_pow,avg.const,le_refl]
  | succ j ih =>
    let P := fun s : Seed n J => prob (stride K) (marks x y s) j i
    let V := fun s : Seed n J => state (stride K) (marks x y s) j i
    have a (s : Seed n J) : 9*(V s)^2-27*(9:ℝ)^j*P s ≤ (state (stride K) (marks x y s) (j+1) i)^2 := by
      have good : marks x y s j i := by simp [marks,show j<J by omega,h]
      rw [recurrence,ite_eq_left good,mul_pow]
      have q : 0≤P s := (bounds ..).1
      have b : (V s)^2 ≤ 9^j := peak ..
      change _ ≤ (3-4*P s)^2*(V s)^2
      linarith [mul_le_mul_of_nonneg_right b q,mul_nonneg (sq_nonneg (P s)) (sq_nonneg (V s)),
        mul_nonneg q (show (0:ℝ)≤9^j by positivity)]
    apply le_trans _ (avg.mono a)
    rw [avg.sub,avg.mul,avg.mul,pow_succ,sum_range_succ]
    have z : avg P ≤ cost n K j := charged x y ⟨j,l⟩ i p u
    unfold V; linarith [ih (by omega),mul_le_mul_of_nonneg_left z (show (0:ℝ) ≤ 9^j by positivity)]

def clicked (a J : ℕ) (x y : Input n) := avg fun s : Seed n J => avg fun i =>
  if x i=y i then (state a (marks x y s) J i)^2 else (0:ℝ)

theorem normalized (a J : ℕ) (x y : Input n) (s : Seed n J) :
    avg (fun i => (state a (marks x y s) J i)^2) = 1 := by
  have p := Program.unit (circuit a (marks x y s) J) ((radius ..).trans (min_le_left ..)) (fun _ => false)
  rw [all,card_univ] at p
  exact (congrArg ((Fintype.card (Wire n):ℝ)⁻¹*·) p).trans (inv_mul_cancel₀ (by positivity))

theorem bounded_hits (x y : Input n) (p : 0<K) (l : 4*K ≤ 2^n)
    (q : (hits x y).Nonempty) (u : (hits x y).card ≤ K) :
    1/(72*(K:ℝ)) ≤ clicked (stride K) (depth n K) x y := by
  obtain ⟨i,h⟩ := q
  let J := depth n K
  have g := detected (J:=J) x y i (mem_filter.mp h).2 u p le_rfl
  let V := fun s : Seed n J => (state (stride K) (marks x y s) J i)^2
  have e (s : Seed n J) : (2^n:ℝ)⁻¹ * V s ≤ avg fun k =>
      if x k=y k then (state (stride K) (marks x y s) J k)^2 else 0 := by
    rw [avg,show (Fintype.card (Wire n):ℝ)=2^n by simp [Wire],← sum_filter]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun k => (state (stride K) (marks x y s) J k)^2)
      (fun _ _ => sq_nonneg _) h) (by positivity)
  apply le_trans _ (avg.mono e)
  rw [avg.mul,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  obtain ⟨b,t,_⟩ := depth_bounds p l
  have a : (2:ℝ)^n < 36*K*9^J := by unfold J; exact_mod_cast t
  apply le_trans _ g
  have w : (1:ℝ)/(72*K)*2^n ≤ 9^J/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]; linarith
  apply w.trans
  linarith [mul_le_mul_of_nonneg_left (losses b) (show (0:ℝ) ≤ 9^J by positivity)]

#print axioms normalized
#print axioms detected
#print axioms bounded_hits
end
end MissingWord.Quantum.Block
