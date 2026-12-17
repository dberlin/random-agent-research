import WireRestriction
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace Wire
open Finset Real
open scoped Classical BigOperators
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

lemma lin_congr {w : I → ℝ} {x y : Cube I} (h : ∀ i, w i ≠ 0 → x i = y i) :
    lin w x = lin w y := by
  apply sum_congr rfl; intro i _; by_cases hi : w i = 0
  · simp [hi]
  rw [h i hi]

lemma Gate.fixed_eq (g : Gate I) {S : Finset I} {x y : Cube I}
    (h : ∀ i ∈ g.inputs, i ∉ S → x i = y i) : g.fixed S x = g.fixed S y := by
  unfold fixed; congr 1; apply lin_congr; intro i hi
  simp [part] at hi; exact h i (by simp [inputs, hi]) hi.1
lemma Gate.outlier_eq (g : Gate I) (t : ℝ) (S : Finset I) {x y : Cube I}
    (h : ∀ i ∈ g.inputs, x i = y i) : g.outlier t S x = g.outlier t S y := by
  unfold outlier; rw [lin_congr (x:=x) (y:=y) (w:=part g.w S) (by
    intro i hi; simp [part] at hi; exact h i (by simp [inputs, hi]))]
lemma Gate.child_sub (g : Gate I) (i : I) (a : Bool) : (g.child i a).inputs ⊆ g.inputs := by
  intro k hk; simp [inputs, child] at hk ⊢; grind

/-- One cost accounting for fan-in exposed or guessed, literal wires and actual errors. -/
def Gate.charge (g : Gate I) (t u v c : ℝ) (S : Finset I) (x : Cube I) :=
  min 1 (u * (g.inputs ∩ S).card) * ind (g.hard t S x) +
    v * ind (g.flex t S x) + c * ind (g.error t S x)

lemma Gate.local_charge (g : Gate I) (t u v c : ℝ) (S : Finset I) :
    Uses g.inputs (g.charge t u v c S) := by
  intro x y h
  have h1 (i : I) (a : Bool) := (g.child i a).fixed_eq (S:=S) (x:=x) (y:=y)
    (fun k hk _ => h k (g.child_sub i a hk))
  have h2 (i : I) := (g.child i false).outlier_eq t S (x:=x) (y:=y) (fun k hk => h k (g.child_sub i false hk))
  simp only [charge, hard, flex, error, h1, h2, g.outlier_eq t S h, g.fixed_eq (S:=S) (fun i hi _ => h i hi)]

lemma Gate.charge_range (g : Gate I) (t : ℝ) {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hv' : v ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1) (S : Finset I) (x : Cube I) :
    0 ≤ g.charge t u v c S x ∧ g.charge t u v c S x ≤ 3 := by
  unfold charge
  have h {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (p : Prop) : 0 ≤ a * ind p ∧ a * ind p ≤ 1 :=
    ⟨mul_nonneg ha (ind_nonneg _), mul_le_one₀ ha' (ind_nonneg _) (ind_le_one _)⟩
  have m := h (a:=min 1 (u * (g.inputs ∩ S).card)) (by positivity) (min_le_left _ _) (g.hard t S x)
  have f := h hv hv' (g.flex t S x)
  have e := h hc hc' (g.error t S x)
  constructor <;> linarith

def rate (t L : ℝ) := (24*t*√L + L * (2 * exp (-(t^2)/2))) / L

theorem Gate.mean_charge (g : Gate I) (t : ℝ) (ht : 1 ≤ t) {u v c : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c) (hc' : c ≤ 1) (K : Type) [Fintype K] [Nonempty K] :
    (𝔼 φ : I → K, 𝔼 j, 𝔼 x, g.charge t u v c (bin φ j) x) ≤
      u * g.inputs.card * (2 * rate t (Fintype.card K) / Fintype.card K) +
      v * rate t (Fintype.card K) + ((Fintype.card I:ℝ)+1) * (2 * exp (-(t^2)/2)) := by
  have pt (S : Finset I) (x : Cube I) : g.charge t u v c S x ≤
      u * ((g.inputs ∩ S).card * ind (g.hard t S x)) +
      v * ind (g.flex t S x) + ind (g.error t S x) := by
    unfold charge; rw [← mul_assoc]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (ind_nonneg _)) le_rfl)
      (mul_le_of_le_one_left (ind_nonneg _) hc')
  have up := expect_le_expect (s := univ) (fun φ : I → K => fun _ => expect_le_expect (s:=univ) fun j _ =>
    expect_le_expect (s:=univ) fun x _ => pt (bin φ j) x)
  simp_rw [expect_add_distrib, ← mul_expect] at up
  apply up.trans
  refine add_le_add (add_le_add ?_ ?_) (expect_le univ_nonempty fun _ _ => expect_le univ_nonempty fun _ _ => g.error_cost t ht _)
  · rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hu
    simp_rw [Fintype.expect_eq_sum_div_card (ι:=K), ← expect_div]
    rw [← mul_div_assoc, rate, ← mul_div_assoc]
    have a := g.hard_cost t ht K
    simp_rw [← mul_expect] at a
    exact div_le_div_of_nonneg_right a (by positivity)
  · apply mul_le_mul_of_nonneg_left _ hv
    apply expect_le univ_nonempty; intro φ _
    rw [Fintype.expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right (g.flex_cost t ht φ) (by positivity)

private lemma variance [Nonempty K] (A : Finset I) (j : K) :
    (𝔼 φ : I → K, (((A ∩ bin φ j).card : ℝ) - A.card / (Fintype.card K:ℝ))^2) ≤
      A.card / (Fintype.card K:ℝ) := by
  let p : ℝ := 1 / Fintype.card K
  let z := fun (φ : I → K) i => ind (φ i = j) - p
  have eq (φ : I → K) : ((A ∩ bin φ j).card : ℝ) - A.card / (Fintype.card K:ℝ) = ∑ i ∈ A, z φ i := by
    unfold z; rw [sum_sub_distrib, sum_ind, sum_const, nsmul_eq_mul]
    have e : A.filter (fun i => φ i = j) = A ∩ bin φ j := by ext; simp [bin]
    rw [e]; unfold p; ring
  have avg : (𝔼 a : K, ind (a = j)) = p := by
    rw [Fintype.expect_eq_sum_div_card]; simp [ind,p]
  have av (i k : I) : (𝔼 φ : I → K, z φ i * z φ k) ≤ if i = k then p else 0 := by
    rw [← avg_coord i]
    apply expect_le univ_nonempty; intro φ _
    by_cases e : i = k
    · subst k
      have id (a : K) : z (Function.update φ i a) i * z (Function.update φ i a) i =
          (1-2*p) * ind (a = j) + p^2 := by simp only [z, Function.update_self, ind]; split <;> ring
      simp only [id, expect_add_distrib, ← mul_expect, avg, Fintype.expect_const, ↓reduceIte]; nlinarith
    · simp only [z, Function.update_self, Function.update_of_ne (Ne.symm e), ite_eq_right e,
        ← expect_mul, expect_sub_distrib, Fintype.expect_const, avg, sub_self, zero_mul, le_refl]
  simp_rw [eq, sq, sum_mul, mul_sum, expect_sum_comm]
  apply (sum_le_sum (s:=A) fun i _ => sum_le_sum (s:=A) fun k _ => av i k).trans
  simp [p, div_eq_mul_inv]

/-- Choose a bin once, independently of the actual input. -/
lemma pick_bin (A : Finset I) (f : Finset I → ℝ) (hf : ∀ S, 0 ≤ f S)
    (K : Type) [Fintype K] [Nonempty K] {T : ℝ} (ht : 0 < T)
    (h : (𝔼 φ : I → K, 𝔼 j, f (bin φ j)) ≤ T / 4)
    (m : ℝ) (hm : m = A.card / (Fintype.card K:ℝ)) (hm' : 16 ≤ m) :
    ∃ S, f S ≤ T ∧ m/2 ≤ ((A ∩ S).card:ℝ) := by
  let q := fun S => T * (((A ∩ S).card:ℝ) - m)^2
  have v (j : K) : (𝔼 φ, q (bin φ j)) ≤ T * m := by
    unfold q; rw [← mul_expect, hm]; exact mul_le_mul_of_nonneg_left (variance A j) ht.le
  have e := expect_le (s:=univ) univ_nonempty (fun j _ => v j)
  rw [expect_comm] at e
  have u := add_le_add (mul_le_mul_of_nonneg_left h (sq_nonneg m)) (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 4))
  simp_rw [mul_expect, ← expect_add_distrib] at u
  obtain ⟨φ,_,hφ⟩ := exists_le_of_expect_le univ_nonempty u
  obtain ⟨j,_,hj⟩ := exists_le_of_expect_le univ_nonempty hφ
  let S := bin φ j
  have h1 : m^2 * f S + 4 * q S < T * m^2 := by
    apply hj.trans_lt
    have h2 : 0 < m := by linarith
    nlinarith only [mul_pos (mul_pos ht h2) (show 0 < 3*m-16 by linarith)]
  unfold q at h1
  refine ⟨S, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < m^2 by nlinarith)
    nlinarith only [h1, mul_nonneg ht.le (sq_nonneg (((A ∩ S).card:ℝ)-m))]
  · by_contra! he
    have hh : m^2 ≤ 4 * (((A ∩ S).card:ℝ) - m)^2 := by nlinarith
    nlinarith only [h1, mul_le_mul_of_nonneg_left hh ht.le, mul_nonneg (sq_nonneg m) (hf S)]


def cost (g : J → Gate I) (t u : ℝ) (v : J → ℝ) (S : Finset I) (x : Cube I) :=
  ∑ j, (g j).charge t u (v j) 1 S x

lemma choose (g : J → Gate I) (A : Finset I) (t u R T : ℝ) (v : J → ℝ) (L : ℕ) (hL : 0 < L)
    (ht : 1 ≤ t) (hu : 0 ≤ u) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1) (hr : 0 < R)
    (hs : Reads (fun j => (g j).inputs) R) (hT : 0 < T)
    (hm : 16 ≤ A.card / (L:ℝ))
    (he : u * (∑ j, ((g j).inputs.card:ℝ)) * (2 * rate t L / L) +
      (∑ j, v j) * rate t L + Fintype.card J * (((Fintype.card I:ℝ)+1) * (2 * exp (-(t^2)/2))) ≤ T / 4) :
    ∃ S, A.card / (L:ℝ) / 2 ≤ ((A ∩ S).card:ℝ) ∧
      (𝔼 x, ind (10*T < cost g t u v S x)) ≤ exp (-T/R) := by
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  have rng (S : Finset I) (j : J) (x : Cube I) :=
    (g j).charge_range t hu (hv j).1 (hv j).2 zero_le_one le_rfl S x
  have avg : (𝔼 φ : I → Fin L, 𝔼 k, 𝔼 x, cost g t u v (bin φ k) x) ≤ T/4 := by
    unfold cost
    simp_rw [expect_sum_comm]
    have a := sum_le_sum (s:=univ) fun j _ =>
      (g j).mean_charge t ht hu (hv j).1 zero_le_one le_rfl (Fin L)
    simp only [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at a
    apply a.trans; linarith only [he]
  obtain ⟨S,hS,hsize⟩ := pick_bin A (fun S => 𝔼 x, cost g t u v S x)
    (fun S => expect_nonneg fun x _ => sum_nonneg fun j _ => (rng S j x).1) (Fin L) hT avg
    _ (by rw [Fintype.card_fin]) hm
  refine ⟨S,hsize,?_⟩
  let f := fun j x => (g j).charge t u (v j) 1 S x / 3
  have loc (j : J) : Uses (g j).inputs (f j) := by
    intro x y h; unfold f; rw [(g j).local_charge t u (v j) 1 S _ _ h]
  have a := read_tail hr _ hs f loc (fun j x => by unfold f; constructor <;> linarith [rng S j x]) (10*T/3)
  have eq (x : Cube I) : (∑ j, f j x) = cost g t u v S x / 3 := by
    simp only [f, cost, div_eq_mul_inv, sum_mul]
  rw [← expect_sum_comm] at a
  simp_rw [eq, div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<3), ← expect_div] at a
  apply a.trans
  rw [exp_le_exp]
  apply div_le_div_of_nonneg_right _ hr.le
  have h1 : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  linarith only [mul_le_mul_of_nonneg_left hS (exp_pos 1).le, mul_le_mul_of_nonneg_right h1 hT.le, hT]

#print axioms choose
#print axioms pick_bin
#print axioms Gate.mean_charge
end Wire
