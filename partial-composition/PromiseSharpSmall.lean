module

public import PromiseSharpFourth

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset PromiseGuard
open scoped Classical
variable {G : ℕ} {X : Type} [Fintype X]

def scale (G : ℕ) : ℝ := 2^(100*G)
def rho (G : ℕ) := (scale G ^ 8)⁻¹

lemma scale_large (h : 0 < G) : (2:ℝ)^100 ≤ scale G := by
  unfold scale; exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma scale_min (h : 0 < G) : 256 ≤ scale G := le_trans (by norm_num) (scale_large h)

lemma scale_pos (G) : 0 < scale G := by unfold scale; positivity

lemma shrink (h : 0 < G) : base G^4*rho G^2 ≤ (scale G^4)⁻¹ := by
  have p := scale_pos G
  have e : base G = 256*scale G^2 := by
    unfold base cutoff scale; push_cast; ring
  rw [e,rho,mul_pow,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    ← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (scale_min h) 4) (by positivity))
    (by positivity))
  exact le_of_eq (by ring)

lemma large_orders (r : Fin G) : 10*G ≤ counts r := by
  have h := Nat.zero_lt_of_lt r.isLt
  apply Nat.le_floor
  push_cast
  have sq : Real.sqrt G ≤ G := Real.sqrt_le_self_iff.mpr (.inr (by exact_mod_cast h))
  have grow : (G:ℝ) ≤ 2^G := by exact_mod_cast (Nat.lt_two_pow_self (n:=G)).le
  rw [cut,le_div_iff₀ (by positivity)]
  calc
    _ ≤ 10*(2:ℝ)^G*(64*2^G*2^r.val) := by gcongr; exact sq.trans grow
    _ ≤ (2:ℝ)^10*2^G*2^G*2^r.val := by
      have p : 0 ≤ (2:ℝ)^G*2^G*2^r.val := by positivity
      linarith only [p]
    _ = (2:ℝ)^(10+G+G+r.val) := by rw [pow_add,pow_add,pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

lemma Filter.small_card (P : Filter G) (h : 0 < G) (S : Finset (Fin G → ℕ)) (n : S.card ≤ P.P.support.card) :
    (S.card:ℝ) ≤ (scale G^2)^G := by
  have a : ((cutoff G:ℝ)+1) ≤ scale G^2 := by
    have eq : (cutoff G:ℝ) = 8*scale G := by unfold cutoff scale; push_cast; rfl
    rw [eq]; nlinarith [scale_min h]
  exact (show (S.card:ℝ) ≤ ((cutoff G:ℝ)+1)^G by exact_mod_cast n.trans P.card).trans
    (pow_le_pow_left₀ (by positivity) a G)

variable (E : Concrete G) (P : Filter G)

theorem prefix_bound (c : X → Letters G) (inj : Function.Injective c) (r : Fin G)
    (common : ∀ x y (i : Fin G), i.val < r.val → c x i = c y i)
    (t : Fin G → Index (100*G) → ℝ) (unit : ∀ i j, |t i j| ≤ 1)
    (small : ∀ x i, r ≤ i → |score E t (c x) i| ≤ rho G) :
    ∑ x, (P.P.value (score E t (c x)))^4 ≤ 2*(scale G^32)⁻¹ := by
  have h := Nat.zero_lt_of_lt r.isLt
  have p := scale_pos G
  have one : 1 ≤ scale G := le_trans (by norm_num) (scale_min h)
  let R := univ.filter (r ≤ ·)
  let S := P.P.support.image (restrictExp R)
  let a := fun β x => slice P.P R β (score E t (c x))*mon β (score E t (c x))
  have cap (β) (hb : β ∈ S) : ∑ x, (a β x)^4 ≤ 2*((scale G^4)⁻¹)^(10*G) := by
    have low := (large_orders r).trans ((inherited_orders P hb r le_rfl).le.trans
      (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)))
    apply (group_fourth E P c inj r common t unit (by unfold rho; positivity) small β hb).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (pow_le_pow_left₀ (by positivity) (shrink h) _).trans
      (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ one)) low)
  simp_rw [collect P.P R]
  apply (batch_four S a cap).trans
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (P.small_card h S card_image_le) 4) (by positivity))
  calc
    _ = 2*(scale G^(32*G))⁻¹ := by
      rw [inv_pow,← pow_mul,← pow_mul,← pow_mul]
      have e : scale G^(4*(10*G)) = scale G^(2*(G*4))*scale G^(32*G) := by
        rw [← pow_add]; congr 1; omega
      rw [e]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ one (by omega))) (by norm_num)

end PartialComposition.Sharp
