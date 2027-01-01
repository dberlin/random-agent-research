module

public import PromiseSharpCover
public import PromiseGuardUnique

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset Unbounded.PromiseCode
open scoped Classical
variable {G : ℕ}

lemma eps_tenth (h : 0 < G) : eps (100*G) ≤ 1/10 := by
  rw [eps_scale,← one_div]
  have a : 10 ≤ scale G := le_trans (by norm_num) (scale_min h)
  exact one_div_le_one_div_of_le (by norm_num) (a.trans (le_self_pow₀ (by linarith) (by decide)))

def exponent (G : ℕ) := 128*(100*G)

private lemma raise_decay {x y : ℝ} {i j : ℕ} (hx : 0 ≤ x)
    (h : x^i ≤ (y^j)⁻¹) (n : ℕ) : x^(i*n) ≤ ((y^n)^j)⁻¹ := by
  rw [pow_mul x i n,← pow_mul y n j,Nat.mul_comm n j,pow_mul y j n,← inv_pow]
  exact pow_le_pow_left₀ (pow_nonneg hx i) h n

lemma decay {z : ℝ} (small : |z| ≤ 4/5) : |z|^exponent G ≤ (scale G ^ 32)⁻¹ := by
  have a : |z|^128 ≤ ((2:ℝ)^32)⁻¹ := by
    have b := pow_le_pow_left₀ (abs_nonneg _) small 128
    exact b.trans (by norm_num)
  exact raise_decay (abs_nonneg z) a (100*G)

lemma total_residual (h : 0 < G) :
    2*(scale G^32)⁻¹ + G*(2*scale G^16*(2*(scale G^32)⁻¹)) ≤ 1/10 := by
  have p := scale_pos G
  have ge := scale_min h
  have gl : (G:ℝ) ≤ scale G := by
    unfold scale
    exact_mod_cast (Nat.lt_two_pow_self (n:=G)).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show G ≤ 100*G by omega))
  have one : 1 ≤ scale G := by linarith
  have cap : 20 + 40*(G:ℝ)*scale G^16 ≤ scale G^32 := by
    calc
      _ ≤ 20*scale G^17 + 40*scale G*scale G^16 := by
        apply add_le_add
        · exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ one)
        gcongr
      _ = 60*scale G^17 := by ring
      _ ≤ scale G*scale G^17 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = scale G^18 := by ring
      _ ≤ _ := pow_le_pow_right₀ one (by decide)
  field_simp
  linarith only [cap]

variable (E : Concrete G) (P : Filter G) (t : Data G)

def response (x : Letters G) := P.P.value (score E t x)

lemma response_unit (unit : ∀ i j, |t i j| ≤ 1) (x : Letters G) : |response E P t x| ≤ 1 := by
  let _ : Nonempty (Index (100*G)) := ⟨⟨0,by positivity⟩⟩
  apply P.unit
  exact fun i => Unbounded.PromiseCode.range (c:=fun z j => E.frame.code z (some i,j)) x (unit i)

lemma group_bound (unit : ∀ i j, |t i j| ≤ 1) (f : Letters G → ℝ)
    (cap : ∀ x, f x ≤ (response E P t x)^4) (last : ∀ x, f x ≤ (scale G^32)⁻¹)
    (i : Fin G) (z : Prefix G) : ∑ x ∈ group E t i z, f x ≤ 2*(scale G^32)⁻¹ := by
  rw [← sum_attach]
  by_cases next : i.val+1 < G
  · let r : Fin G := ⟨i.val+1,next⟩
    refine (sum_le_sum fun x _ => cap x.val).trans ?_
    exact prefix_bound E P (fun x : ↥(group E t i z) => x.val) Subtype.val_injective r
      (group_common E t i z) t unit (fun x j hj => (mem_filter.mp x.property).2.2 j hj)
  have one : (group E t i z).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact funext fun j => group_common E t i z ⟨x,hx⟩ ⟨y,hy⟩ j (by omega)
  apply (sum_le_sum fun x _ => last x.val).trans
  rw [sum_const,card_attach,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast one.trans (by decide : 1 ≤ 2))
    (by have := scale_pos G; positivity)

lemma residual (h : 0 < G) (unit : ∀ i j, |t i j| ≤ 1) (f : Letters G → ℝ)
    (nn : ∀ x, 0 ≤ f x) (cap : ∀ x, f x ≤ (response E P t x)^4)
    (last : ∀ x, f x ≤ (scale G^32)⁻¹) : ∑ x, f x ≤ 1/10 := by
  have p := scale_pos G
  apply (cover_sum E t f nn).trans
  apply le_trans _ (total_residual h)
  apply add_le_add
  · rw [← sum_attach]
    refine (sum_le_sum fun x _ => cap x.val).trans ?_
    exact prefix_bound E P (fun x : ↥(dark E t) => x.val) Subtype.val_injective ⟨0,h⟩
      (fun _ _ _ bad => False.elim ((Nat.not_lt_zero _) bad)) t unit
      (fun x j _ => (mem_filter.mp x.property).2 j)
  have step (i) : ∑ z ∈ bright E t i, ∑ x ∈ group E t i z, f x ≤
      2*scale G^16*(2*(scale G^32)⁻¹) := by
    apply (sum_le_sum fun z _ => group_bound E P t unit f cap last i z).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (bright_bound E t unit i) (by positivity)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun i _ => step i)

end PartialComposition.Sharp
