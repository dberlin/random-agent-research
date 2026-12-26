module

public import IteratedErosion
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section
noncomputable section
namespace LeakyCovers.GrowingErosion
open Real Filter FacetErosion HiddenMedoid
open scoped Classical Topology

open IteratedErosion

/-! The integer schedule for the growing-degree menu. `l` is the binary
logarithm of the original population. No algorithm is asked for the
logarithm of any hidden cover weight. -/

def u (l : ℕ) := ⌈logb 2 (l:ℝ)⌉₊
def v (l : ℕ) := ⌈sqrt ((l:ℝ)*u l)⌉₊
def h (l : ℕ) := ⌈sqrt ((l:ℝ)/u l)⌉₊
def q (l : ℕ) := l^2
def b (l : ℕ) := ⌈logb 2 (q l:ℝ)⌉₊
def j (C l : ℕ) := b l + ⌈((C:ℝ)+4)*l/(h l+1)⌉₊
def M (l : ℕ) : ℕ := 2^(l-1)
def H (C l : ℕ) : ℕ := 2^(l-1-j C l)
def budget (a : ℝ) (l : ℕ) := ⌈a*l⌉₊
def target (C : ℕ) (a : ℝ) (l : ℕ) := saving l C (v l) (budget a l)
def steps (C : ℕ) (a : ℝ) (l : ℕ) := target C a l / q l
def removed (C : ℕ) (a : ℝ) (l : ℕ) := q l * steps C a l

variable {C l : ℕ} {a : ℝ}

private theorem log_ceiling {n : ℕ} (p : 0 < n) : n ≤ 2^⌈logb 2 (n:ℝ)⌉₊ := by
  have t := (logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
    (by positivity : 0 < (n:ℝ))).mp (Nat.le_ceil _)
  rw [Real.rpow_natCast] at t
  exact_mod_cast t

theorem u_pos (p : 2 ≤ l) : 1 ≤ u l :=
  Nat.ceil_pos.mpr (Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < l from p)))

theorem b_bound (p : 2 ≤ l) : q l ≤ 2^b l ∧ b l ≤ 2*u l := by
  have lp : 0 < l := by omega
  refine ⟨log_ceiling (by unfold q; positivity),Nat.ceil_le.mpr ?_⟩
  unfold q; push_cast; rw [Real.logb_pow]; push_cast
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)

theorem v_lower (l : ℕ) : l*u l ≤ (v l)^2 := by
  have t : sqrt ((l:ℝ)*u l) ≤ v l := Nat.le_ceil _
  exact_mod_cast (Real.sqrt_le_iff.mp t).2

theorem v_upper (l : ℕ) : (v l:ℝ) < sqrt ((l:ℝ)*u l)+1 :=
  Nat.ceil_lt_add_one (by positivity)

theorem h_bounds (p : 2 ≤ l) :
    1 ≤ h l ∧ h l*u l ≤ v l + u l ∧ l ≤ h l*v l := by
  have up : 0 < (u l:ℝ) := by exact_mod_cast (u_pos p)
  have lp : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have m : sqrt ((l:ℝ)/u l)*u l = sqrt ((l:ℝ)*u l) := by
    rw [sqrt_div lp.le,sqrt_mul lp.le]
    have sq := Real.sq_sqrt up.le
    field_simp
    rw [sq]
  have z : sqrt ((l:ℝ)/u l)*sqrt ((l:ℝ)*u l) = l := by
    rw [← m,← mul_assoc,← sq,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ up.ne']
  have lo : sqrt ((l:ℝ)/u l) ≤ h l := Nat.le_ceil _
  have hi : (h l:ℝ) < sqrt ((l:ℝ)/u l)+1 := Nat.ceil_lt_add_one (by positivity)
  have vlo : sqrt ((l:ℝ)*u l) ≤ v l := Nat.le_ceil _
  refine ⟨Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · have t : (h l:ℝ)*u l ≤ v l + (u l:ℝ) := by
      linarith [mul_le_mul_of_nonneg_right hi.le up.le]
    exact_mod_cast t
  have t : (l:ℝ) ≤ h l*(v l:ℝ) :=
    z.symm.trans_le (mul_le_mul lo vlo (by positivity) (by positivity))
  exact_mod_cast t

theorem shift_bounds (C : ℕ) (p : 2 ≤ l) :
    b l*(h l+1)+(C+4)*l ≤ j C l*(h l+1) ∧ j C l ≤ 2*u l + (C+4)*v l := by
  let x := ((C:ℝ)+4)*l/(h l+1)
  have t := (div_le_iff₀ (by positivity : 0 < (h l:ℝ)+1)).mp (Nat.le_ceil x)
  have r : (C+4)*l ≤ ⌈x⌉₊*(h l+1) := by exact_mod_cast t
  have z : ⌈x⌉₊ ≤ (C+4)*v l := by
    apply Nat.ceil_le.mpr
    unfold x
    rw [div_le_iff₀ (by positivity)]
    push_cast
    have m : (l:ℝ) ≤ h l*(v l:ℝ) := by exact_mod_cast (h_bounds p).2.2
    nlinarith [mul_le_mul_of_nonneg_left m (show 0 ≤ (C:ℝ)+4 by positivity)]
  unfold j; rw [Nat.add_mul (b l)]
  exact ⟨Nat.add_le_add_left r _,Nat.add_le_add (b_bound p).2 z⟩

/-- A convenient integer form of `u=o(l)` retaining all ceilings. -/
theorem u_small (A : ℕ) : ∀ᶠ l : ℕ in atTop, A*(u l+1) ≤ l := by
  have c : 0 < log 2 / (2*((A:ℝ)+1)) := div_pos (log_pos (by norm_num)) (by positivity)
  have t := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Real.isLittleO_log_id_atTop.def c)
  filter_upwards [t,eventually_ge_atTop (4*(A+1))] with l t large
  have lp : 1 < (l:ℝ) := by exact_mod_cast (show 1 < l by omega)
  have scale : 4*((A:ℝ)+1) ≤ l := by exact_mod_cast large
  change ‖log (l:ℝ)‖ ≤ _ * ‖(l:ℝ)‖ at t
  rw [Real.norm_of_nonneg (log_pos lp).le,Real.norm_of_nonneg (by positivity)] at t
  have u1 : (u l:ℝ) < logb 2 (l:ℝ) + 1 :=
    Nat.ceil_lt_add_one (logb_pos (by norm_num) lp).le
  have p := log_pos (by norm_num : (1:ℝ) < 2)
  have y : logb 2 (l:ℝ) ≤ (l:ℝ)/(2*((A:ℝ)+1)) := by
    rw [Real.logb,div_le_iff₀ p]
    exact t.trans_eq (by ring)
  have r : (A:ℝ)*(u l+1) ≤ l := by
    have d := (le_div_iff₀ (by positivity)).mp y
    nlinarith [mul_le_mul_of_nonneg_left u1.le (show 0 ≤ (A:ℝ)+1 by positivity)]
  exact_mod_cast r

theorem u_below_v (A : ℕ) : ∀ᶠ l : ℕ in atTop, A*u l ≤ v l := by
  filter_upwards [u_small (A^2)] with l h
  have le : A^2*u l ≤ l := by nlinarith
  have t : (A*u l)^2 ≤ (v l)^2 := by
    rw [mul_pow,sq (u l),← mul_assoc]; exact (Nat.mul_le_mul_right _ le).trans (v_lower l)
  nlinarith

theorem v_small (A : ℕ) : ∀ᶠ l : ℕ in atTop, A*(v l+1) ≤ l := by
  filter_upwards [u_small ((2*A)^2),eventually_ge_atTop (4*A)] with l t s
  have e : ((2*(A:ℝ))^2)*(u l:ℝ) ≤ l := by
    exact_mod_cast (show (2*A)^2*u l ≤ l by nlinarith)
  have large : 4*(A:ℝ) ≤ l := by exact_mod_cast s
  have root : 2*(A:ℝ)*sqrt ((l:ℝ)*u l) ≤ l := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg l)]
  have r : (A:ℝ)*(v l+1) ≤ l := by
    nlinarith [mul_le_mul_of_nonneg_left (v_upper l).le (Nat.cast_nonneg A)]
  exact_mod_cast r

theorem v_large (A : ℕ) : ∀ᶠ l : ℕ in atTop, A ≤ v l := by
  filter_upwards [eventually_ge_atTop 2,u_below_v A] with l p z
  exact (Nat.le_mul_of_pos_right _ (u_pos p)).trans z

private theorem power {r s : ℕ} (z : r ≤ s) : (2:ℕ)^r ≤ 2^s :=
  Nat.pow_le_pow_right (by norm_num) z

theorem paths (p : 2 ≤ l) (gap : 8*u l ≤ v l) (small : 2*(v l+1) ≤ l) :
    (h l+1)*q l^(h l+1) ≤ 2^(4*v l) := by
  have t := (h_bounds p).2.1
  have h1 := Nat.le_mul_of_pos_right (h l) (u_pos p)
  have h2 : h l+1 ≤ 2^u l := (show h l+1 ≤ l by omega).trans (log_ceiling (by omega))
  have q1 := (b_bound p).1.trans (power (b_bound p).2)
  apply (Nat.mul_le_mul h2 (Nat.pow_le_pow_left q1 (h l+1))).trans
  rw [← pow_mul,← pow_add,Nat.mul_add,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm (u l) (h l)]
  exact power (by omega)

theorem room (p : 2 ≤ l) (gap : 4*u l+1 ≤ l) : 2*(q l).choose 2 ≤ M l := by
  have t : 2*(q l).choose 2 ≤ q l^2 := by
    rw [Nat.choose_two_right,sq]
    exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  apply (t.trans (Nat.pow_le_pow_left ((b_bound p).1.trans (power (b_bound p).2)) _)).trans
  rw [← pow_mul]; exact power (by omega)

theorem overhead (A : ℕ) : ∀ᶠ l : ℕ in atTop, A*l*(h l+1) ≤ q l := by
  filter_upwards [eventually_ge_atTop 2,v_small (2*A),u_below_v 1] with l p small gap
  have r := (h_bounds p).2.1
  have t := Nat.le_mul_of_pos_right (h l) (u_pos p)
  have a : A*(h l+1) ≤ l := by
    rw [Nat.mul_comm 2, Nat.mul_assoc] at small
    exact (Nat.mul_le_mul_left A (show h l+1 ≤ 2*(v l+1) by omega)).trans small
  rw [Nat.mul_comm A,Nat.mul_assoc,q,sq]
  exact Nat.mul_le_mul_left _ a

theorem dyadic (C : ℕ) :
    ∀ᶠ l : ℕ in atTop, Dyadic (M l) ((2^l)^C) (q l) (H C l) (h l) l C (v l) (j C l) (b l) := by
  filter_upwards [eventually_ge_atTop 2,u_below_v 8,v_small 2,
    v_large (8*(C+5)),v_small (C+8)] with l p gap sm large tiny
  have le := log_ceiling (show 0 < l by omega)
  change l ≤ 2^u l at le
  have shift : j C l ≤ (C+5)*v l := by
    have t := (shift_bounds C p).2
    rw [Nat.add_mul] at t ⊢; omega
  have bits : v l + u l ≤ l - 1 - j C l := by
    rw [Nat.mul_add,Nat.add_mul] at tiny
    rw [Nat.add_mul] at shift
    omega
  have fr : 8*(C+5) ≤ 2^v l := large.trans (Nat.lt_two_pow_self.le)
  refine ⟨?_,?_,le_rfl,(b_bound p).1,(shift_bounds C p).1,paths p gap sm,shift,?_,?_,by omega⟩
  · unfold M; rw [mul_comm,← pow_succ,Nat.sub_add_cancel (by omega)]
  · unfold M H; rw [← pow_add,Nat.sub_add_cancel (by omega)]
  · have e : 8*(C*l+l+4*v l) ≤ 8*(C+5)*l := by nlinarith
    apply (e.trans (Nat.mul_le_mul fr le)).trans
    rw [← pow_add]; exact power bits
  · have e : 1+C*l ≤ 8*(C+5)*l := by nlinarith
    rw [sq]
    exact e.trans (Nat.mul_le_mul fr (le.trans (power (by omega))))

/-- Extra `v` in the exponent will pay for rounding the length and
dominate every fixed multiple of a single step width. -/
theorem budget_room (C : ℕ) (ap : 0 ≤ a) (al : a < 1/2) :
    ∀ᶠ l : ℕ in atTop, budget a l + (C+15)*v l + v l ≤ l/2 := by
  have d : 0 < 1/2-a := by linarith
  obtain ⟨A,hA⟩ := exists_nat_gt (((C:ℝ)+18)/(1/2-a))
  have z := (div_lt_iff₀ d).mp hA
  filter_upwards [v_small A] with l small
  have scale : (A:ℝ)*(v l+1) ≤ l := by exact_mod_cast small
  have u : (budget a l:ℝ) < a*l+1 := Nat.ceil_lt_add_one (by positivity)
  have f : (l:ℝ) ≤ 2*((l/2:ℕ):ℝ)+1 := by exact_mod_cast (show l ≤ 2*(l/2)+1 by omega)
  have r : (budget a l:ℝ)+(C+15:ℝ)*v l+v l ≤ (l/2:ℕ) := by
    linarith [mul_le_mul_of_nonneg_right scale d.le,
      mul_le_mul_of_nonneg_right z.le (show 0 ≤ (v l:ℝ)+1 by positivity),Nat.cast_nonneg (α:=ℝ) C,
      Nat.cast_nonneg (α:=ℝ) (v l)]
  exact_mod_cast r

theorem target_large (C : ℕ) (ap : 0 ≤ a) (al : a < 1/2) (A : ℕ) :
    ∀ᶠ l : ℕ in atTop, A*q l ≤ target C a l := by
  filter_upwards [budget_room C ap al,eventually_ge_atTop 2,v_large (2*A),u_below_v 4]
    with l r p large gap
  apply (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=A)).le (b_bound p).1).trans
  rw [← pow_add]
  exact power (by have := (b_bound p).2; omega)

structure Conditions (C : ℕ) (a : ℝ) (l : ℕ) : Prop where
  degree : 1 ≤ h l
  collisions : 2*(q l).choose 2 ≤ M l
  marks : 0 < H C l
  contained : H C l ≤ M l
  positive : 0 < q l
  fits : budget a l + (C+15)*v l ≤ l/2
  space : target C a l + M l ≤ 2^l
  cheap : 8*l*(h l+1) ≤ q l
  scale : 2*q l ≤ target C a l
  large : 8 ≤ target C a l
  numbers : Dyadic (M l) ((2^l)^C) (q l) (H C l) (h l) l C (v l) (j C l) (b l)

theorem eventual_conditions (C : ℕ) (ap : 0 ≤ a) (al : a < 1/2) :
    ∀ᶠ l : ℕ in atTop, Conditions C a l := by
  filter_upwards [dyadic C,eventually_ge_atTop 2,u_small 4,budget_room C ap al,
    overhead 8,target_large C ap al 2] with l d p g r cheap scale
  have qp : 4 ≤ q l := by unfold q; nlinarith
  have s : target C a l ≤ M l := power (by omega)
  exact ⟨(h_bounds p).1,room p (by omega),by unfold H; positivity,power (Nat.sub_le ..),
    by omega,by omega,by have := d.pool; omega,cheap,scale,by omega,d⟩

/-! Rounding losses and limits, with the actual integer logarithmic
budget rather than exact real powers in the schedule. -/

def error (l : ℕ) : ℝ := 4 / (q l * (2:ℝ)^(3*v l))

theorem error_zero : Tendsto error atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr; intro ε ep
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (4/ε)),
    eventually_ge_atTop 1] with l hl lp
  have ql : l ≤ q l := by unfold q; nlinarith
  have r : (l:ℝ) ≤ q l * (2:ℝ)^(3*v l) :=
    (Nat.cast_le.mpr ql).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  have p : 0 < q l := lp.trans ql
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by unfold error; positivity)]
  rw [error,div_lt_iff₀ (by positivity),mul_comm]
  exact (div_lt_iff₀ ep).mp (hl.trans_le r)

theorem stages_grow (C : ℕ) (ap : 0 ≤ a) (al : a < 1/2) :
    Tendsto (steps C a) atTop atTop := by
  apply Filter.tendsto_atTop.mpr; intro A
  filter_upwards [target_large C ap al A,eventual_conditions C ap al] with l s ok
  exact (Nat.le_div_iff_mul_le ok.positive).mpr s

theorem width_ratio (C : ℕ) (ap : 0 ≤ a) (al : a < 1/2) :
    Tendsto (fun l => (removed C a l:ℝ)/target C a l) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr; intro ε ep
  obtain ⟨A,hA⟩ := exists_nat_gt (1/ε)
  filter_upwards [target_large C ap al A,eventual_conditions C ap al] with l s ok
  have p : 0 < target C a l := by linarith [ok.large]
  have qp := ok.positive
  have r := rounded_size (s:=target C a l) qp
  have w : (removed C a l:ℝ) ≤ target C a l := by
    unfold removed steps; exact_mod_cast r.1
  have t : (target C a l:ℝ) < removed C a l + (q l:ℝ) := by
    unfold removed steps; exact_mod_cast r.2
  have k : (A:ℝ)*q l ≤ target C a l := by exact_mod_cast s
  have e := (div_lt_iff₀ ep).mp hA
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ((div_le_one (by positivity)).mpr w)),
    neg_sub,sub_lt_comm,lt_div_iff₀ (by positivity)]
  linarith only [t,mul_le_mul_of_nonneg_right k ep.le,
    mul_lt_mul_of_pos_right e (by positivity : 0 < (q l:ℝ))]

theorem log_target (C : ℕ) (ap : 0 ≤ a) (al : a < 1/2) :
    ∀ᶠ l : ℕ in atTop,
      let x := (1/2-a)*l - (C+15:ℝ)*v l
      x-2 ≤ logb 2 (target C a l:ℝ) ∧ logb 2 (target C a l:ℝ) ≤ x := by
  filter_upwards [eventual_conditions C ap al] with l ok
  have logeq : logb 2 (target C a l:ℝ) =
      ((l/2-budget a l-(C+15)*v l:ℕ):ℝ) := by
    unfold target saving; push_cast
    rw [← Real.rpow_natCast,Real.logb_rpow (by norm_num) (by norm_num)]
  have b : a*l ≤ budget a l := Nat.le_ceil _
  have u : (budget a l:ℝ) < a*l+1 := Nat.ceil_lt_add_one (by positivity)
  have f : (l:ℝ) ≤ 2*((l/2:ℕ):ℝ)+1 := by exact_mod_cast (show l ≤ 2*(l/2)+1 by omega)
  have g : 2*((l/2:ℕ):ℝ) ≤ l := by exact_mod_cast (show 2*(l/2) ≤ l by omega)
  have eq : ((l/2-budget a l-(C+15)*v l:ℕ):ℝ) + budget a l + (C+15:ℝ)*v l =
      (l/2:ℕ) := by
    exact_mod_cast (show l/2-budget a l-(C+15)*v l + budget a l + (C+15)*v l = l/2 from
      by have := ok.fits; omega)
  dsimp only; rw [logeq]; constructor <;> linarith

private theorem one_le_log (p : 2 ≤ l) : 1 ≤ logb 2 (l:ℝ) := by
  have pe : (2:ℝ) ≤ l := by exact_mod_cast p
  have t := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num) pe
  simpa [Real.logb,div_self (log_pos (by norm_num : (1:ℝ) < 2)).ne'] using t

theorem root_bound (p : 2 ≤ l) :
    sqrt ((l:ℝ)*logb 2 (l:ℝ)) ≤ v l ∧ (v l:ℝ) ≤ 2*sqrt ((l:ℝ)*logb 2 (l:ℝ))+1 := by
  have z := one_le_log p
  have low : logb 2 (l:ℝ) ≤ u l := Nat.le_ceil _
  have high : (u l:ℝ) < logb 2 (l:ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨(sqrt_le_sqrt (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ (l:ℝ)))).trans
    (Nat.le_ceil _),?_⟩
  apply (v_upper l).le.trans; apply add_le_add_left
  rw [sqrt_le_iff,mul_pow,Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))]
  have r : (u l:ℝ) ≤ 4*logb 2 (l:ℝ) := by linarith
  exact ⟨by positivity,by linarith [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg l)]⟩

theorem budget_covers (a : ℝ) (l : ℕ) :
    ((2:ℝ)^l)^a ≤ (2:ℝ)^(budget a l) := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast,mul_comm]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)

theorem schedule_price (C : ℕ) :
    ∀ᶠ l : ℕ in atTop,
      menuPrice (M l) ((2^l)^C) (q l) (H C l) (h l)
        (ErosionRates.headPrice (M l) (q l) (H C l) (h l)) ≤
        (2:ℝ)^((C+12)*v l)/2^(l/2) := by
  filter_upwards [dyadic C,eventually_ge_atTop 2] with l d p
  exact dyadic_price d (one_le_pow₀ (one_le_pow₀ (by norm_num)))
    (by unfold H; positivity) (by unfold q; positivity)

/-- Any logarithmically bounded polynomial overhead is absorbed in the
explicit query saving. `n` may be any full input size, not the table size. -/
theorem absorb (C A : ℕ) (ap : 0 ≤ a) (al : a < 1/2) :
    ∀ᶠ l : ℕ in atTop, ∀ n work : ℕ, 2^l ≤ n → work ≤ 2^(A*l) →
      work*2^(n-target C a l/4) ≤ 2^(n-target C a l/8) := by
  filter_upwards [eventual_conditions C ap al,target_large C ap al (16*A),eventually_ge_atTop 1]
    with l ok large lp
  intro n work pop paid
  have le := ok.space.trans pop
  have u := (Nat.mul_le_mul_left (16*A) (show l ≤ q l by unfold q; nlinarith)).trans large
  rw [Nat.mul_assoc] at u
  apply (Nat.mul_le_mul_right _ paid).trans
  rw [← pow_add]; exact power (by omega)

section Uniform
variable {J U Z : Type*} [Field J] [Fintype J] [DecidableEq J] [Fintype U] [LinearOrder U]
  [Fintype Z]

/-- The guarantee is stated for actual filtered histories. The exterior
type, its size, and all values of the function may vary with the length.
Selection minimizes observable integer scores before quantifying over hidden
columns. Arbitrary orderings of the field and evaluation nodes work. -/
theorem winner (ok : Conditions C a l) (fieldSize : Fintype.card J = M l)
    (population : Fintype.card U = 2^l) (nodes : Fin (q l) ↪ J)
    (rank : J ≃ Fin (Fintype.card J)) (fit : Fintype.card J ≤ Fintype.card U)
    {z : ℕ} (hz : Fintype.card Z = 2^z) (f : Z → (U → Bool) → Bool) :
    queries nodes rank fit Z (h l) (steps C a l) ≤ 2^(z+2^l-target C a l/4) ∧
    ∃ w : Trials nodes (h l) (steps C a l),
      (trimmed nodes rank fit w).card = removed C a l ∧
      Fintype.card (Z × PairScore.Bits (trimmed nodes rank fit w)ᶜ) = 2^(z+2^l-removed C a l) ∧
      (∀ w' : Trials nodes (h l) (steps C a l),
        total nodes rank fit f w ≤ total nodes rank fit f w') ∧
      ∀ A : Z → ℝ, (∀ z, Covered (f z) ((2^l)^C) (A z)) → avg A ≤ ((2:ℝ)^l)^a →
        disagreement (liftTable f (trimmed nodes rank fit w)) (Function.uncurry f) ≤ error l := by
  have room : 2*(q l).choose 2 ≤ Fintype.card J := fieldSize.symm ▸ ok.collisions
  have hm : H C l ≤ Fintype.card J := fieldSize.symm ▸ ok.contained
  have space : target C a l + Fintype.card J ≤ Fintype.card U := by
    rw [fieldSize,population]; exact ok.space
  have bits : Fintype.card J ≤ 2^l := by rw [fieldSize]; exact power (Nat.sub_le ..)
  have d : Dyadic (Fintype.card J) ((2^l)^C) (q l) (H C l) (h l) l C (v l) (j C l) (b l) :=
    fieldSize.symm ▸ ok.numbers
  obtain ⟨count,w,sz,_,best,err⟩ := scheduled_winner nodes rank fit ok.degree room ok.marks hm
    (one_le_pow₀ (one_le_pow₀ (by norm_num))) ok.positive ok.fits space bits ok.cheap ok.scale
    ok.large d hz f
  have small : q l * steps C a l + Fintype.card J ≤ Fintype.card U :=
    (Nat.add_le_add_right (rounded_size (s:=target C a l) ok.positive).1 _).trans space
  have entries := entry_count nodes rank fit ok.degree room small hz w
  rw [population] at entries count
  exact ⟨count,w,sz,entries,best,fun A col m => err A col (m.trans (budget_covers a l))⟩

/-- A size-only consequence for the actual pre-filter cost of generating
ordered histories. The all-pairs version squares this bound. -/
theorem build_cost (ok : Conditions C a l) (fieldSize : Fintype.card J = M l)
    (nodes : Fin (q l) ↪ J) :
    generation nodes (h l) (steps C a l) ≤ steps C a l * 2^(removed C a l / 8) := by
  have room : 2*(q l).choose 2 ≤ Fintype.card J := fieldSize.symm ▸ ok.collisions
  apply (generation_bill nodes ok.degree room _).trans
  apply Nat.mul_le_mul_left
  have t : Fintype.card J ≤ 2^l := by rw [fieldSize]; exact power (Nat.sub_le ..)
  apply (Nat.pow_le_pow_left t _).trans
  rw [← pow_mul]
  have le := Nat.mul_le_mul_right (steps C a l) ok.cheap
  rw [Nat.mul_assoc,Nat.mul_assoc] at le
  apply power; unfold removed; omega

end Uniform

/-- There is no field-existence hypothesis at these lengths. -/
theorem available (lp : 2 ≤ l) :
    ∃ (J : Type) (_ : Field J) (_ : Fintype J), Fintype.card J = M l := by
  let J := GaloisField 2 (l-1)
  have e : Nat.card J = M l := GaloisField.card 2 (l-1) (by omega)
  let _ : Finite J := Nat.finite_of_card_ne_zero (by rw [e]; unfold M; positivity)
  let _ : Fintype J := Fintype.ofFinite _
  exact ⟨J,inferInstance,inferInstance,by rwa [Nat.card_eq_fintype_card] at e⟩

/-- The field, nodes and ranking are selected before the function and
all hidden covers. `U` is an ordered pool of `2^l` sites. -/
theorem eventual_winner (C : ℕ) (ap : 0 ≤ a) (al : a < 1/2) :
    ∀ᶠ l : ℕ in atTop,
    ∃ (J : Type) (_ : Field J) (_ : Fintype J) (_ : DecidableEq J)
      (nodes : Fin (q l) ↪ J) (rank : J ≃ Fin (Fintype.card J)),
      Fintype.card J = M l ∧
      generation nodes (h l) (steps C a l) ≤ steps C a l * 2^(removed C a l / 8) ∧
      ∀ (U : Type) (_ : Fintype U) (_ : LinearOrder U), Fintype.card U = 2^l →
      ∃ fit : Fintype.card J ≤ Fintype.card U,
      ∀ (Z : Type) (_ : Fintype Z) (z : ℕ), Fintype.card Z = 2^z →
      ∀ f : Z → (U → Bool) → Bool,
        queries nodes rank fit Z (h l) (steps C a l) ≤ 2^(z+2^l-target C a l/4) ∧
        ∃ w : Trials nodes (h l) (steps C a l),
          (trimmed nodes rank fit w).card = removed C a l ∧
          Fintype.card (Z × PairScore.Bits (trimmed nodes rank fit w)ᶜ) =
            2^(z+2^l-removed C a l) ∧
          (∀ w' : Trials nodes (h l) (steps C a l),
            total nodes rank fit f w ≤ total nodes rank fit f w') ∧
          ∀ A : Z → ℝ, (∀ z, Covered (f z) ((2^l)^C) (A z)) → avg A ≤ ((2:ℝ)^l)^a →
            disagreement (liftTable f (trimmed nodes rank fit w)) (Function.uncurry f) ≤ error l := by
  filter_upwards [eventual_conditions C ap al,eventually_ge_atTop 2] with l ok lp
  obtain ⟨J,field,fin,e⟩ := available lp
  have room : 2*(q l).choose 2 ≤ Fintype.card J := e.symm ▸ ok.collisions
  obtain ⟨nodes⟩ := FieldMenu.nodes_exist (I:=J) room
  let rank := Fintype.equivFin J
  refine ⟨J,field,fin,inferInstance,nodes,rank,e,build_cost ok e nodes,?_⟩
  intro U finU ord pop
  have fit : Fintype.card J ≤ Fintype.card U := by rw [e,pop]; exact power (Nat.sub_le ..)
  exact ⟨fit,fun _ _ _ hz f => winner ok e pop nodes rank fit hz f⟩

theorem binary_steps (l : ℕ) : ErosionRates.binaryWidth (2^l) = q l := by
  unfold ErosionRates.binaryWidth q
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast (2:ℝ) l,Real.logb_rpow (by norm_num) (by norm_num),
    ← Nat.cast_pow,Nat.ceil_natCast]

/-- In logarithmic coordinates the subpower penalty is bounded explicitly
by a constant times `sqrt(l log₂ l)`. -/
theorem target_scale (C : ℕ) (ap : 0 ≤ a) (al : a < 1/2) :
    ∀ᶠ l : ℕ in atTop,
      let r := sqrt ((l:ℝ)*logb 2 (l:ℝ))
      (1/2-a)*l - (3*C+47:ℝ)*r ≤ logb 2 (target C a l:ℝ) ∧
      logb 2 (target C a l:ℝ) ≤ (1/2-a)*l - (C+15:ℝ)*r := by
  filter_upwards [log_target C ap al,eventually_ge_atTop 2] with l t p
  let r := sqrt ((l:ℝ)*logb 2 (l:ℝ))
  have lp : (2:ℝ) ≤ l := by exact_mod_cast p
  have z := one_le_log p
  have rp : 1 ≤ r := Real.le_sqrt_of_sq_le (by nlinarith)
  have bounds : r ≤ v l ∧ (v l:ℝ) ≤ 2*r+1 := root_bound p
  have l1 := mul_le_mul_of_nonneg_left bounds.1 (by positivity : 0 ≤ (C:ℝ)+15)
  have l2 := mul_le_mul_of_nonneg_left (show (v l:ℝ) ≤ 3*r by linarith [bounds.2])
    (by positivity : 0 ≤ (C:ℝ)+15)
  change (1/2-a)*l - (3*C+47:ℝ)*r ≤ _ ∧ _ ≤ (1/2-a)*l - (C+15:ℝ)*r
  constructor <;> linarith [t.1,t.2]

theorem polynomial_overhead (C A D : ℕ) (ap : 0 ≤ a) (al : a < 1/2) :
    ∀ᶠ l : ℕ in atTop, ∀ n : ℕ, 2^l ≤ n → n ≤ (2^l)^D →
      n^A * 2^(n-target C a l/4) ≤ 2^(n-target C a l/8) := by
  filter_upwards [absorb C (D*A) ap al] with l r
  intro n low high
  apply r n _ low
  apply (Nat.pow_le_pow_left high A).trans
  rw [← pow_mul,← pow_mul,Nat.mul_comm (D*A)]

#check binary_steps
#print axioms binary_steps
#check target_scale
#print axioms target_scale
#check polynomial_overhead
#print axioms polynomial_overhead
#check schedule_price
#print axioms schedule_price
#check build_cost
#print axioms build_cost
#check root_bound
#print axioms root_bound
#check available
#print axioms available
#check absorb
#print axioms absorb
#check winner
#print axioms winner
#check eventual_winner
#print axioms eventual_winner
#check log_target
#print axioms log_target
#check width_ratio
#print axioms width_ratio
#check stages_grow
#print axioms stages_grow
#check error_zero
#print axioms error_zero
#check dyadic
#print axioms dyadic
#check budget_room
#print axioms budget_room
#check target_large
#print axioms target_large
#check eventual_conditions
#print axioms eventual_conditions
#check v_small
#print axioms v_small
#check h_bounds
#check shift_bounds
end LeakyCovers.GrowingErosion
