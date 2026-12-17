module
public import ErrorProfiles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! False positives: error probability is conditional on acceptance. All
constants in the final bound are uniform in the block and the Boolean test. -/
@[expose] public section
namespace DivisorProfiles
open Finset Real Filter GrowingBudget
open scoped Classical
noncomputable section
variable {m n a k l L : ℕ} {D c r C γ ρ : ℝ}

/-- The entire closed interval of primes, including both endpoints. -/
def erroneous (D : ℝ) (f : Input m → Bool) := (accepted f).filter fun x =>
  ∃ p : ℕ, p.Prime ∧ (m+1)^4 ≤ p ∧ (p:ℝ) ≤ ((m:ℝ)+1)^D ∧ p ∣ value x

namespace Error
private theorem trim (h : 0 < c) (U : Finset ℕ) (hu : c ≤ mass U) :
    ∃ P ⊆ U, c ≤ mass P ∧ mass P ≤ c+1 := by
  induction U using Finset.induction_on with
  | empty => simp [mass] at hu; linarith
  | @insert p U hp ih =>
    by_cases le : c ≤ mass U
    · obtain ⟨P,sub,x⟩ := ih le
      exact ⟨P,sub.trans (subset_insert _ _),x⟩
    refine ⟨_,subset_rfl,hu,?_⟩
    have one : 1/(p:ℝ) ≤ 1 := by
      rcases Nat.eq_zero_or_pos p with e|e
      · simp [e]
      · exact div_le_self zero_le_one (by exact_mod_cast e)
    rw [mass,sum_insert hp]; unfold mass at le; linarith

private theorem parameters {H : ℝ} (hh : 0 < H) (hr : r < H/(1+H)) (hc : 0 < c) :
    ∃ ρ h C γ : ℝ, r < ρ ∧ (0 < ρ ∧ ρ < 1) ∧ 0 < h ∧ h < H ∧ 0 < C ∧ 0 < γ ∧
      1 ≤ C*((ρ-r)*c) ∧ ∀ y : ℝ, h ≤ y → y ≤ h+1 →
        ρ*(1+y)^2 + (3+4*y)*(2*γ) ≤ y+y^2 := by
  obtain ⟨ρ,a,b⟩ := exists_between (max_lt hr (show 0 < H/(1+H) by positivity))
  have x := (max_lt_iff.mp a).1
  have y := (max_lt_iff.mp a).2
  have z : ρ < 1 := b.trans ((div_lt_one (by linarith)).mpr (by linarith))
  have gap : ρ/(1-ρ) < H := (div_lt_iff₀ (by linarith)).mpr (by linarith [(lt_div_iff₀ (by linarith)).mp b])
  obtain ⟨h,h1,h2⟩ := exists_between gap
  have hp : 0 < h := (div_pos y (by linarith)).trans h1
  have slack : 0 < h-ρ*(1+h) := by linarith [(div_lt_iff₀ (by linarith)).mp h1]
  let γ := (h-ρ*(1+h))/(2*(3+4*(h+1)))
  have gp : 0 < γ := by unfold γ; positivity
  have p := mul_pos (sub_pos.mpr x) hc
  refine ⟨ρ,h,1/((ρ-r)*c),γ,x,⟨y,z⟩,hp,h2,by positivity,gp,(one_div_mul_cancel p.ne').ge,?_⟩
  intro u lo hi
  have eq : γ*(2*(3+4*(h+1))) = h-ρ*(1+h) := div_mul_cancel₀ _ (by positivity)
  have le : h-ρ*(1+h) ≤ u-ρ*(1+u) := by nlinarith
  linarith only [eq,le,mul_le_mul_of_nonneg_left hi gp.le,mul_nonneg (hp.le.trans lo) (slack.le.trans le)]

private theorem prepare (hd : 5 ≤ D) (hc : 0 < c)
    (hr : r < log (D/4)/(1+log (D/4))) :
    ∀ᶠ m : ℕ in atTop, ∀ l s t : ℕ, ((m:ℝ)+1)^D ≤ (2:ℝ)^l → (2^s)^2 ≤ m+1 →
      t ≤ m+1 → (2^(2*l))^t ≤ 2^(m+1) → ∃ P C γ ρ, Regime P (m+1) l s t C γ ρ ∧
        r < ρ ∧ 1 ≤ C*((ρ-r)*c) ∧ 4*C ≤ (m:ℝ)+1 ∧
        ∀ f : Input m → Bool, badInputs P f ⊆ erroneous D f := by
  obtain ⟨ρ,h,C,γ,rho,bound,hp,hh,cp,gp,cost,slack⟩ := parameters
    (log_pos (by linarith : 1 < D/4)) hr hc
  have lim : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (Harmonic.lower hd hh),eventually_ge_atTop 1,
    lim.eventually (eventually_ge_atTop (4*C)),
    lim.eventually (eventually_ge_atTop (16*C*((h+1)+(h+1)^2)/γ^2)),
    lim.eventually (eventually_ge_atTop (16*C*(1+(h+1))/γ))] with m dens hm small h1 h2 l s t hl hs ht fit
  obtain ⟨P,sub,lo,hi⟩ := trim hp _ dens
  have mem (p) (h : p ∈ P) : p.Prime ∧ (m+1)^4 ≤ p ∧ (p:ℝ) ≤ ((m:ℝ)+1)^D := by
    obtain ⟨q,pr⟩ := mem_filter.mp (sub h)
    obtain ⟨le,ge⟩ := mem_Ioc.mp q
    refine ⟨pr,?_,(Nat.le_floor_iff (by positivity)).mp ge⟩
    have e : ((m:ℝ)+1)^4 < (p:ℝ) := (Nat.floor_lt (by positivity)).mp le
    exact_mod_cast e.le
  have band : Band P (m+1) l := ⟨by omega,fun p hp => (mem p hp).1,fun p hp => (mem p hp).2.1,
    fun p hp => by exact_mod_cast (mem p hp).2.2.trans hl⟩
  refine ⟨P,C,γ,ρ,⟨band,cp,gp,bound,?_,?_,slack _ lo hi,hs,ht,fit⟩,rho,cost,small,?_⟩
  · have pos := mass_nonneg P
    rw [Nat.cast_succ,mul_comm (γ^2)]
    exact le_trans (by gcongr) ((div_le_iff₀ (by positivity : 0 < γ^2)).mp h1)
  · rw [Nat.cast_succ,mul_comm γ]
    exact le_trans (by gcongr) ((div_le_iff₀ gp).mp h2)
  · intro f x hx
    obtain ⟨hx,p,hp,dv⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,p,(mem p hp).1,(mem p hp).2.1,(mem p hp).2.2,dv⟩

private theorem floor_rate {l k L a n : ℕ} (ha : 1 ≤ a) (hl : 4 ≤ L) (hd : 0 < l)
    (hu : l ≤ 3*a*L) (hk : k ≤ 12*a*L) (hn : 100000*a*a*L ≤ n) :
    n/(100*a) + 2*k + 3*(L+1) ≤ (L/2)*(n/(2*l)) := by
  let t := n/(2*l)
  have u : n < (t+1)*(2*l) := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self t)
  have v : 2*l ≤ 18*a*(L/2) := by
    have small : L ≤ 3*(L/2) := by omega
    have := Nat.mul_le_mul_left (6*a) small
    rw [← mul_assoc,show 6*a*3 = 18*a by ring] at this
    rw [show 18*a*(L/2) = 18*a*(L/2) by rfl]; linarith
  have mid : n ≤ 18*a*((L/2)*t) + 6*a*L := by
    rw [Nat.succ_mul,mul_comm t] at u
    rw [← mul_assoc (18*a)]
    linarith only [u,Nat.mul_le_mul_right t v,hu]
  have big := Nat.div_mul_le_self n (100*a)
  have top : a*L ≤ a*a*L := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ ha)
  have ku := Nat.mul_le_mul_left a hk
  have lu : L ≤ a*L := Nat.le_mul_of_pos_left L ha
  have al : a ≤ a*L := Nat.le_mul_of_pos_right _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 100*a by positivity)
  change 100*a*(_+_+_) ≤ 100*a*((L/2)*t)
  linarith only [hn,big,ku,top,al,lu,mid]

private theorem times (ha : 1 ≤ a) (hl : 4 ≤ L) (hk : 0 < k) (hu : k ≤ 12*a*L)
    (hn : 100000*a*a*L ≤ m+1) (e : L = Nat.log 2 (m+1)) {f : Input m → Bool}
    (profiles : ∀ j, j+k ≤ m → 2^((m+1)/(100*a)) ≤ profileNumber (block m j k) f) :
    (∀ F : Formula m, F.eval = f → (m+1)^2 ≤ 2*k*(1000*a*F.size)) ∧
    (∀ N (P : BP m N), P.eval = f → (m+1)^2 ≤ 2*k*(1000*a*L*N)) := by
  have aa : a*L ≤ a*a*L := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ ha)
  have al : a ≤ a*L := Nat.le_mul_of_pos_right a (by omega)
  have fit : 2*k ≤ m+1 := by linarith only [aa,hu,hn]
  let z := (m+1)/(100*a)
  have top : m+1 < (z+1)*(100*a) := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self z)
  constructor
  · intro F he
    refine pay hk fit (1000*a) (fun i => F.charge (block m (i*k) k)) ?_ (F.accounting _ _ (intervals m k _))
    intro i hi; rw [Nat.succ_mul] at hi
    have le := profiles _ hi
    rw [← he] at le
    have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (le.trans (F.count (merge_rows _) univ))
    have up := Nat.mul_le_mul_left a h
    unfold z at top
    linarith only [up,hn,aa,al,top]
  · intro N P he
    refine pay hk fit (1000*a*L) (fun i => (P.nodes (block m (i*k) k)).card) ?_
      (P.accounting _ _ (intervals m k _))
    intro i hi; rw [Nat.succ_mul] at hi
    let d := (P.nodes (block m (i*k) k)).card
    change m+1 ≤ 1000*a*L*d
    by_cases large : m+1 ≤ d
    · exact large.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have le := profiles _ hi
    rw [← he] at le
    have high : m+1 < 2^(L+1) := by rw [e]; exact Nat.lt_pow_succ_log_self (by decide) _
    have small : d+2 ≤ 2^(2*L) := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show L+2 ≤ 2*L by omega)
      rw [pow_succ 2 (L+1)] at this; omega
    have hh := (le.trans (P.count (merge_rows _) univ)).trans (Nat.pow_le_pow_left small _)
    rw [← pow_mul] at hh
    have h : z ≤ 2*L*(2*d+1) := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
    linarith only [Nat.mul_le_mul_left a h,hn,aa,al,top]

private theorem transfer (reg : Regime P (m+1) l (L/2) ((m+1)/(2*l)) C γ ρ)
    (hr : r < ρ) (hc : 1 ≤ C*((ρ-r)*c)) (small : 4*C ≤ (m:ℝ)+1)
    {f : Input m → Bool} (hf : c*2^(m+1) ≤ ((m:ℝ)+1)^2*(accepted f).card)
    (he : ((badInputs P f).card:ℝ) ≤ r*(accepted f).card)
    (ha : 1 ≤ a) (hl : 4 ≤ L) (hd : 0 < l) (hu : l ≤ 3*a*L)
    (hk : k ≤ 12*a*L) (hn : 100000*a*a*L ≤ m+1) (e : L = Nat.log 2 (m+1))
    (kw : 2*(2*l) ≤ k) (j : ℕ) (hj : j+k ≤ m) :
    2^((m+1)/(100*a)) ≤ profileNumber (block m j k) f := by
  have sub : block m j (2*(2*l)) ⊆ block m j k := by
    intro i hi; obtain ⟨h,u,v⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h,u,v.trans_le (Nat.add_le_add_left kw _)⟩
  have bound := profile_estimate reg hr hc hf he j (by omega)
  have more := enlarge sub f; rw [block_card hj] at more
  have rate := floor_rate ha hl hd hu hk hn
  have high : (m:ℝ)+1 ≤ 2^(L+1) := by rw [e]; exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m+1)).le
  let R := profileNumber (block m j k) f
  have up : (2:ℝ)^((m+1)/(100*a)+2*k+3*(L+1)) ≤ (R:ℝ)*2^(2*k+3*(L+1)) := by
    apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) rate).trans
    apply bound.trans
    calc
      _ ≤ (2:ℝ)^(L+1)*(2^(L+1))^2*(R*2^k)*2^k := by
        have pos := reg.pos
        have b : (profileNumber (block m j (2*(2*l))) f:ℝ) ≤ R*2^k := by exact_mod_cast more
        exact mul_le_mul (mul_le_mul (mul_le_mul (small.trans high)
          (pow_le_pow_left₀ (by positivity) high _) (by positivity) (by positivity)) b (by positivity)
          (by positivity)) (pow_le_pow_right₀ (by norm_num) kw) (by positivity) (by positivity)
      _ = _ := by rw [pow_add _ (2*k),two_mul,mul_comm 3 (L+1),pow_mul,pow_add _ k]; ring
  rw [add_assoc,pow_add] at up
  exact_mod_cast le_of_mul_le_mul_right up (by positivity)

end Error
open Error

/-- Theorem 2. The universal constant in the denominator can be chosen
uniformly for fixed `D`; the starting length may depend on all three
parameters. The error count is divided by the accepted count, not `2^m`. -/
theorem false_positives (hd : 5 ≤ D) (hc : 0 < c)
    (hr : r < log (D/4)/(1+log (D/4))) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ᶠ m : ℕ in atTop, ∀ f : Input m → Bool,
      c*2^(m+1) ≤ ((m:ℝ)+1)^2*(accepted f).card →
      ((erroneous D f).card:ℝ) ≤ r*(accepted f).card →
      let k := ⌈(4*D+1)*logb 2 ((m:ℝ)+1)⌉₊
      (∀ j, j+k ≤ m → 2^((m+1)/(100*a)) ≤ profileNumber (block m j k) f) ∧
      (∀ F : Formula m, F.eval = f → (m+1)^2 ≤ 2*k*(1000*a*F.size)) ∧
      (∀ N (P : BP m N), P.eval = f → (m+1)^2 ≤ 2*k*(1000*a*Nat.log 2 (m+1)*N)) := by
  let a := ⌈D⌉₊+1
  have ha : 1 ≤ a := Nat.succ_pos _
  have da : D ≤ a := (Nat.le_ceil D).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have lim : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨a,ha,?_⟩
  filter_upwards [prepare hd hc hr,eventually_ge_atTop 16,
    lim.eventually (scale (by norm_num : (0:ℝ) < 1) (100000*a*a))] with m prep hm grow f hf he
  let x := (m:ℝ)+1
  let y := logb 2 x
  let L := Nat.log 2 (m+1)
  let l := ⌈D*y⌉₊
  let k := ⌈(4*D+1)*y⌉₊
  have hx : 0 < x := by unfold x; positivity
  have hL : 4 ≤ L := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have low : (L:ℝ) ≤ y := by
    apply (le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) hx).mpr
    rw [rpow_natCast]; unfold x; exact_mod_cast Nat.pow_log_le_self 2 (by omega : m+1 ≠ 0)
  have high : y ≤ (L:ℝ)+1 := by
    apply (logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hx).mpr
    rw [← Nat.cast_succ,rpow_natCast]; unfold x; exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m+1)).le
  change 100000*(a:ℝ)*a*y ≤ x^(1:ℝ) at grow; rw [rpow_one] at grow
  have hn : 100000*a*a*L ≤ m+1 := by
    have := (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ 100000*(a:ℝ)*a)).trans grow
    unfold x at this; exact_mod_cast this
  have hl : (4:ℝ) ≤ L := by exact_mod_cast hL
  have al : (1:ℝ) ≤ a := by exact_mod_cast ha
  have yp : 0 < y := by linarith
  have ld : D*y ≤ l := Nat.le_ceil _
  have lu : (l:ℝ) < D*y+1 := Nat.ceil_lt_add_one (by nlinarith)
  have kd : (4*D+1)*y ≤ k := Nat.le_ceil _
  have ku : (k:ℝ) < (4*D+1)*y+1 := Nat.ceil_lt_add_one (by nlinarith)
  have dl : 0 < l := by exact_mod_cast (show (0:ℝ) < l by nlinarith)
  have fit : 2*(2*l) ≤ k := by exact_mod_cast (show 2*(2*(l:ℝ)) ≤ k by linarith)
  have h1 := mul_le_mul_of_nonneg_right da yp.le
  have h2 := mul_le_mul_of_nonneg_left high (Nat.cast_nonneg a)
  have hu : l ≤ 3*a*L := by exact_mod_cast (show (l:ℝ) ≤ 3*a*L by nlinarith)
  have hk : k ≤ 12*a*L := by exact_mod_cast (show (k:ℝ) ≤ 12*a*L by nlinarith)
  have pw : x^D ≤ (2:ℝ)^l := by
    rw [← Real.rpow_natCast,← logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity),
      logb_rpow_eq_mul_logb_of_pos hx]
    exact ld
  have rate : (2^(L/2))^2 ≤ m+1 := by
    rw [← pow_mul]; exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self L 2)).trans
      (Nat.pow_log_le_self _ (by omega))
  obtain ⟨P,C,γ,ρ,reg,rho,slack,sm,sub⟩ := prep l (L/2) ((m+1)/(2*l)) pw rate (Nat.div_le_self _ _)
    (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _))
  have err := (Nat.cast_le.mpr (card_le_card (sub f))).trans he
  have all := transfer reg rho slack sm hf err ha hL dl hu hk hn rfl fit
  exact ⟨all,times ha hL (by omega) hk hn rfl all⟩

#print axioms false_positives
end
end DivisorProfiles
