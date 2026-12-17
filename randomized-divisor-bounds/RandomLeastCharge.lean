module
public import BitInput
public import RandomPrograms

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.SieveModel
open Real Finset GrowingBudget RandomizedDivisorBounds
open AdaptiveDivisorBounds hiding flag
open scoped Classical
variable {m k h w T : ℕ} {Q U : Finset ℕ}

/-- Weight charged only for the indicated squarefree least-factor class. -/
def errorWeight (Q U : Finset ℕ) (h : ℕ) (x : Input m) :=
  if Squarefree (number x) ∧ (number x).minFac ∈ Q then
    light Q (number x) * W U (depth m h) (number x) else 0

def errorSum (Q U : Finset ℕ) (h : ℕ) (P : BP m w) (T : ℕ) :=
  ∑ x, flag (answer P T x) * errorWeight Q U h x

lemma errorWeight_nonneg (x : Input m) : 0 ≤ errorWeight Q U h x := by
  unfold errorWeight; split
  · exact mul_nonneg (light_pos ..) (W_pos ..)
  · exact le_rfl

lemma error_nonneg (P : BP m w) : 0 ≤ errorSum Q U h P T :=
  sum_nonneg fun _ _ => mul_nonneg (by unfold flag;split <;> norm_num) (errorWeight_nonneg _)

namespace Band
variable (b : Band m k h Q U)
include b

lemma total_error_weight : (∑ x : Input m, errorWeight Q U h x) ≤ 2^m*G U := by
  have hq : 0 ≤ harmonic Q := by linarith [b.low]
  have gp := G_ge b.pu'
  have kp : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := b.hk;omega)
  apply le_trans _ (show (∑ x : Input m, light Q (number x)*W U (depth m h) (number x)) ≤ 2^m * G U from ?_)
  · apply sum_le_sum; intro x _
    unfold errorWeight; split
    · exact le_rfl
    · exact mul_nonneg (light_pos ..) (W_pos ..)
  have e := b.qshort (W_period U (depth m h)) (by positivity)
    (W_short b.pu' _ (dvd_mul_left _ _)) (W_pos U _)
  rw [← pow_add,show 2+4=6 by decide] at e
  have hm := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (W_mean b.pu b.rd.2.2 b.rd.1).2 hq).trans (mul_le_mul_of_nonneg_right b.small
    (zero_le_one.trans gp))) (show 0 ≤ (2:ℝ)^m by positivity)
  have hs := (le_mul_of_one_le_left (by positivity) kp).trans b.short_error
  have hp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2^depth m h by exact one_le_pow₀ (by norm_num)) (by decide : 6 ≤ 8)
  linarith only [e,hm,hs,hp,mul_le_mul_of_nonneg_left gp (show 0 ≤ (2:ℝ)^m by positivity),
    show 0 ≤ (2:ℝ)^m by positivity]

lemma pay_with_error (x : Input m) :
    (if x ∈ marks m (1024*window m k h) then (G U)^2/4096 else 0) ≤
      signed Q U (depth m h) (value x) + (payment m k h Q U x + errorWeight Q U h x) := by
  unfold errorWeight
  by_cases e : Squarefree (number x) ∧ (number x).minFac ∈ Q
  · have hm : x ∉ marks m (1024*window m k h) := by
      intro hx
      have rough : Rough (Q ∪ U) (number x) := by rw [b.part];exact (mem_filter.mp hx).2
      exact rough _ (mem_union_left U e.2) (Nat.minFac_dvd _)
    rw [ite_eq_right hm,ite_eq_left e]
    have eq : signed Q U (depth m h) (value x) =
        (harmonic Q - light Q (number x)) * W U (depth m h) (number x) := by
      simp only [signed,test,one_mul,sum_sub_distrib,number,light,harmonic]
    rw [eq]
    linarith only [mul_nonneg (show 0 ≤ harmonic Q by linarith [b.low]) (W_pos U (depth m h) (number x)),
      payment_pos (m:=m) (k:=k) (h:=h) (Q:=Q) (U:=U) x]
  · rw [ite_eq_right e,add_zero]; exact b.pay x (fun sf h => e ⟨sf,h⟩)

set_option maxHeartbeats 800000 in
/-- A program covering half of the common rough set pays in the other
least-factor class, without any deterministic correctness hypothesis. -/
lemma error_lower (P : BP m w) (ht : T+2*m ≤ k*m)
    (hm : (k:ℝ)^2 ≤ m*(q k)^(4*k^2)) (hw : log w * (k:ℝ)^2 ≤ m*(q k)^(4*k^2)/2^32)
    (hmark : (marks m (1024*window m k h)).card ≤
      2*((marks m (1024*window m k h)) ∩ P.accepted T).card) :
    (2:ℝ)^m * G U / 2^20 ≤ k * errorSum Q U h P T := by
  let M := marks m (1024*window m k h)
  let F := signed Q U (depth m h)
  let E := exceptional F m k
  let H := (M ∩ P.accepted T) \ E
  have he : (E.card:ℝ) ≤ 2^m * exp (-s0 m k/2^16) := by
    apply (exceptions b.trace b.hh b.scale).trans
    have h1 := b.logsmall
    gcongr;linarith [b.large]
  have hg := G_ge b.pu'
  have gp : 0 < G U := by linarith
  have e := mul_le_mul_of_nonneg_right he gp.le
  have el := mul_le_mul_of_nonneg_left b.slack.2 (show 0 ≤ (2:ℝ)^m by positivity)
  have h1 : (M.card:ℝ) ≤ 2*(H.card+ (E.card:ℝ)) := by
    have h2 : (M ∩ P.accepted T).card ≤ H.card + E.card := card_le_card_sdiff_add_card
    exact_mod_cast hmark.trans (Nat.mul_le_mul_left 2 h2)
  have h2 : (2:ℝ)^m / 32 ≤ H.card * G U := by
    have h3 : (2:ℝ)^m/8 ≤ M.card*G U := b.many
    linarith only [h3,e,el,mul_le_mul_of_nonneg_right h1 gp.le,show 0 ≤ (2:ℝ)^m by positivity]
  have h3 : (2:ℝ)^m * exp (-s0 m k/2^16) ≤ H.card := by
    apply le_of_mul_le_mul_right _ gp
    linarith only [h2,el,show 0 ≤ (2:ℝ)^m by positivity]
  obtain ⟨R,hr,over,prop⟩ := marked_cover P H
    (fun _ hx => (mem_inter.mp (mem_sdiff.mp hx).1).2) b.hk ht hm h3 hw
  have hh := charge H R (fun x => F (value x)) (fun x => payment m k h Q U x +
    flag (answer P T x)*errorWeight Q U h x) ((G U)^2/4096) (lossRate m k)
    (by positivity) (exp_pos _).le (fun x => add_nonneg (payment_pos _)
      (mul_nonneg (by unfold flag;split <;> norm_num) (errorWeight_nonneg x))) over (by
      intro S hS good
      obtain ⟨A,B,z,V,D,hd,ha,hb,hc,he',hv,hd',eq⟩ := (prop S hS).2
      rw [eq] at good ⊢
      obtain ⟨x,hx,hx'⟩ := good
      exact region_bound ⟨hd,ha,hb,hc,he'⟩ z V D hv hd' ⟨x,hx,(mem_sdiff.mp hx').2⟩)
    (by
      intro S hS x hx
      have ha : answer P T x = true := by simpa only [BP.mem_accepted,answer] using (prop S hS).1 hx
      rw [flag,ite_eq_left ha,one_mul]
      apply le_trans _ (b.pay_with_error x)
      by_cases hin : x ∈ H
      · rw [ite_eq_left hin,ite_eq_left (show x ∈ M from (mem_inter.mp (mem_sdiff.mp hin).1).1)]
      rw [ite_eq_right hin];split <;> positivity)
  simp only [sum_add_distrib,Input,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at hh
  have h4 : (H.card:ℝ) ≤ 2*(H ∩ R.biUnion id).card := by exact_mod_cast hr
  have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (G U))
  have h6 := mul_le_mul_of_nonneg_right h2 gp.le
  have h7 := mul_le_mul_of_nonneg_left b.slack.1 (show 0 ≤ (2:ℝ)^m by positivity)
  have h8 := mul_le_mul_of_nonneg_left hg (show 0 ≤ (2:ℝ)^m by positivity)
  unfold errorSum
  linarith only [h5,h6,h7,h8,b.total_payment,hh,show 0 < (2:ℝ)^m by positivity]

end Band
#print axioms Band.total_error_weight
#print axioms Band.error_lower
end LeastPrimeBitBounds.SieveModel
