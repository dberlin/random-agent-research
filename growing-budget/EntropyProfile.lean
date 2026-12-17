import EntropySizes
import EntropyBridge

/-! Account for the thin part, exceptional inputs, and both fair-mask failures,
then assemble the extraction profile from a single simultaneous law. -/
noncomputable section
namespace GrowingBudget
open Finset Real RestrictionEnvelope
open scoped Classical
namespace Entropy.Sizes
variable {K : ℝ} {M N : ℕ} (S : Sizes K M N)

theorem enough (hk : 1 ≤ K) {B : ℕ} (hB : (B:ℝ) ≤ 2*smallRate K*N) :
    2 * (segments K+1)^(D K) * ((S.y + B)*M + N*S.ℓ) ≤ N*M := by
  have hq := q_pos K
  have hn : 8*q K*B ≤ N := by
    refine (mul_le_mul_of_nonneg_left hB (show 0 ≤ 8*q K by positivity)).trans ?_
    unfold smallRate
    rw [← q_pow]
    have h : 16 ≤ q K^7 := (show 16 ≤ q K by linarith [q_min hk]).trans
      (le_self_pow₀ (q_one hk) (by decide))
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) N)]
  have h : 2 * q K * (((S.y:ℝ)+B)*M + N*S.ℓ) ≤ N*(M:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) M),
      mul_le_mul_of_nonneg_right S.small (Nat.cast_nonneg (α := ℝ) M),
      mul_le_mul_of_nonneg_left S.thin (Nat.cast_nonneg (α := ℝ) N),
      show 0 ≤ (N:ℝ)*M by positivity]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (mask_budget K))).trans
  unfold q at h
  exact_mod_cast h

theorem tiny (hk : 1 ≤ K) : smallRate K * M + 2 ≤ (S.a:ℝ)/(65536*q K) := by
  have hq := q_pos K
  have hq' := q_min hk
  have hm : (M:ℝ) ≤ q K^3 * S.a := by
    apply S.low.trans
    rw [pow_succ' _ 2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (by positivity)
  have ht : (S.a:ℝ)/q K^5 ≤ S.a/(131072*q K) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have h : 131072*q K ≤ q K^2 := by nlinarith
    exact h.trans (pow_le_pow_right₀ (q_one hk) (by decide))
  have hc : 2 ≤ (S.a:ℝ)/(131072*q K) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hq',hq,S.big]
  rw [show (S.a:ℝ)/(65536*q K) = 2 * ((S.a:ℝ)/(131072*q K)) by ring]
  linarith only [mass_small hm,ht,hc]

theorem positive : 0 < (S.a:ℝ)/2048 := by
  have ha := (pow_pos (q_pos K) 2).trans_le S.big
  positivity

private theorem failed_masks (a N : ℕ) :
    exp ((a:ℝ)/2048) * (N * exp (-(1-log 2)*a) + completions a * (N / (2:ℝ)^a)) ≤ 2*N := by
  have h2 : log 2 ≤ 3/4 := by
    rw [log_le_iff_le_exp (by norm_num)]
    exact le_trans (by norm_num) (quadratic_le_exp_of_nonneg (by norm_num))
  have hfirst : exp ((a:ℝ)/2048) * (N * exp (-(1-log 2)*a)) ≤ N := by
    rw [mul_left_comm, ← exp_add]
    apply mul_le_of_le_one_right (Nat.cast_nonneg _)
    rw [exp_le_one_iff]
    nlinarith only [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) a),
      Nat.cast_nonneg (α := ℝ) a]
  have hsecond : exp ((a:ℝ)/2048) * (completions a * (N / (2:ℝ)^a)) ≤ N := by
    have he : exp ((a:ℝ)/2048) * completions a ≤ 2^a := by
      apply (mul_le_mul_of_nonneg_left (comp_upper a) (exp_pos _).le).trans
      rw [← exp_add, ← exp_log (show 0 < (2:ℝ)^a by positivity), log_pow,exp_le_exp]
      linarith [Nat.cast_nonneg (α := ℝ) a]
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ N/(2:ℝ)^a)).trans_eq
    field_simp
  rw [mul_add]
  linarith only [hfirst,hsecond]

theorem slack (hk : 1 ≤ K) {T : ℝ} (hT : T ≤ (N:ℝ) * log 2 * (smallRate K * M)) :
    T + exp ((S.a:ℝ)/2048) * (N * exp (-(1-log 2)*S.a) + completions S.a * (N / (2:ℝ)^S.a)) ≤
    ((S.y:ℝ)-S.z)*(S.a/2048:ℝ) := by
  have hq := q_pos K
  have hr : 0 ≤ smallRate K * M := by unfold smallRate; positivity
  have ht : T ≤ (N:ℝ)*(smallRate K*M) := hT.trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) log_two_le) hr)
  calc
    _ ≤ N * (smallRate K * M + 2) := by linarith only [ht,failed_masks S.a N]
    _ ≤ N * ((S.a:ℝ)/(65536*q K)) := mul_le_mul_of_nonneg_left (S.tiny hk) (Nat.cast_nonneg _)
    _ = ((N:ℝ)/(32*q K)) * (S.a/2048:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right S.gap (by positivity)

end Entropy.Sizes
open Entropy
namespace CutLaw
variable {K : ℝ} {m w : ℕ} {L : Lists m (segments K) w} {s : Scale}
  {E : Finset (Input m)} {V : Finset (Finset (Fin (segments K)))}

theorem profile (W : CutLaw (K := K) L s E V) (hk : 1 ≤ K) (hr : s.H = cap K)
    (hm : (2:ℝ)^(32*cap K) ≤ s.p*m) (p : Partition (segments K)) (hf : p.Full (depth K))
    (hroot : p.leaves = univ) (hv : p.leaves ∈ V)
    (G : Finset (Law.Pair m)) (hg : G.Nonempty) (hsub : G ⊆ W.μ.X ×ˢ W.μ.live)
    (hdense : W.μ.X.card*W.μ.live.card ≤ 2*G.card)
    (hreg : ∀ a ∈ G, W.μ.Regular a p (depth K) (D K)) :
    ∃ S : Sizes K W.μ.live.card W.μ.X.card, ∃ U : Profile L s E K,
      U.μ = W.μ ∧ U.a = S.a ∧ U.b = S.b ∧ U.c = S.c ∧ U.d = completions S.a ∧
        U.anchors = S.z := by
  have hpm : 0 < s.p*m := lt_of_lt_of_le (by positivity) hm
  have hlive := W.lo
  have hsize : q K^32 ≤ 2*(W.μ.live.card:ℝ) := by
    rw [q_pow]; linarith only [hm,hlive]
  have hdef := W.deficiency
  rw [W.μ.entropy_eq W.nonempty] at hdef
  obtain ⟨S⟩ := size_choices hk hsize (card_pos.mpr W.nonempty) hdef
  have hq := q_pos K
  have hq' := q_min hk
  refine ⟨S, {
    μ := W.μ
    live_pos := Nat.cast_pos.mp ((show 0 < s.p*m/2 by positivity).trans_le hlive)
    p := p, full := hf, root := hroot
    G := G, nonempty := hg, sub := hsub, dense := hdense, regular := hreg
    good := W.good, marked := W.marked, outside := W.outside
    a := S.a, b := S.b, c := S.c, d := completions S.a
    ℓ := S.ℓ, anchors := S.z, eligible := S.y
    t := S.a/2048, tpos := S.positive
    live := S.live
    fair_size := ?_
    enough := S.enough hk W.bad
    red := ?_
    entropy := ?_
    margins := S.margins
    lower := ?_
    order := S.order
    upper := (Nat.cast_le.mpr S.upper).trans W.hi
    ratio := by rw [hr]; exact S.ratio },rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rw [exp_neg,exp_nat_mul,exp_log (by norm_num)]
    exact S.fair
  · intro R hR x hx
    rw [inter_biUnion]
    have h : ((R.biUnion fun i => W.μ.live ∩ L.touched x i).card:ℝ) ≤
        D K * (8 * unitCost K W.μ.live.card) := by
      refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
      rw [Nat.cast_sum]
      refine (sum_le_sum (fun i _ => W.width x hx i)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hR) (by unfold unitCost; positivity)
    apply Nat.le_of_lt_succ
    rw [← Nat.cast_lt (α := ℝ),Nat.cast_add,Nat.cast_succ]
    exact (add_le_add_right h _).trans_lt S.red
  · intro R hR
    have ht := W.tc _ (groups_mem V hv hR)
    rw [hroot] at ht
    rw [W.μ.total_eq W.nonempty]
    exact S.slack hk (mul_le_mul_of_nonneg_left ht (by positivity))
  · rw [hr, show exp (-(3 * (cap K:ℝ) * log 2)) = (q K^3)⁻¹ by
      rw [exp_neg, ← exp_log (show 0 < q K^3 by positivity), log_pow, q_log]
      push_cast
      rw [mul_assoc]]
    rw [mul_assoc, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    have h : 64*q K^2 ≤ q K^3 := by rw [pow_succ' _ 2]; gcongr; linarith
    linarith only [hlive,S.low,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) S.a)]

#print axioms profile
end CutLaw

/-- A graph-to-list reduction that does not use soundness or a
number-theoretic promise. The length `t` is the chosen witness length,
not an assumption that all branches halt by `T`. -/
theorem Program.rectangle_from_lists {m N T : ℕ} {K : ℝ} (P : Program m N)
    (ht : (T:ℝ) ≤ K*m) (hne : (P.accepted T).Nonempty)
    (hcost : P.cost T < (m:ℝ) / tower K) (lists : ListEstimate m K) :
    ∃ s : Scale, InRange K s ∧ ∀ E : Finset (Input m),
      (E.card:ℝ) ≤ (2:ℝ)^m * exp (-(s.rate*m*log 2)) →
      ∃ z A B, z ∉ E ∧ s.Admissible A B ∧ ProductAt P T A B z := by
  have hr : 0 < segments K := by unfold segments; positivity
  have hw : T ≤ segments K * width K m := by
    have h := (div_le_iff₀ (show (0:ℝ) < segments K by positivity)).mp (Nat.le_ceil (K*m / segments K))
    change K*m ≤ (width K m:ℝ)*segments K at h
    rw [mul_comm (width K m:ℝ)] at h
    exact_mod_cast ht.trans h
  obtain ⟨t,v,H,ht',hsrc,hsink,hfit,hcount⟩ := P.common_cut hr hw hne
  obtain ⟨hh,hsmall⟩ := P.fiber_deficiency ht hne hcost hcount
  obtain ⟨L,hL,paths⟩ := Program.decision_lists H hfit
  subst H
  obtain ⟨s,hs,h⟩ := lists L hh hsmall
  refine ⟨s,hs,?_⟩
  intro E he
  obtain ⟨C⟩ := h E he
  exact C.rectangle paths hsrc hsink ht'
end GrowingBudget
