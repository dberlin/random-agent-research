module
public import BitCharge
public import AdaptiveExtraction

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.SieveModel
open Real Finset GrowingBudget AdaptiveDivisorBounds Filter
open scoped Classical
variable {m k h w T : ℕ} {Q U : Finset ℕ}

set_option maxHeartbeats 800000 in
lemma Band.contradiction (b : Band m k h Q U) (P : BP m w) (ht : T+2*m ≤ k*m)
    (hm : (k:ℝ)^2 ≤ m*(q k)^(4*k^2)) (hw : log w * (k:ℝ)^2 ≤ m*(q k)^(4*k^2)/2^32)
    (hs : ∀ x ∈ P.accepted T, Squarefree (number x) → (number x).minFac ∉ Q)
    (hmark : (marks m (1024*window m k h)).card ≤
      2*((marks m (1024*window m k h)) ∩ P.accepted T).card) : False := by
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
  have hh := charge H R (fun x => F (value x)) (payment m k h Q U) ((G U)^2/4096) (lossRate m k)
    (by positivity) (exp_pos _).le Band.payment_pos over (by
      intro S hS good
      obtain ⟨A,B,z,V,D,hd,ha,hb,hc,he',hv,hd',eq⟩ := (prop S hS).2
      rw [eq] at good ⊢
      obtain ⟨x,hx,hx'⟩ := good
      exact region_bound ⟨hd,ha,hb,hc,he'⟩ z V D hv hd' ⟨x,hx,(mem_sdiff.mp hx').2⟩)
    (by
      intro S hS x hx
      apply le_trans _ (b.pay x (hs x ((prop S hS).1 hx)))
      by_cases hin : x ∈ H
      · rw [ite_eq_left hin,ite_eq_left (show x ∈ M from (mem_inter.mp (mem_sdiff.mp hin).1).1)]
      rw [ite_eq_right hin];split <;> positivity)
  simp only [Input,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at hh
  have h4 : (H.card:ℝ) ≤ 2*(H ∩ R.biUnion id).card := by exact_mod_cast hr
  have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (G U))
  have h6 := mul_le_mul_of_nonneg_right h2 gp.le
  have h7 := mul_le_mul_of_nonneg_left b.slack.1 (show 0 ≤ (2:ℝ)^m by positivity)
  have h8 := mul_le_mul_of_nonneg_left hg (show 0 ≤ (2:ℝ)^m by positivity)
  linarith only [h5,h6,h7,h8,b.total_payment,hh,show 0 < (2:ℝ)^m by positivity]

lemma select_band {a : ZMod 4} (ha : IsUnit a) : ∀ᶠ m : ℕ in atTop,
    ∀ {k h}, Valid m k h → ∃ Q U, Band m k h Q U ∧ ∀ p ∈ Q, (p:ZMod 4) = a := by
  obtain ⟨D,hD⟩ := eventually_atTop.1 (class_density ha)
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually (eventually_ge_atTop (D:ℝ))] with m hm
  change (D:ℝ) ≤ log m at hm
  intro k h v
  let d := window m k h
  have hd : D ≤ d := by exact_mod_cast (show (D:ℝ) ≤ d by unfold d;linarith [v.large,v.window_bounds.1])
  have h5 : 5 ≤ d := by exact_mod_cast (show (5:ℝ) ≤ d by unfold d;linarith [v.large,v.window_bounds.1])
  have ht (p) (hp : p ∈ classPrimes a d) : 32 ≤ p :=
    (show 2^5 ≤ 2^d from Nat.pow_le_pow_right (by decide) h5).trans (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  obtain ⟨Q,hq,h1,h2⟩ := thin ht (hD d hd)
  have sub : Q ⊆ primes (1024*d) := by
    intro p hp
    have e := hq hp
    exact mem_erase.mpr ⟨by have := ht _ e;omega,Nat.mem_primesLE.mpr
      ⟨(mem_Ioc.mp (mem_filter.mp e).1).2,(mem_filter.mp e).2.1⟩⟩
  refine ⟨Q,primes (1024*d) \ Q,⟨v,?_,disjoint_left.mpr (fun _ hp h => (mem_sdiff.mp h).2 hp),?_,h1,h2⟩,
    fun p hp => (mem_filter.mp (hq hp)).2.2⟩
  · exact union_sdiff_of_subset sub
  · intro p hp; exact (mem_Ioc.mp (mem_filter.mp (hq hp)).1).1

#print axioms Band.contradiction
#print axioms select_band
end LeastPrimeBitBounds.SieveModel
