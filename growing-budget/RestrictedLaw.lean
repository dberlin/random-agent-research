import RestrictedLawCost

/-! Fixed restriction of a marked common-cut family. Independent masks and
uniform exterior fibres are used only in proving existence; a single
nonempty fibre meets every bound, including those for the selected terms. -/
noncomputable section
namespace GrowingBudget
open Finset Real RestrictionEnvelope
open scoped Classical
variable {m r w : ℕ} {K : ℝ}
namespace Restrict

lemma live_card (L : Lists m r w) (F : Finset (Fin m)) (i : Fin r) (x : Input m) :
    (L.liveSupport F i (L.first x i)).card = (F ∩ L.touched x i).card := by
  apply card_bij (fun a _ => a.val)
  · exact fun a ha => mem_inter.mpr ⟨a.property,(mem_filter.mp ha).2⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · exact fun y hy => ⟨⟨y,(mem_inter.mp hy).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hy).2⟩,rfl⟩

lemma selected_tail {L : Lists m r w} (μ : Law L) (E : Finset (Input m)) (u : ℕ)
    (i : Fin r) :
    (∑ x : ↥μ.X, if (L.liveSupport μ.live i (L.first x.val i)).card ≤ u then 0 else μ.prob x)
      ≤ bad E u μ := by
  unfold bad
  rw [← uniform_avg]
  apply sum_le_sum
  intro x _
  have h := mul_le_mul_of_nonneg_left (flag_width L E u μ.live x.val i)
    (show 0 ≤ uniform μ.X x by unfold uniform; positivity)
  rw [live_card]
  split_ifs at * <;> simpa only [mul_zero,mul_one] using h

lemma selected_cost {L : Lists m (segments K) w} (μ : Law L) (hne : μ.X.Nonempty)
    (hk : 1 ≤ K) {E : Finset (Input m)} {u : ℕ}
    (lossBound : loss μ ≤ smallRate K * μ.live.card) (badBound : bad E u μ ≤ smallRate K)
    (hl : 1 ≤ unitCost K μ.live.card) (hu : (u:ℝ) ≤ 8*unitCost K μ.live.card) (i : Fin (segments K)) :
    entropy μ.prob (fun x => L.first x.val i) ≤ 35*unitCost K μ.live.card := by
  obtain ⟨z,hz⟩ := hne
  have e : smallRate K * μ.live.card ≤ unitCost K μ.live.card := rate_times hk _ (by positivity)
  apply L.segment_cost μ.live z μ.prob (fun x => x.val)
    (fun x => by unfold Law.prob; positivity) (uniform_sum _ ⟨z,hz⟩)
    (fun x => μ.marked x.property) (fun x => μ.fixed _ x.property _ hz) i u hl hu
    (lossBound.trans e)
  exact (mul_le_mul_of_nonneg_right ((selected_tail μ E u i).trans badBound)
    (Nat.cast_nonneg _)).trans e

lemma selected_good {L : Lists m r w} (μ : Law L) (hne : μ.X.Nonempty)
    (E : Finset (Input m)) (u : ℕ) :
    ∃ good ⊆ μ.X, Disjoint good E ∧ ((μ.X \ good).card:ℝ) ≤ bad E u μ * μ.X.card ∧
      ∀ x ∈ good, ∀ i, (μ.live ∩ L.touched x i).card ≤ u := by
  let f := flag L E u μ.live
  let good := μ.X.filter fun x => f x < 1
  refine ⟨good,filter_subset _ _,disjoint_left.mpr ?_,?_,?_⟩
  · intro x hx he
    have h := flag_ge L E u μ.live x
    rw [ite_eq_left he] at h
    exact (mem_filter.mp hx).2.not_ge h
  · have hc : (μ.X.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hne).ne'
    unfold bad avg
    rw [div_mul_cancel₀ _ hc]
    calc
      _ = ∑ _x ∈ μ.X \ good, (1:ℝ) := by simp
      _ ≤ ∑ x ∈ μ.X \ good, f x := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hm,hn⟩ := mem_sdiff.mp hx
        exact le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hm,h⟩))
      _ ≤ ∑ x ∈ μ.X, f x := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => flag_nn ..)
  · intro x hx i
    by_contra hn
    have h := flag_width L E u μ.live x i
    rw [ite_eq_right hn] at h
    exact (mem_filter.mp hx).2.not_ge h

lemma charge_bounds {n M ε d t b : ℝ} (hn : 0 < n) (hp : 0 < ε) (hu : ε ≤ 1/4)
    (hloss : 0 ≤ d) (htc : 0 ≤ t) (hb : 0 ≤ b)
    (h : (M-n)^2/n + d + t + n * b < ε*n/2) :
    n/2 ≤ M ∧ M ≤ 2*n ∧ d ≤ ε*M ∧ t ≤ ε*M ∧ b ≤ ε := by
  have hvar : 0 ≤ (M-n)^2/n := by positivity
  have hbad := mul_nonneg hn.le hb
  have var : (M-n)^2 ≤ n/4*n := by
    rw [← div_le_iff₀ hn]
    linarith only [h,hloss,htc,hbad,hn,mul_le_mul_of_nonneg_right hu hn.le]
  have lo : n/2 ≤ M := by
    by_contra! he
    have hsq : (n/2)^2 < (n-M)^2 := by gcongr; linarith
    nlinarith only [var,hsq]
  have hi : M ≤ 2*n := by
    by_contra! he
    have hsq : (n/2)^2 < (M-n)^2 := by gcongr; linarith
    nlinarith only [var,hsq]
  have hr : ε*n/2 ≤ ε*M := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left lo hp.le
  refine ⟨lo,hi,by linarith only [h,hvar,hbad,htc,hr],by linarith only [h,hvar,hloss,hbad,hr],?_⟩
  apply le_of_mul_le_mul_left _ hn
  linarith only [h,hvar,htc,hloss,mul_pos hp hn]

private lemma individual {α : Type} {G : Finset α} {f : α → ℝ} {c : ℝ}
    (h : ∀ i, 0 ≤ f i) (hs : (∑ i : ↥G, f i.val) ≤ c) : ∀ i ∈ G, f i ≤ c := by
  intro i hi
  have hle := single_le_sum (f := fun j : ↥G => f j.val) (fun j _ => h j.val)
    (mem_univ (⟨i,hi⟩ : ↥G))
  exact hle.trans hs

lemma from_charge_eq {L : Lists m (segments K) w} (hk : 1 ≤ K) {s : Scale}
    (size : (2:ℝ)^(32*cap K) ≤ s.p*m)
    (V : Finset (Finset (Fin (segments K)))) (E : Finset (Input m)) (μ : Law L)
    (hne : μ.X.Nonempty)
    (h : charge (s.p*m) (groups V (D K)) E ⌊4*base K (s.p*m)⌋₊ μ < smallRate K*(s.p*m)/2) :
    ∃ S : CutLaw (K := K) L s E V, S.μ = μ := by
  let n : ℝ := s.p*m
  let M : ℝ := μ.live.card
  let G := groups V (D K)
  let u := ⌊4*base K n⌋₊
  have hn : 0 < n := lt_of_lt_of_le (by positivity) size
  have hp := rate_pos K
  have htc : 0 ≤ ∑ I : ↥G, μ.tc I.val := sum_nonneg fun _ _ => tc_nonneg ..
  obtain ⟨lo,hi,lossBound,sumBound,badBound⟩ := charge_bounds (M := M) hn hp (rate_le hk)
    (loss_nonneg μ hne) htc (bad_nn E u μ) h
  have tcBound : ∀ I ∈ G, μ.tc I ≤ smallRate K*M :=
    individual (f := μ.tc) (G := G) (tc_nonneg μ) sumBound
  have scale : base K n ≤ 2*unitCost K μ.live.card := by
    change k K*n/segments K ≤ 2*(k K*M/segments K)
    rw [← mul_div_assoc,mul_left_comm (2:ℝ) (k K) M]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (show n ≤ 2*M by linarith only [lo]) (k_pos hk).le)
      (seg_pos K).le
  have baseLo : 1 ≤ unitCost K μ.live.card := by linarith only [scale,base_large hk size]
  have widthHi : (u:ℝ) ≤ 8*unitCost K μ.live.card := by
    have ha : 0 < base K n := lt_of_lt_of_le (by norm_num) (base_large hk size)
    exact (Nat.floor_le (show 0 ≤ 4*base K n by positivity)).trans (by linarith only [scale])
  obtain ⟨good,sub,out,hc,hw⟩ := selected_good μ hne E u
  refine ⟨⟨μ,hne,lo,?_,lossBound,tcBound,selected_cost μ hne hk lossBound badBound baseLo widthHi,
    good,sub,out,?_,?_⟩,rfl⟩
  · rw [mul_assoc]; exact hi
  · exact hc.trans (mul_le_mul_of_nonneg_right (by linarith only [badBound,hp]) (by positivity))
  · exact fun x hx i => (Nat.cast_le.mpr (hw _ hx i)).trans widthHi

lemma from_charge {L : Lists m (segments K) w} (hk : 1 ≤ K) {s : Scale}
    (size : (2:ℝ)^(32*cap K) ≤ s.p*m)
    (V : Finset (Finset (Fin (segments K)))) (E : Finset (Input m)) (μ : Law L)
    (hne : μ.X.Nonempty)
    (h : charge (s.p*m) (groups V (D K)) E ⌊4*base K (s.p*m)⌋₊ μ < smallRate K*(s.p*m)/2) :
    Nonempty (CutLaw (K := K) L s E V) := by
  obtain ⟨S,_⟩ := from_charge_eq hk size V E μ hne h
  exact ⟨S⟩

#print axioms from_charge_eq
#print axioms from_charge
end Restrict

/-- Lemma 3. A simultaneous rate from `Lists.group_scale` is fixed *before*
the choice of exception. For each sufficiently small exception, one
realized live set and one exterior fibre work for all segment groups. -/
theorem Lists.cut_law (hk : 1 ≤ K) (hm : 0 < m) (L : Lists m (segments K) (GrowingBudget.width K m))
    (hne : L.domain.Nonempty) (V : Finset (Finset (Fin (segments K))))
    (_hv : V.Nonempty) (_hV : V.card ≤ 2*segments K) (s : Scale) (_hr : InRange K s)
    (hc : (∑ I : ↥(groups V (D K)), liveCorrelation (fun _ : ↥L.domain => (L.domain.card:ℝ)⁻¹)
        (fun x => x.val) (fun x => fun i : Fin (segments K) =>
          if i ∈ I.val then some (L.first x.val i) else none) s.p) ≤ 4 / 2^(11*cap K))
    (size : (2:ℝ)^(32*cap K) ≤ s.p*m)
    (deficit : log ((2:ℝ)^m / L.domain.card) ≤ s.p*m / (2:ℝ)^(16*cap K))
    (E : Finset (Input m)) (he : (E.card:ℝ) ≤ (L.domain.card:ℝ) / (2:ℝ)^(16*cap K)) :
    Nonempty (CutLaw (K := K) L s E V) := by
  obtain ⟨μ,hne',hc'⟩ := Restrict.exists_charge hk hm L hne (groups V (D K)) s hc size deficit E he
  exact Restrict.from_charge hk size V E μ hne' hc'

/-- The scale is chosen without the exceptional set, from the marked
family and the deletion groups only. -/
theorem Lists.choose_cut_law (hk : 1 ≤ K) (hm : 0 < m)
    (L : Lists m (segments K) (GrowingBudget.width K m)) (hne : L.domain.Nonempty)
    (V : Finset (Finset (Fin (segments K)))) (hv : V.Nonempty) (hV : V.card ≤ 2*segments K)
    (size : ∀ s : Scale, InRange K s → (2:ℝ)^(32*cap K) ≤ s.p*m)
    (deficit : ∀ s : Scale, InRange K s →
      log ((2:ℝ)^m / L.domain.card) ≤ s.p*m / (2:ℝ)^(16*cap K)) :
    ∃ s : Scale, InRange K s ∧ ∀ E : Finset (Input m),
      (E.card:ℝ) ≤ (L.domain.card:ℝ) / (2:ℝ)^(16*cap K) → Nonempty (CutLaw (K := K) L s E V) := by
  obtain ⟨s,hr,hc⟩ := L.group_scale hm hk hne V hv hV
  exact ⟨s,hr,L.cut_law hk hm hne V hv hV s hr hc (size s hr) (deficit s hr)⟩

#print axioms Lists.choose_cut_law
#print axioms Lists.cut_law
end GrowingBudget
