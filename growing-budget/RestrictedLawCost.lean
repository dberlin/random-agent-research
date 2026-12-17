import RestrictedLawSample
import RestrictedLawFiber
import RestrictedLawSize

noncomputable section
namespace GrowingBudget.Restrict
open Finset Real RestrictionEnvelope
open scoped Classical
variable {m r w : ℕ} {K : ℝ}

def flag (L : Lists m r w) (E : Finset (Input m)) (u : ℕ) (F : Finset (Fin m)) (x : Input m) :=
  (if x ∈ E then (1:ℝ) else 0) +
    ∑ i : Fin r, if (F ∩ L.touched x i).card ≤ u then (0:ℝ) else 1

lemma flag_ge (L : Lists m r w) (E : Finset (Input m)) (u : ℕ) (F : Finset (Fin m)) (x : Input m) :
    (if x ∈ E then (1:ℝ) else 0) ≤ flag L E u F x := by
  apply le_add_of_nonneg_right
  exact sum_nonneg fun _ _ => ite_nonneg le_rfl zero_le_one

lemma flag_nn (L : Lists m r w) (E : Finset (Input m)) (u : ℕ) (F : Finset (Fin m)) (x : Input m) :
    0 ≤ flag L E u F x := (ite_nonneg zero_le_one le_rfl).trans (flag_ge L E u F x)

lemma flag_width (L : Lists m r w) (E : Finset (Input m)) (u : ℕ) (F : Finset (Fin m)) (x : Input m)
    (i : Fin r) : (if (F ∩ L.touched x i).card ≤ u then (0:ℝ) else 1) ≤ flag L E u F x := by
  refine le_trans ?_ (le_add_of_nonneg_left (ite_nonneg zero_le_one le_rfl))
  exact single_le_sum (f := fun i => if (F ∩ L.touched x i).card ≤ u then (0:ℝ) else 1)
    (fun _ _ => ite_nonneg le_rfl zero_le_one) (mem_univ i)

def bad {L : Lists m r w} (E : Finset (Input m)) (u : ℕ) (μ : Law L) :=
  avg μ.X (flag L E u μ.live)

lemma bad_nn {L : Lists m r w} (E : Finset (Input m)) (u : ℕ) (μ : Law L) :
    0 ≤ bad E u μ :=
  div_nonneg (sum_nonneg (fun _ _ => flag_nn ..)) (by positivity)

lemma avg_sample {α ι : Type} [DecidableEq ι] (S : Finset α) (p : ℝ) (l : List ι)
    (f : Finset ι → α → ℝ) : sample p l (fun F => avg S (f F)) =
      avg S (fun x => sample p l (fun F => f F x)) := by
  unfold avg; rw [sample_div,sample_sum]

lemma bad_estimate (L : Lists m r w) (hne : L.domain.Nonempty) (s : Scale)
    (E : Finset (Input m)) {a : ℝ} (ha : 0 < a) (hw : s.p*w ≤ 2*a) :
    sample s.p univ.toList (fun F => avg L.domain (fun x => bad E ⌊4*a⌋₊ (restrict L F x))) ≤
      E.card/(L.domain.card:ℝ) + r*(1/a) := by
  change sample s.p univ.toList (fun F => avg L.domain (fun x =>
    avg (part L.domain (outside F) x) (flag L E ⌊4*a⌋₊ F))) ≤ _
  simp only [avg_split]
  rw [avg_sample]
  have pt (x : Input m) (hx : x ∈ L.domain) :
      sample s.p univ.toList (fun F => flag L E ⌊4*a⌋₊ F x) ≤
        (if x ∈ E then (1:ℝ) else 0) + r*(1/a) := by
    unfold flag
    rw [sample_add,sample_const,sample_sum]
    apply add_le_add le_rfl
    refine (sum_le_sum (g := fun _ => 1/a) ?_).trans (by simp)
    intro i _
    apply width_tail s.pos.le s.le_one _ ha
    apply le_trans _ hw
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (L.width _ (L.first_spec hx i).1 i)) s.pos.le
  apply (avg_mono L.domain pt).trans
  rw [avg_add,avg_const L.domain hne]
  apply add_le_add _ le_rfl
  unfold avg
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (fun _ h => (mem_filter.mp h).2)))
    (by positivity)

lemma tc_estimate (L : Lists m r w) (s : Scale) (G : Finset (Finset (Fin r))) (hm : 0 < m)
    {c : ℝ} (hc : (∑ I : ↥G, liveCorrelation (uniform L.domain) (fun x => x.val)
        (fun x => code L I.val x.val) s.p) ≤ c) :
    sample s.p univ.toList (fun F => avg L.domain (fun x => ∑ I : ↥G, (restrict L F x).tc I.val))
      ≤ c * (s.p*m) := by
  simp only [avg_sum,tc_split]
  rw [sample_sum]
  unfold liveCorrelation at hc
  simp only [Fintype.card_fin,div_eq_mul_inv,← sum_mul] at hc
  have h := (div_le_iff₀ (mul_pos s.pos (show (0:ℝ) < m by positivity))).mp
    (by rw [div_eq_mul_inv]; exact hc :
      (∑ I : ↥G, (sample s.p univ.toList
        (liveMarginals (uniform L.domain) (fun x => x.val) (fun x => code L I.val x.val)) -
        sample s.p univ.toList
        (residualEntropy (uniform L.domain) (fun x => x.val) (fun x => code L I.val x.val)))) /
        (s.p*m) ≤ c)
  simpa only [sample_sub] using h

/-- All four bad events are charged on the same pair (mask, exterior).
The first term is a variance penalty, not an assumption on the live size. -/
def charge {L : Lists m r w} (n : ℝ) (G : Finset (Finset (Fin r))) (E : Finset (Input m)) (u : ℕ)
    (μ : Law L) :=
  ((μ.live.card:ℝ)-n)^2/n + loss μ + (∑ I : ↥G, μ.tc I.val) + n * bad E u μ

lemma variance_estimate (s : Scale) (hm : 0 < m) :
    sample s.p (univ : Finset (Fin m)).toList
      (fun F => ((F.card:ℝ)-s.p*m)^2 / (s.p*m)) ≤ 1 := by
  have h := variance_bound s.pos.le s.le_one (univ : Finset (Fin m))
  simp only [inter_univ,card_univ,Fintype.card_fin] at h
  rw [sample_div,div_le_one (mul_pos s.pos (by positivity))]; exact h

lemma exists_charge (hk : 1 ≤ K) (hm : 0 < m) (L : Lists m (segments K) (width K m))
    (hne : L.domain.Nonempty) (G : Finset (Finset (Fin (segments K)))) (s : Scale)
    (hc : (∑ I : ↥G, liveCorrelation (uniform L.domain) (fun x => x.val)
      (fun x => code L I.val x.val) s.p) ≤ 4/2^(11*cap K))
    (size : (2:ℝ)^(32*cap K) ≤ s.p*m)
    (deficit : log ((2:ℝ)^m / L.domain.card) ≤ s.p*m / (2:ℝ)^(16*cap K))
    (E : Finset (Input m)) (he : (E.card:ℝ) ≤ (L.domain.card:ℝ) / (2:ℝ)^(16*cap K)) :
    ∃ μ : Law L, μ.X.Nonempty ∧
      charge (s.p*m) G E ⌊4*base K (s.p*m)⌋₊ μ < smallRate K*(s.p*m)/2 := by
  let n := s.p*m
  let a := base K n
  let u := ⌊4*a⌋₊
  have hn : 0 < n := mul_pos s.pos (by positivity)
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) (base_large hk size)
  have lossBd : sample s.p univ.toList (fun F => avg L.domain (fun x => loss (restrict L F x))) ≤
      2*(n/2^(16*cap K)) := by
    apply (sample_mono s.pos.le s.le_one _ fun F _ => loss_avg L hne F).trans
    rw [sample_const,div_le_iff₀ (by positivity : 0 < log 2)]
    apply deficit.trans
    change n/2^(16*cap K) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left half_le_log_two (show 0 ≤ n/2^(16*cap K) by positivity)]
  have failBd : sample s.p univ.toList (fun F => avg L.domain (fun x => bad E u (restrict L F x))) ≤
      1/2^(16*cap K) + segments K*(1/a) := by
    apply (bad_estimate L hne s E ha (width_estimate hk size)).trans
    apply add_le_add _ le_rfl
    have hN : 0 < (L.domain.card:ℝ) := by exact_mod_cast card_pos.mpr hne
    rw [div_le_iff₀ hN,div_mul_eq_mul_div,one_mul]; exact he
  let f := fun F x => charge n G E u (restrict L F x)
  have bd : sample s.p univ.toList (fun F => avg L.domain (f F)) < smallRate K*n/2 := by
    apply lt_of_le_of_lt _ (total_cost_lt hk size)
    unfold f charge
    simp only [avg_add,avg_mul]
    change sample s.p univ.toList (fun F => avg L.domain (fun _ => ((F.card:ℝ)-n)^2/n) +
      avg L.domain (fun x => loss (restrict L F x)) +
      avg L.domain (fun x => ∑ I : ↥G, (restrict L F x).tc I.val) +
      n * avg L.domain (fun x => bad E u (restrict L F x))) ≤ _
    simp only [avg_const _ hne,sample_add,sample_mul]
    exact add_le_add (add_le_add (add_le_add (variance_estimate s hm) lossBd)
      (tc_estimate L s G hm hc)) (mul_le_mul_of_nonneg_left failBd hn.le)
  obtain ⟨F,hF⟩ := exists_sample_lt s.pos.le s.le_one bd
  obtain ⟨x,hx,h⟩ := exists_avg_lt _ hne hF
  exact ⟨restrict L F x,part_ne _ _ hx,h⟩

#print axioms exists_charge
end GrowingBudget.Restrict
