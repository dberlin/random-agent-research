import RegularOwners
import RegularMerge

/-! Union of merge failures for a binary partition. We bucket by the sum
of the two scores, so even charging every ordered pair of nodes fits the
budget. The masking and score decisions refer to the realized cell. -/
noncomputable section
namespace GrowingBudget
open Finset Real Law.Noise
open scoped Classical

private def event {α : Type} (X : Finset α) (F : α → Prop) := X.filter F

private theorem mem_event {α : Type} {X : Finset α} {P : α → Prop} {a : α} :
    a ∈ event X P ↔ a ∈ X ∧ P a := mem_filter

private theorem union_budget {α β : Type} (X : Finset α) (T : Finset β)
    (F : β → α → Prop) (B : ℝ) (bound : ∀ i ∈ T, ((event X (F i)).card:ℝ) ≤ B) :
    ((event X fun a => ∃ i ∈ T, F i a).card:ℝ) ≤ (T.card:ℝ)*B := by
  have sub : (event X fun a => ∃ i ∈ T, F i a) ⊆ T.biUnion (fun i => event X (F i)) := by
    intro a ha
    obtain ⟨hx,i,hi,h⟩ := mem_event.mp ha
    exact mem_biUnion.mpr ⟨i,hi,mem_event.mpr ⟨hx,h⟩⟩
  have h := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card sub).trans card_biUnion_le)
  rw [Nat.cast_sum] at h
  exact h.trans ((sum_le_sum bound).trans_eq (by rw [sum_const,nsmul_eq_mul]))

private def masks (r t : ℕ) := univ.filter fun R : Finset (Fin r) => R.card = t

namespace Law
variable {m r w : ℕ} {L : Lists m r w} (μ : Law L)

private theorem failure_indices (p : Partition r) (H s d : ℕ) (a : Pair m)
    (bad : ¬p.Merges (μ.score H a) (16*s) d) :
    ∃ z ∈ p.nodes ×ˢ p.nodes, ∃ t ∈ range (d+1), ∃ R ∈ masks r t, ∃ n ∈ range H,
      fails μ (z.1 \ R) (z.2 \ R) H n (8*s*(t+1)) a := by
  induction p with
  | single i => exact False.elim (bad trivial)
  | join l u il iu =>
    have subl : l.nodes ⊆ (Partition.join l u).nodes :=
      fun _ h => mem_insert_of_mem (mem_union_left _ h)
    have subu : u.nodes ⊆ (Partition.join l u).nodes :=
      fun _ h => mem_insert_of_mem (mem_union_right _ h)
    unfold Partition.Merges at bad
    rcases not_and_or.mp bad with h|h
    · obtain ⟨z,hz,hf⟩ := il h
      exact ⟨z, product_subset_product subl subl hz, hf⟩
    rcases not_and_or.mp h with h|h
    · obtain ⟨z,hz,hf⟩ := iu h
      exact ⟨z, product_subset_product subu subu hz, hf⟩
    push Not at h
    obtain ⟨R,hR,hd,h⟩ := h
    let I := l.leaves \ R
    let J := u.leaves \ R
    let n := μ.score H a I + μ.score H a J
    have e : (l.leaves ∪ u.leaves) \ R = I ∪ J := by
      ext; simp only [I,J,mem_sdiff,mem_union]; tauto
    rw [e,show 16*s*(R.card+1) = 2*(8*s*(R.card+1)) by ring] at h
    have nh : n < H := (Nat.le_add_right _ _).trans_lt (h.trans_le (score_cap μ _ H a))
    exact ⟨(l.leaves,u.leaves),mem_product.mpr ⟨subl l.root_mem,subu u.root_mem⟩,
      R.card, mem_range.mpr (by omega), R, mem_filter.mpr ⟨mem_univ _,rfl⟩,
      n, mem_range.mpr nh, rfl, h⟩
end Law

namespace CutLaw
variable {m w : ℕ} {K : ℝ} {L : Lists m (segments K) w} {s : Scale}
  {E : Finset (Input m)} {p : Partition (segments K)} (W : CutLaw (K:=K) L s E p.nodes)

private lemma correlation_bound {U : Finset (Fin (segments K))} (hu : U ∈ p.nodes)
    {R : Finset (Fin (segments K))} (hr : R.card ≤ D K) :
    W.μ.totalCorrelation (univ \ (U \ R)) ≤
      W.μ.X.card * ((W.μ.live.card:ℝ) / 2^cap K) := by
  rw [W.μ.total_eq W.nonempty, show univ \ (univ \ (U \ R)) = U \ R by ext; simp]
  have t := W.tc _ (groups_mem _ hu hr)
  have hp : 0 ≤ (W.μ.X.card:ℝ)*log 2 := by positivity
  refine (mul_le_mul_of_nonneg_left t hp).trans ?_
  unfold smallRate
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_of_le_one_left (by positivity) log_two_le).trans ?_
  rw [div_mul_eq_mul_div, one_mul]
  gcongr
  · norm_num
  · omega

private theorem one_bucket (hk : 1 ≤ K) {U V : Finset (Fin (segments K))}
    (hu : U ∈ p.nodes) (hv : V ∈ p.nodes) {t : ℕ} (ht : t ∈ range (D K+1))
    {R : Finset (Fin (segments K))} (hr : R ∈ masks (segments K) t) (n : ℕ) :
    ((event W.μ.pairs (fails W.μ (U \ R) (V \ R) (cap K) n (8*depth K*(t+1)))).card:ℝ) ≤
      (W.μ.X.card:ℝ) * W.μ.live.card * 20 / 2^(8*depth K*(t+1)) := by
  have hd := depth_four hk
  by_cases h : n+2*(8*depth K*(t+1)) < cap K
  · have hr' : R.card ≤ D K := (mem_filter.mp hr).2.le.trans (Nat.le_of_lt_succ (mem_range.mp ht))
    exact bucket W.μ _ _ (by positivity) h (W.correlation_bound hu hr') (W.correlation_bound hv hr')
  · have none : ∀ a, ¬fails W.μ (U \ R) (V \ R) (cap K) n (8*depth K*(t+1)) a :=
      fun a hf => h (hf.2.trans_le (score_cap W.μ _ _ a))
    unfold event
    rw [filter_eq_empty_iff.mpr (fun a _ => none a),card_empty,Nat.cast_zero]
    positivity

/-- The extra cost for t deletions is absorbed by the t-dependent tail. -/
private theorem masks_price (hk : 1 ≤ K) (t : ℕ) :
    ((masks (segments K) t).card:ℝ) * (segments K : ℝ)^8 ≤ 2^(8*depth K*(t+1)) := by
  have h := Law.mask_count (masks (segments K) t) t (fun _ h => (mem_filter.mp h).2.le)
  have d := depth_four hk
  have b : segments K + 1 ≤ 2^(8*depth K) := by
    calc
      _ ≤ 2^(depth K+1) := by
        unfold segments
        rw [pow_succ]
        have : 0 < 2^depth K := by positivity
        omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have n : (masks (segments K) t).card * (segments K)^8 ≤ 2^(8*depth K*(t+1)) := by
    refine (Nat.mul_le_mul_right _ (h.trans (Nat.pow_le_pow_left b t))).trans_eq ?_
    rw [pow_mul (2:ℕ) (8*depth K), pow_succ _ t]
    congr 1
    unfold segments
    rw [← pow_mul, mul_comm]
  exact_mod_cast n

private theorem pair_budget (hk : 1 ≤ K) {U V : Finset (Fin (segments K))}
    (hu : U ∈ p.nodes) (hv : V ∈ p.nodes) :
    ((event W.μ.pairs fun a => ∃ t ∈ range (D K+1), ∃ R ∈ masks (segments K) t,
      ∃ n ∈ range (cap K), fails W.μ (U \ R) (V \ R) (cap K) n (8*depth K*(t+1)) a).card:ℝ) ≤
      (D K+1:ℕ) * ((cap K:ℝ) * (W.μ.X.card * (W.μ.live.card:ℝ) * 20) / (segments K:ℝ)^8) := by
  have sp : 0 < (segments K:ℝ) := by unfold segments; positivity
  let B := W.μ.X.card * (W.μ.live.card:ℝ) * 20
  let f := fun t R n => fails W.μ (U \ R) (V \ R) (cap K) n (8*depth K*(t+1))
  let g := fun t R a => ∃ n ∈ range (cap K), f t R n a
  let j := fun t a => ∃ R ∈ masks (segments K) t, g t R a
  have inner (t) (ht : t ∈ range (D K+1)) (R) (hr : R ∈ masks (segments K) t) :
      ((event W.μ.pairs (g t R)).card:ℝ) ≤ (cap K:ℝ) * (B / 2^(8*depth K*(t+1))) := by
    have h := union_budget W.μ.pairs (range (cap K)) (f t R) (B / 2^(8*depth K*(t+1)))
      (fun n _ => W.one_bucket hk hu hv ht hr n)
    rw [card_range] at h
    exact h
  have outer (t) (ht : t ∈ range (D K+1)) :
      ((event W.μ.pairs (j t)).card:ℝ) ≤ (cap K:ℝ)*B / (segments K:ℝ)^8 := by
    refine (union_budget W.μ.pairs (masks (segments K) t) (g t) _ (inner t ht)).trans ?_
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right (masks_price hk t)
      (show 0 ≤ (cap K:ℝ)*B by unfold B; positivity)
    linarith only [h]
  have h := union_budget W.μ.pairs (range (D K+1)) j _ outer
  rw [card_range] at h
  exact h

/-- Fewer than one eighth of the pairs can violate any merge. -/
theorem merge_bound (hk : 1 ≤ K) (hf : p.Full (depth K)) :
    ((W.μ.pairs.filter (fun a => ¬p.Merges (W.μ.score (cap K) a) (16*depth K) (D K))).card:ℝ) ≤
      (W.μ.X.card:ℝ) * W.μ.live.card / 8 := by
  let P := fun (z : Finset (Fin (segments K)) × Finset (Fin (segments K))) (a : Law.Pair m) =>
    ∃ t ∈ range (D K+1), ∃ R ∈ masks (segments K) t, ∃ n ∈ range (cap K),
      fails W.μ (z.1 \ R) (z.2 \ R) (cap K) n (8*depth K*(t+1)) a
  have sub : (W.μ.pairs.filter fun a => ¬p.Merges (W.μ.score (cap K) a) (16*depth K) (D K)) ⊆
      (event W.μ.pairs fun a => ∃ z ∈ p.nodes ×ˢ p.nodes, P z a) := by
    intro a ha
    obtain ⟨hm,h⟩ := mem_filter.mp ha
    exact mem_event.mpr ⟨hm,W.μ.failure_indices p _ _ _ a h⟩
  refine (Nat.cast_le.mpr (card_le_card sub)).trans ((union_budget _ _ P _
    (fun z hz => W.pair_budget hk (mem_product.mp hz).1 (mem_product.mp hz).2)).trans ?_)
  let r := (segments K:ℝ)
  have rp : 0 < r := by unfold r segments; positivity
  have r16 : 16 ≤ r := by
    unfold r segments; push_cast
    exact (show (16:ℝ) ≤ 2^4 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (depth_four hk))
  have dr : ((D K+1:ℕ):ℝ) ≤ r := by
    have dp := deletion_large hk
    have hd : D K + 1 ≤ cap K := by
      unfold cap
      exact (show D K+1 ≤ 128 * D K by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))
    unfold r
    exact_mod_cast hd.trans (cap_le_segments hk)
  have cr : (cap K:ℝ) ≤ r := by unfold r; exact_mod_cast cap_le_segments hk
  have nr : (p.nodes.card:ℝ) ≤ 2*r := by unfold r; exact_mod_cast p.nodes_card hf
  rw [card_product, Nat.cast_mul]
  let N := (W.μ.X.card:ℝ)*W.μ.live.card
  have Np : 0 ≤ N := by unfold N; positivity
  calc
    _ ≤ (2*r)*(2*r)*(r*(r*(N*20)/r^8)) := by unfold N r at *; gcongr
    _ = N*80/r^4 := by field_simp; ring
    _ ≤ N/8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h : 640 ≤ r^4 := (by norm_num : (640:ℝ) ≤ 16^4).trans (pow_le_pow_left₀ (by norm_num) r16 _)
      linarith only [mul_le_mul_of_nonneg_left h Np]

/-- The complete regularity conclusion, with all scores and owner events
computed from the same uniform marked law. -/
theorem regular_pairs (hk : 1 ≤ K) (hm : 0 < m) (hf : p.Full (depth K)) (hr : p.leaves = univ) :
    ∃ G : Finset (Law.Pair m), G.Nonempty ∧ G ⊆ W.μ.X ×ˢ W.μ.live ∧
      W.μ.X.card*W.μ.live.card ≤ 2*G.card ∧ ∀ a ∈ G, W.μ.Regular a p (depth K) (D K) := by
  let ok := fun a => W.μ.owner a ∅ = false ∧ (p.mask (W.μ.owner a)).card ≤ D K ∧
      p.count (W.μ.owner a) ≤ D K * (depth K + 1)
  let M := fun a => p.Merges (W.μ.score (cap K) a) (16*depth K) (D K)
  let G := W.μ.pairs.filter fun a => ok a ∧ M a
  have cover : W.μ.pairs ⊆ G ∪ ((W.μ.pairs.filter fun a => ¬ok a) ∪ (W.μ.pairs.filter fun a => ¬M a)) := by
    intro a ha
    simp only [mem_union, G, mem_filter, ha, true_and]; tauto
  have count := (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_union_le _ _) _))
  have hbad : ((W.μ.pairs.filter fun a => ¬ok a).card:ℝ) ≤ (W.μ.X.card:ℝ)*W.μ.live.card/4 := by
    have e : ((W.μ.pairs.filter fun a => ¬ok a).card:ℝ) =
        ∑ a ∈ W.μ.pairs, if ok a then (0:ℝ) else 1 := by
      rw [← sum_boole]; apply sum_congr rfl; intro a _; simp [ite_not]
    rw [e]; exact W.owner_bound hk hf hr
  have hmer : ((W.μ.pairs.filter fun a => ¬M a).card:ℝ) ≤ (W.μ.X.card:ℝ)*W.μ.live.card/8 := W.merge_bound hk hf
  have total : W.μ.pairs.card = W.μ.X.card*W.μ.live.card := card_product _ _
  rw [total] at count
  have h := Nat.cast_le (α:=ℝ) |>.mpr count
  push_cast at h
  have dense : W.μ.X.card*W.μ.live.card ≤ 2*G.card := by
    exact_mod_cast (show (W.μ.X.card:ℝ)*W.μ.live.card ≤ 2*G.card by
      linarith only [h,hbad,hmer,Nat.cast_nonneg (α:=ℝ) G.card])
  have lpos : 0 < W.μ.live.card := Nat.cast_pos (α:=ℝ) |>.mp
    ((show 0 < s.p*m/2 by have := s.pos; positivity).trans_le W.lo)
  have all := Nat.mul_pos (card_pos.mpr W.nonempty) lpos
  refine ⟨G,card_pos.mp (by omega),filter_subset _ _,dense,?_⟩
  intro a ha
  obtain ⟨⟨he,hl,ho⟩,hm⟩ := (mem_filter.mp ha).2
  exact ⟨he,hl,ho,hm⟩

#print axioms merge_bound
#print axioms regular_pairs
end CutLaw
end GrowingBudget
