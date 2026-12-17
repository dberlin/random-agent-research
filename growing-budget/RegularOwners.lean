import RegularNoise
import EntropyBridge
import EntropyGrowth

/-! Each owner permits coding a coordinate with weights 3/4 and 1/4
within its conditional cell. The product code gives the joint deficit
bound without any assumption of independence. -/
noncomputable section
namespace GrowingBudget
open Finset Real RestrictionEnvelope
open scoped Classical
namespace Law
variable {m r w : ℕ} {L : Lists m r w} (μ : Law L) (I : Finset (Fin r))

private def rareBit (z : Input m) (j : Fin m) : Bool :=
  decide (μ.freq I z j true ≤ μ.freq I z j false)

private lemma rare_freq (z : Input m) (j : Fin m) :
    μ.freq I z j (μ.rareBit I z j) = μ.minority (z,j) I := by
  rw [μ.minority_freq]
  unfold rareBit
  by_cases he : μ.freq I z j true ≤ μ.freq I z j false
  · simp [he]
  · simp [he, min_eq_right (le_of_not_ge he)]

private def vote (z : Input m) (j : Fin m) (b : Bool) : ℝ :=
  if μ.owner (z,j) I then (if b = μ.rareBit I z j then 1/4 else 3/4) else 1/2

private theorem vote_pos (z : Input m) (j : Fin m) (b : Bool) : 0 < μ.vote I z j b := by
  unfold vote; split_ifs <;> norm_num

private theorem vote_sum (z : Input m) (j : Fin m) : ∑ b, μ.vote I z j b = 1 := by
  rw [Fintype.sum_bool]
  cases h : μ.rareBit I z j <;> cases ho : μ.owner (z,j) I <;> norm_num [vote,h,ho]

private theorem vote_column {z : Input m} (hz : z ∈ μ.X) (j : Fin m) :
    (∑ x ∈ μ.cell z I, (μ.owner (x,j) I).toNat * (log 2/8)) ≤
      ∑ x ∈ μ.cell z I, (log 2 + log (μ.vote I z j (x j))) := by
  have same (x) (hx : x ∈ μ.cell z I) : μ.owner (x,j) I = μ.owner (z,j) I := by
    simp only [owner,minority,μ.cell_same hx]
  rw [sum_congr rfl (fun x hx => congrArg (fun b : Bool => (b.toNat:ℝ)*(log 2/8)) (same x hx)),
    sum_const,nsmul_eq_mul]
  by_cases h : μ.owner (z,j) I = true
  · let A := (μ.cell z I).filter fun x => x j = μ.rareBit I z j
    have e : (A.card:ℝ) ≤ 1/4 * (μ.cell z I).card := by
      have own : μ.minority (z,j) I ≤ 1/4 := by simpa [owner] using h
      rw [← μ.rare_freq I z j] at own
      exact (div_le_iff₀ (μ.cell_pos hz I)).mp own
    have l3 : 3 * log 2 ≤ 2 * log 3 := by
      have e := log_le_log (by norm_num : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3 ≤ 3^2)
      rw [log_pow,log_pow] at e
      exact_mod_cast e
    have cost (x : Input m) : log 2 + log (μ.vote I z j (x j)) =
        log 3 - log 2 - (if x j = μ.rareBit I z j then log 3 else 0) := by
      unfold vote
      rw [ite_eq_left h]
      split <;> rw [log_div (by norm_num) (by norm_num), show (4:ℝ) = 2^2 by norm_num,
        log_pow] <;> norm_num <;> ring
    rw [sum_congr rfl (fun x _ => cost x),sum_sub_distrib,← sum_filter,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,h]
    simp only [Bool.toNat_true, Nat.cast_one, one_mul]
    unfold A at e
    linarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ log 3 by positivity),
      mul_le_mul_of_nonneg_right l3 (Nat.cast_nonneg (α:=ℝ) (μ.cell z I).card)]
  · simp [vote, h, one_div, log_inv]

private theorem vote_mass {z : Input m} (hz : z ∈ μ.X) :
    ∑ x ∈ μ.cell z I, ∏ j ∈ μ.live, μ.vote I z j (x j) ≤ 1 := by
  let f := fun j b => if j ∈ μ.live then μ.vote I z j b else if z j = b then 1 else 0
  have nn (j b) : 0 ≤ f j b := by
    unfold f; split; exact (μ.vote_pos ..).le; split <;> norm_num
  have norm (j) : ∑ b, f j b = 1 := by
    by_cases hj : j ∈ μ.live
    · simpa only [f, ite_eq_left hj] using μ.vote_sum I z j
    · simp [f,hj]
  have e (x) (hx : x ∈ μ.cell z I) :
      (∏ j ∈ μ.live, μ.vote I z j (x j)) = ∏ j, f j (x j) := by
    rw [← prod_subset (subset_univ μ.live) (f := fun j => f j (x j)) (by
      intro j _ hj
      simp [f,hj,μ.fixed z hz x (mem_filter.mp hx).1 j hj])]
    exact prod_congr rfl (fun j hj => by simp [f,hj])
  rw [sum_congr rfl e]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun x _ _ => prod_nonneg (fun j _ => nn j (x j)))).trans_eq ?_
  rw [← Fintype.prod_sum f]
  exact prod_eq_one fun _ _ => norm _

private theorem cell_owner_bound {z : Input m} (hz : z ∈ μ.X) :
    (∑ x ∈ μ.cell z I, ((∑ j ∈ μ.live, (μ.owner (x,j) I).toNat * (log 2/8)) -
      μ.live.card * log 2 + log (μ.cell x I).card)) ≤ 0 := by
  let C := μ.cell z I
  have cp := μ.cell_pos hz I
  have column := sum_le_sum (s:=μ.live) (fun j _ => μ.vote_column I hz j)
  rw [sum_comm,sum_comm (s:=μ.live)] at column
  have e (x) (hx : x ∈ C) : log (μ.cell x I).card = log C.card := by
    unfold C; rw [μ.cell_same hx]
  rw [sum_add_distrib,sum_sub_distrib,sum_congr rfl e]
  apply le_trans (add_le_add (sub_le_sub column le_rfl) le_rfl)
  have test (x : Input m) : (∑ j ∈ μ.live, (log 2 + log (μ.vote I z j (x j)))) -
      μ.live.card * log 2 + log C.card ≤ C.card * (∏ j ∈ μ.live, μ.vote I z j (x j)) - 1 := by
    have hp := prod_pos (s:=μ.live) (fun j _ => μ.vote_pos I z j (x j))
    have l := log_le_sub_one_of_pos (mul_pos cp hp)
    rw [log_mul cp.ne' hp.ne',log_prod (fun j _ => (μ.vote_pos I z j (x j)).ne')] at l
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    unfold C; linarith
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine (sum_le_sum (fun x _ => test x)).trans ?_
  rw [sum_sub_distrib, ← mul_sum, sum_const,nsmul_eq_mul,mul_one]
  exact sub_nonpos.mpr (mul_le_of_le_one_right cp.le (μ.vote_mass I hz))

lemma cell_log_sum (hne : μ.X.Nonempty) :
    (∑ x ∈ μ.X, log (μ.cell x I).card) = (μ.X.card:ℝ) * log 2 *
      conditionalEntropy μ.prob (fun x => x.val) (μ.labels I) := by
  have hp : 0 < (μ.X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  unfold conditionalEntropy
  simp only [μ.log_cell hne, prob, ← mul_sum]
  rw [← sum_attach]
  have hlog : 0 < log 2 := by positivity
  field_simp
  rfl

lemma label_sum (L : Lists m r w) (μ : Law L) (I : Finset (Fin r)) :
    entropy μ.prob (μ.labels I) ≤ ∑ i ∈ I, entropy μ.prob (fun x => L.first x.val i) := by
  let f := fun (i : Fin r) (x : ↥μ.X) => L.first x.val i
  have eq : entropy μ.prob (μ.labels I) = entropy μ.prob (labelTuple f I) := by
    apply conditionalEntropy_equiv
    · intro u v
      rw [labelTuple_eq_iff]
      constructor
      · intro e i hi; simpa [labels,hi,f] using congrFun e i
      · intro h; funext i; by_cases hi : i ∈ I
        · simp [labels,hi,show L.first u.val i = L.first v.val i from h i hi]
        · simp [labels,hi]
    · intros; rfl
  rw [eq]
  exact conditionalEntropy_tuple_le_sum μ.prob f (fun _ => ()) (fun _ => by unfold prob; positivity) I

/-- Owner count at any node, including the empty label. -/
theorem owner_cost (hne : μ.X.Nonempty) :
    ∑ a ∈ μ.X ×ˢ μ.live, ((μ.owner a I).toNat:ℝ) ≤ 8*μ.X.card *
      ((μ.live.card:ℝ) - entropy μ.prob (fun x => x.val) +
        ∑ i ∈ I, entropy μ.prob (fun x => L.first x.val i)) := by
  have h : (∑ x ∈ μ.X, ((∑ j ∈ μ.live, (μ.owner (x,j) I).toNat * (log 2/8)) -
      μ.live.card * log 2 + log (μ.cell x I).card)) ≤ 0 := by
    rw [μ.redistribute I]
    exact sum_nonpos fun z hz => div_nonpos_of_nonpos_of_nonneg (μ.cell_owner_bound I hz) (by positivity)
  have joint := entropy_le_joint μ.prob (fun x => x.val) (μ.labels I) (fun _ => by unfold prob; positivity)
  rw [entropy_chain] at joint
  have lbl := label_sum L μ I
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,μ.cell_log_sum I hne] at h
  simp only [← sum_mul] at h
  rw [sum_product]
  have hl : 0 < log 2 := by positivity
  apply le_of_mul_le_mul_right _ hl
  linarith only [h,mul_le_mul_of_nonneg_left joint (show 0 ≤ (μ.X.card:ℝ)*log 2 by positivity),
    mul_le_mul_of_nonneg_left lbl (show 0 ≤ (μ.X.card:ℝ)*log 2 by positivity)]
abbrev pairs := μ.X ×ˢ μ.live

end Law

namespace CutLaw
variable {m w : ℕ} {K : ℝ} {L : Lists m (segments K) w} {s : Scale}
  {E : Finset (Input m)} {V : Finset (Finset (Fin (segments K)))} (W : CutLaw (K:=K) L s E V)

private lemma unit_large (hk : 1 ≤ K) (M : ℕ) :
    smallRate K * M ≤ unitCost K M := by
  have hd : 1 ≤ D K := by have := deletion_large hk; omega
  have hh : depth K ≤ 8 * cap K := by
    unfold cap
    exact (show depth K ≤ (depth K+1)^2 by nlinarith).trans
      ((Nat.le_mul_of_pos_left _ (show 0 < 128*D K by positivity)).trans
        (Nat.le_mul_of_pos_left _ (by decide)))
  have h : (segments K : ℝ) ≤ 2^(8*cap K) := by
    unfold segments; push_cast; exact pow_le_pow_right₀ (by norm_num) hh
  have h1 : (1:ℝ) ≤ ⌈K+1⌉₊ := by linarith [Nat.le_ceil (K+1)]
  have sp : (0:ℝ) < segments K := by unfold segments; positivity
  unfold unitCost smallRate
  rw [div_mul_eq_mul_div, one_mul]
  apply div_le_div₀ <;> first | assumption | positivity | exact le_mul_of_one_le_left (by positivity) h1

private def unitOwners : ℝ := 288 * W.μ.X.card * unitCost K W.μ.live.card

private lemma node_owner (hk : 1 ≤ K) {I : Finset (Fin (segments K))} (hi : I.Nonempty) :
    ∑ a ∈ W.μ.pairs, ((W.μ.owner a I).toNat:ℝ) ≤ W.unitOwners * I.card := by
  have defic := W.deficiency.trans (unit_large hk _)
  have hp : (1:ℝ) ≤ I.card := by exact_mod_cast card_pos.mpr hi
  have nn : 0 ≤ unitCost K W.μ.live.card := by unfold unitCost; positivity
  have cost := sum_le_sum (s:=I) (fun i _ => W.cost i)
  rw [sum_const, nsmul_eq_mul] at cost
  refine (W.μ.owner_cost I W.nonempty).trans ?_
  have he := defic.trans (le_mul_of_one_le_left nn hp)
  unfold unitOwners
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) W.μ.X.card),
    mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg (α:=ℝ) W.μ.X.card)]

private lemma tree_owner (hk : 1 ≤ K) (p : Partition (segments K)) {h : ℕ} (hf : p.Full h) :
    p.leaves.Nonempty ∧
    (∑ a ∈ W.μ.pairs, ((p.mask (W.μ.owner a)).card:ℝ)) ≤ W.unitOwners * p.leaves.card ∧
    (∑ a ∈ W.μ.pairs, (p.count (W.μ.owner a):ℝ)) ≤ W.unitOwners * p.leaves.card * (h+1) := by
  induction p generalizing h with
  | single i =>
    have eq : h = 0 := hf
    subst h
    have e (a) : ((Partition.single i).mask (W.μ.owner a)).card = (W.μ.owner a {i}).toNat := by
      cases ho : W.μ.owner a {i} <;> simp [Partition.mask,ho]
    simp only [e,Partition.leaves,Partition.count,Nat.cast_zero,zero_add,mul_one]
    have h := W.node_owner hk (singleton_nonempty i)
    exact ⟨singleton_nonempty _, h, h⟩
  | join l u il iu =>
    cases h with
    | zero => exact False.elim hf
    | succ h =>
      obtain ⟨fl,fu,ds⟩ := hf
      obtain ⟨el,ml,ol⟩ := il fl
      obtain ⟨eu,mu,ou⟩ := iu fu
      have ep : (l.leaves ∪ u.leaves).Nonempty := el.mono (subset_union_left)
      have charge := W.node_owner hk ep
      have join (a : Law.Pair m) :
          ((Partition.join l u).mask (W.μ.owner a)).card =
            (l.mask (W.μ.owner a)).card + (u.mask (W.μ.owner a)).card :=
        card_union_of_disjoint (ds.mono (l.mask_sub _) (u.mask_sub _))
      rw [card_union_of_disjoint ds, Nat.cast_add] at charge
      refine ⟨ep,?_,?_⟩
      · simp only [join,Nat.cast_add,sum_add_distrib,Partition.leaves,card_union_of_disjoint ds]
        linarith only [ml,mu]
      · simp only [Partition.count,Nat.cast_add,Nat.cast_one,sum_add_distrib,Partition.leaves,
          card_union_of_disjoint ds]
        linarith only [ol,ou,charge]

/-- Failures of the two owner budgets and the empty-label check. -/
theorem owner_bound (hk : 1 ≤ K) {p : Partition (segments K)}
    (hf : p.Full (depth K)) (hr : p.leaves = univ) :
    ∑ a ∈ W.μ.pairs, (if W.μ.owner a ∅ = false ∧ (p.mask (W.μ.owner a)).card ≤ D K ∧
      p.count (W.μ.owner a) ≤ D K * (depth K + 1) then (0:ℝ) else 1) ≤
      (W.μ.X.card:ℝ)*W.μ.live.card/4 := by
  let U := (W.μ.X.card:ℝ)*W.μ.live.card
  let d := (D K:ℝ)
  let h := (depth K:ℝ)+1
  have dp : 0 < d := Nat.cast_pos.mpr (by have := deletion_large hk; omega)
  have hp : 0 < h := by unfold h; positivity
  have up : 0 ≤ U := by unfold U; positivity
  obtain ⟨_,ml,ol⟩ := W.tree_owner hk p hf
  rw [hr,card_univ,Fintype.card_fin] at ml ol
  have scale : W.unitOwners * segments K ≤ d * U / 16 := by
    have sp : (0:ℝ) < segments K := by unfold segments; positivity
    unfold unitOwners unitCost d U D
    push_cast
    field_simp
    linarith [show 0 ≤ (⌈K+1⌉₊:ℝ)*W.μ.live.card*W.μ.X.card by positivity]
  have small : smallRate K ≤ 1/256 := by
    unfold smallRate
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 8 ≤ 8*cap K by have := cap_large hk; omega)
    exact one_div_le_one_div_of_le (by norm_num) (by norm_num at hp; exact hp)
  have empty : (∑ a ∈ W.μ.pairs, ((W.μ.owner a ∅).toNat:ℝ)) ≤ U/16 := by
    refine (W.μ.owner_cost ∅ W.nonempty).trans ?_
    rw [sum_empty,add_zero]
    have e := W.deficiency.trans (mul_le_mul_of_nonneg_right small
      (Nat.cast_nonneg (α:=ℝ) W.μ.live.card))
    unfold U
    linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) W.μ.X.card),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) W.μ.X.card) (Nat.cast_nonneg (α:=ℝ) W.μ.live.card)]
  have mlim := ml.trans scale
  have olim : (∑ a ∈ W.μ.pairs, (p.count (W.μ.owner a):ℝ)) ≤ d*U/16*h :=
    ol.trans (mul_le_mul_of_nonneg_right scale hp.le)
  have point (a : Law.Pair m) : (if W.μ.owner a ∅ = false ∧ (p.mask (W.μ.owner a)).card ≤ D K ∧
      p.count (W.μ.owner a) ≤ D K * (depth K + 1) then (0:ℝ) else 1) ≤
      (W.μ.owner a ∅).toNat + ((p.mask (W.μ.owner a)).card:ℝ)/d +
      (p.count (W.μ.owner a):ℝ)/(d*h) := by
    split
    · positivity
    rename_i hn
    by_cases ho : W.μ.owner a ∅ = false
    · rw [ho,Bool.toNat_false,Nat.cast_zero,zero_add]
      by_cases hm : (p.mask (W.μ.owner a)).card ≤ D K
      · apply le_add_of_nonneg_of_le (by positivity)
        apply (one_le_div (by positivity : 0 < d*h)).mpr
        unfold d h
        exact_mod_cast (le_of_not_ge fun e => hn ⟨ho,hm,e⟩)
      · apply le_add_of_le_of_nonneg _ (by positivity)
        exact (one_le_div dp).mpr (by unfold d; exact_mod_cast (le_of_not_ge hm))
    · rw [show W.μ.owner a ∅ = true by simpa using ho,Bool.toNat_true,Nat.cast_one]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  refine (sum_le_sum fun a _ => point a).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_div,← sum_div]
  have e₁ := (div_le_iff₀ dp).mpr (mlim.trans_eq (show d*U/16 = U/16*d by ring))
  have e₂ := (div_le_iff₀ (mul_pos dp hp)).mpr (olim.trans_eq (show d*U/16*h = U/16*(d*h) by ring))
  change _ ≤ U/4
  linarith only [empty,e₁,e₂,up]

#print axioms owner_bound
end CutLaw
end GrowingBudget
