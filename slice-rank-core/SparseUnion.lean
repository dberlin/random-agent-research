module

public import SparseBlock
public import SparsePower
import all LevelMatchUnion

@[expose] public section
noncomputable section
namespace SliceCore.LevelMatch
open Finset Classical Filter Topology
variable {r L n K m : ℕ}

/-- The bad selections for one possible distinguished group, without
conditioning on which tuple or which group is ultimately used. -/
def sparseAt (i : Fin r) (L n K : ℕ) : Finset (Fin K → Matching r n) :=
  univ.filter fun p => ∃ S : Fin r → Box n, let m := n - #(S i)
    2 ≤ m ∧ 8*L*m ≤ n ∧ (∑ j ∈ univ.erase i, #(S j)) ≤ L*(m-1) ∧
      ∀ k, #(misses (p k) S) ≤ 1

def sparseFailures (r L n K : ℕ) := univ.biUnion fun i : Fin r => sparseAt i L n K

private def decode (i : Fin r) (z : Box n × Finset (Fin r × Fin n)) (j : Fin r) : Box n :=
  if j = i then univ \ z.1 else univ.filter fun x => (j,x) ∈ z.2

private lemma blocker_count (i : Fin r) (z : Box n × Finset (Fin r × Fin n)) :
    (∑ j ∈ univ.erase i, #(decode i z j)) ≤ #z.2 := by
  let f (j : Fin r) := z.2.filter fun p => p.1 = j
  have e : #z.2 = ∑ j, #(f j) := card_eq_sum_card_fiberwise
    (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)
  refine le_trans ?_ ((sum_le_sum_of_subset (erase_subset i univ)).trans e.ge)
  refine sum_le_sum fun j hj => ?_
  apply card_le_card_of_injOn (fun x => (j,x))
  · intro x hx
    rw [decode,ite_eq_right (mem_erase.mp hj).1] at hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,rfl⟩
  · exact fun _ _ _ _ h => congrArg Prod.snd h

/-- Uniformly for `2 ≤ m ≤ n/2`, `(m/n)^(2m) ≤ 1/n²`. -/
private lemma tail_scale (hm : 2 ≤ m) (hn : 2*m ≤ n) :
    n^2 * m^(2*m) ≤ n^(2*m) := by
  have h : n*m^m ≤ n^m := by
    have e : m = (m-1)+1 := by omega
    have b : m ≤ 2^(m-1) := by have := Nat.lt_two_pow_self (n:=m-1); omega
    calc
      _ = (m * m^(m-1))*n := by rw [← pow_succ',← e,mul_comm]
      _ ≤ (2*m)^(m-1)*n := by rw [mul_pow]; gcongr
      _ ≤ n^(m-1)*n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn _)
      _ = _ := by rw [← pow_succ,← e]
  rw [mul_comm 2 m,pow_mul,pow_mul n m,← mul_pow]
  exact Nat.pow_le_pow_left h _

private lemma sparse_axis (i : Fin r) (hL : 1 ≤ L) (hn : 0 < n)
    (power : ∀ {m p P : ℕ}, 2 ≤ m → 8*L*m ≤ n → n^(m-1)*p ≤ (2*L*m)^(m-1)*P →
      n^(2*m) * (n.choose m * (r*n).choose (L*m)) * p^K ≤ m^(2*m)*P^K) :
    n * #(sparseAt i L n K) ≤ Fintype.card (Fin K → Matching r n) := by
  let I := (range n).filter fun m => 2 ≤ m ∧ 8*L*m ≤ n
  let X (m : ℕ) := (univ : Box n).powersetCard m ×ˢ
    (univ : Finset (Fin r × Fin n)).powersetCard (L*m)
  let fails (z : Box n × Finset (Fin r × Fin n)) :=
    Fintype.piFinset fun _ : Fin K => onePass (decode i z)
  let bad (m : ℕ) := (X m).biUnion fails
  have sub : sparseAt i L n K ⊆ I.biUnion bad := by
    intro p hp
    obtain ⟨S,hm,hscale,hcost,hit⟩ := (mem_filter.mp hp).2
    let m := n - #(S i)
    let A := univ \ S i
    have ha : #A = m := by simp [A,m,card_sdiff_of_subset]
    let B := (univ.erase i).biUnion fun j => (S j).image fun x => (j,x)
    have hb : #B ≤ L*m := card_biUnion_le.trans ((sum_le_sum fun _ _ => card_image_le).trans
      (hcost.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))))
    have room : L*m ≤ #(univ : Finset (Fin r × Fin n)) := by
      rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
      exact ((Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans
        (by rw [← mul_assoc]; exact hscale)).trans (Nat.le_mul_of_pos_left _ (by have := i.isLt; omega))
    obtain ⟨D,bd,_,hd⟩ := exists_subsuperset_card_eq (subset_univ _) hb room
    have small : m < n := by
      have h := (Nat.mul_le_mul_right m (show 2 ≤ 8*L by omega)).trans hscale
      change 2 ≤ m at hm
      omega
    refine mem_biUnion.mpr ⟨m,mem_filter.mpr ⟨mem_range.mpr small,hm,hscale⟩,?_⟩
    refine mem_biUnion.mpr ⟨(A,D),mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ha⟩,
      mem_powersetCard.mpr ⟨subset_univ _,hd⟩⟩,?_⟩
    have inc (j) : S j ⊆ decode i (A,D) j := by
      by_cases h : j = i
      · subst j
        simp [decode,A]
      intro x hx
      rw [decode,ite_eq_right h]
      exact mem_filter.mpr ⟨mem_univ _,bd (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨h,mem_univ _⟩,
        mem_image_of_mem _ hx⟩)⟩
    apply Fintype.mem_piFinset.mpr
    intro k
    refine mem_filter.mpr ⟨mem_univ _,(card_le_card ?_).trans (hit k)⟩
    exact fun x hx => mem_filter.mpr ⟨mem_univ _,fun j hj => (mem_filter.mp hx).2 j (inc j hj)⟩
  rw [Fintype.card_pi_const]
  refine (Nat.mul_le_mul_left n (card_le_card sub)).trans (union_bound I bad n _ ?_)
  intro m hm
  obtain ⟨_,hpos,hscale⟩ := mem_filter.mp hm
  have two := (Nat.mul_le_mul_right m (show 2 ≤ 8*L by omega)).trans hscale
  have hi : #I ≤ n := (card_filter_le _ _).trans (card_range _).le
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi)).trans ?_
  rw [← sq]
  refine union_bound (X m) fails _ _ ?_
  intro z hz
  obtain ⟨ha,hb⟩ := mem_product.mp hz
  have single := badMatching_bound (L:=L) i z.1 (decode i z) hpos (mem_powersetCard.mp ha).2
    (by simp [decode]) ((blocker_count i z).trans (mem_powersetCard.mp hb).2.le)
  have amplified := power hpos hscale single
  simp only [X,card_product,card_powersetCard,card_univ,Fintype.card_fin,Fintype.card_prod,
    fails,Fintype.card_piFinset_const]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n^(2*m) by positivity)
  calc
    _ = n^2 * (n^(2*m) * (n.choose m * (r*n).choose (L*m)) * #(onePass (decode i z))^K) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ amplified).trans (by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (tail_scale hpos two))

/-- Summing over all possible private groups and all omission counts
costs at most `r/n` once the number of matchings is large enough. -/
theorem sparseFailures_tendsto (r L : ℕ) (hr : 1 ≤ r) (hL : 1 ≤ L) :
    ∀ᶠ K : ℕ in atTop, Tendsto (fun n : ℕ => (#(sparseFailures r L n K) : ℝ) /
      Fintype.card (Fin K → Matching r n)) atTop (𝓝 0) := by
  obtain ⟨k,hk⟩ := sparse_power_bound r L hr hL
  filter_upwards [eventually_ge_atTop k] with K hK
  have lim : Tendsto (fun n : ℕ => (r : ℝ) / n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (r : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : n * #(sparseFailures r L n K) ≤ r * Fintype.card (Fin K → Matching r n) := by
    refine (Nat.mul_le_mul_left n card_biUnion_le).trans ?_
    rw [mul_sum]
    exact (sum_le_sum (fun i _ => sparse_axis i hL hn (hk K hK))).trans (by simp)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_comm]
  exact_mod_cast h

#check sparseFailures_tendsto
#print axioms sparseFailures_tendsto
end SliceCore.LevelMatch
