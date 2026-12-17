module
public import RepairPrinter
@[expose] public section
noncomputable section
namespace SignedRepair
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

theorem repair_improves {p : Table I} {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (hp : 0 < debt p)
    (h : IntegralRepair p m) : ∃ q, Exact p q ∧ Improves Raw c p q ∧ Improves Cells c p q ∧ Improves TV c p q := by
  obtain ⟨u,hu,he⟩ := h
  let q := normalize m u
  have hq : debt q = 0 := by
    apply sum_eq_zero
    intro r _
    exact max_eq_right (neg_nonpos.mpr (div_nonneg (by exact_mod_cast hu r) (Nat.cast_nonneg _)))
  have hg : debt q < debt p := hq.trans_lt hp
  have hd := mul_nonneg hc (sub_nonneg.mpr hg.le)
  exact ⟨q,he,⟨he.mass_eq,hg,he.raw hd⟩,⟨he.mass_eq,hg,(he.tv hd).cells⟩,⟨he.mass_eq,hg,he.tv hd⟩⟩

/-- Complete promise and decision equivalences for the printed integer list.
    The adversary is any real table on the entire cube; no gain is prescribed. -/
structure HardCase (yes : Prop) (c : ℝ) (m : ℕ) (out : Sparse I) (p : Table I) : Prop where
  width : Fintype.card I + 2 ≤ m + 2
  length : out.rows.card ≤ Graph.slots m + 1
  den : 0 < out.den ∧ out.den ≤ Graph.countBudget m * Graph.slots m
  representation : ∃ u : Row I → ℤ, p = normalize out.den u ∧
    (∀ r a, (r,a) ∈ out.rows ↔ a = u r ∧ a ≠ 0) ∧ u Game.z = -1 ∧
    (∀ r, r ≠ Game.z → 0 ≤ u r ∧ u r ≤ (Graph.countBudget m : ℤ))
  normalized : mass p = 1
  negative : debt p = 1 / (out.den : ℝ)
  cells : PositiveCells p
  positive : PositiveDefinite p
  repair : yes → IntegralRepair p out.den
  minimum : ¬yes → ∀ q, Exact p q → debt p ≤ debt q
  robust : ¬yes → ∀ q, debt q < debt p →
    let d := c * (debt p - debt q)
    ¬(Raw p q d ∨ Cells p q d ∨ TV p q d)
  exact_iff : yes ↔ ∃ q, Exact p q ∧ debt q < debt p
  raw_iff : yes ↔ ∃ q, Improves Raw c p q
  cells_iff : yes ↔ ∃ q, Improves Cells c p q
  tv_iff : yes ↔ ∃ q, Improves TV c p q

namespace Graph
variable {n k r : ℕ} (g : Graph n)

theorem annotate_length (Z : Finset (Row I)) (c : ℕ) :
    (annotate Z c).rows.card ≤ Z.card + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)

theorem print_length {m : ℕ} (hi : Fintype.card (Item n k r) ≤ m) :
    (printRun g k r).value.rows.card ≤ slots m + 1 := by
  simp only [printRun]
  exact (annotate_length _ _).trans (Nat.add_le_add_right
    ((card_filter_le _ _).trans (slots_bound _ hi)) _)

theorem dichotomy (hk : 2 ≤ k) (hkn : k ≤ n) {c : ℝ} (hc : 0 ≤ c) (h1 : c < 1)
    (hr : 12*c < (1-c)*r) :
    HardCase (Clique g (k+1)) c (size n r) (printRun g k r).value ((game g k r).input (D n k r)) := by
  let G := game g k r
  let d := D n k r
  let p := G.input d
  have hi := (size_bound hkn r).2
  have hm : 0 < G.M := positive g k r
  have ht := frame g hk r
  have hp : 0 < debt p := by rw [show p = G.input d by rfl, G.debt_input d hm]; exact one_div_pos.mpr (G.denom_pos d)
  have hy (h : Clique g (k+1)) : IntegralRepair p (G.denom d) := by
    obtain ⟨y,hy⟩ := yes g h r
    exact ht.repairIntegral hy
  have hn (h : ¬ Clique g (k+1)) := G.obstruction d (k_le g k r) hm (no g hk h r) c hc (gap g hk hc h1 hr)
  have hx (h : ¬ Clique g (k+1)) (q : Table (Item n k r)) (he : Exact p q) : debt p ≤ debt q := by
    by_contra! hg
    exact hn h q hg (.inl (he.raw (mul_nonneg hc (sub_nonneg.mpr hg.le))))
  have hg (h : Clique g (k+1)) := repair_improves hc hp (hy h)
  have ho := prints g k r
  refine ⟨Nat.add_le_add_right hi _,print_length g hi,?_,?_,G.mass_input d,?_,ht.cells,G.gramPositive d,
    ?_,hx,hn,?_,?_,?_,?_⟩
  · rw [ho.1]
    have hd := G.denominator d
    have hz : (G.Z d).card ≤ slots (size n r) := (card_filter_le _ _).trans (slots_bound d hi)
    exact ⟨by change 0 < G.C * (G.Z d).card - 1; omega,
      (Nat.sub_le _ _).trans (Nat.mul_le_mul (count_bound g hkn r) hz)⟩
  · obtain ⟨hz,hu,_⟩ := G.oneNegative d hm
    refine ⟨G.counts d, by rw [ho.1]; rfl,ho.2,hz,?_⟩
    intro u hne
    rw [hu u hne]
    have hb : G.C ≤ countBudget (size n r) := count_bound g hkn r
    split <;> omega
  · rw [ho.1]; exact G.debt_input d hm
  · rw [ho.1]; exact hy
  · constructor
    · intro h; obtain ⟨q,e,a,_⟩ := hg h; exact ⟨q,e,a.2.1⟩
    · rintro ⟨q,e,a⟩; exact by_contra fun h => (hx h q e).not_gt a
  · constructor
    · intro h; obtain ⟨q,_,a,_⟩ := hg h; exact ⟨q,a⟩
    · rintro ⟨q,_,a,b⟩; exact by_contra fun h => hn h q a (.inl b)
  · constructor
    · intro h; obtain ⟨q,_,_,a,_⟩ := hg h; exact ⟨q,a⟩
    · rintro ⟨q,_,a,b⟩; exact by_contra fun h => hn h q a (.inr (.inl b))
  · constructor
    · intro h; obtain ⟨q,_,_,_,a⟩ := hg h; exact ⟨q,a⟩
    · rintro ⟨q,_,a,b⟩; exact by_contra fun h => hn h q a (.inr (.inr b))
end Graph

/-- A single padding parameter for each fixed drift factor, independent of
    the order, threshold and adjacency matrix. The displayed time and output
    bounds are polynomials in the order for each such parameter. -/
theorem strictImprovementHardness (c : ℝ) (hc : 0 ≤ c) (h1 : c < 1) :
    ∃ r : ℕ, ∀ n k : ℕ, 2 ≤ k → k ≤ n → ∀ g : Graph n,
      (Graph.printRun g k r).cost ≤ Graph.work (Graph.size n r) ∧
      c * (Graph.game g k r).B < (Graph.game g k r).M ∧
      HardCase (Clique g (k+1)) c (Graph.size n r) (Graph.printRun g k r).value
        ((Graph.game g k r).input (Graph.D n k r)) := by
  obtain ⟨r,hr⟩ := exists_nat_gt (12*c / (1-c))
  have h : 12*c < (1-c)*r := by rw [mul_comm (1-c)]; exact (div_lt_iff₀ (sub_pos.mpr h1)).mp hr
  exact ⟨r,fun _ _ hk hn g => ⟨Graph.runtime g hn r, Graph.gap g hk hc h1 h,
    Graph.dichotomy g hk hn hc h1 h⟩⟩

/-- Endpoint algorithm: discard all negative rows and renormalize the
    positive part. For integer inputs the new denominator is just the sum
    of the positive counts. -/
def cancel (p : Table I) : Table I := fun r => max (p r) 0 / (1 + debt p)

omit [DecidableEq I] in
theorem endpoint (p : Table I) (hp : mass p = 1) :
    mass (cancel p) = 1 ∧ (∀ r, 0 ≤ cancel p r) ∧ debt (cancel p) = 0 ∧
    ∀ f : Row I → ℝ, (∀ r, 0 ≤ f r ∧ f r ≤ 1) →
      |mean (cancel p) f - mean p f| ≤ debt p := by
  let a (r : Row I) := max (p r) 0
  let b (r : Row I) := max (-p r) 0
  have split (r : Row I) : a r = p r + b r := by
    unfold a b
    rcases le_total 0 (p r) with h|h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h),add_zero]
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),add_neg_cancel]
  have hn : 0 ≤ debt p := sum_nonneg fun _ _ => le_max_right _ _
  have ht : 0 < 1 + debt p := by linarith
  have ha : mass a = 1 + debt p := by
    unfold mass; simp only [split,sum_add_distrib]; rw [show ∑ r, p r = 1 from hp]; rfl
  have hq (r : Row I) : 0 ≤ cancel p r := div_nonneg (le_max_right _ _) ht.le
  have hm : mass (cancel p) = 1 := by
    unfold mass cancel
    simp only [div_eq_mul_inv,← sum_mul]
    change mass a * _ = _
    rw [ha,mul_inv_cancel₀ ht.ne']
  refine ⟨hm,hq,sum_eq_zero (fun r _ => max_eq_right (neg_nonpos.mpr (hq r))),?_⟩
  intro f hf
  have bounded (w : Table I) (hw : ∀ r, 0 ≤ w r) : 0 ≤ mean w f ∧ mean w f ≤ mass w := by
    exact ⟨sum_nonneg (fun r _ => mul_nonneg (hw r) (hf r).1),
      sum_le_sum (fun r _ => mul_le_of_le_one_right (hw r) (hf r).2)⟩
  obtain ⟨b0,b1⟩ := bounded b (fun _ => le_max_right _ _)
  change mean b f ≤ debt p at b1
  obtain ⟨q0,q1⟩ := bounded _ hq
  rw [hm] at q1
  have he : mean (cancel p) f * (1 + debt p) = mean p f + mean b f := by
    unfold mean
    rw [sum_mul,← sum_add_distrib]
    apply sum_congr rfl; intro r _
    rw [mul_right_comm,← add_mul]
    unfold cancel
    rw [div_mul_cancel₀ _ ht.ne',← split]
  apply abs_le.mpr
  constructor <;> nlinarith only [he,b0,b1,mul_nonneg hn q0,mul_le_of_le_one_right hn q1]

/-- A single scan of the explicit sparse support computes the positive
    count denominator. The output copies only surviving numerators. -/
def cancelRun (S : Finset (Row I)) (u : Row I → ℤ) : Run (Sparse I) :=
  let pos := S.filter (fun r => 0 < u r)
  ⟨⟨pos.image (fun r => (r,u r)),∑ r ∈ pos, (u r).toNat⟩,
    1 + S.card * (Fintype.card I + 5)⟩

theorem endpoint_sparse (S : Finset (Row I)) (u : Row I → ℤ)
    (hs : ∀ r, r ∉ S → u r = 0) (m : ℕ) (hm : 0 < m) (hp : mass (normalize m u) = 1) :
    let o := cancelRun S u
    o.cost ≤ 1 + S.card * (Fintype.card I + 5) ∧
    (∀ r a, (r,a) ∈ o.value.rows ↔ a = u r ∧ 0 < a) ∧
    0 < o.value.den ∧
    cancel (normalize m u) = normalize o.value.den (fun r => max (u r) 0) := by
  intro o
  have hp' : (0:ℝ) < m := by exact_mod_cast hm
  let p := normalize m u
  have eq (r : Row I) : max (p r) 0 * m = ((max (u r) 0 : ℤ) : ℝ) := by
    by_cases h : 0 < u r
    · have h' : 0 < p r := div_pos (by exact_mod_cast h) hp'
      rw [max_eq_left h'.le,max_eq_left h.le]
      exact div_mul_cancel₀ _ hp'.ne'
    · have h' : p r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_gt h) hp'.le
      rw [max_eq_right h',max_eq_right (le_of_not_gt h),zero_mul,Int.cast_zero]
  have hd : (o.value.den : ℝ) = (1 + debt p) * m := by
    have hsum : (∑ r, max (p r) 0) = 1 + debt p := by
      rw [← hp]
      change _ = (∑ r, p r) + ∑ r, max (-p r) 0
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro r _
      rcases le_total 0 (p r) with h|h
      · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero]
      · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),add_neg_cancel]
    rw [← hsum,sum_mul]
    simp only [o,cancelRun,Nat.cast_sum,eq]
    rw [← sum_subset (subset_univ (S.filter (fun r => 0 < u r))) (f := fun r => ((max (u r) 0 : ℤ) : ℝ))
      (by
        intro r _ h
        have hn : u r ≤ 0 := by
          by_contra! hu
          exact h (mem_filter.mpr ⟨by by_contra h'; rw [hs r h'] at hu; contradiction,hu⟩)
        rw [max_eq_right hn, Int.cast_zero])]
    apply sum_congr rfl; intro r hr
    have hu := (mem_filter.mp hr).2
    rw [max_eq_left hu.le]
    exact_mod_cast Int.toNat_of_nonneg hu.le
  have hn : 0 ≤ debt p := sum_nonneg fun _ _ => le_max_right _ _
  have hd' : (0:ℝ) < o.value.den := by rw [hd]; positivity
  refine ⟨le_rfl,?_,Nat.cast_pos.mp hd',?_⟩
  · intro r a
    simp only [o,cancelRun,mem_image,mem_filter,Prod.mk.injEq]
    constructor
    · rintro ⟨x,⟨_,hx⟩,rfl,rfl⟩; exact ⟨rfl,hx⟩
    · rintro ⟨rfl,hr⟩
      exact ⟨r,⟨by by_contra h; rw [hs r h] at hr; contradiction,hr⟩,rfl,rfl⟩
  · funext r
    change max (p r) 0 / (1 + debt p) = ((max (u r) 0 : ℤ) : ℝ) / o.value.den
    rw [← eq,hd,mul_div_mul_right _ _ hp'.ne']

#print axioms endpoint
#print axioms endpoint_sparse
#print axioms strictImprovementHardness
end SignedRepair
