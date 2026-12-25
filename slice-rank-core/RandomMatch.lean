module

public import SparseUnion
public import TupleBudget
public import LevelMatch

@[expose] public section
noncomputable section
namespace SliceCore.LevelMatch
open Finset Classical Filter Topology
variable {r L n K v : ℕ}

/-- The sample space has one independent list per required level tuple. -/
abbrev Offsets (r L : ℕ) := ↥((univ : Box r).finsuppAntidiag (L-1))
abbrev Draw (r L n K : ℕ) := Offsets r L → Fin K → Matching r n

def Valid (p : Draw r L n K) (S : Selection r v n) : Prop :=
  S.Feasible L ∅ ∧ ∀ a k, #(misses (p a k) (fun i => S.pos (i,a.val i))) ≤ 1

def Successful (p : Draw r L n K) : Prop :=
  ∀ v : ℕ, 0 < v →
    (∀ S : Selection r v n, Valid p S → S.cost L ≤ budget r v n L →
      ∃ x : Mark r v n L, S.uncovered x.val) ∧
    (∀ x : Mark r v n L, ∃ S : Selection r v n, Valid p S ∧ S.cost L = budget r v n L ∧
      ∀ y : Mark r v n L, S.uncovered y.val ↔ y = x)

private theorem outside (hr : 2 ≤ r) (hL : 0 < L) (hn : 8*L < n)
    {p : Draw r L n K} (good : ∀ a, p a ∉ denseFailures r n K (1 / (8*(L : ℝ))) ∧
      p a ∉ sparseFailures r L n K) : Successful p := by
  let t := n / (8*L) + 1
  have ht : 0 < t := Nat.succ_pos _
  have gap : (L+1)*t < n := by
    have h := Nat.mul_div_le n (8*L)
    have u := Nat.mul_le_mul_right (n / (8*L)) (show 4*(L+1) ≤ 8*L by omega)
    unfold t
    rw [mul_add,mul_one]
    rw [mul_assoc] at u
    omega
  intro v hv
  constructor
  · rintro S ⟨base,hit⟩ cost
    refine S.lower_of_tuples hr hv hL ht gap base cost ?_
    intro a ha
    let b := Finsupp.onFinset univ a (fun i _ => mem_univ i)
    have hb : b ∈ (univ : Box r).finsuppAntidiag (L-1) :=
      mem_finsuppAntidiag.mpr ⟨by change (∑ i, a i) = L-1; omega,subset_univ _⟩
    let z : Offsets r L := ⟨b,hb⟩
    let T (i) := S.pos (i,a i)
    have pass (k) : #(misses (p z k) T) ≤ 1 := hit z k
    constructor
    · by_contra! many
      apply (good z).1
      rw [denseFailures,mem_filter]
      refine ⟨mem_univ _,T,?_,pass⟩
      intro i
      have lt := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 8*L)).mp
        (show n/(8*L) < n - #(T i) from many i)
      rw [one_div,inv_mul_eq_div]
      apply (div_le_iff₀ (by positivity)).mpr
      exact_mod_cast lt.le
    · intro i small cheap
      by_contra! two
      apply (good z).2
      rw [sparseFailures,mem_biUnion]
      refine ⟨i,mem_univ _,?_⟩
      rw [sparseAt,mem_filter]
      refine ⟨mem_univ _,T,?_,?_,cheap,pass⟩
      · exact two
      · rw [mul_comm (8*L)]
        exact (Nat.le_div_iff_mul_le (by positivity : 0 < 8*L)).mp (Nat.le_of_lt_succ small)
  · intro x
    obtain ⟨cost,hf,alone⟩ := isolation hv univ x
    refine ⟨isolate x.val,⟨⟨hf.low,hf.base,by simp [Meets]⟩,?_⟩,cost,alone⟩
    intro a k
    have eq := (mem_finsuppAntidiag.mp a.property).1
    exact hf.matching a.val (by rw [eq]; omega) (p a k) (mem_univ _)

private lemma probability_lower {N a b c : ℕ} (hN : 0 < N) (h : N ≤ a + (b+c)) :
    (1 : ℝ) - ((b : ℝ) / N + (c : ℝ) / N) ≤ (a : ℝ) / N := by
  rw [sub_le_iff_le_add,← add_div,← add_div,one_le_div (by positivity)]
  exact_mod_cast h

/-- Uniform probability on independent lists indexed by `ι`. -/
def fraction (ι : Type) [Fintype ι] {α : Type} [Fintype α] (P : (ι → α) → Prop) : ℝ :=
  (#{p | P p} : ℝ) / Fintype.card (ι → α)

private theorem success_limit (ι : Type) [Fintype ι] {α : ℕ → Type}
    [∀ n, Fintype (α n)] [∀ n, Nonempty (α n)]
    (B C : ∀ n, Finset (α n)) (P : ∀ n, (ι → α n) → Prop)
    (hb : Tendsto (fun n => (#(B n) : ℝ) / Fintype.card (α n)) atTop (𝓝 0))
    (hc : Tendsto (fun n => (#(C n) : ℝ) / Fintype.card (α n)) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ p, (∀ a, p a ∉ B n ∧ p a ∉ C n) → P n p) :
    Tendsto (fun n => fraction ι (P n)) atTop (𝓝 1) := by
  have dense := tupleFailures_tendsto ι B hb
  have sp := tupleFailures_tendsto ι C hc
  have low := (tendsto_const_nhds (x:=(1:ℝ))).sub (dense.add sp)
  rw [zero_add,sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  · filter_upwards [h] with n hn
    let U := univ.filter (P n)
    have sub : univ ⊆ U ∪ (tupleFailures ι (B n) ∪ tupleFailures ι (C n)) := by
      intro p hp
      by_cases bad : p ∈ tupleFailures ι (B n) ∪ tupleFailures ι (C n)
      · exact mem_union_right _ bad
      refine mem_union_left _ (mem_filter.mpr ⟨hp,hn p fun a => ⟨?_,?_⟩⟩)
      · exact fun e => bad (mem_union_left _ (mem_filter.mpr ⟨hp,a,e⟩))
      · exact fun e => bad (mem_union_right _ (mem_filter.mpr ⟨hp,a,e⟩))
    have count := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    rw [card_univ] at count
    exact probability_lower Fintype.card_pos count
  · refine Eventually.of_forall fun n => ?_
    unfold fraction
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast card_le_univ _)

/-- The random construction of Theorem 26, separately from the bounded
Cartesian pack in `finite_level_theorem`. Each sample must work for all
selections and zero-group sizes, and permit every mark to be isolated. -/
theorem random_matching (hr : 2 ≤ r) (hL : 0 < L) :
    ∀ᶠ K : ℕ in atTop, Tendsto (fun n : ℕ =>
      fraction (Offsets r L) (fun p : Draw r L n K => Successful p)) atTop (𝓝 1) := by
  filter_upwards [denseFailures_tendsto r (by positivity : (0 : ℝ) < 1 / (8*(L : ℝ))),
    sparseFailures_tendsto r L (by omega) hL] with K dense sparse
  refine success_limit (Offsets r L) (α := fun n => Fin K → Matching r n)
    (fun n => denseFailures r n K (1 / (8*(L : ℝ)))) (fun n => sparseFailures r L n K)
    (fun _ => Successful) dense sparse ?_
  filter_upwards [eventually_gt_atTop (8*L)] with n hn
  exact fun _ => outside hr hL hn

#check random_matching
#print axioms random_matching
end SliceCore.LevelMatch
