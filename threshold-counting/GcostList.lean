module

public import GcostEstimate
public import GcostCoarse

@[expose] public section

/-! Theorem 7. One deterministic algorithm with both branches, including the
precision, draw count, greedy draws and supported recovery. -/

namespace ThresholdCounting.Gcost
open Finset Counted ProductPanel Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Gcost
open scoped Classical
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 100000

lemma size_pow (T d : ℕ) : runSize T d = T^((10000000*40*66)*2^d) := by
  unfold runSize height
  rw [← pow_mul, ← pow_mul, ← pow_mul]
  congr 1; ring

lemma size_dominates {T k : ℕ} (d : ℕ) (ht : 2 ≤ T) (hk : k ≤ 10000000) :
    (T^(2^d))^k ≤ runSize T d := by
  refine (pow_le_height d ht hk).trans ?_
  exact (Nat.le_self_pow (show 40 ≠ 0 by decide) _).trans (Nat.le_self_pow (by decide) _)

lemma size_ge {T k : ℕ} (d : ℕ) (ht : 2 ≤ T) (hk : k ≤ 10000000) : T^k ≤ runSize T d :=
  (Nat.pow_le_pow_left (Nat.le_self_pow (by positivity) T) k).trans (size_dominates d ht hk)

lemma le_size {T : ℕ} (d : ℕ) (ht : 2 ≤ T) : T ≤ runSize T d := by
  simpa only [pow_one] using size_ge d ht (show 1 ≤ 10000000 by decide)

/-- Generate the power of two and compare. The input-size threshold does not
involve the rank, the width product, or a search over independent subsets. -/
def enumTest (n d : ℕ) : Counted Bool :=
  let powers := cpowList (d+1)
  let t := powers.val[d]'(by simp [powers, cpowList_val])
  let r := clt n t
  ⟨r.val, opCost d 1 + (powers.cost + ((d+1) + r.cost))⟩

lemma enumTest_power (d : ℕ) :
    (cpowList (d+1)).val[d]'(by simp [cpowList_val]) = 2^d := by
  simp [cpowList_val]

lemma enumTest_val (n d : ℕ) : (enumTest n d).val = decide (n < 2^d) := by
  simp [enumTest, enumTest_power]
  norm_cast

lemma enumTest_cost {T n : ℕ} (ht : 2 ≤ T) (hn : n ≤ T) (d : ℕ) :
    (enumTest n d).cost ≤ runSize T d := by
  let X := T^(2^d)
  have htx : T ≤ X := Nat.le_self_pow (by positivity) _
  have hx := ht.trans htx
  have hd : 2^d ≤ X := (Nat.lt_two_pow_self (n := 2^d)).le.trans (Nat.pow_le_pow_left ht _)
  have : Fact (2 ≤ X) := ⟨hx⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have hdX := (Nat.lt_two_pow_self (n := d)).le.trans hd
  have := pw_of_le hdX
  have := pw_of_le (le_refl X)
  simp only [enumTest, enumTest_power, clt_cost]
  exact (Nat.add_le_add (opCost_fits (Fits.natLe hdX) (Fits.one.mono (Nat.zero_le X)))
    (Nat.add_le_add (cpowList_cost _) (Nat.add_le_add le_rfl
      (opCost_fits (Fits.natLe (hn.trans htx)) (Fits.natLe hd))))).trans
    ((Pw.bound1 X _ hx (k := 40) (by decide)).trans
      (size_dominates d ht (by decide)))

/-- Measure the supplied record, including recovered coefficients if present.
The scan pays for every bit read and every counter increment. Enumerate the
patterns once, count the actual cells, and keep that very list for the draws. -/
def singleSetup (D K : Type) [Fintype D] [Fintype K] [DecidableEq K] (n : ℕ) (ε : ℚ) :
    Counted (ℕ × Roster (K → Bool) × (ℕ × ℚ)) := do
  tick (lengthScan n)
  let a ← GuardList.labelTable K
  let k ← FamilySetup.countCells a.items
  let v ← FamilySetup.countCells (panelOrder D).items
  let p ← singleParams v k ε
  pure (n, a, p)

lemma singleSetup_val (D K : Type) [Fintype D] [Fintype K] [DecidableEq K] (n : ℕ) (ε : ℚ) :
    (singleSetup D K n ε).val = (n, (GuardList.labelTable K).val,
      GuardList.length (K → Bool) ε, GuardList.accuracy D (K → Bool) ε) := by
  simp only [singleSetup, bind_val, FamilySetup.countCells_val, Roster.length, Order.length,
    singleParams_val (D := D) (K := K), pure_val]

lemma singleSetup_cost (D K : Type) [Fintype D] [Fintype K] [DecidableEq K] {n T : ℕ} {ε : ℚ}
    (ht : 2 ≤ T) (hn : n ≤ T) (hv : Fintype.card D ≤ T) (hk : Fintype.card (K → Bool) ≤ T)
    (he : Fits ε T) : (singleSetup D K n ε).cost ≤ T^50 := by
  have ha : (GuardList.labelTable K).cost ≤ 6 * T := by
    refine (FamilySetup.rows_size (panelOrder K).items).2.trans (Nat.mul_le_mul_left 6 ?_)
    rw [Order.length]
    rwa [Fintype.card_fun, Fintype.card_bool] at hk
  have hc := FamilySetup.countCells_cost (GuardList.labelTable K).val.items
    ((Roster.length _).trans_le hk)
  have hd := FamilySetup.countCells_cost (panelOrder D).items ((Order.length _).trans_le hv)
  have : Fact (2 ≤ T) := ⟨ht⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le hn
  have := pw_of_le (le_refl T)
  simp only [singleSetup, bind_cost, tick_cost, FamilySetup.countCells_val, Roster.length,
    Order.length, pure_cost, Nat.add_zero]
  exact (Nat.add_le_add le_rfl (Nat.add_le_add ha (Nat.add_le_add hc
    (Nat.add_le_add hd (singleParams_cost ht hv hk he))))).trans (Pw.bound1 T _ ht (by decide))

variable {ι D K : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    [Fintype K] [DecidableEq K] {d : ℕ} {L E : ι → D → ℚ} {θ : ι → ℚ}
    {β : K → ι → ℚ} {τ : K → ℚ} {ε ξ : ℚ} {T : ℕ}

variable (L E θ β τ) (sparse : ∀ i, (rowSupport (realRows E) i).card ≤ d) (μ : D → Bool → ℚ)

def chooseRun (n : ℕ) (hx : 0 < ξ) : PrefixRun D (K → Bool) := fun s x => do
  let b ← enumTest n d
  if b then cexact L E θ β τ μ s x else guardedRun L E θ β τ sparse μ hx s x

lemma chooseRun_bound (h : Budget L E θ β τ μ ε T) (p : Precision L ξ T)
    {n : ℕ} (hv : Fintype.card D ≤ n) (hn : n ≤ T) (hx : 0 < ξ) :
    EstimateBound (chooseRun L E θ β τ sparse μ n hx) ((runSize T d)^2) := by
  let U := runSize T d
  have hu := h.two.trans (le_size d h.two)
  have hsum : U + U ≤ U^2 := by unfold U; nlinarith
  have hl : U ≤ U^2 := Nat.le_self_pow (by decide) _
  constructor
  · intro s x
    refine (bind_add_le _ _ (enumTest_cost h.two hn d) ?_).trans hsum
    rw [enumTest_val]
    by_cases e : n < 2^d
    · rw [ite_eq_left (decide_eq_true e)]
      exact ((cexact_bound h (hv.trans e.le)).cost s x).trans (size_dominates _ h.two (by decide))
    · rw [ite_eq_right (by simpa only [decide_eq_true_eq] using e)]
      exact (guardedRun_bound h p sparse hx).cost s x
  · intro s x y
    simp only [chooseRun, bind_val, enumTest_val, decide_eq_true_eq]
    split
    next e =>
      exact ((cexact_bound h (hv.trans e.le)).fits s x y).mono
        ((size_dominates d h.two (by decide)).trans hl)
    · exact ((guardedRun_bound h p sparse hx).fits s x y).mono hl

/-- The measured accuracy drives the prefix calls. The measured length controls
all draws; only the public result index is transported. -/
def sampleStored (he : 0 < ε) (n : ℕ) (a : Roster (K → Bool)) (p : ℕ × ℚ)
    (hp : p = (GuardList.length (K → Bool) ε, GuardList.accuracy D (K → Bool) ε)) :
    Counted (Fin (GuardList.length (K → Bool) ε) → D → Bool) :=
  let run := chooseRun L E θ β τ sparse μ n
    (ξ := p.2) (by rw [hp]; exact GuardList.accuracy_pos D (K → Bool) he)
  let xs := csample μ run a p.1
  ⟨fun i => xs.val (Fin.cast (congrArg Prod.fst hp).symm i), xs.cost⟩

lemma sampleStored_eq (he : 0 < ε) (n : ℕ) (a : Roster (K → Bool)) (p : ℕ × ℚ)
    (hp : p = (GuardList.length (K → Bool) ε, GuardList.accuracy D (K → Bool) ε)) :
    sampleStored L E θ β τ sparse μ he n a p hp =
      csample μ (chooseRun L E θ β τ sparse μ n
        (GuardList.accuracy_pos D (K → Bool) he)) a (GuardList.length (K → Bool) ε) := by
  subst p
  rfl

def rationalList (he : 0 < ε) : Counted (Fin (GuardList.length (K → Bool) ε) → D → Bool) :=
  let setup := singleSetup D K (sourceSize L E θ β τ μ ε) ε
  let xs := sampleStored L E θ β τ sparse μ he setup.val.1 setup.val.2.1 setup.val.2.2
    (congrArg (fun z => z.2.2) (singleSetup_val D K (sourceSize L E θ β τ μ ε) ε))
  ⟨xs.val, setup.cost + xs.cost⟩

lemma rationalList_val (he : 0 < ε) :
    (rationalList L E θ β τ sparse μ he).val =
      if sourceSize L E θ β τ μ ε < 2^d then
        GuardList.sample (GuardList.labelTable K).val μ (exactLaw (GuardList.answer L E θ β τ) μ) (GuardList.length (K → Bool) ε)
      else constructX L E θ β τ sparse μ he := by
  simp only [rationalList, sampleStored_eq, singleSetup_val, csample_val, chooseRun, bind_val, enumTest_val, decide_eq_true_eq]
  split
  · simp only [cexact_val]
  · simp only [guardedRun_val, constructX]

abbrev exponent7 := 10000000*40*66*2*81

lemma rationalList_cost (he : 0 < ε) (h1 : ε ≤ 1) :
    (rationalList L E θ β τ sparse μ he).cost ≤ (base L E θ β τ μ ε)^(exponent7 * 2^d) := by
  let T := base L E θ β τ μ ε
  let U := (runSize T d)^2
  have h := budget_of_base (L := L) (E := E) (θ := θ) (β := β) (τ := τ) (μ := μ) he h1 (le_refl T)
  have hsu : runSize T d ≤ U := Nat.le_self_pow (by decide) _
  have ht := (le_size d h.two).trans hsu
  have hu := h.two.trans ht
  have hn : sourceSize L E θ β τ μ ε ≤ T := by unfold T base; omega
  have hv : Fintype.card D ≤ sourceSize L E θ β τ μ ε := by unfold sourceSize; omega
  have hb := chooseRun_bound L E θ β τ sparse μ h (single_precision h) hv hn
    (GuardList.accuracy_pos D (K → Bool) he)
  have hm := (length_bound h).trans ((size_ge d h.two (by decide)).trans hsu)
  have hs := (csample_cost μ _ (GuardList.labelTable K).val (fun i b => Fits.ofBits ((h.weights i b).trans ht)) hb.cost hb.fits _).trans
    (sample_poly hu (h.cols.trans ht) (h.labels.trans ht) hm le_rfl le_rfl)
  have hp := (singleSetup_cost D K h.two hn h.cols h.labels (Fits.ofBits h.bits)).trans
    ((size_ge d h.two (by decide)).trans hsu)
  have heq : U^81 = T^(exponent7 * 2^d) := by
    unfold U exponent7
    rw [size_pow, ← pow_mul, ← pow_mul]
    congr 1; ring
  have : Fact (2 ≤ U) := ⟨hu⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le (le_refl U)
  simp only [rationalList, sampleStored_eq, singleSetup_val]
  exact (Nat.add_le_add hp hs).trans ((Pw.bound1 U _ hu (by decide)).trans_eq heq)

/-- **Theorem 7**, with an actual supported sample, the finer draw length,
all subsequent events simultaneously, and both cost estimates. -/
theorem rational_list_clock [Nonempty K] (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1)
    (he : 0 < ε) (h1 : ε ≤ 1) :
    let r := Module.finrank ℝ (Submodule.span ℝ (Set.range (realRows L)))
    let n := sourceSize L E θ β τ μ ε
    let run := rationalList L E θ β τ sparse μ he
    0 < GuardList.length (K → Bool) ε ∧
    (∀ j, 0 < wordMass (A := fun _ : D => Bool) μ (run.val j)) ∧
    (∀ event : (K → Bool) → Bool,
      let f := event ∘ GuardList.answer L E θ β τ
      |eventFrequency (A := fun _ : D => Bool) run.val f - eventMass (A := fun _ : D => Bool) μ f| ≤ ε) ∧
    run.cost ≤ (base L E θ β τ μ ε)^(exponent7 * 2^d) ∧
    (base L E θ β τ μ ε)^(exponent7 * 2^d) ≤
      (n^(r + Fintype.card K) + ⌈1/ε⌉₊)^((15*exponent7) * 2^d) := by
  intro r n run
  have coarse := coarse_base (L := L) (E := E) (θ := θ) (β := β) (τ := τ) (ε := ε) (μ := μ)
    (r := r) independentSet_card_le (le_refl n)
  have hc := Nat.pow_le_pow_left coarse (exponent7 * 2^d)
  rw [← pow_mul, ← Nat.mul_assoc] at hc
  refine ⟨GuardList.length_pos _ he, ?_, ?_, rationalList_cost L E θ β τ sparse μ he h1, hc⟩
  · unfold run; rw [rationalList_val]; split
    · exact (enum_list (GuardList.answer L E θ β τ) μ (GuardList.labelTable K).val hw total he).1
    · exact (rational_list_explicit L E θ β τ sparse μ hw total he h1).2.1
  · intro event
    unfold run; rw [rationalList_val]; split
    · exact (enum_list (GuardList.answer L E θ β τ) μ (GuardList.labelTable K).val hw total he).2 event
    · exact ((rational_list_explicit L E θ β τ sparse μ hw total he h1).2.2 event).2

end
end ThresholdCounting.Gcost
