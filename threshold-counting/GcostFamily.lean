module

public import GcostFamilyParams
public import GcostList

@[expose] public section

/-! Theorem 7 for separate families. The gate sets I f, K f and their sizes can
vary with f. No estimator or answer-evaluation hypothesis is passed to the clock. -/

namespace ThresholdCounting.Gcost
open Finset Counted ProductPanel Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Gcost
open scoped Classical
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 100000

variable {F D : Type} [Fintype F] [DecidableEq F] [Fintype D] [DecidableEq D]
  {I K : F → Type} [∀ f, Fintype (I f)] [∀ f, DecidableEq (I f)]
  [∀ f, Fintype (K f)] [∀ f, DecidableEq (K f)] {d : ℕ} {ε : ℚ}
  (L E : ∀ f, I f → D → ℚ) (θ : ∀ f, I f → ℚ) (β : ∀ f, K f → I f → ℚ) (τ : ∀ f, K f → ℚ)
  (sparse : ∀ f i, (rowSupport (realRows (E f)) i).card ≤ d) (μ : D → Bool → ℚ)

/-- The maximum *input* length, used for the branch test. -/
def nMax (ε : ℚ) := univ.sup fun f => sourceSize (L f) (E f) (θ f) (β f) (τ f) μ ε

/-- Input lengths are the lengths of the supplied records. Read each record,
then compare lengths; this maximum, unlike the complexity parameters, is used
to select the algorithm. -/
def csizeMax (ε : ℚ) :=
  cmaxM (fun f => do
    let n := sourceSize (L f) (E f) (θ f) (β f) (τ f) μ ε
    tick n
    pure n) (panelOrder F).items

omit [DecidableEq D] [∀ f, DecidableEq (I f)] [∀ f, DecidableEq (K f)] in
lemma csizeMax_val : (csizeMax L E θ β τ μ ε).val = nMax L E θ β τ μ ε := by
  simp only [csizeMax, cmaxM_val, bind_val, pure_val, foldr_max_eq_sup, Order.complete, nMax]

omit [DecidableEq D] [∀ f, DecidableEq (I f)] [∀ f, DecidableEq (K f)] in
lemma csizeMax_cost {T : ℕ} (ht : 2 ≤ T) (hf : Fintype.card F ≤ T) (hn : nMax L E θ β τ μ ε ≤ T) :
    (csizeMax L E θ β τ μ ε).cost ≤ T^20 := by
  have : Fact (2 ≤ T) := ⟨ht⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le hf
  have := pw_of_le (le_refl T)
  have hw (f : F) : sourceSize (L f) (E f) (θ f) (β f) (τ f) μ ε ≤ T :=
    (le_sup (f := fun j => sourceSize (L j) (E j) (θ j) (β j) (τ j) μ ε) (mem_univ f)).trans hn
  unfold csizeMax
  refine (cmaxM_cost _ _ (c := T) (G := T) (fun f _ => ?_) (fun f _ => ?_)).trans ?_
  · simp only [bind_cost, tick_cost, pure_cost, Nat.add_zero]; exact hw f
  · exact (hw f).trans Nat.lt_two_pow_self.le
  · rw [Order.length]; exact Pw.bound1 T _ ht (by decide)

/-- The maxima are taken separately, never by combining gates of different families. -/
def familyBase (ε : ℚ) := nMax L E θ β τ μ ε +
    (univ.sup fun f => widthStar (L f) (E f) (θ f) (β f) (τ f)) +
    ⌈((univ.sup fun f => termsA (L f) : ℕ) : ℚ) / ε⌉₊

def outputs (f : F) := GuardList.answer (L f) (E f) (θ f) (β f) (τ f)

def estRun (he : 0 < ε) (s : Finset D) (x : D → Bool) (f : F) :=
  chooseRun (L f) (E f) (θ f) (β f) (τ f) (sparse f) μ (nMax L E θ β τ μ ε)
    (Families.tolerance_pos (I := D) he) s x

def familyEst (he : 0 < ε) : Families.Estimator D (fun _ : D => Bool) (fun f => K f → Bool) :=
  fun s x f => (estRun L E θ β τ sparse μ he s x f).val

omit [DecidableEq F] in
lemma family_valid (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1) (he : 0 < ε) (h1 : ε ≤ 1) :
    Families.Valid (A := fun _ : D => Bool) μ (outputs L E θ β τ)
      (familyEst L E θ β τ sparse μ he) (Families.tolerance D ε) := by
  have hp := Families.tolerance_pos (I := D) he
  have hl := (Families.tolerance_le (I := D) he).trans h1
  intro s x _
  have hs (f : F) := prefixLawX_spec (L f) (E f) (θ f) (β f) (τ f) (sparse f) μ
    hw total _ hp hl s x
  constructor
  · intro f o
    simp only [familyEst, estRun, chooseRun, bind_val]
    split
    · rw [cexact_val]
      exact sum_nonneg fun y _ => by
        split
        · exact prod_nonneg fun i _ => fixed_nonneg hw s x i _
        · exact le_rfl
    · rw [guardedRun_val]; exact (hs f).1 o
  · intro f S
    have ha : ∑ a ∈ S, GuardList.atom (GuardList.fixed μ s x) (outputs L E θ β τ f) a =
        eventMass (A := fun _ : D => Bool) (Families.pin (A := fun _ : D => Bool) μ s x)
          (fun y => decide (outputs L E θ β τ f y ∈ S)) := by
      rw [← fixed_eq_pin μ s x]
      exact Families.atom_sum (A := fun _ : D => Bool) _ _ S
    rw [← ha]
    simp only [familyEst, estRun, chooseRun, bind_val]
    split
    · simp only [cexact_val, exactLaw, outputs, sub_self, abs_zero]; exact hp.le
    · simp only [guardedRun_val]
      exact ((hs f).2.2 S).trans (by linarith only [hp])

abbrev familyLen (K : F → Type) [∀ f, Fintype (K f)] (ε : ℚ) :=
  Families.listLength (Families.patterns K) (Fintype.card F) ε

def familyWords (he : 0 < ε) := Families.list (A := fun _ : D => Bool) μ (fun _ => letters)
  (panelOrder D) (outputs L E θ β τ) (familyEst L E θ β τ sparse μ he) (Families.rate ε) (familyLen K ε)

/-- Generate the full answer orders and the scalar parameters in one pass
through the shared family setup. The stored tolerance is positive. -/
def familyReady (D : Type) [Fintype D] (K : F → Type) [∀ f, Fintype (K f)]
    [∀ f, DecidableEq (K f)] (he : 0 < ε) :
    Counted ((∀ f, Order (K f → Bool)) × ℕ × {ξ : ℚ // 0 < ξ} × ℚ) :=
  let p := FamilySetup.prepare (panelOrder F) (fun f => panelOrder (K f)) (panelOrder D) ε
  ⟨(p.val.po, p.val.listLength, ⟨p.val.tolerance,
    FamilySetup.prepare_pos (panelOrder F) (fun f => panelOrder (K f)) (panelOrder D) he⟩,
    p.val.rate), p.cost⟩

omit [DecidableEq D] [∀ f, Fintype (I f)] [∀ f, DecidableEq (I f)] in
lemma familyReady_val (he : 0 < ε) :
    (familyReady D K he).val =
      ((FamilySetup.orders (panelOrder F) (fun f => panelOrder (K f)) (Fintype.card F)).val,
       familyLen K ε, ⟨Families.tolerance D ε, Families.tolerance_pos (I := D) he⟩,
       Families.rate ε) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (Subtype.ext ?_) ?_)) <;>
    simp only [familyReady, FamilySetup.prepare_val, familyLen]

omit [DecidableEq D] [∀ f, Fintype (I f)] [∀ f, DecidableEq (I f)] in
lemma familyReady_cost (he : 0 < ε) {X : ℕ} (hx : 2 ≤ X) (hf : Fintype.card F ≤ X)
    (hv : Fintype.card D ≤ X) (hk : Families.patterns K ≤ X) (hb : scalarBits ε ≤ X)
    (hp : ⌈1 / ε⌉₊ ≤ X) : (familyReady D K he).cost ≤ (X^10)^32 := by
  refine (FamilySetup.prepare_cost (panelOrder F) (fun f => panelOrder (K f)) (panelOrder D)
    he hf hv hb).trans (Nat.pow_le_pow_left ?_ _)
  have h : 3 ≤ X^2 := by nlinarith
  calc X + Families.patterns K + ⌈1 / ε⌉₊ ≤ 3 * X := by omega
       _ ≤ X^2 * X := Nat.mul_le_mul_right _ h
       _ = X^3 := (pow_succ _ 2).symm
       _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

def familyRun (he : 0 < ε) : Counted (List (D → Bool)) := do
  let n ← csizeMax L E θ β τ μ ε
  let data ← familyReady D K he
  let p := data.2
  let ys ← Families.clist (panelOrder F) data.1
    (A := fun _ : D => Bool) μ (fun _ => letters) (panelOrder D)
    (fun s x f => chooseRun (L f) (E f) (θ f) (β f) (τ f) (sparse f) μ n p.2.1.property s x)
    (fun f => canswer (L f) (E f) (θ f) (β f) (τ f)) p.2.2 p.1
  tick p.1
  pure ys.reverse

lemma familyRun_val (he : 0 < ε) : (familyRun L E θ β τ sparse μ he).val =
    List.ofFn (familyWords L E θ β τ sparse μ he) := by
  simp only [familyRun, bind_val, pure_val, csizeMax_val, familyReady_val]
  change (Families.clist (panelOrder F) (FamilySetup.orders (panelOrder F) (fun f => panelOrder (K f)) (Fintype.card F)).val
    (A := fun _ : D => Bool) μ (fun _ => letters) (panelOrder D)
    (estRun L E θ β τ sparse μ he) (fun f => canswer (L f) (E f) (θ f) (β f) (τ f))
    (Families.rate ε) (familyLen K ε)).val.reverse = _
  rw [Families.clist_val (est := familyEst L E θ β τ sparse μ he) (out := outputs L E θ β τ)
    _ _ _ _ _ (fun _ _ _ => rfl) (fun _ _ => canswer_val _) _ _, List.reverse_reverse]
  refine List.ext_getElem (by simp) fun j _ _ => ?_
  simp [familyWords, Families.list]

omit [DecidableEq F] [DecidableEq D] [∀ f, DecidableEq (I f)] [∀ f, DecidableEq (K f)] in
lemma budget_each (he : 0 < ε) (h1 : ε ≤ 1) (f : F) :
    Budget (L f) (E f) (θ f) (β f) (τ f) μ ε (familyBase L E θ β τ μ ε) := by
  refine budget_of_base he h1 (Nat.add_le_add (Nat.add_le_add
    (le_sup (f := fun i => sourceSize (L i) (E i) (θ i) (β i) (τ i) μ ε) (mem_univ f))
    (le_sup (f := fun i => widthStar (L i) (E i) (θ i) (β i) (τ i)) (mem_univ f)))
    (Nat.ceil_mono (div_le_div_of_nonneg_right ?_ he.le)))
  exact Nat.cast_le.mpr (le_sup (f := fun i => termsA (L i)) (mem_univ f))

end
end ThresholdCounting.Gcost
