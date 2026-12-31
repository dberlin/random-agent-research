module

public import GcostFamily

@[expose] public section

/-! Closed common-list clock and kernel dependency checks for Theorem 7. -/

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

variable [Nonempty F]

abbrev familyExponent := 10000000*40*66*2*10*65

lemma familyRun_cost (he : 0 < ε) (h1 : ε ≤ 1) :
    (familyRun L E θ β τ sparse μ he).cost ≤
      (Fintype.card F)^650 * (familyBase L E θ β τ μ ε)^(familyExponent * 2^d) := by
  let T := familyBase L E θ β τ μ ε
  let H := Fintype.card F
  let U := (runSize T d)^2
  let X := H * U
  let Z := X^10
  have h (f : F) := budget_each L E θ β τ μ he h1 f
  obtain ⟨f₀⟩ := ‹Nonempty F›
  have b := h f₀
  have ht : 2 ≤ T := b.two
  have hp : 1 ≤ H := Fintype.card_pos
  have hu : runSize T d ≤ U := Nat.le_self_pow (by decide) _
  have htu := (le_size d ht).trans hu
  have hux : U ≤ X := Nat.le_mul_of_pos_left _ hp
  have htx := htu.trans hux
  have hx := ht.trans htx
  have hxz : X ≤ Z := Nat.le_self_pow (by decide) _
  have hz := hx.trans hxz
  have hH : H ≤ X := Nat.le_mul_of_pos_right _ (by have := ht.trans htu; omega)
  have hk : Families.patterns K ≤ X := by
    unfold Families.patterns
    exact Finset.sup_le_iff.mpr fun i _ => (h i).patterns.trans htx
  have hm : familyLen K ε ≤ Z := family_length hx hk hH he (b.prec.trans htx)
  have hv := b.cols.trans htx
  have hw := fun i a => Fits.ofBits ((b.weights i a).trans htx)
  have he' := Fits.ofBits (b.bits.trans htx)
  have hη : Fits (Families.rate ε) Z := by
    have h2 : Fits (2 : ℚ) X := by simpa using Fits.natLe hx
    exact (he'.div h2).mono (by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ X) (show 2 ≤ 10 by decide)
      unfold Z; nlinarith)
  have hn : nMax L E θ β τ μ ε ≤ T := by unfold T familyBase; omega
  have hn' : Fintype.card D ≤ nMax L E θ β τ μ ε := by
    refine le_trans ?_ (le_sup (f := fun f => sourceSize (L f) (E f) (θ f) (β f) (τ f) μ ε) (mem_univ f₀))
    unfold sourceSize; omega
  have hb (f : F) := chooseRun_bound (L f) (E f) (θ f) (β f) (τ f) (sparse f) μ (h f)
    (family_precision (h f)) hn' hn (Families.tolerance_pos (I := D) he)
  have huz := hux.trans hxz
  have hans (f : F) (x : D → Bool) : (canswer (L f) (E f) (θ f) (β f) (τ f) x).cost ≤ Z :=
    (canswer_cost (h f) x).trans (((size_ge d ht (by decide)).trans hu).trans huz)
  have hr := Families.clist_cost (A := fun _ : D => Bool) (Ω := fun f => K f → Bool)
    (panelOrder F) (FamilySetup.orders (panelOrder F) (fun f => panelOrder (K f)) (Fintype.card F)).val μ (fun _ => letters) (panelOrder D)
    (cest := estRun L E θ β τ sparse μ he) (cout := fun f => canswer (L f) (E f) (θ f) (β f) (τ f))
    hη hw (fun s x f a => (hb f).fits s x a) (fun s x f => (hb f).cost s x) hans
    (N := Families.patterns K) (fun i => by
      rw [Order.length, Fintype.card_fun, Fintype.card_bool]
      exact le_sup (f := fun j => 2 ^ Fintype.card (K j)) (mem_univ i))
    (al := 2) (fun _ => le_rfl) (familyLen K ε)
  rw [Order.length, Order.length] at hr
  obtain ⟨hc, ha⟩ := Families.arith_poly hz (hH.trans hxz) (hk.trans hxz) (hv.trans hxz)
    hz hm (le_refl Z) (le_refl Z) huz hxz
  have hr' := hr.trans (Nat.add_le_add (Nat.mul_le_mul hc huz) ha)
  have hcm := (csizeMax_cost L E θ β τ μ hx hH (hn.trans htx)).trans (Nat.pow_le_pow_left hxz _)
  have hfp := familyReady_cost (D := D) (K := K) he hx hH hv hk (b.bits.trans htx) (b.prec.trans htx)
  have heq : Z^65 = H^650 * T^(familyExponent * 2^d) := by
    unfold Z X U familyExponent
    rw [size_pow, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul]
    congr 2; ring
  have : Fact (2 ≤ Z) := ⟨hz⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le (le_refl Z)
  unfold H T at heq
  rw [← heq]
  simp only [familyRun, bind_cost, pure_cost, tick_cost, Nat.add_zero,
    csizeMax_val, familyReady_val]
  exact (Nat.add_le_add hcm (Nat.add_le_add hfp (Nat.add_le_add hr' hm))).trans
    (Pw.bound1 Z _ hz (by decide))

/-- Theorem 7, separate families. One list, H-polynomial overhead with an
absolute exponent, and no cross-family width, rank or joint-law requirement. -/
theorem families_list_clock (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1)
    (he : 0 < ε) (h1 : ε ≤ 1) :
    let xs := familyWords L E θ β τ sparse μ he
    let run := familyRun L E θ β τ sparse μ he
    run.val = List.ofFn xs ∧ run.val.length = Families.listLength (Families.patterns K)
      (Fintype.card F) ε ∧ 0 < run.val.length ∧
    (∀ j, 0 < wordMass (A := fun _ : D => Bool) μ (xs j)) ∧
    (∀ f (event : (K f → Bool) → Bool),
      let p := event ∘ outputs L E θ β τ f
      |eventFrequency (A := fun _ : D => Bool) xs p - eventMass (A := fun _ : D => Bool) μ p| ≤ ε) ∧
    run.cost ≤ (Fintype.card F)^650 * (familyBase L E θ β τ μ ε)^(familyExponent * 2^d) := by
  intro xs run
  have hk (f : F) : Fintype.card (K f → Bool) ≤ Families.patterns K := by
    rw [Fintype.card_fun, Fintype.card_bool]
    exact le_sup (f := fun j => 2 ^ Fintype.card (K j)) (mem_univ f)
  have hs := Families.list_spec (A := fun _ : D => Bool) (letters := fun _ => letters)
    hw total (panelOrder D) he hk (family_valid L E θ β τ sparse μ hw total he h1)
  have hv : run.val = List.ofFn xs := familyRun_val L E θ β τ sparse μ he
  have hl : run.val.length = familyLen K ε := by rw [hv, List.length_ofFn]
  obtain ⟨f⟩ := ‹Nonempty F›
  exact ⟨hv, hl, hl.symm ▸ Families.listLength_pos he (Fintype.card_pos.trans_le (hk f)),
    hs.1, hs.2, familyRun_cost L E θ β τ sparse μ he h1⟩

#print axioms independentRoster_spec
#print axioms independentRoster_cost
#print axioms cwidths_val
#print axioms indices_full
#print axioms cprepare_val
#print axioms singleParams_val
#print axioms familyReady_val
#print axioms familyReady_cost
#print axioms csizeMax_val
#print axioms cguardA_val
#print axioms panel_bounds
#print axioms cestA_val
#print axioms guardedRun_val
#print axioms guardedRun_bound
#print axioms cexact_val
#print axioms cexact_bound
#print axioms crecover_val
#print axioms csample_val
#print axioms csample_cost
#print axioms rationalList_val
#print axioms rationalList_cost
#print axioms rational_list_clock
#print axioms familyRun_val
#print axioms familyRun_cost
#print axioms families_list_clock

end
end ThresholdCounting.Gcost
