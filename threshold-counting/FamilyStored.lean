module

public import FamilySetup
public import Close45Families

@[expose] public section

/-! Theorem 5 on finite product alphabets, including construction of the
answer alphabets and all scalar parameters of the simultaneous loop. -/

namespace ThresholdCounting.FamilyStored
open Counted Finset ProductPanel

/-- The empirical law can be read from the returned list itself, in storage order. -/
lemma frequency_reverse {I : Type} {A : I → Type} {n : ℕ} (D : Fin n → Word A)
    (p : Word A → Bool) :
    eventFrequency (List.ofFn D).reverse.get p = eventFrequency D p := by
  let g (m : ℕ) (x : Word A) := if p x then (m : ℚ)⁻¹ else 0
  have h (xs : List (Word A)) : eventFrequency xs.get p = (xs.map (g xs.length)).sum := by
    rw [eventFrequency, ← List.sum_ofFn]
    change (List.ofFn (g xs.length ∘ xs.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [h, List.length_reverse, List.length_ofFn, List.map_reverse, List.sum_reverse,
    List.map_ofFn, List.sum_ofFn]
  rfl

variable {I : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
  [Fintype I] [∀ i, Fintype (A i)]
  {F : Type} [Fintype F] [DecidableEq F] {K : F → Type} [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (K i)] {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] {d : ℕ}
  (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
  (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k)) (fo : Order F)
  (f : ∀ i k, J i k → RationalTable A d) (a : ∀ i, K i → ℚ) {ε : ℚ}

/-- The stored orders drive both the pattern histogram after each pinned
Theorem 1 call and the weight updates. The stored tolerance is passed to
every call, and the stored rate and length control the rounds. -/
def loop (po : ∀ i, Order (K i → Bool)) (η : ℚ) (m : ℕ) {τ : ℚ} (ht : 0 < τ) :
    Counted (List (Word A)) :=
  Families.clist fo po w letters io
    (fun s x i => Close45.ccall letters io ko js po f a ht (Families.pin w s x) i)
    (Close45.cans letters io ko js f a) η m

/-- No list of answer patterns, round count, or derived precision is input. -/
def run (he : 0 < ε) : Counted (List (Word A)) :=
  let data := FamilySetup.prepare fo ko io ε
  let r := loop w letters io ko js fo f a data.val.po data.val.rate data.val.listLength
    (τ := data.val.tolerance) (FamilySetup.prepare_pos fo ko io he)
  ⟨r.val, data.cost + r.cost⟩

lemma loop_eq (he : 0 < ε) (po : ∀ i, Order (K i → Bool)) {η τ : ℚ} {m : ℕ}
    (ht : 0 < τ) (et : τ = Families.tolerance I ε) (er : η = Families.rate ε)
    (em : m = Families.listLength (Families.patterns K) (Fintype.card F) ε) :
    loop w letters io ko js fo f a po η m ht = Close45.cfamList w letters io ko js po fo f a he := by
  subst τ η m
  rfl

/-- Exact accounting: the setup is executed once, outside all pinned calls. -/
theorem run_split (he : 0 < ε) :
    let data := FamilySetup.prepare fo ko io ε
    let r := Close45.cfamList w letters io ko js data.val.po fo f a he
    run w letters io ko js fo f a he = ⟨r.val, data.cost + r.cost⟩ := by
  have h := loop_eq w letters io ko js fo f a he (FamilySetup.prepare fo ko io ε).val.po
    (FamilySetup.prepare_pos fo ko io he) (FamilySetup.prepare_tolerance fo ko io ε)
    (FamilySetup.prepare_rate fo ko io ε) (FamilySetup.prepare_listLength fo ko io ε)
  simp only [run, h]

theorem run_val (he : 0 < ε) :
    (run w letters io ko js fo f a he).val =
      (List.ofFn (Families.tableList w letters io ko js f a he)).reverse := by
  let po := (FamilySetup.prepare fo ko io ε).val.po
  rw [run_split, Families.ofFn_tableList]
  exact Families.clist_val fo po w letters io
    (est := Families.tableEstimator letters io ko js f a (Families.tolerance_pos (I := I) he) w)
    (fun s x i => Close45.ccall_val letters io ko js po f a _ (Families.pin w s x) i)
    (fun i y => Close45.cans_val letters io ko js f a i y) (Families.rate ε) _

/-- The support and all event guarantees are for the actual returned list, not
for a second run of the solver. This also covers the empty list of families. -/
theorem run_spec (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1)
    (he : 0 < ε) (hr : ε ≤ 1) :
    let xs := (run w letters io ko js fo f a he).val
    xs.length = Families.listLength (Families.patterns K) (Fintype.card F) ε ∧
    (∀ x ∈ xs, 0 < wordMass w x) ∧
    ∀ (i : F) (event : (K i → Bool) → Bool),
      |eventFrequency xs.get (event ∘ Families.answers f a i) -
        eventMass w (event ∘ Families.answers f a i)| ≤ ε := by
  rw [run_val]
  obtain ⟨supp, events⟩ := Families.family_list w letters io ko js f a he hw total hr
  refine ⟨by rw [List.length_reverse, List.length_ofFn], ?_, ?_⟩
  · intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hx)
    exact supp j
  · intro i event
    rw [frequency_reverse]
    exact events i event

/-- With no families the initial dictionary is empty and there are no rounds. -/
theorem run_empty [IsEmpty F] (he : 0 < ε) :
    (run w letters io ko js fo f a he).val = [] ∧
    (run w letters io ko js fo f a he).cost ≤ (Fintype.card I + scalarBits ε + ⌈1 / ε⌉₊) ^ 32 := by
  have hF : Fintype.card F = 0 := Fintype.card_eq_zero
  have hfo : fo.items = [] := List.length_eq_zero_iff.mp (fo.length.trans hF)
  have hN : Families.patterns K = 0 := by simp [Families.patterns]
  have hm : Families.listLength (Families.patterns K) (Fintype.card F) ε = 0 := by
    simp [Families.listLength, hN]
  have hc := FamilySetup.prepare_cost fo ko io (L := Fintype.card I + scalarBits ε)
    he (by omega) (by omega) (by omega)
  rw [hN, Nat.add_zero] at hc
  rw [run_split]
  simp only [Close45.cfamList, hm, Families.clist, Families.croot, hfo, Families.crun,
    Families.cones, Families.cfillD, bind_cost, pure_cost, bind_val, pure_val, Nat.add_zero,
    Families.readCharge, Families.listReads, tick_cost, List.map_nil, List.sum_nil,
    Nat.zero_mul]
  exact ⟨by trivial, hc⟩

lemma combine {Y H d : ℕ} (hY : 2 ≤ Y) :
    (Y + H) ^ 32 + (H + 1) ^ 60 * Y ^ (198200 * 2 ^ d) ≤
      (H + 1) ^ 60 * Y ^ (198201 * 2 ^ d) := by
  have hh : 1 ≤ H + 1 := by omega
  have : Fact (2 ≤ Y) := ⟨hY⟩
  have : Fact (1 ≤ H + 1) := ⟨hh⟩
  have : Pw Y (H + 1) Y 1 0 := ⟨by simp⟩
  have : Pw Y (H + 1) H 0 1 := ⟨by simp⟩
  have : Pw Y (H + 1) (H + 1) 0 1 := ⟨by simp⟩
  rw [mul_comm ((H + 1) ^ 60) (Y ^ (198201 * 2 ^ d))]
  refine Pw.bound Y (H + 1) _ hY hh ?_ (by rw [Nat.zero_mul]; decide)
  have := Nat.one_le_two_pow (n := d)
  omega

/-- **Theorem 5 including paid setup.** The length, support and event guarantee
refer to the stored words. The input and width maxima remain per-family;
there is no product of widths across different families. -/
theorem families_bit_cost [Nonempty F] (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1)
    (he : 0 < ε) (hr : ε ≤ 1) :
    let r := run w letters io ko js fo f a he
    let m := Families.listLength (Families.patterns K) (Fintype.card F) ε
    0 < m ∧ r.val.length = m ∧
    (∀ x ∈ r.val, 0 < wordMass w x) ∧
    (∀ (i : F) (event : (K i → Bool) → Bool),
      |eventFrequency r.val.get (event ∘ Families.answers f a i) -
        eventMass w (event ∘ Families.answers f a i)| ≤ ε) ∧
    r.cost ≤ (Fintype.card F + 1) ^ 60 *
      (Close45.maxInput w letters io ko js f a ε + Close45.maxWidth f a + ⌈1 / ε⌉₊) ^
        (198201 * 2 ^ d) := by
  obtain ⟨i₀⟩ := ‹Nonempty F›
  obtain ⟨hlen, hsupp, hev⟩ := run_spec w letters io ko js fo f a hw total he hr
  have hp : 0 < Families.patterns K :=
    lt_of_lt_of_le (by positivity) (FamilySetup.count_bound (K := K) i₀)
  refine ⟨Families.listLength_pos he hp, hlen, hsupp, hev, ?_⟩
  let L := Close45.maxInput w letters io ko js f a ε
  let B := Close45.maxWidth f a
  let Y := L + B + ⌈1 / ε⌉₊
  have h₀ : tableInputSize w letters io (ko i₀) (js i₀) (f i₀) (a i₀) ε ≤ L :=
    le_sup (f := fun i => tableInputSize w letters io (ko i) (js i) (f i) (a i) ε) (mem_univ i₀)
  have hI := (tis_io w letters io (ko i₀) (js i₀) (f i₀) (a i₀) ε).trans h₀
  have hε := (tis_eps w letters io (ko i₀) (js i₀) (f i₀) (a i₀) ε).trans h₀
  have hY : 2 ≤ Y := (tis_two w letters io (ko i₀) (js i₀) (f i₀) (a i₀) ε).trans
    (h₀.trans (by unfold Y; omega))
  have hN : Families.patterns K ≤ B := by
    refine Finset.sup_le fun i _ => ?_
    have h := (panel_parameters (widths (f i) (a i))).1
    rw [Fintype.card_fun, Fintype.card_bool] at h
    exact h.trans (le_sup (f := fun i => PanelCost.size (widths (f i) (a i))) (mem_univ i))
  have setup : (FamilySetup.prepare fo ko io ε).cost ≤ (Y + Fintype.card F) ^ 32 :=
    (FamilySetup.prepare_cost fo ko io (L := L + Fintype.card F) he
      (by omega) (by omega) (by omega)).trans (Nat.pow_le_pow_left (by unfold Y; omega) _)
  have core := (Close45.families_bit_cost w letters io ko js (FamilySetup.prepare fo ko io ε).val.po
    fo f a hw total he hr).2.2
  rw [run_split]
  exact (Nat.add_le_add setup core).trans (combine hY)

#print axioms run_split
#print axioms run_val
#print axioms run_spec
#print axioms run_empty
#print axioms families_bit_cost

end ThresholdCounting.FamilyStored
