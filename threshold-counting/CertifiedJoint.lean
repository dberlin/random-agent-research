module

public import CertifiedPrefixCost

@[expose] public section
namespace ThresholdCounting.Certified.Panel
open Counted Finset ProductPanel Families

/-- Charge a scan of the family roster for the comparison and term orders,
pattern order, literal tables, thresholds and the two supplied arrays. -/
def fetch {α : Type} (H : ℕ) (r : Counted α) : Counted α := ⟨r.val, 10*H + r.cost⟩

lemma patternCount {F : Type} [Fintype F] (K : F → Type) [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (K i)] (i : F) : Fintype.card (K i → Bool) ≤ patterns K := by
  rw [Fintype.card_fun,Fintype.card_bool]
  exact FamilySetup.count_bound (K:=K) i

variable {I F : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
    [Fintype I] [∀ i, Fintype (A i)] [Fintype F] [DecidableEq F]
    {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] {d : ℕ} {ε : ℚ}
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k)) (fo : Order F)
    (f : ∀ i k, J i k → RationalTable A d) (a : ∀ i, K i → ℚ)
    (D U : ∀ i, K i → ℕ) (he : 0 < ε)

/-- The family search looks up its inputs, then runs only that family's
certified histogram. Its updates use exact original rational comparisons. -/
def loop (po : ∀ i, Order (K i → Bool)) (η : ℚ) (m : ℕ) {τ : ℚ} (ht : 0 < τ) :=
  clist fo po w letters io
    (fun s x i => fetch fo.items.length
      (query w letters io s x (ko i) (js i) (po i) (f i) (a i) (D i) (U i) ht))
    (fun i y => fetch fo.items.length (Close45.cans letters io ko js f a i y)) η m

/-- Generate all pattern orders, tolerances and round parameters once.
No prefix distributions or candidate word lists are supplied. -/
def run : Counted (List (Word A)) :=
  let p := FamilySetup.prepare fo ko io ε
  let xs := loop w letters io ko js fo f a D U p.val.po p.val.rate p.val.listLength
    (τ:=p.val.tolerance) (FamilySetup.prepare_pos fo ko io he)
  ⟨xs.val, p.cost + xs.cost⟩

lemma split_run :
    let p := FamilySetup.prepare fo ko io ε
    let xs := loop w letters io ko js fo f a D U p.val.po (rate ε)
      (listLength (patterns K) (Fintype.card F) ε) (tolerance_pos (I:=I) he)
    run w letters io ko js fo f a D U he = ⟨xs.val, p.cost + xs.cost⟩ := by
  let po := (FamilySetup.prepare fo ko io ε).val.po
  have eq {τ η : ℚ} {m : ℕ} (ht : 0 < τ) (hτ : τ = Families.tolerance I ε) (hη : η = rate ε)
      (hm : m = listLength (patterns K) (Fintype.card F) ε) :
      loop w letters io ko js fo f a D U po η m ht = loop w letters io ko js fo f a D U po
        (rate ε) (listLength (patterns K) (Fintype.card F) ε) (tolerance_pos (I:=I) he) := by
    subst τ η m; rfl
  have h := eq (FamilySetup.prepare_pos fo ko io he) (FamilySetup.prepare_tolerance fo ko io ε)
    (FamilySetup.prepare_rate fo ko io ε) (FamilySetup.prepare_listLength fo ko io ε)
  simp only [run, po] at h ⊢
  rw [h]

/-- The accuracy and support conclusions concern the returned list in storage
order. The only promise about U is for the full cleared score on each word. -/
theorem run_spec (hd : ∀ i, Clears (frac (f i) (a i)) (D i))
    (hu : ∀ i y k, (scores (cleared (frac (f i) (a i)) (D i)) y k).natAbs ≤ U i k)
    (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1) :
    let xs := (run w letters io ko js fo f a D U he).val
    xs.length = listLength (patterns K) (Fintype.card F) ε ∧
    (∀ x ∈ xs, 0 < wordMass w x) ∧
    ∀ (i : F) (event : (K i → Bool) → Bool),
      |eventFrequency xs.get (event ∘ Families.answers f a i) -
        eventMass w (event ∘ Families.answers f a i)| ≤ ε := by
  let ht := tolerance_pos (I:=I) he
  let est : Estimator I A (fun i => K i → Bool) := fun s x i =>
    estimate w letters io s x (ko i) (js i) (f i) (a i) (D i) (U i) ht
  have cert : Families.Valid w (Families.answers f a) est (Families.tolerance I ε) := by
    intro s x _
    have ok (i : F) := valid w letters io s x (ko i) (js i) (f i) (a i) (D i) (U i) ht
      (hd i) (hu i) hw total
    exact ⟨fun i => (ok i).1, fun i => (ok i).2⟩
  let m := listLength (patterns K) (Fintype.card F) ε
  let xs := Families.list w letters io (Families.answers f a) est (rate ε) m
  have eq : List.ofFn xs = (List.range m).map
      (word w letters io (Families.answers f a) est (rate ε)) := by
    refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
    simp [xs, Families.list]
  have out : (run w letters io ko js fo f a D U he).val = (List.ofFn xs).reverse := by
    rw [split_run, eq]
    let ps := (FamilySetup.prepare fo ko io ε).val.po
    exact clist_val fo ps w letters io (est:=est) (out:=Families.answers f a)
      (cest:=fun s x i => fetch fo.items.length
        (query w letters io s x (ko i) (js i) (ps i) (f i) (a i) (D i) (U i) ht))
      (cout:=fun i y => fetch fo.items.length (Close45.cans letters io ko js f a i y))
      (fun s x i => query_val w letters io s x (ko i) (js i) (ps i) (f i) (a i) (D i) (U i) ht
        (hd i) (hu i) hw total) (fun i y => Close45.cans_val letters io ko js f a i y) (rate ε) m
  rw [out]
  obtain ⟨supp, acc⟩ := list_spec (letters:=letters) hw total io he
    (patternCount K) cert
  refine ⟨by rw [List.length_reverse, List.length_ofFn], ?_, ?_⟩
  · intro y hy
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hy)
    exact supp j
  · intro i event
    rw [FamilyStored.frequency_reverse]
    exact acc i event

end ThresholdCounting.Certified.Panel
