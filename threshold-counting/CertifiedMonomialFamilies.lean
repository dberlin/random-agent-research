module
public import CertifiedMonomialSize
public import MonoFamiliesList

@[expose] public section
namespace ThresholdCounting.Certified.Succinct
open Counted Finset ProductPanel Families
variable {I F : Type} [DecidableEq I] [Fintype I] [Fintype F] [DecidableEq F]
  {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] {d : ℕ} {ε : ℚ}
  (c : Cube) (io : Order I) (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k))
  (po : ∀ i, Order (K i → Bool)) (fo : Order F)
  (f : ∀ i k, J i k → Monomial I) (hd : ∀ i k j, ((f i k j).support c).card ≤ d)
  (a : ∀ i, K i → ℚ) (D U : ∀ i, K i → ℕ) (he : 0 < ε)

/-- Each conditional distribution uses the certificate for just that
    family. Prefix restriction changes only the law on the cube. -/
def estimator : Estimator I (fun _ => Bool) (fun i => K i → Bool) := fun s x i =>
  estimate c io (ko i) (js i) (f i) (hd i) (a i) (D i) (U i) (tolerance_pos (I:=I) he) s x

omit [Fintype F] [DecidableEq F] in
lemma estimator_valid (h : ∀ i, Multiples (f i) (a i) (D i))
    (hu : ∀ i, Bounded c (f i) (a i) (D i) (U i)) :
    Families.Valid fairLaw (MonoFamilies.out c f a) (estimator c io ko js f hd a D U he)
      (Families.tolerance I ε) := by
  intro s x _
  have pin (i : F) := valid c io (ko i) (js i) (f i) (hd i) (a i) (D i) (U i)
    (tolerance_pos (I:=I) he) s x (h i) (hu i)
  exact ⟨fun i => (pin i).1, fun i => (pin i).2⟩

def words : Fin (listLength (patterns K) (Fintype.card F) ε) → I → Bool :=
  Families.list fairLaw (fun _ => boolRoster) io (MonoFamilies.out c f a)
    (estimator c io ko js f hd a D U he) (rate ε) (listLength (patterns K) (Fintype.card F) ε)

/-- The exact answer evaluation after selection uses the original coefficients,
    with no precision parameter derived from a product of widths. -/
def loop (eps η : ℚ) (m : ℕ) {τ : ℚ} (ht : 0 < τ) : Counted (List (I → Bool)) :=
  clist fo po fairLaw (fun _ => boolRoster) io
    (fun s x i => loaded fo.items.length
      (call c io (ko i) (js i) (po i) (f i) (hd i) (a i) (D i) (U i) ht s x))
    (fun i y => loaded fo.items.length
      (MonoFamilies.cans c io (ko i) (js i) (f i) (hd i) (a i) eps y)) η m

/-- FamilySetup generates the pattern dictionaries, learning rate, tolerance
    and exact round count. The monomial operations scan the original binary
    powers in place, without expanding or normalizing an assignment table. -/
def families : Counted (List (I → Bool)) :=
  let p := FamilySetup.prepare fo ko io ε
  let r := loop c io ko js p.val.po fo f hd a D U ε p.val.rate p.val.listLength
    (τ:=p.val.tolerance) (FamilySetup.prepare_pos fo ko io he)
  ⟨r.val,p.cost + r.cost⟩

lemma split_run :
    let p := FamilySetup.prepare fo ko io ε
    let r := loop c io ko js p.val.po fo f hd a D U ε (rate ε)
      (listLength (patterns K) (Fintype.card F) ε) (tolerance_pos (I:=I) he)
    families c io ko js fo f hd a D U he = ⟨r.val,p.cost + r.cost⟩ := by
  have eq {τ η : ℚ} {m : ℕ} (ht : 0 < τ) (hτ : τ = Families.tolerance I ε) (hη : η = rate ε)
      (hm : m = listLength (patterns K) (Fintype.card F) ε) :
      loop c io ko js (FamilySetup.prepare fo ko io ε).val.po fo f hd a D U ε η m ht =
      loop c io ko js (FamilySetup.prepare fo ko io ε).val.po fo f hd a D U ε (rate ε)
        (listLength (patterns K) (Fintype.card F) ε) (tolerance_pos (I:=I) he) := by
    subst τ η m; rfl
  have h := eq (FamilySetup.prepare_pos fo ko io he) (FamilySetup.prepare_tolerance fo ko io ε)
    (FamilySetup.prepare_rate fo ko io ε) (FamilySetup.prepare_listLength fo ko io ε)
  simp only [families,h]

omit [DecidableEq F] in
private lemma words_eq : List.ofFn (words c io ko js f hd a D U he) =
    (List.range (listLength (patterns K) (Fintype.card F) ε)).map
      (word fairLaw (fun _ => boolRoster) io (MonoFamilies.out c f a)
        (estimator c io ko js f hd a D U he) (rate ε)) := by
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  simp [words,Families.list]

theorem families_val (h : ∀ i, Multiples (f i) (a i) (D i))
    (hu : ∀ i, Bounded c (f i) (a i) (D i) (U i)) :
    (families c io ko js fo f hd a D U he).val =
      (List.ofFn (words c io ko js f hd a D U he)).reverse := by
  rw [split_run,words_eq]
  let ps := (FamilySetup.prepare fo ko io ε).val.po
  unfold loop
  apply clist_val fo ps fairLaw (fun _ => boolRoster) io (est := estimator c io ko js f hd a D U he)
    (out := MonoFamilies.out c f a)
  · exact fun s x i => call_val c io (ko i) (js i) (ps i) (f i) (hd i) (a i) (D i) (U i)
      (tolerance_pos (I:=I) he) s x (h i) (hu i)
  · exact fun i => MonoFamilies.cans_val c io (ko i) (js i) (f i) (hd i) (a i) ε

omit [DecidableEq F] in
theorem words_spec (h : ∀ i, Multiples (f i) (a i) (D i))
    (hu : ∀ i, Bounded c (f i) (a i) (D i) (U i)) :
    let xs := words c io ko js f hd a D U he
    (∀ j, 0 < wordMass fairLaw (xs j)) ∧
    ∀ (i : F) (event : (K i → Bool) → Bool),
      |eventFrequency xs (event ∘ comparisons (Monomial.value c) (f i) (a i)) -
        eventMass fairLaw (event ∘ comparisons (Monomial.value c) (f i) (a i))| ≤ ε :=
  list_spec (w := fairLaw) (letters := fun _ => boolRoster) (fun _ _ => by norm_num [fairLaw])
    (fun _ => by norm_num [fairLaw]) io he (MonoFamilies.pattern_bound K)
    (estimator_valid c io ko js f hd a D U he h hu)

end ThresholdCounting.Certified.Succinct
