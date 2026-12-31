module
public import MixedCertifiedEstimate

@[expose] public section
namespace ThresholdCounting.Mixed.CertifiedFamilies
open Counted Finset ParityScope ProductPanel MixedInput
variable {I F : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  {K : F → Type} [∀ f, Fintype (K f)] [∀ f, DecidableEq (K f)]
  {J : ∀ f, K f → Type} [∀ f k, Fintype (J f k)] {d R : ℕ}
  (P : ∀ f, MixedInput I (K f) (J f) d) (O : MeanOracle R) (io : Order I)
  (ko : ∀ f, Order (K f)) (js : ∀ f k, Order (J f k)) (D U : ∀ f, K f → ℕ)
  (fo : Order F) {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (q : ℕ) {ε : ℚ} (he : 0 < ε)

/-- One shared normalization pass, before conditioning any coordinates. -/
def bank : Counted (∀ f, Prepared I (K f) ((P f).Mk (ko f))) :=
  let t := Families.cfillD (Q := fun f => Option (Prepared I (K f) ((P f).Mk (ko f))))
    (fun f => do let z ← (P f).prepareAt io (ko f) (D f) (U f) q; pure (some z)) (fun _ => none) fo.items
  have full (f) : (t.val f).isSome := by
    simp only [t, Families.cfillD_val, bind_val, pure_val, Option.isSome_some]
  ⟨fun f => (t.val f).get (full f), t.cost⟩

omit [Fintype I] [Fintype F] [∀ f k, Fintype (J f k)] in
theorem bank_val : (bank P io ko D U fo q).val = fun f => (P f).expectedAt (ko f) (D f) (U f) q := by
  funext f
  apply Option.some.inj
  simp only [bank, Option.some_get, Families.cfillD_val, bind_val, pure_val, prepareAt_val]

def loop (po : ∀ f, Order (K f → Bool)) (rate : ℚ) (m : ℕ) {τ : ℚ} (ht : 0 < τ) :
    Counted (List (Bits I)) := do
  let z ← bank P io ko D U fo q
  let w ← prepareLaw io hp
  Families.clist fo po (fun i b => if b then (w i).1 else (w i).2.1) (fun _ => mbools) io
    (fun s x f => afterRead (Fintype.card F) (invoke P O io ko js po hp q ht s x f (z f)))
    (fun f y => afterRead (Fintype.card F) ((P f).cansFrom (ko f) (js f) (z f) y)) rate m

def run : Counted (List (Bits I)) :=
  let a := FamilySetup.prepare fo ko io ε
  let r := loop P O io ko js D U fo hp q a.val.po a.val.rate a.val.listLength
    (τ := a.val.tolerance) (FamilySetup.prepare_pos fo ko io he)
  ⟨r.val, a.cost + r.cost⟩

omit [∀ f k, Fintype (J f k)] in
theorem split_run :
    let data := FamilySetup.prepare fo ko io ε
    let r := loop P O io ko js D U fo hp q data.val.po (Families.rate ε)
      (Families.listLength (Families.patterns K) (Fintype.card F) ε) (Families.tolerance_pos (I:=I) he)
    run P O io ko js D U fo hp q he = ⟨r.val,data.cost+r.cost⟩ := by
  have eq {η τ : ℚ} {m : ℕ} (ht : 0 < τ) (et : τ = Families.tolerance I ε)
      (er : η = Families.rate ε) (em : m = Families.listLength (Families.patterns K) (Fintype.card F) ε) :
      let go := loop P O io ko js D U fo hp q (FamilySetup.prepare fo ko io ε).val.po
      go η m ht = go (Families.rate ε) (Families.listLength (Families.patterns K) (Fintype.card F) ε)
        (Families.tolerance_pos (I:=I) he) := by subst η τ m; rfl
  have a := eq (FamilySetup.prepare_pos fo ko io he) (FamilySetup.prepare_tolerance fo ko io ε)
    (FamilySetup.prepare_rate fo ko io ε) (FamilySetup.prepare_listLength fo ko io ε)
  dsimp only at a
  simp only [run,a]

omit [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F] [∀ f, Fintype (K f)]
    [∀ f, DecidableEq (K f)] [∀ f k, Fintype (J f k)] in
lemma law_eq : (fun i (b : Bool) => if b then (lawSpec hp i).1 else (lawSpec hp i).2.1) = bitLaw p := rfl

noncomputable def words := Families.list (bitLaw p) (fun _ => mbools) io (fun f => (P f).answer)
  (estimate P O io ko js D U hp q (Families.tolerance_pos (I:=I) he)) (Families.rate ε)
  (Families.listLength (Families.patterns K) (Fintype.card F) ε)

theorem run_val (v : ValidAt P ko D U q R) :
    (run P O io ko js D U fo hp q he).val = (List.ofFn (words P O io ko js D U hp q he)).reverse := by
  let po := (FamilySetup.prepare fo ko io ε).val.po
  have eq : List.ofFn (words P O io ko js D U hp q he) =
      (List.range (Families.listLength (Families.patterns K) (Fintype.card F) ε)).map
        (Families.word (bitLaw p) (fun _ => mbools) io (fun f => (P f).answer)
          (estimate P O io ko js D U hp q (Families.tolerance_pos (I:=I) he)) (Families.rate ε)) := by
    refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
    simp [words, Families.list]
  rw [split_run, eq]
  simp only [loop, bind_val, bank_val, prepareLaw_val, law_eq]
  exact Families.clist_val (est := estimate P O io ko js D U hp q (Families.tolerance_pos (I:=I) he))
    (out := fun f => (P f).answer)
    (cest := fun s x f => afterRead (Fintype.card F)
      (call P O io ko js D U po hp q (Families.tolerance_pos (I:=I) he) s x f))
    (cout := fun f y => afterRead (Fintype.card F) ((P f).cansFrom (ko f) (js f)
      ((P f).expectedAt (ko f) (D f) (U f) q) y)) fo po (bitLaw p) (fun _ => mbools) io
    (fun s x f => call_val P O io ko js D U po hp q v _ s x f)
    (fun f y => (P f).readAnswersAt (ko f) (js f) (D f) (U f) (v.clears f) y) _ _

/-- One and the same list of the prescribed length for all families,
    with no read or mask-count condition across their union. -/
theorem list_spec (v : ValidAt P ko D U q R) (hr : ε ≤ 1) :
    let ys := words P O io ko js D U hp q he
    (run P O io ko js D U fo hp q he).val = (List.ofFn ys).reverse ∧
    (∀ j, 0 < wordMass (bitLaw p) (ys j)) ∧ ∀ f (e : (K f → Bool) → Bool),
    |eventFrequency ys (e ∘ (P f).answer) - eventMass (bitLaw p) (e ∘ (P f).answer)| ≤ ε :=
  ⟨run_val P O io ko js D U fo hp q he v,
    Families.list_spec (letters := fun _ => mbools) (bitLaw_nonneg hp) (bitLaw_total p) io he
      (card_le_patterns (K:=K)) (valid P O io ko js D U hp q v _ ((Families.tolerance_le he).trans hr))⟩

end ThresholdCounting.Mixed.CertifiedFamilies
