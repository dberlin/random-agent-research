module

public import MonoPacketCost
public import FamilyStored
public import FamilySetup

@[expose] public section
namespace ThresholdCounting.MonoFamilies.PacketRead
open Counted ProductPanel Certified Certified.Records Families

variable {I F : Type} [DecidableEq I] [Fintype I] [Fintype F]
  {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] {d : ℕ}
  (c : Cube) (io : Order I) (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k)) (fo : Order F)
  (f : ∀ i k, J i k → Monomial I) (hd : ∀ i k j, ((f i k j).support c).card ≤ d)
  (a : ∀ i, K i → ℚ) (ε : ℚ)

/-- Publication counts repetitions in the actual order. Queries are selected
later; the print and read fees do not contain a degree-dependent exponent. -/
def Serves (Y : ℕ) (xs : List (I → Bool)) : Prop :=
  let out := printList io xs
  let H := Fintype.card F
  let m := listLength (patterns K) H ε
  0 < m ∧ out.val.length = m ∧ out.val = xs.map (encode io) ∧
  (∀ x ∈ xs, 0 < wordMass fairLaw x) ∧ out.cost ≤ (H+1)^60*Y^100 ∧
  ∀ (i : F) (po : Order (K i → Bool)) (event : (K i → Bool) → Bool),
    let r := ask c io ko js fo f hd a ε i (truth (ko i) po event) out.val
    let test := event ∘ comparisons (Monomial.value c) (f i) (a i)
    r.val = eventFrequency xs.get test ∧ r.val ∈ Set.Icc (0:ℚ) 1 ∧
    |r.val - eventMass fairLaw test| ≤ ε ∧ r.cost ≤ (H+1)^60*Y^100

theorem serve [Nonempty F] (he : 0 < ε) {Y : ℕ}
    (raw : ∀ i, monoInputSize io (ko i) (js i) (f i) (a i) ε ≤ Y)
    (hp : patterns K ≤ Y) (prec : ⌈1/ε⌉₊ ≤ Y) (xs : List (I → Bool))
    (D : Fin (listLength (patterns K) (Fintype.card F) ε) → I → Bool)
    (pos : 0 < listLength (patterns K) (Fintype.card F) ε) (eq : xs = (List.ofFn D).reverse)
    (support : ∀ j, 0 < wordMass fairLaw (D j))
    (acc : ∀ (i : F) (event : (K i → Bool) → Bool),
      |eventFrequency D (event ∘ comparisons (Monomial.value c) (f i) (a i)) -
        eventMass fairLaw (event ∘ comparisons (Monomial.value c) (f i) (a i))| ≤ ε) :
    Serves c io ko js fo f hd a ε Y xs := by
  classical
  subst xs
  obtain ⟨i₀⟩ := ‹Nonempty F›
  have len : (List.ofFn D).reverse.length = listLength (patterns K) (Fintype.card F) ε := by
    rw [List.length_reverse,List.length_ofFn]
  have fee := fees c io ko js fo f hd a he raw hp prec _ len
  unfold Serves
  intro out H m
  refine ⟨pos,?_,print_val io _,?_,(fee i₀ ((FamilySetup.prepare fo ko io ε).val.po i₀)
    (fun _ => false)).1,fun i po event => ?_⟩
  · unfold out
    rw [print_val,List.length_map]
    exact len
  · intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hx)
    exact support j
  · intro r test
    have read : r.val = eventFrequency (List.ofFn D).reverse.get test := by
      unfold r out test
      rw [print_val,ask_val]
    refine ⟨read,?_,?_,(fee i po event).2⟩
    · rw [read]
      exact eventFrequency_mem (pos.trans_eq len.symm) _ _
    · rw [read,FamilyStored.frequency_reverse (A:=fun _ : I => Bool)]
      exact acc i event

end ThresholdCounting.MonoFamilies.PacketRead
