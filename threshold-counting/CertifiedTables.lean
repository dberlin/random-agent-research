module

public import CertifiedRun

@[expose] public section
namespace ThresholdCounting.Certified
open Counted Finset ProductPanel

variable {K I : Type} {A : I → Type} {J : K → Type} {d L : ℕ} {ε : ℚ}

/-- Encoding length of the supplied multiplier and the range certificate.
Only its bit width, rather than its numerical magnitude, enters the setup. -/
def certificateSize [Fintype K] (D U : K → ℕ) :=
  ∑ i, (scalarBits (D i : ℚ) + (extraBits (U i) + 1))

lemma certificate_le [Fintype K] (D U : K → ℕ) (i : K) :
    scalarBits (D i : ℚ) + (extraBits (U i) + 1) ≤ certificateSize D U :=
  single_le_sum (f := fun k => scalarBits (D k : ℚ) + (extraBits (U k) + 1))
    (fun _ _ => Nat.zero_le _) (mem_univ i)

variable [DecidableEq I] [∀ i, Fintype (A i)]
    (letters : ∀ i, Roster (A i)) (io : Order I)
    (f : ∀ i, J i → RationalTable A d) (a : K → ℚ)

/-- Look up the original rational entry. In particular, never form the
product of the table denominators to perform this access. -/
def readTable (i : K) : Option (J i) → Word A → Counted ℚ
  | none, _ => do
    tick (scalarBits (a i))
    cneg (a i)
  | some j, x => do
    let q := (f i j).value x
    tick (wordAddr letters io (f i j).scope + scalarBits q)
    pure q

lemma readTable_val (i : K) (j : Option (J i)) (x : Word A) :
    (readTable letters io f a i j x).val = (frac f a i j).value x := by
  cases j with
  | none =>
    simp only [readTable, bind_val, cneg_val, frac, withThreshold, LocalFraction.value,
      Int.cast_neg, neg_div, Rat.num_div_den]
  | some j => exact ((f i j).fraction_value x).symm

variable [Fintype K] [∀ i, Fintype (J i)] [Fintype I]

lemma read_bounds (hI : Fintype.card I ≤ L)
    (ha : ∀ i, (letters i).items.length ≤ L) (ht : tableBits f a ≤ L) (i : K)
    (j : Option (J i)) (x : Word A) :
    (readTable letters io f a i j x).cost ≤ L + (L + 3)^2 + (L * L + 1 + L) ∧
    Fits ((frac f a i j).value x) L := by
  have hi := (tableV_le f a i).trans ht
  rw [← readTable_val letters io f a i j x]
  cases j with
  | none =>
    have hv : scalarBits (a i) ≤ L := (Nat.le_add_right _ _).trans hi
    simp only [readTable, bind_cost, bind_val, tick_cost, cneg_val, cneg_cost, opCost, scalarBits_zero]
    refine ⟨?_, (Fits.ofBits hv).neg⟩
    have := Nat.pow_le_pow_left (show scalarBits (a i) + 2 + 1 ≤ L + 3 by omega) 2
    omega
  | some j =>
    have hd := (bits_le_tableV f a i j).trans hi
    have hq : scalarBits ((f i j).value x) ≤ L :=
      (entry_bits_le (f i j) (fun k => x k)).trans (by omega)
    have haddr := (wordAddr_le ha io (f i j).scope).trans
      (Nat.add_le_add (Nat.mul_le_mul hI hI) (Nat.add_le_add_right (Nat.mul_le_mul_right _ hI) 1))
    have : L * L ≤ (L + 3)^2 := by nlinarith
    simp only [readTable, bind_cost, bind_val, tick_cost, pure_val, pure_cost]
    exact ⟨by omega, Fits.ofBits hq⟩

def tableSource (hI : Fintype.card I ≤ L) (ha : ∀ i, (letters i).items.length ≤ L)
    (ht : tableBits f a ≤ L) : Source A d (fun i => Option (J i)) L
      (L + (L + 3)^2 + (L * L + 1 + L)) where
  data := frac f a
  access := readTable letters io f a
  value := readTable_val letters io f a
  cost i j x := (read_bounds letters io f a hI ha ht i j x).1
  fits i j x := (read_bounds letters io f a hI ha ht i j x).2

variable [DecidableEq K] [∀ i, DecidableEq (A i)]

def tablesRun (w : ∀ i, A i → ℚ) (ko : Order K) (js : ∀ i, Order (J i))
    (D U : K → ℕ) (he : 0 < ε) :=
  let N := 2 * tableInputSize w letters io ko js f a ε + certificateSize D U
  have hN : tableInputSize w letters io ko js f a ε ≤ N := by unfold N; omega
  let G := tableSource letters io f a ((tis_io w letters io ko js f a ε).trans hN)
    (fun i => (tis_letters w letters io ko js f a ε i).trans hN)
    ((tis_bits w letters io ko js f a ε).trans (Nat.le_add_right _ (certificateSize D U)))
  have hD (i) : scalarBits (D i : ℚ) ≤ N := by
    have := certificate_le D U i
    unfold N; omega
  (integer G D hD).cexecute w letters io ko (termOrder ko js) (options js)
    (fun i => extraBits (U i)) he

/-- Theorem 1 with supplied denominator multiples and sharper score bounds.
The law in the conclusion is that of the original weak comparisons. -/
theorem tables (w : ∀ i, A i → ℚ) (ko : Order K) (js : ∀ i, Order (J i))
    (D U : K → ℕ) (hd : Clears (frac f a) D)
    (hu : ∀ x i, (scores (cleared (frac f a) D) x i).natAbs ≤ U i)
    (hw : ∀ i x, 0 ≤ w i x) (total : ∀ i, ∑ x, w i x = 1) (he : 0 < ε) :
    let N := 2 * tableInputSize w letters io ko js f a ε + certificateSize D U
    let b := fun i => extraBits (U i)
    let m := CScore.ecount io ko b he
    let out := tablesRun letters io f a w ko js D U he
    0 < m ∧ (∀ j, 0 < wordMass w (out.val.1 j)) ∧
      (∀ j i, out.val.2 j i = comparisons RationalTable.value f a (out.val.1 j) i) ∧
      (∀ event : (K → Bool) → Bool,
        let g := event ∘ comparisons RationalTable.value f a
        eventFrequency out.val.1 g ∈ Set.Icc (0 : ℚ) 1 ∧
        |eventFrequency out.val.1 g - eventMass w g| ≤ 3 * ε / 4) ∧
      out.cost ≤ (N + ⌈1/ε⌉₊ + PanelCost.size b) ^ (2 * (18620 * 2^d)) := by
  intro N b m
  have hN : tableInputSize w letters io ko js f a ε ≤ N := by unfold N; omega
  have h2 := (tis_two w letters io ko js f a ε).trans hN
  have hI := (tis_io w letters io ko js f a ε).trans hN
  have ha := fun i => (tis_letters w letters io ko js f a ε i).trans hN
  have ht := (tis_bits w letters io ko js f a ε).trans (Nat.le_add_right _ (certificateSize D U))
  let G := tableSource letters io f a hI ha ht
  have hD (i) : scalarBits (D i : ℚ) ≤ N := by
    have := certificate_le D U i
    unfold N; omega
  have hU (i) : extraBits (U i) ≤ N := by
    have := certificate_le D U i
    unfold N; omega
  have hc : N + (N + 3)^2 + (N * N + 1 + N) ≤ N ^ 8 := by
    have h64 := Nat.pow_le_pow_left h2 6
    have hh : N ^ 8 = N ^ 6 * N ^ 2 := by ring
    rw [hh]
    exact le_trans (b := 64 * N ^ 2) (by nlinarith) (Nat.mul_le_mul_right _ h64)
  have h := run_spec G D w letters io ko js U he hD (fun i j => (f i j).fraction) a rfl hd hu hw total
    h2 hI ((tis_ko w letters io ko js f a ε).trans hN) ha
    (fun i x => (tis_weight w letters io ko js f a ε i x).trans hN)
    (fun i => (tis_js w letters io ko js f a ε i).trans hN)
    ((tis_len w letters io ko js f a ε).trans hN) ((tis_eps w letters io ko js f a ε).trans hN) hU hc
  have heq : comparisons LocalFraction.value (fun i j => (f i j).fraction) a =
      comparisons RationalTable.value f a := by
    funext x i
    simp only [comparisons, RationalTable.fraction_value]
  simp only [heq] at h
  exact h

#print axioms ThresholdCounting.Certified.tables
end ThresholdCounting.Certified
