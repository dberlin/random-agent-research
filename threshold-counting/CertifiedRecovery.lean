module

public import CertifiedDecode
public import CertifiedFamilyPrint

@[expose] public section
namespace ThresholdCounting.Certified.Records
open ProductPanel Counted Finset

variable {I K : Type} {A : I → Type} [DecidableEq I] [Fintype I]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {d : ℕ} {ε : ℚ}
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)

section Tables
variable [Fintype K] [DecidableEq K] {J : K → Type} [∀ k, Fintype (J k)]
    (ko : Order K) (js : ∀ k, Order (J k))
    (f : ∀ k, J k → RationalTable A d) (a : K → ℚ) (D U : K → ℕ) (he : 0 < ε)

/-- The list recovered by the charged readers has exactly the original
multiplicities, and includes every original comparison result. The cost
is summed over all coordinate and answer reads for all returned records. -/
theorem recover_tables (hd : Clears (frac f a) D)
    (hu : ∀ y k, (scores (cleared (frac f a) D) y k).natAbs ≤ U k)
    (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1) :
    let rs := (publish w letters io ko js f a D U he).val
    let xs := (tablesRun letters io f a w ko js D U he).val.1
    let test := comparisons RationalTable.value f a
    let L := tableInputSize w letters io ko js f a ε
    rs.map (unpack letters io ko) = List.ofFn (fun j =>
      (fun i => some (xs j i),fun k => some (test (xs j) k))) ∧
    (rs.map (decodingCost letters io ko)).sum ≤ rs.length * (9*L^2) := by
  intro rs xs test L
  have e : rs = List.ofFn (fun j => row letters io ko (xs j,test (xs j))) :=
    (publish_spec w letters io ko js f a D U he hd hu hw total).1
  constructor
  · rw [e,List.map_ofFn]
    exact congrArg List.ofFn (funext fun j => unpack_row letters io ko (xs j,test (xs j)))
  refine List.sum_map_le_mul rs _ ?_
  intro r hr
  rw [e,List.mem_ofFn] at hr
  obtain ⟨j,rfl⟩ := hr
  exact decoding_bound letters io ko (io.length.le.trans (tis_io w letters io ko js f a ε))
    (tis_letters w letters io ko js f a ε) (tis_ko w letters io ko js f a ε) _

end Tables

section Separate
variable {F : Type} [Fintype F] [DecidableEq F] [Nonempty F]
    {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)]
    (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k)) (fo : Order F)
    (f : ∀ i k, J i k → RationalTable A d) (a : ∀ i, K i → ℚ)
    (D U : ∀ i, K i → ℕ) (he : 0 < ε)

/-- Separate families print only words. Reading one fixed coordinate of
all records is a linear number of alphabet scans, without enumerating F. -/
theorem recover_families (hd : ∀ i, Clears (frac (f i) (a i)) (D i))
    (hu : ∀ i y k, (scores (cleared (frac (f i) (a i)) (D i)) y k).natAbs ≤ U i k)
    (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1) (i : I) :
    let rs := (publishFamilies w letters io ko js fo f a D U he).val
    let xs := (Panel.run w letters io ko js fo f a D U he).val
    (rs.map fun r => (readSymbol letters io r i).val) = xs.map (fun x => some (x i)) ∧
    (rs.map fun r => (readSymbol letters io r i).cost).sum ≤
      rs.length * (3*io.items.length + 3*(letters i).items.length) := by
  intro rs xs
  have eq : rs = xs.map (word letters io) :=
    (families_printed w letters io ko js fo f a D U he hd hu hw total).1
  constructor
  · rw [eq,List.map_map]
    exact List.map_inj_left.mpr (fun x _ => (read_word letters io x i).1)
  refine List.sum_map_le_mul rs _ ?_
  intro r hr
  rw [eq,List.mem_map] at hr
  obtain ⟨x,_,rfl⟩ := hr
  exact (read_word letters io x i).2

end Separate
end ThresholdCounting.Certified.Records
