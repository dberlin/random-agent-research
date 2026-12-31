module

public import AtomIndices

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Exec Finset Lookup Classical

abbrev second (v m : ℕ) := modulus (modulus v m) m
abbrev subsets (v m : ℕ) := masks (second v m) 0 m

def rows (v m : ℕ) := modulus v m * (second v m * (subsets v m).card)

def rowIndex (v m : ℕ) :
    (Fin (modulus v m) × Fin (second v m) × Fin (subsets v m).card) ≃ Fin (rows v m) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def accepts (v m : ℕ) (x : Fin v) (r : Fin (rows v m)) :=
  let i := (rowIndex v m).symm r
  let y := hash _ m i.2.1 (hash v m i.1 x)
  (select (subsets v m) i.2.2).val.testBit y.val = true

lemma realizes {v m : ℕ} (a : Fin (modulus v m)) (b : Fin (second v m))
    (W : Finset (Fin (second v m))) (le : W.card ≤ m) :
    ∃ r : Fin (rows v m), ∀ x, accepts v m x r ↔ hash _ m b (hash v m a x) ∈ W := by
  obtain ⟨u,e⟩ := binary_full W
  have mem : u ∈ subsets v m := mem_filter.mpr ⟨mem_univ _,Nat.zero_le _,e ▸ le⟩
  let c := number (subsets v m) ⟨u,mem⟩
  refine ⟨rowIndex v m (a,b,c),fun x => ?_⟩
  rw [accepts,Equiv.symm_apply_apply]
  have eq : select (subsets v m) c = u := congrArg Subtype.val
    ((number (subsets v m)).symm_apply_apply ⟨u,mem⟩)
  simp only [eq,← e,binaryCode,mem_filter,mem_univ,true_and]

/-- Canonical, duplicate-free enumeration of the triples (x,y,W). The
    truth patterns may coincide, which does not affect the dictionary. -/
theorem universal {v m : ℕ} (S : Finset (Fin v)) (h : S.card ≤ m) (f : Fin v → Bool) :
    ∃ r : Fin (rows v m), ∀ i ∈ S, accepts v m i r ↔ f i = true := by
  obtain ⟨a,ha⟩ := injects S h
  obtain ⟨b,hb⟩ := injects (S.image (hash v m a)) (card_image_le.trans h)
  let g := fun i => hash _ m b (hash v m a i)
  let W := (S.filter fun i => f i = true).image g
  have le : W.card ≤ m := card_image_le.trans ((card_filter_le _ _).trans h)
  obtain ⟨r,hr⟩ := realizes a b W le
  refine ⟨r,fun i hi => (hr i).trans ?_⟩
  constructor
  · intro mem
    obtain ⟨j,hj,eq⟩ := mem_image.mp mem
    obtain ⟨hs,hit⟩ := mem_filter.mp hj
    have same : j = i := ha hs hi (hb (mem_image_of_mem _ hs) (mem_image_of_mem _ hi) eq)
    exact same ▸ hit
  · exact fun hit => mem_image_of_mem g (mem_filter.mpr ⟨hi,hit⟩)

end Multi.UnorderedGap.Atoms
