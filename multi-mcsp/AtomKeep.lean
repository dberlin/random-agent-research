module

public import AtomColumns

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Finset Lookup Schedule Classical
variable {s : ℕ}

/-- The two guard bits followed by an ordinary binary mask. -/
def unpack (s : ℕ) (x : Point s) : Finset (Data s) :=
  univ.filter (fun j => (j.val = 0 ∧ x.2.1.val = 1) ∨
    (0 < j.val ∧ x.2.2.val.testBit (j.val - 1) = true))

lemma zero (x : Point s) : 0 ∈ unpack s x ↔ x.2.1.val = 1 := by simp [unpack]

lemma succ (x : Point s) (j : D s) : j.succ ∈ unpack s x ↔ x.2.2.val.testBit j.val = true := by
  simp [unpack]

lemma hit (z : Bool) (X : Finset (Data s)) :
    ∃ x : Point s, decide (x.1.val = 1) = z ∧ unpack s x = X := by
  obtain ⟨y,e⟩ := binary_full (univ.filter fun j : D s => j.succ ∈ X)
  let b : Bit := if z then 1 else 0
  let c : Bit := if 0 ∈ X then 1 else 0
  refine ⟨(b,c,y),by cases z <;> simp [b],?_⟩
  ext j
  cases j using Fin.cases with
  | zero => rw [zero]; by_cases h : 0 ∈ X <;> simp [c,h]
  | succ j =>
    rw [succ]
    simpa [binaryCode] using Finset.ext_iff.mp e j

def value (s : ℕ) (u : Slot s) (x : Point s) :=
  column s u (decide (x.1.val = 1)) (unpack s x)

lemma values (u v : Slot s) : (∀ x, value s u x ↔ value s v x) ↔ column s u = column s v := by
  constructor
  · intro agree
    funext z X
    obtain ⟨x,rfl,rfl⟩ := hit z X
    exact propext (agree x)
  · intro eq x; rw [value,value,eq]

/-- Retain exactly the first nonempty instance of each column, comparing
    complete functions rather than names of the two input gates. -/
def first (s : ℕ) (u : Slot s) := enabled s u ∧
  ∀ j : Fin (slots s), j.val < (numbering s u).val → enabled s ((numbering s).symm j) →
    ¬ ∀ x : Fin (cube s), value s ((numbering s).symm j) ((coordinates s).symm x) ↔
      value s u ((coordinates s).symm x)

lemma first_iff (u : Slot s) : first s u ↔ enabled s u ∧
    ∀ v, enabled s v → column s v = column s u → (numbering s u).val ≤ (numbering s v).val := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro h v hv eq
    by_contra! bad
    have e := h (numbering s v) bad
    rw [Equiv.symm_apply_apply] at e
    exact e hv (fun _ => (values v u).mpr eq _)
  · intro h j lt en equal
    have same : column s ((numbering s).symm j) = column s u := by
      apply (values _ _).mp
      intro x
      simpa only [Equiv.symm_apply_apply] using equal (coordinates s x)
    have le := h _ en same
    rw [Equiv.apply_symm_apply] at le
    exact lt.not_ge le

def dictionary (s : ℕ) := (univ.filter (enabled s)).image (column s)

def kept (s : ℕ) := univ.filter (first s)

lemma covers (s : ℕ) : (kept s).image (column s) = dictionary s := by
  ext g
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.1⟩)
  intro h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  let F := univ.filter fun v => enabled s v ∧ column s v = column s u
  have ok : u ∈ F := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2,rfl⟩
  obtain ⟨v,hv,le⟩ := exists_min_image F (fun v => (numbering s v).val) ⟨u,ok⟩
  obtain ⟨en,e⟩ := (mem_filter.mp hv).2
  exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,(first_iff v).mpr
    ⟨en,fun w hw h => le w (mem_filter.mpr ⟨mem_univ _,hw,h.trans e⟩)⟩⟩,e⟩

lemma dictionary_size (s : ℕ) : (kept s).card = (dictionary s).card ∧
    (dictionary s).card ≤ 2 * atoms s * count s * (dim s + 2) := by
  rw [← covers]
  have inj : Set.InjOn (column s) (kept s) := by
    intro x hx y hy eq
    obtain ⟨u,hu⟩ := (first_iff x).mp (mem_filter.mp hx).2
    obtain ⟨v,hv⟩ := (first_iff y).mp (mem_filter.mp hy).2
    exact (numbering s).injective (Fin.ext (le_antisymm (hu y v eq.symm) (hv x u eq)))
  rw [card_image_of_injOn inj]
  refine ⟨rfl,(card_le_univ _).trans ?_⟩
  rw [Fintype.card_congr (numbering s),Fintype.card_fin,slots]
  exact (by ac_rfl : (dim s+2)*(count s*(2*atoms s)) = 2*atoms s*count s*(dim s+2)).le

end Multi.UnorderedGap.Atoms
