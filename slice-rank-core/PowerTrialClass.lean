module

public import PowerTrialCorrection

/-! One complete trial for the prescribed-direction argument. Its
reference bases and interpolation operators are fixed before any
surviving sides, tests, or assigned sublists are quantified. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Passive
open Classical Finset Module PivotSchedule ListPack TwoFlags

variable {I J K L F : Type} [Fintype I] [Fintype J] [Field F]
  {X : I → Type} {Y : J → Type} [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]
  (H : SimpleGraph I) (G : SimpleGraph J) (C : I → J → Prop)
  (a : ∀ i, X i → L) (b : ∀ j, Y j → L)
  (T : (∀ j, Y j) → (∀ i, X i) → F) (c : I → K)
  (s E h ε : ℝ) (D : ∀ i, Finset (X i))

abbrev weight (E : ℝ) := 1/(16*(1+E))

structure TrialData (cap : ℕ) where
  S : ∀ i, Finset (X i)
  Q : Finset (∀ j, Y j)
  ok : Test H G C a b D S Q
  small : ∀ i, (S i).card ≤ cap
  short : Q.card ≤ cap
  near : (1-ε)*trialMaximum H G C a b T s (weight E) D ≤
    weighted s (weight E) (subfamily T S Q)
  d : ∀ k j, Basis (refAxes c S (reference H C a b D S Q) Q k j) F
    (refAxes c S (reference H C a b D S Q) Q k j → F)
  z : ∀ k j, refAxes c S (reference H C a b D S Q) Q k j → ℝ
  opt : ∀ k, Optimum s (multiplier (weight E))
    (fun _ : Unit => pack (subfamily T (patch c S (reference H C a b D S Q) k) Q)) (d k) (z k)
  plan : Interpolation H a (reference H C a b D S Q)
    (ownSpace c S (reference H C a b D S Q)
      (fun k i => levelSpan F (d k (some i)) (z k (some i)) h))

variable {H G C a b T c s E h ε D} {cap : ℕ}

namespace TrialData
variable (t : TrialData H G C a b T c s E h ε D cap)

def used := footprint a b t.S (flatten t.plan.piv) t.Q

theorem used_card : t.used.all.card ≤ (Fintype.card I + Fintype.card J) * cap +
    ∑ i, (t.plan.piv i).card := by
  simpa only [used,flatten_size] using footprint_card b a t.S (flatten t.plan.piv) t.Q t.small t.short

theorem price (hs : 1 < s) (hh : 0 < h) (proper : ∀ i j, H.Adj i j → c i ≠ c j) :
    ((∑ i, (t.plan.piv i).card : ℕ) : ℝ) ≤ Fintype.card I *
      (trialMaximum H G C a b T s (weight E) D / h^(s-1)) := by
  simpa only [flatten_size] using interpolation_price hs hh c t.d t.z t.opt
    (fun k => (t.ok.reference_patch c proper k).upper T) t.plan

variable {N U : ∀ i, Finset (X i)} {R : Finset (∀ j, Y j)}

def output (sub : ∀ i, N i ⊆ D i) (gone : ∀ i, ∀ x ∈ N i, a i x ∉ t.used.all)
    (r : ∀ j, Y j) :=
  t.plan.corrected (Interpolation.survivor_in sub gone) (T r)

/-- The class bound uses the maximum on this trial's own available
alphabets. An arbitrary output index can point to any assigned member. -/
theorem class_bound [Nonempty I] [Fintype K] {P : Type}
    (hs : 1 < s) (hs' : s ≤ 2) (hE : 0 ≤ E)
    (budget : trialMaximum H G C a b T s (weight E) D ≤ E)
    (proper : ∀ i j, H.Adj i j → c i ≠ c j)
    (hh : 0 < h) (cut : Fintype.card I*h ≤ 1/8 ∨ (s = 2 ∧ Fintype.card I*h ≤ 1/4))
    (sub : ∀ i, N i ⊆ D i) (gone : ∀ i, ∀ x ∈ N i, a i x ∉ t.used.all)
    (later : Test H G C a b N U R) (assigned : ∀ r ∈ R, Disjoint t.used.active (tupleLabels b r))
    (member : P → R) :
    energy s (fun _ => 1) (fun u => fun y : ∀ i, U i =>
      t.output sub gone (member u).val (fun i => pick later.inside i (y i))) ≤
        payment s * Fintype.card K * ε * trialMaximum H G C a b T s (weight E) D := by
  have old : Test H G C a b D U R :=
    {later with inside := fun i => Subset.trans (later.inside i) (sub i)}
  let Z := fun i => t.S i ∪ flatten t.plan.piv i ∪ U i
  obtain ⟨inside,large⟩ := t.ok.enlarge t.plan.safe (flatten_sub t.plan.piv) old
    (fun i x hx => gone i x (later.inside i hx)) assigned
  have inc : ∀ i, N i ⊆ reference H C a b D t.S t.Q i := Interpolation.survivor_in sub gone
  have alive : ∀ i, ∀ x ∈ N i, a i x ∉ activeLabels a (flatten t.plan.piv) :=
    fun i x hx hmem => gone i x hx (mem_union_left _ (mem_union_right _ hmem))
  obtain ⟨M,kill,eq⟩ := t.plan.compare (Z:=Z) inc alive later.inside inside
    (fun _ _ hx => mem_union_right _ hx) (fun _ _ hx => mem_union_left _ (mem_union_right _ hx))
  let g (u : P) : ↥(t.Q ∪ R) := ⟨(member u).val,mem_union_right _ (member u).property⟩
  have bound := patch_gap hs hs' hE budget c T t.d t.z t.opt
    (fun k => (t.ok.reference_patch c proper k).upper T) t.near (large.upper T)
    (fun _ _ hx => mem_union_left _ (mem_union_left _ hx)) subset_union_left
    (pick inside) (fun _ _ => rfl) M g hh cut kill
  have same : (fun u => act M (subfamily T Z (t.Q ∪ R) (g u))) =
      fun u => fun y : ∀ i, U i => t.output sub gone (member u).val
        (fun i => pick later.inside i (y i)) := funext fun u => eq (T (member u).val)
  rw [same] at bound
  exact bound

#print axioms used_card
#print axioms price
#print axioms class_bound
end TrialData
end SliceCore.TensorTransport.Power.Passive
