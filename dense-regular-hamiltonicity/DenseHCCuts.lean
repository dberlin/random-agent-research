module

public import DenseHCMarkOrder
public import DenseHCExposure

@[expose] public section

namespace DenseHC.Factor
open scoped Classical
open Finset

variable {V I : Type} {f : V → V} {p : Labels V I} {S : Finset V}

/-- Delete exactly the marked successor edges. -/
def cut (f : V → V) (S : Finset V) : DGraph V := fun i j => i ∉ S ∧ f i = j

def arcType (p : Labels V I) (f : V → V) (i : V) := (p.row i, p.col (f i))

namespace cut

theorem end_iff (f : V → V) (S : Finset V) (i : V) : EndRow (cut f S) i ↔ i ∈ S := by
  exact ⟨fun h => Classical.byContradiction fun hn => h _ ⟨hn,rfl⟩, fun hi _ e => e.1 hi⟩

theorem start_iff (hi : Function.Injective f) (S : Finset V) (i : V) :
    StartCol (cut f S) (f i) ↔ i ∈ S := by
  constructor
  · exact fun h => Classical.byContradiction fun hn => h _ ⟨hn,rfl⟩
  · rintro h j ⟨hj,e⟩
    exact hj ((hi e).symm ▸ h)

theorem partialPerm (hi : Function.Injective f) (S : Finset V) : Partial (cut f S) where
  row e g := e.2.symm.trans g.2
  col e g := hi (e.2.trans g.2.symm)

theorem forest [Finite V] (hc : OneCycle f) (ne : S.Nonempty) : Forest (cut f S) where
  toPartial := partialPerm hc.inj S
  acyclic := by
    intro P hp i hi
    obtain ⟨a,ha⟩ := ne
    have closed : Closed f P := by
      intro j hj
      obtain ⟨_,⟨_,rfl⟩,hk⟩ := hp j hj
      exact hk
    obtain ⟨_,h,_⟩ := hp _ (hc _ closed i hi a)
    exact h.1 ha

theorem balance [Finite V] (hc : OneCycle f)
    (counts : ∀ a, Nat.card {i // i ∈ S ∧ p.row i = a} =
      Nat.card {i // i ∈ S ∧ p.col (f i) = a}) : Balanced p (cut f S) := by
  intro a
  let e : {i // i ∈ S ∧ p.col (f i) = a} → FreeC p (cut f S) a :=
    fun i => ⟨f i, (start_iff hc.inj S i).mpr i.2.1, i.2.2⟩
  have bij : Function.Bijective e := by
    constructor
    · exact fun _ _ he => Subtype.ext (hc.inj (congrArg Subtype.val he))
    · rintro ⟨j,hj,hc'⟩
      obtain ⟨i,rfl⟩ := hc.surj j
      exact ⟨⟨i,(start_iff hc.inj S i).mp hj,hc'⟩,rfl⟩
  have he : (fun i => EndRow (cut f S) i) = (fun i => i ∈ S) :=
    funext fun i => propext (end_iff f S i)
  unfold FreeR
  simp only [show EndRow (cut f S) = (fun i => i ∈ S) from he]
  exact (counts a).trans (Nat.card_congr (Equiv.ofBijective e bij))

/-- If each cut type has a representative stretch whose two end marks have
that same type, then every cut is monochromatic in any consistent coloring. -/
theorem wired [Finite V] (hc : OneCycle f)
    (pair : ∀ (P : V → Prop), (∀ i ∉ S, P i ↔ P (f i)) → ∀ i ∈ S,
      ∃ a ∈ S, ∃ b ∈ S, p.col (f a) = p.col (f i) ∧ p.row b = p.row i ∧ (P (f a) ↔ P b)) :
    Wired p (cut f S) := by
  intro P L fixed ends starts
  have along : ∀ i ∉ S, P i ↔ P (f i) := fun i hi => fixed _ _ ⟨hi,rfl⟩
  intro v w hv
  refine hc P ?_ v hv w
  intro i hi
  by_cases h : i ∈ S
  · obtain ⟨a,ha,b,hb,ea,eb,he⟩ := pair P along i h
    have hr := (ends i ((end_iff _ _ _).mpr h)).mp hi
    have hp := (ends b ((end_iff _ _ _).mpr hb)).mpr (eb.symm ▸ hr)
    have hl := (starts _ ((start_iff hc.inj _ _).mpr ha)).mp (he.mpr hp)
    exact (starts _ ((start_iff hc.inj _ _).mpr h)).mpr (ea ▸ hl)
  · exact (along _ h).mp hi

theorem wired_paired [Finite V] (hc : OneCycle f) (d : Listing f) {T : Finset (I × I)}
    (pairs : Paired d.rank (arcType p f) T S) : Wired p (cut f S) := by
  apply wired hc
  intro P along i hi
  obtain ⟨a,b,ha,hb,ea,eb,lt,_,gap⟩ := pairs.pair _ (pairs.only _ hi)
  exact ⟨a,ha,b,hb,congrArg Prod.snd ea,congrArg Prod.fst eb,d.between lt gap P along⟩

theorem count (f : V → V) (S : Finset V) :
    arcCount (cut f S) = size (fun i => i ∉ S) := by
  let emb : V → V × V := fun i => (i, f i)
  have hi : Function.Injective emb := fun _ _ he => congrArg Prod.fst he
  rw [← size_image hi]
  apply size_eq
  rintro ⟨i,j⟩
  constructor
  · rintro ⟨h,he⟩; exact ⟨i,h,Prod.ext rfl he⟩
  · rintro ⟨x,hx,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨hx,rfl⟩

end cut
end DenseHC.Factor
