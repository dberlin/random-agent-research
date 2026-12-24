module

public import FourRows
public import Essential
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
noncomputable section
namespace SliceCore.Block.FullPair
open Classical

abbrev Axis := Bool × Bool
abbrev out : Axis := (false,false)
abbrev fst : Axis := (false,true)
abbrev snd : Axis := (true,false)
abbrev last : Axis := (true,true)

abbrev axes (O X Y Z : Type) : Axis → Type
  | (false,false) => O
  | (false,true) => X
  | (true,false) => Y
  | (true,true) => Z

variable {O X Y Z F : Type} [Field F] {t k : ℕ}

abbrev Point (O X Y Z : Type) := ∀ i, axes O X Y Z i

def point (o : O) (x : X) (y : Y) (z : Z) : Point O X Y Z
  | (false,false) => o
  | (false,true) => x
  | (true,false) => y
  | (true,true) => z

abbrev Slots (t k : ℕ) := Fin t ⊕ Fin t ⊕ Fin (k*k-1) ⊕ Fin t

def fixed : Slots t k → Finset Axis
  | .inl _ => {fst}
  | .inr (.inl _) => {snd}
  | .inr (.inr (.inl _)) => {fst,snd}
  | .inr (.inr (.inr _)) => {fst,last}

def free : Slots t k → Finset Axis
  | .inl _ => {out,snd,last}
  | .inr (.inl _) => {out,fst,last}
  | .inr (.inr (.inl _)) => {out,last}
  | .inr (.inr (.inr _)) => {out,snd}

private theorem different (i : Slots t k) : fixed i ≠ free i := by
  rcases i with _ | _ | _ | _ <;> simp only [fixed,free] <;> decide

def slotCut (i : Slots t k) : Pattern Axis where
  parts := {fixed i,free i}
  nonempty := by
    intro B h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> rcases i with _ | _ | _ | _ <;> simp [fixed,free]
  unique := by
    intro a
    have comp : a ∈ fixed i ↔ a ∉ free i := by
      rcases a with ⟨_ | _, _ | _⟩ <;> rcases i with _ | _ | _ | _ <;>
        simp only [fixed,free] <;> decide
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h : a ∈ fixed i
    · refine ⟨fixed i, ⟨Or.inl rfl,h⟩, ?_⟩
      rintro B ⟨rfl | rfl,mem⟩
      · rfl
      · exact (comp.mp h mem).elim
    · have hf := not_not.mp (mt comp.mpr h)
      refine ⟨free i, ⟨Or.inr rfl,hf⟩, ?_⟩
      rintro B ⟨rfl | rfl,mem⟩
      · exact (h mem).elim
      · rfl

def cuts (t k : ℕ) (j : Fin (Fintype.card (Slots t k))) : Pattern Axis :=
  slotCut ((Fintype.equivFin (Slots t k)).symm j)

private theorem two_blocks (T : Point O X Y Z → F) :
    Rectangular.Realizes T (cuts t k) ↔
    ∃ f g : Slots t k → Point O X Y Z → F,
      (∀ i p r, (∀ a ∈ fixed i, p a = r a) → f i p = f i r) ∧
      (∀ i p r, (∀ a ∈ free i, p a = r a) → g i p = g i r) ∧
      ∀ p, T p = ∑ i, f i p * g i p := by
  let e := Fintype.equivFin (Slots t k)
  have part (i : Slots t k) : (cuts t k (e i)).parts = {fixed i,free i} := by
    simp [e,cuts,slotCut]
  constructor
  · rintro ⟨h,dep,eq⟩
    refine ⟨fun i => h (e i) (fixed i), fun i => h (e i) (free i),
      fun i => dep _ _ (by rw [part]; simp), fun i => dep _ _ (by rw [part]; simp), ?_⟩
    intro p
    rw [eq, ← e.sum_comp]
    simp [part, different]
  · rintro ⟨f,g,hf,hg,eq⟩
    refine ⟨fun j B => if B = fixed (e.symm j) then f (e.symm j) else g (e.symm j), ?_, ?_⟩
    · intro j B hB
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [part, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl
      · simpa using hf i
      · simpa [Ne.symm (different i)] using hg i
    · intro p
      rw [eq, ← e.sum_comp (fun j => ∏ B ∈ (cuts t k j).parts,
        (if B = fixed (e.symm j) then f (e.symm j) else g (e.symm j)) p)]
      simp [part, different, Ne.symm (different _)]

def table (T : O → X × Y × Z → F) (p : Point O X Y Z) : F :=
  T (p out) (p fst,p snd,p last)

/-- The shared fixed blocks and row-dependent multipliers are equivalent to
actual set partitions, in both directions and with no restriction on factors. -/
theorem realizes_iff [Nonempty O] [Nonempty X] [Nonempty Y] [Nonempty Z]
    (T : O → X × Y × Z → F) :
    Rectangular.Realizes (table T) (cuts t k) ↔
    ∃ H : FourList X Y Z F t k, ∀ o, H.Generates (T o) := by
  rw [two_blocks]
  constructor
  · rintro ⟨f,g,hf,hg,eq⟩
    obtain ⟨o₀⟩ := ‹Nonempty O›
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    obtain ⟨z₀⟩ := ‹Nonempty Z›
    refine ⟨⟨fun i x => f (.inl i) (point o₀ x y₀ z₀),
      fun i y => f (.inr (.inl i)) (point o₀ x₀ y z₀),
      fun i x y => f (.inr (.inr (.inl i))) (point o₀ x y z₀),
      fun i x z => f (.inr (.inr (.inr i))) (point o₀ x y₀ z)⟩, fun o => ?_⟩
    refine ⟨fun i y z => g (.inl i) (point o x₀ y z),
      fun i x z => g (.inr (.inl i)) (point o x y₀ z),
      fun i z => g (.inr (.inr (.inl i))) (point o x₀ y₀ z),
      fun i y => g (.inr (.inr (.inr i))) (point o x₀ y z₀), ?_⟩
    intro x y z
    refine (eq (point o x y z)).trans ?_
    simp only [Slots, Fintype.sum_sum_type, add_assoc]
    refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_))
    all_goals
      apply Finset.sum_congr rfl
      intro i _
      refine congrArg₂ (· * ·) (hf _ _ _ ?_) (hg _ _ _ ?_)
      all_goals
        intro a ha
        simp only [fixed, free, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with (rfl | rfl | rfl) <;> rfl
  · rintro ⟨H,all⟩
    choose u v w l eq using all
    let f : Slots t k → Point O X Y Z → F
      | .inl i, p => H.left i (p fst)
      | .inr (.inl i), p => H.right i (p snd)
      | .inr (.inr (.inl i)), p => H.pair i (p fst) (p snd)
      | .inr (.inr (.inr i)), p => H.mixed i (p fst) (p last)
    let g : Slots t k → Point O X Y Z → F
      | .inl i, p => u (p out) i (p snd) (p last)
      | .inr (.inl i), p => v (p out) i (p fst) (p last)
      | .inr (.inr (.inl i)), p => w (p out) i (p last)
      | .inr (.inr (.inr i)), p => l (p out) i (p snd)
    refine ⟨f,g,?_,?_,?_⟩
    · rintro (i | i | i | i) p r same <;> simp only [f] <;>
        congr 1 <;> apply same <;> simp [fixed]
    · rintro (i | i | i | i) p r same <;> simp only [g] <;>
        congr 1 <;> apply same <;> simp [free]
    · intro p
      simpa only [table, Slots, Fintype.sum_sum_type, f, g, add_assoc] using
        eq (p out) (p fst) (p snd) (p last)

#check realizes_iff
#print axioms realizes_iff
end SliceCore.Block.FullPair
