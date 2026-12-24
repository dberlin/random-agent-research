module

public import Selector
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
noncomputable section
namespace Multi.Counting
open Finset Classical

variable {D : Type} {j k : ℕ}

private abbrev Pin (D : Type) (j : ℕ) := Option D ⊕ Fin j
private abbrev Op (D : Type) (j : ℕ) := Fin 3 × Pin D j × Pin D j
private abbrev Code (D : Type) (j k : ℕ) := (Fin j → Op D j) × (Fin k → Pin D j)

private def read (x : Fin j → Table D) : Pin D j → Table D
  | .inl none => guard D
  | .inl (some i) => mono {i}
  | .inr i => x i

private def eval (x : Fin j → Table D) (p : Op D j) : Table D :=
  if p.1 = 0 then both (read x p.2.1) (read x p.2.2)
  else if p.1 = 1 then either (read x p.2.1) (read x p.2.2)
  else neg (read x p.2.1)

private def Agree (W : Finset (Table D)) (x y : Fin j → Table D) :=
  ∀ i, x i ∈ W → y i = x i

private theorem pin {W : Finset (Table D)} {x : Fin j → Table D} {f : Table D}
    (cover : ∀ g ∈ W, ∃ i, x i = g) (h : Has W f) :
    ∃ p, ∀ y, Agree W x y → read y p = f := by
  rcases h with (rfl | ⟨a, rfl⟩) | hf
  · exact ⟨.inl none, fun _ _ => rfl⟩
  · exact ⟨.inl (some a), fun _ _ => rfl⟩
  · obtain ⟨i, rfl⟩ := cover _ hf
    exact ⟨.inr i, fun _ h => h i hf⟩

private theorem op {W : Finset (Table D)} {x : Fin j → Table D} {f : Table D}
    (cover : ∀ g ∈ W, ∃ i, x i = g) (h : Step W f) :
    ∃ p, ∀ y, Agree W x y → eval y p = f := by
  cases h with
  | conj a b =>
    obtain ⟨p, hp⟩ := pin cover a
    obtain ⟨q, hq⟩ := pin cover b
    exact ⟨(0,p,q), fun y e => congrArg₂ both (hp y e) (hq y e)⟩
  | disj a b =>
    obtain ⟨p, hp⟩ := pin cover a
    obtain ⟨q, hq⟩ := pin cover b
    exact ⟨(1,p,q), fun y e => congrArg₂ either (hp y e) (hq y e)⟩
  | inv a =>
    obtain ⟨p, hp⟩ := pin cover a
    exact ⟨(2,p,p), fun y e => congrArg neg (hp y e)⟩

/-- Number the *distinct* gate functions however we like. The first producer of
    each table supplies its equation. Even out of order these force every value. -/
private theorem equations {l : List (Table D)} (h : Program l) (x : Fin j → Table D)
    (cover : ∀ g ∈ l.toFinset, ∃ i, x i = g) :
    ∃ c : Fin j → Op D j, (∀ i, x i ∈ l.toFinset → eval x (c i) = x i) ∧
      ∀ y, (∀ i, x i ∈ l.toFinset → eval y (c i) = y i) → Agree l.toFinset x y := by
  induction h with
  | nil => exact ⟨fun _ => (0,.inl none,.inl none), by simp, by simp [Agree]⟩
  | @cons l f _ h ih =>
    have sub : l.toFinset ⊆ (f :: l).toFinset := by simp
    have old : ∀ g ∈ l.toFinset, ∃ i, x i = g := fun g hg => cover g (sub hg)
    obtain ⟨c, hc, force⟩ := ih old
    obtain ⟨p, hp⟩ := op old h
    refine ⟨fun i => if x i ∈ l.toFinset then c i else p, ?_, ?_⟩
    · intro i hi
      by_cases e : x i ∈ l.toFinset
      · simpa only [ite_eq_left e] using hc i e
      · have eq : x i = f := by simpa [List.toFinset_cons, e] using hi
        simpa only [ite_eq_right e] using (hp x (fun _ _ => rfl)).trans eq.symm
    · intro y sol
      have agree := force y fun i hi => by simpa [hi] using sol i (sub hi)
      intro i hi
      by_cases e : x i ∈ l.toFinset
      · exact agree i e
      · have eq : x i = f := by simpa [List.toFinset_cons, e] using hi
        have v : eval y p = y i := by simpa [e] using sol i hi
        exact v.symm.trans ((hp y agree).trans eq.symm)

private def Encodes (out : Fin k → Table D) (x : Fin j → Table D) (c : Code D j k) :=
  (∀ i, eval x (c.1 i) = x i) ∧
  (∀ y, (∀ i, eval y (c.1 i) = y i) → y = x) ∧ (∀ i, read x (c.2 i) = out i)

private theorem encode {l : List (Table D)} (h : Program l) (out : Fin k → Table D)
    (ho : ∀ i, Has l.toFinset (out i)) (e : Fin j ≃ ↥l.toFinset) :
    ∃ c, Encodes out (fun i => (e i).val) c := by
  let x := fun i => (e i).val
  have cover : ∀ g ∈ l.toFinset, ∃ i, x i = g := by
    intro g hg
    exact ⟨e.symm ⟨g,hg⟩, by simp [x]⟩
  obtain ⟨c, sol, force⟩ := equations h x cover
  choose p hp using fun i => pin cover (ho i)
  exact ⟨(c,p), fun i => sol i (e i).property,
    fun y hy => funext fun i => force y (fun a _ => hy a) i (e i).property,
    fun i => hp i x (fun _ _ => rfl)⟩

-- Keep the equality decision used by `Program` and `Fits` even when the
-- input type is finite; do not reduce pointwise equality of truth tables.
local instance tableEq : DecidableEq (Table D) := inferInstance

variable [Fintype D]

/-- The labelled descriptions overcount even cyclic wirings. Dividing by j!
    is justified by an injection, not by assuming that circuits have no symmetries. -/
theorem labelled (A : Finset (Fin k → Table D)) (j : ℕ)
    (real : ∀ f ∈ A, ∃ l, Program l ∧ l.toFinset.card = j ∧ ∀ i, Has l.toFinset (f i)) :
    let n := Fintype.card D + 1 + j
    A.card * j.factorial ≤ (3 * n ^ 2) ^ j * n ^ k := by
  choose l prog size outputs using fun f : ↥A => real f.val f.property
  let base (f : ↥A) : Fin j ≃ ↥(l f).toFinset :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (size f))).symm
  let labels (a : ↥A × Equiv.Perm (Fin j)) := a.2.trans (base a.1)
  choose c hc using fun a : ↥A × Equiv.Perm (Fin j) =>
    encode (prog a.1) a.1.val (outputs a.1) (labels a)
  have inj : Function.Injective c := by
    rintro ⟨f,p⟩ ⟨g,r⟩ eq
    obtain ⟨_, force, out⟩ := hc (f,p)
    have other := hc (g,r)
    rw [← eq] at other
    have same := force _ other.1
    have fg : f = g := by
      apply Subtype.ext
      funext i
      have w := other.2.2 i
      rw [same] at w
      exact (out i).symm.trans w
    subst g
    have rp : r = p := by
      apply Equiv.ext
      intro i
      exact (base f).injective (Subtype.ext (congrFun same i))
    rw [rp]
  have bound := Fintype.card_le_of_injective c inj
  simp only [Code, Pin, Op, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
    Fintype.card_perm, Fintype.card_fin, Fintype.card_sum, Fintype.card_option] at bound
  simpa only [sq] using bound

/-- Count ordered output tuples, charging one pointer per output. -/
theorem count (A : Finset (Fin k → Table D)) (s : ℕ)
    (real : ∀ f ∈ A, Fits (univ.image f) s) :
    A.card ≤ ∑ j ∈ range (s+1),
      let n := Fintype.card D + 1 + j
      (3 * n ^ 2) ^ j * n ^ k / j.factorial := by
  let exactSize (j : ℕ) (f : Fin k → Table D) :=
    ∃ l, Program l ∧ l.toFinset.card = j ∧ ∀ i, Has l.toFinset (f i)
  let group (j : ℕ) := A.filter (exactSize j)
  have sub : A ⊆ (range (s+1)).biUnion group := by
    intro f hf
    obtain ⟨l,h,le,avail⟩ := real f hf
    have b := l.toFinset_card_le.trans le
    refine mem_biUnion.mpr ⟨l.toFinset.card, mem_range.mpr (Nat.lt_succ_of_le b), ?_⟩
    refine mem_filter.mpr ⟨hf, l, h, rfl, ?_⟩
    exact fun i => avail (f i) (mem_image.mpr ⟨i, mem_univ i, rfl⟩)
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  refine sum_le_sum fun j _ => (Nat.le_div_iff_mul_le (Nat.factorial_pos j)).mpr ?_
  exact labelled (group j) j fun _ e => (mem_filter.mp e).2

/-- The finite count for a single addressed bit, including free outputs. -/
theorem single (A : Finset (Table D)) (s : ℕ) (real : ∀ f ∈ A, Fits {f} s) :
    A.card ≤ ∑ j ∈ range (s+1),
      let n := Fintype.card D + 1 + j
      n * (3 * n ^ 2) ^ j / j.factorial := by
  let one (f : Table D) := fun _ : Fin 1 => f
  have inj : Function.Injective one := fun _ _ h => congrFun h 0
  have bound := count (A.image one) s (by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    simpa [one] using real f hf)
  rw [card_image_of_injective _ inj] at bound
  simpa only [pow_one, Nat.mul_comm] using bound

#check count
#check single
#print axioms labelled
#print axioms count
#print axioms single
end Multi.Counting
