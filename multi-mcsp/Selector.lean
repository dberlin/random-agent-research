module

public import Clone

@[expose] public section
noncomputable section
namespace Multi.Clone
open Finset Classical
variable {D V K B H C : Type}

/-- One output in the same charged-NOT model as the joint lower bound. -/
def Cost (f : Table D) (s : ℕ) := ∃ l, Program l ∧ l.length ≤ s ∧ Has l.toFinset f

theorem concatenate {u v : List (Table D)} (hu : Program u) (hv : Program v) :
    Program (u ++ v) := by
  induction hu with
  | nil => exact hv
  | cons _ h ih => exact .cons ih (h.mono (by simp))

variable {f g : Table D} {s t : ℕ}
private theorem Cost.weaken (h : Cost f s) (le : s ≤ t) : Cost f t := by
  obtain ⟨l, p, b, a⟩ := h
  exact ⟨l, p, b.trans le, a⟩

private theorem Cost.merge (a : Cost f s) (b : Cost g t) {u : Table D}
    (gate : ∀ {W}, Has W f → Has W g → Step W u) : Cost u (s+t+1) := by
  obtain ⟨l, p, n, x⟩ := a
  obtain ⟨r, q, m, y⟩ := b
  refine ⟨u :: (l ++ r), .cons (concatenate p q) (gate (x.mono (by simp)) (y.mono (by simp))),
    by simp only [List.length_cons, List.length_append]; omega, Or.inr (by simp)⟩

private theorem Cost.inv (a : Cost f s) : Cost (neg f) (s+1) := by
  obtain ⟨l, p, n, x⟩ := a
  exact ⟨neg f :: l, .cons p (.inv x), Nat.succ_le_succ n, Or.inr (by simp)⟩

private theorem input {u : Table D} (h : Free u) : Cost u 0 :=
  ⟨[], .nil, le_rfl, Or.inl h⟩

private theorem foldOr {I : Type} (A : Finset I) (w : I → Table D) (n : ℕ)
    (h : ∀ i ∈ A, Cost (w i) n) :
    Cost (fun x R => ∃ i ∈ A, w i x R) (2 + A.card * (n+1)) := by
  induction A using Finset.induction_on with
  | empty =>
    have z : Cost (guard D) 0 := input (.inl rfl)
    convert z.merge z.inv Step.conj using 1
    · funext x R; simp [both, neg]
    · simp
  | @insert i A hi ih =>
    have prev := ih fun j hj => h j (mem_insert_of_mem hj)
    convert (h i (mem_insert_self ..)).merge prev Step.disj using 1
    · funext x R; simp [either]
    · rw [card_insert_of_notMem hi, Nat.succ_mul]; omega

private theorem foldAnd {I : Type} (A : Finset I) (w : I → Table D) (n : ℕ)
    (h : ∀ i ∈ A, Cost (w i) n) :
    Cost (fun x R => ∀ i ∈ A, w i x R) (2 + A.card * (n+1)) := by
  induction A using Finset.induction_on with
  | empty =>
    have z : Cost (guard D) 0 := input (.inl rfl)
    convert z.merge z.inv Step.disj using 1
    · funext x R; simp [either, neg, or_not]
    · simp
  | @insert i A hi ih =>
    have prev := ih fun j hj => h j (mem_insert_of_mem hj)
    convert (h i (mem_insert_self ..)).merge prev Step.conj using 1
    · funext x R; simp [both]
    · rw [card_insert_of_notMem hi, Nat.succ_mul]; omega

def matchBits [Fintype H] (pos : H → D) (code : Finset H) : Table D :=
  fun _ R => ∀ i ∈ (univ : Finset H), (pos i ∈ R ↔ i ∈ code)

theorem matchCost [Fintype H] (pos : H → D) (code : Finset H) :
    Cost (matchBits pos code) (2 + Fintype.card H * 2) := by
  let w (i : H) : Table D := fun _ R => (pos i ∈ R ↔ i ∈ code)
  have h (i : H) (_ : i ∈ (univ : Finset H)) : Cost (w i) 1 := by
    have x : Cost (mono {pos i}) 0 := input (.inr ⟨_, rfl⟩)
    by_cases e : i ∈ code
    · convert x.weaken (t := 1) (by decide) using 1; funext b R; simp [w, mono, e]
    · convert x.inv using 1; funext b R; simp [w, mono, neg, e]
  have result := foldAnd univ w 1 h
  rw [card_univ] at result
  exact result

abbrev Pins (D H C : Type) := D ⊕ H ⊕ C ⊕ C
def data (a : Finset D) : Table (Pins D H C) :=
  fun _ R => ∀ i ∈ a, Sum.inl i ∈ R

private theorem label [Fintype D] (a : Finset D) :
    Cost (data (H := H) (C := C) a) (2 + Fintype.card D) := by
  let w (i : D) : Table (Pins D H C) := mono {Sum.inl i}
  have h := foldAnd a w 0 fun i _ => input (.inr ⟨_, rfl⟩)
  have eq : data (H := H) (C := C) a = fun x R => ∀ i ∈ a, w i x R := by
    funext x R; simp [data, w, mono]
  rw [eq]; exact h.weaken (by simpa using card_le_univ a)

variable [Fintype B] [Fintype H] [Fintype C]
def first (i : C) : Pins D H C := .inr (.inr (.inl i))
def second (i : C) : Pins D H C := .inr (.inr (.inr i))
def header (i : H) : Pins D H C := .inr (.inl i)

def pick (S : V × B → Finset D) (tag : B → Finset C) (pos : C → Pins D H C) (v : V) :
    Table (Pins D H C) := fun x R => ∃ b ∈ (univ : Finset B),
      both (matchBits pos (tag b)) (data (S (v,b))) x R

/-- Address fields are the column group and two clone indices. Unused addresses
return zero; the auxiliary columns occupy just the zero-zero suffix. -/
def selected [Fintype K] (G : Edges V K) (S : V × B → Finset D) (A : Finset (Finset D))
    (edgeId : K → Finset H) (auxId : Finset D → Finset H) (tag : B → Finset C) :
    Table (Pins D H C) := either
    (fun x R => ∃ e ∈ (univ : Finset K),
      both (matchBits header (edgeId e)) (both (guard _)
        (both (pick S tag first (G.left e)) (pick S tag second (G.right e)))) x R)
    (fun x R => ∃ a ∈ A, both (matchBits header (auxId a))
      (both (matchBits first ∅) (both (matchBits second ∅) (data a))) x R)

variable [Fintype D]
omit [Fintype H] in
private theorem pick_cost (S : V × B → Finset D) (tag : B → Finset C) (pos : C → Pins D H C) (v : V) :
    Cost (pick S tag pos v) (2 + Fintype.card B * (2 + Fintype.card C * 2 +
      (2 + Fintype.card D) + 1 + 1)) := by
  have result := foldOr univ
    (fun b => both (matchBits pos (tag b)) (data (S (v,b)))) _ (fun b _ =>
      (matchCost pos _).merge (label _) Step.conj)
  rw [card_univ] at result
  exact result

theorem selector [Fintype K] (G : Edges V K) (S : V × B → Finset D) (A : Finset (Finset D))
    (edgeId : K → Finset H) (auxId : Finset D → Finset H) (tag : B → Finset C) :
    let w := Fintype.card H
    let r := Fintype.card C
    let d := Fintype.card D
    let p := 2 + Fintype.card B * (d + 2*r + 6)
    Cost (selected G S A edgeId auxId tag)
      (5 + Fintype.card K * (2*w + 2*p + 6) + A.card * (2*w + 4*r + d + 12)) := by
  dsimp only
  let edgeTerm (e : K) : Table (Pins D H C) := both (matchBits header (edgeId e)) (both (guard _)
    (both (pick S tag first (G.left e)) (pick S tag second (G.right e))))
  let auxTerm (a : Finset D) : Table (Pins D H C) := both (matchBits header (auxId a))
    (both (matchBits first ∅) (both (matchBits second ∅) (data a)))
  have z : Cost (guard (Pins D H C)) 0 := input (.inl rfl)
  have el := foldOr univ edgeTerm _ fun e _ => (matchCost header (edgeId e)).merge
    (z.merge ((pick_cost S tag first (G.left e)).merge (pick_cost S tag second (G.right e))
      Step.conj) Step.conj) Step.conj
  have al := foldOr A auxTerm _ fun a _ => (matchCost header (auxId a)).merge
    ((matchCost first (∅ : Finset C)).merge ((matchCost second (∅ : Finset C)).merge (label a)
      Step.conj) Step.conj) Step.conj
  apply (el.merge al Step.disj).weaken
  rw [card_univ]; exact le_of_eq (by ring)

/-- A selected bit is exactly a matching edge or auxiliary column evaluated on
the original row. Injective disjoint codes give one match, unused codes none. -/
theorem lookup [Fintype K] (G : Edges V K) (S : V × B → Finset D) (A : Finset (Finset D))
    (edgeId : K → Finset H) (auxId : Finset D → Finset H) (tag : B → Finset C)
    (x : Bool) (R : Finset (Pins D H C)) :
    let row := univ.filter fun i : D => (Sum.inl i : Pins D H C) ∈ R
    selected G S A edgeId auxId tag x R ↔
      (∃ e a b, matchBits header (edgeId e) x R ∧ matchBits first (tag a) x R ∧
        matchBits second (tag b) x R ∧ edge S (pair G (e,a,b)) x row) ∨
      (∃ u ∈ A, matchBits header (auxId u) x R ∧ matchBits first ∅ x R ∧
        matchBits second ∅ x R ∧ mono u x row) := by
  have hd (u : Finset D) : (∀ i ∈ u, (Sum.inl i : Pins D H C) ∈ R) ↔
      u ⊆ univ.filter (fun i => (Sum.inl i : Pins D H C) ∈ R) := by simp [Finset.subset_iff]
  simp only [selected, either, both, pick, data, hd, mem_univ, true_and, edge, pair,
    biUnion_insert, singleton_biUnion, mono, union_subset_iff]
  apply or_congr _ Iff.rfl
  constructor
  · rintro ⟨e, he, hx, ⟨a, ha, hu⟩, b, hb, hv⟩
    exact ⟨e,a,b,he,ha,hb,hx,hu,hv⟩
  · rintro ⟨e,a,b,he,ha,hb,hx,hu,hv⟩
    exact ⟨e,he,hx,⟨a,ha,hu⟩,b,hb,hv⟩

#print axioms lookup
#check selector
#print axioms selector
end Multi.Clone
