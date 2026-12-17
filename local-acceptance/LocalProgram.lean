import LocalKernel

namespace LocalAcceptance
open Finset
open scoped symmDiff Classical
noncomputable section

/-- Vertices are numbered topologically. `none` labels a free edge. -/
structure Program (m : ℕ) where
  size : ℕ
  source : Fin size
  sink : Fin size
  edge : Fin size → Fin size → Option (Fin m × Bool) → Prop
  acyclic : ∀ i j e, edge i j e → i < j
  deadline : ℕ

variable {m : ℕ} (G : Program m)

/-- A path reading x, making exactly k tests, all outside B. -/
inductive Path (x B : Cube m) : Fin G.size → Fin G.size → ℕ → Prop
  | nil (i) : Path x B i i 0
  | free {i j k n} : G.edge i j none → Path x B j k n → Path x B i k n
  | read {i j k n a} : G.edge i j (some (a, decide (a ∈ x))) → a ∉ B →
      Path x B j k n → Path x B i k (n+1)

variable {G} {x B : Cube m}

theorem Path.transfer {i j n} (h : Path G x B i j n) (y C : Cube m)
    (hs : C ⊆ B) (he : ∀ a ∉ B, a ∈ x ↔ a ∈ y) : Path G y C i j n := by
  induction h with
  | nil => exact .nil _
  | free e _ ih => exact .free e ih
  | read e ha _ ih =>
    apply Path.read _ (fun h => ha (hs h)) ih
    simpa only [he _ ha] using e

theorem Path.append {i j k n t} (h : Path G x B i j n) (h' : Path G x B j k t) :
    Path G x B i k (n+t) := by
  induction h with
  | nil => simpa using h'
  | free e _ ih => exact .free e (ih h')
  | read e ha _ ih => rw [Nat.succ_add]; exact .read e ha (ih h')

variable (G)

def Accepts (x : Cube m) := ∃ n ≤ G.deadline, Path G x ∅ G.source G.sink n

def accepted (S : Finset (Cube m)) := S.filter (Accepts G)

structure Segment where
  start : Fin G.size
  stop : Fin G.size
  cost : ℕ
  red : Bool

def linked (i : Fin G.size) : List (Segment G) → Prop
  | [] => i = G.sink
  | s :: rest => i = s.start ∧ linked s.stop rest

def valid (plan : List (Segment G)) := linked G G.source plan ∧
  (plan.map Segment.cost).sum ≤ G.deadline

def part (plan : List (Segment G)) (red : Bool) (x B : Cube m) :=
  ∀ s ∈ plan, s.red = red → Path G x B s.start s.stop s.cost

variable {G}

theorem stitch (plan : List (Segment G)) (i : Fin G.size) (hc : linked G i plan)
    (hs : ∀ s ∈ plan, Path G x ∅ s.start s.stop s.cost) :
    Path G x ∅ i G.sink (plan.map Segment.cost).sum := by
  induction plan generalizing i with
  | nil => simp only [linked] at hc; subst i; exact .nil _
  | cons s l ih =>
    obtain ⟨rfl, hc'⟩ := hc
    exact (hs s (by simp)).append (ih s.stop hc' (fun t ht => hs t (by simp [ht])))

/-- All red completions, represented as displacements on A. In particular
these are not limited to the originally selected variations. -/
def rows (G : Program m) (plan : List (Segment G)) (x A B : Cube m) :=
  A.powerset.filter fun t => part G plan true (x ∆ t) B

theorem splice {A t : Cube m} {plan : List (Segment G)}
    (hc : valid G plan) (hw : part G plan false x A) (ht : t ∈ rows G plan x A B) :
    Accepts G (x ∆ t) := by
  obtain ⟨htA, hr⟩ := mem_filter.mp ht
  have hsub := mem_powerset.mp htA
  refine ⟨_, hc.2, stitch _ _ hc.1 ?_⟩
  intro s hs
  cases he : s.red with
  | false =>
    apply (hw s hs he).transfer _ _ (empty_subset _)
    intro a ha
    have hn : a ∉ t := fun h => ha (hsub h)
    simp [mem_symmDiff, hn]
  | true => exact (hr s hs he).transfer _ _ (empty_subset _) (fun _ _ => Iff.rfl)

theorem rows_column_independent {A : Cube m} {plan : List (Segment G)} {y : Cube m}
    (he : ∀ a ∉ B, a ∈ x ↔ a ∈ y) : rows G plan x A B = rows G plan y A B := by
  have tr (u v : Cube m) (h : ∀ a ∉ B, a ∈ u ↔ a ∈ v) : rows G plan u A B ⊆ rows G plan v A B := by
    intro t ht
    obtain ⟨htA, hp⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨htA, fun s hs hr => (hp s hs hr).transfer _ _ Subset.rfl ?_⟩
    intro a ha
    simp only [mem_symmDiff, h a ha]
  exact Subset.antisymm (tr _ _ he) (tr _ _ (fun a ha => (he a ha).symm))

#print axioms splice
#print axioms rows_column_independent
end
end LocalAcceptance
