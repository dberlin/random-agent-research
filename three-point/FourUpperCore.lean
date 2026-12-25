module
public import FourModel

@[expose] public section
namespace ThreePoint.Four.Construction
open Finset
open scoped Classical
noncomputable section

variable {I : Type} {f g : Wire I} {m n : ℕ}

private theorem weaken {L M : List (Gate I)} (h : L ⊆ M) (a : Avail L f) : Avail M f := by
  rcases a with c | v | ⟨k, hk, s⟩
  · exact .inl c
  · exact .inr (.inl v)
  · exact .inr (.inr ⟨k, h hk, s⟩)

private theorem append {L M : List (Gate I)} (p : Program L) (q : Program M) :
    Program (L ++ M) := by
  induction p with
  | nil => exact q
  | cons _ l r ih =>
    exact .cons ih (weaken (fun _ h => List.mem_append_left _ h) l)
      (weaken (fun _ h => List.mem_append_left _ h) r)

theorem free (a : Avail [] f) : Fits f 0 := ⟨[], .nil, a, le_rfl⟩

theorem combine (op : Bool → Bool → Bool) (a : Fits f m) (b : Fits g n) :
    Fits (fun u => op (f u) (g u)) (m + n + 1) := by
  obtain ⟨L, p, hf, hm⟩ := a
  obtain ⟨M, q, hg, hn⟩ := b
  let k : Gate I := ⟨f, g, op⟩
  refine ⟨k :: (L ++ M), .cons (append p q) ?_ ?_,
    .inr (.inr ⟨k, List.mem_cons_self, Signed.refl _⟩), ?_⟩
  · exact weaken (fun _ h => List.mem_append_left _ h) hf
  · exact weaken (fun _ h => List.mem_append_right _ h) hg
  · rw [List.length_cons, List.length_append]
    omega

/-- Charge a check for its own gates and the AND joining it to the other checks.
The empty conjunction costs nothing and the last AND need never be built. -/
def Checks (f : Wire I) (m : ℕ) : Prop :=
  (∀ u, f u = true) ∨ ∃ k, Fits f k ∧ k + 1 ≤ m

theorem Checks.mono (h : Checks f m) (le : m ≤ n) : Checks f n := by
  rcases h with e | ⟨k, a, b⟩
  · exact .inl e
  · exact .inr ⟨k, a, b.trans le⟩

theorem Checks.join (a : Checks f m) (b : Checks g n) :
    Checks (fun u => f u && g u) (m + n) := by
  rcases a with e | ⟨i, hi, li⟩
  · simp only [e, Bool.true_and]
    exact b.mono (by omega)
  rcases b with e | ⟨j, hj, lj⟩
  · simp only [e, Bool.and_true]
    exact .inr ⟨i, hi, by omega⟩
  exact .inr ⟨_, combine (· && ·) hi hj, by omega⟩

theorem Checks.finish (h : Checks f m) : Fits f (m - 1) := by
  rcases h with e | ⟨k, ⟨L, p, a, b⟩, l⟩
  · exact ⟨[], .nil, .inl ⟨true, e⟩, Nat.zero_le _⟩
  · exact ⟨L, p, a, by omega⟩

-- Orient the singleton columns towards their isolated row and the balanced
-- columns towards the pairs AB, AC, BC respectively.
def A : Tag := (true, true, true)
def B : Tag := (true, false, false)
def C : Tag := (false, true, false)
def D : Tag := (false, false, true)
def P : Tag := (false, true, true)
def Q : Tag := (true, false, true)
def R : Tag := (true, true, false)
def phase (t : Tag) : Bool := decide (t = A ∨ t = P ∨ t = Q)
def val (t : Tag) (j : Row) : Bool := bit t j ^^ phase t

def allTags : Finset Tag := {A, B, C, D, P, Q, R}
def Separates (T : Finset Tag) : Prop :=
  ∀ i j : Row, i ≠ j → ∃ t ∈ T, val t i ≠ val t j

def test (w : Tag → Wire I) (T : Finset Tag) : Wire I := fun u =>
  decide (∃ j : Row, ∀ t ∈ T, w t u = val t j)

/-- Every extra column is predicted by two retained columns. -/
abbrev Predicts (S U : Finset Tag) : Prop :=
  ∀ t ∈ U, t ∉ S → ∃ a ∈ S, ∃ b ∈ S, ∀ i j : Row,
    val a i = val a j → val b i = val b j → val t i = val t j

variable {S T U : Finset Tag} (w : Tag → Wire I) (hw : ∀ t, Avail [] (w t))
include hw in
theorem extend (base : Checks (test w S) m) (pred : Predicts S U)
    (lo : S ⊆ T) (hi : T ⊆ U) : Checks (test w T) (m + 3 * (T.card - S.card)) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : T ⊆ S
    · rw [Subset.antisymm h lo]
      exact base.mono (by omega)
    obtain ⟨t, ht, nt⟩ := not_subset.mp h
    have sub := subset_erase.mpr ⟨lo, nt⟩
    have prev := ih _ (erase_ssubset ht) sub ((erase_subset _ _).trans hi)
    obtain ⟨a, ha, b, hb, same⟩ := pred t (hi ht) nt
    let op := fun x y : Bool => decide (∃ j : Row, x = val a j ∧ y = val b j ∧ val t j = true)
    have predicts (i : Row) : op (val a i) (val b i) = val t i := by
      apply Bool.eq_iff_iff.mpr
      simp only [op, decide_eq_true_eq]
      exact ⟨fun ⟨j, e, d, f⟩ => (same i j e d).trans f, fun e => ⟨i, rfl, rfl, e⟩⟩
    let check : Wire I := fun u => decide (w t u = op (w a u) (w b u))
    have hc : Checks check 3 := .inr ⟨_, combine (fun x y => decide (x = y)) (free (hw t))
      (combine op (free (hw a)) (free (hw b))), le_rfl⟩
    have eq : test w T = fun u => test w (T.erase t) u && check u := by
      funext u
      apply Bool.eq_iff_iff.mpr
      simp only [test, check, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨⟨j, fun s hs => hj s (mem_of_mem_erase hs)⟩, ?_⟩
        rw [hj a (lo ha), hj b (lo hb), predicts, hj t ht]
      · rintro ⟨⟨j, hj⟩, e⟩
        refine ⟨j, fun s hs => ?_⟩
        by_cases st : s = t
        · rw [st, e, hj a (sub ha), hj b (sub hb), predicts]
        · exact hj s (mem_erase.mpr ⟨st, hs⟩)
    rw [eq]
    apply (prev.join hc).mono
    have := card_le_card sub
    have := card_erase_add_one ht
    omega

#check extend
#print axioms extend
end
end ThreePoint.Four.Construction
