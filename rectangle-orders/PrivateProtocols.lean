module

public import RectangleOrders

@[expose] public section

/-! From private binary communication trees to winning record rectangles. -/

namespace RectangleOrders

open Finset

variable {I X K : Type*}

/-- A node fixes the speaker and the local rule before its bit is sent. -/
inductive Protocol (I X : Type*) where
  | stop
  | send (i : I) (bit : X → Bool) (next : Bool → Protocol I X)

namespace Protocol

def run : Protocol I X → (I → X) → List Bool
  | .stop, _ => []
  | .send i f next, x => f (x i) :: (next (f (x i))).run x

/-- A transcript shared by one witness per coordinate replays on their splice. -/
theorem splice [Nonempty I] (P : Protocol I X) (x : I → X) (a : List Bool)
    (h : ∀ i, ∃ y, y i = x i ∧ P.run y = a) : P.run x = a := by
  induction P generalizing a with
  | stop =>
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨_, _, eq⟩ := h i
    exact eq
  | send i f next ih =>
    obtain ⟨y, hy, eq⟩ := h i
    rw [run, hy] at eq
    subst a
    rw [run]
    congr 1
    apply ih
    intro j
    obtain ⟨z, hz, e⟩ := h j
    rw [run, List.cons.injEq] at e
    exact ⟨z, hz, e.1 ▸ e.2⟩

/-- Short terminal paths, including any unreachable ones. -/
def paths : Protocol I X → ℕ → Finset (List Bool)
  | .stop, _ => {[]}
  | .send .., 0 => ∅
  | .send _ _ next, t + 1 =>
    ((next false).paths t).image (List.cons false) ∪
    ((next true).paths t).image (List.cons true)

theorem mem_paths (P : Protocol I X) (x : I → X) (t : ℕ)
    (h : (P.run x).length ≤ t) : P.run x ∈ P.paths t := by
  induction P generalizing t with
  | stop => simp [paths, run]
  | send i f next ih =>
    cases t with
    | zero => simp [run] at h
    | succ t =>
      rw [run, List.length_cons, Nat.succ_le_succ_iff] at h
      have mem := mem_image_of_mem (List.cons (f (x i))) (ih (f (x i)) t h)
      rw [run, paths, mem_union]
      cases eq : f (x i) <;> rw [eq] at mem
      · exact Or.inl mem
      · exact Or.inr mem

theorem paths_card (P : Protocol I X) (t : ℕ) : (P.paths t).card ≤ 2 ^ t := by
  induction P generalizing t with
  | stop =>
    rw [paths, card_singleton]
    exact Nat.pow_pos (by decide)
  | send i f next ih =>
    cases t with
    | zero => simp [paths]
    | succ t =>
      rw [paths, pow_succ, mul_two]
      exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (ih false t))
        (card_image_le.trans (ih true t)))

end Protocol

abbrev Record (K : Type*) := K × List Bool

/-- Asymmetry and a winning comparison suffice; no assumption on triples is needed. -/
structure Contest (I X K : Type*) where
  tree : K → Protocol I X
  key : (I → X) → K
  beats : Record K → Record K → Prop
  asymm : ∀ a b, beats a b → ¬ beats b a
  first : ∀ x k, k ≠ key x →
    beats (key x, (tree (key x)).run x) (k, (tree k).run x)

namespace Contest

variable (C : Contest I X K)

def winner (x : I → X) : Record K := (C.key x, (C.tree (C.key x)).run x)

noncomputable def model [Nonempty I] [Fintype X] : Model I X (Record K) := by
  classical
  refine {
    side := fun a i => univ.filter fun u => ∃ y, y i = u ∧ (C.tree a.1).run y = a.2
    win := C.winner
    active := fun x i => mem_filter.mpr ⟨mem_univ _, x, rfl, rfl⟩
    allows := fun a b => a = b ∨ C.beats b a
    refl := fun _ => Or.inl rfl
    antisymm := ?_
    consistent := ?_
  }
  · intro a b hab hba
    exact hab.elim id (fun h => hba.elim Eq.symm (fun g => (C.asymm b a h g).elim))
  · intro x a h
    have replay := (C.tree a.1).splice x a.2 (fun i => (mem_filter.mp (h i)).2)
    by_cases eq : a.1 = C.key x
    · left
      apply Prod.ext eq
      change a.2 = (C.tree (C.key x)).run x
      rw [← eq, replay]
    · right
      have win := C.first x a.1 eq
      rw [replay] at win
      exact win

/-- Only actual winners must have short paths. -/
theorem record_cover [Nonempty I] [Fintype X] [Fintype K] (t : ℕ)
    (cost : ∀ x, (C.winner x).2.length ≤ t) :
    ∃ S, C.model.Covers (fun _ => univ) S ∧ S.card ≤ Fintype.card K * 2 ^ t := by
  classical
  let paths (k : K) := ((C.tree k).paths t).image (Prod.mk k)
  refine ⟨univ.biUnion paths, ?_, ?_⟩
  · intro x _
    exact mem_biUnion.mpr ⟨C.key x, mem_univ _, mem_image_of_mem (Prod.mk (C.key x))
      ((C.tree (C.key x)).mem_paths x t (cost x))⟩
  · apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _k : K, 2 ^ t :=
        sum_le_sum fun k _ => card_image_le.trans ((C.tree k).paths_card t)
      _ = _ := by simp

end Contest

/-- Distributed range avoidance directly for a family of private communication trees. -/
theorem protocol_xor_bound {b N m t : ℕ} [Fintype K]
    (C : Contest Bool (Fin N → Word b) K) (out : Record K → Word b)
    (keys : Fintype.card K ≤ 2 ^ m) (cost : ∀ x, (C.winner x).2.length ≤ t)
    (correct : ∀ x i, xorWord (x false i) (x true i) ≠ out (C.winner x)) :
    2 * N ≤ (m + t) * (m + t + 1) := by
  obtain ⟨S, hc, size⟩ := C.record_cover t cost
  exact xor_bound C.model out S hc (size.trans (Nat.mul_le_mul_right _ keys)) correct

/-- Simulate a protocol when each original party's input is a local function
of one of two players' inputs. Constant messages still count as bits. -/
def Protocol.simulate (speaker : I → Bool) (localInput : I → X → X) :
    Protocol I X → Protocol Bool X
  | .stop => .stop
  | .send i f next => .send (speaker i) (f ∘ localInput i)
      (fun b => (next b).simulate speaker localInput)

theorem Protocol.run_simulate (speaker : I → Bool) (localInput : I → X → X)
    (P : Protocol I X) (x : Bool → X) :
    (P.simulate speaker localInput).run x = P.run (fun i => localInput i (x (speaker i))) := by
  induction P with
  | stop => rfl
  | send i f next ih => simp only [simulate, run, Function.comp_apply, ih]

def xorShares {k b : ℕ} (shares : Fin k → Word b) : Word b :=
  (List.ofFn shares).foldr xorWord (fun _ => false)

private theorem xorShares_zero (k b : ℕ) :
    xorShares (k := k) (b := b) (fun _ _ => false) = fun _ => false := by
  induction k with
  | zero => simp [xorShares]
  | succ k ih =>
    unfold xorShares at *
    rw [List.ofFn_succ, List.foldr_cons, ih]
    rfl

/-- Theorem 1. All parties beyond the first two hold zero tables.
The simulation preserves the entire winning record, not just the decoded word. -/
theorem multiparty_xor_bound {k b N m t : ℕ} [Fintype K] (hk : 2 ≤ k)
    (C : Contest (Fin k) (Fin N → Word b) K) (out : Record K → Word b)
    (keys : Fintype.card K ≤ 2 ^ m) (cost : ∀ x, (C.winner x).2.length ≤ t)
    (correct : ∀ x i, xorShares (fun j => x j i) ≠ out (C.winner x)) :
    2 * N ≤ (m + t) * (m + t + 1) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm] at hn
  subst k
  let X := Fin N → Word b
  let speaker (j : Fin (n+2)) := decide (j.val = 1)
  let localInput (j : Fin (n+2)) (u : X) : X := if j.val < 2 then u else fun _ _ => false
  let lift (x : Bool → X) (j : Fin (n+2)) := localInput j (x (speaker j))
  let D : Contest Bool X K := {
    tree := fun a => (C.tree a).simulate speaker localInput
    key := fun x => C.key (lift x)
    beats := C.beats
    asymm := C.asymm
    first := by
      intro x a ha
      rw [Protocol.run_simulate, Protocol.run_simulate]
      exact C.first (lift x) a ha
  }
  have win (x : Bool → X) : D.winner x = C.winner (lift x) :=
    Prod.ext rfl (Protocol.run_simulate _ _ _ _)
  apply protocol_xor_bound D out keys
  · intro x; rw [win]; exact cost _
  intro x i
  rw [win]
  have eq : xorShares (fun j => lift x j i) = xorWord (x false i) (x true i) := by
    have extra (j : Fin n) : lift x j.succ.succ i = fun _ => false := by
      unfold lift localInput
      rw [ite_eq_right (show ¬ j.succ.succ.val < 2 by simp only [Fin.val_succ]; omega)]
    unfold xorShares
    rw [List.ofFn_succ, List.foldr_cons, List.ofFn_succ, List.foldr_cons]
    simp only [extra]
    have zero := xorShares_zero n b
    unfold xorShares at zero
    rw [zero]
    change xorWord (x false i) (xorWord (x true i) (fun _ => false)) = _
    funext j; simp [xorWord]
  rw [← eq]
  exact correct _ _


/-- A strict order is required only on records from the same input. -/
theorem ordered_xor_bound {k b N m t : ℕ} [Fintype K] [Nonempty K] (hk : 2 ≤ k)
    (tree : K → Protocol (Fin k) (Fin N → Word b)) (beats : Record K → Record K → Prop)
    (out : Record K → Word b) (keys : Fintype.card K ≤ 2 ^ m)
    (strict : ∀ x, IsStrictTotalOrder K fun i j => beats (i, (tree i).run x) (j, (tree j).run x))
    (cost : ∀ x i, (∀ j, j ≠ i → beats (i, (tree i).run x) (j, (tree j).run x)) →
      ((tree i).run x).length ≤ t)
    (correct : ∀ x i, (∀ j, j ≠ i → beats (i, (tree i).run x) (j, (tree j).run x)) →
      ∀ r, xorShares (fun j => x j r) ≠ out (i, (tree i).run x)) :
    2 * N ≤ (m + t) * (m + t + 1) := by
  classical
  let R (x : Fin k → Fin N → Word b) (i j : K) := beats (i, (tree i).run x) (j, (tree j).run x)
  have least (x) : ∃ i, ∀ j, j ≠ i → R x i j := by
    let : IsStrictTotalOrder K (R x) := strict x
    let pred (a : K) := univ.filter (fun b => R x b a)
    obtain ⟨i, _, h⟩ := univ.exists_min_image (fun i => (pred i).card) univ_nonempty
    refine ⟨i, fun j ne => ?_⟩
    rcases trichotomous_of (R x) i j with l | e | r
    · exact l
    · exact (ne e.symm).elim
    exfalso
    apply (h j (mem_univ _)).not_gt
    apply card_lt_card
    refine ⟨fun a ha => mem_filter.mpr ⟨mem_univ _, trans_of (R x) (mem_filter.mp ha).2 r⟩, ?_⟩
    exact fun sub => irrefl_of (R x) j (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _, r⟩))).2
  choose key first using least
  let C : Contest (Fin k) (Fin N → Word b) K := {
    tree, key
    beats := fun a b => beats a b ∧ ¬ beats b a
    asymm := fun _ _ h g => h.2 g.1
    first := by
      intro x j h
      let : IsStrictTotalOrder K (R x) := strict x
      exact ⟨first x j h, asymm_of (R x) (first x j h)⟩
  }
  exact multiparty_xor_bound hk C out keys (fun x => cost x _ (first x))
    (fun x => correct x _ (first x))

#print axioms ordered_xor_bound
#print axioms multiparty_xor_bound
end RectangleOrders
