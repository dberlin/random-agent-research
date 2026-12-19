module

public import Block

namespace Noise.Block
noncomputable section
open scoped Classical

variable {X Y : Type}

/-- A pass on a sublist returns a summary, not yet a decision. -/
private structure Scan (X Y : Type) where
  State : Type
  finite : Fintype State
  start : State
  step : State → X → Bool → State
  read : State → Y

namespace Scan

private def eval (M : Scan X Y) (xs : List X) (f : X → Bool) : Y :=
  M.read (xs.foldl (fun z x => M.step z x (f x)) M.start)

private def size (M : Scan X Y) := @Fintype.card M.State M.finite

variable (L R : Scan X Y)

/-- At the boundary, discard the left workspace and keep just its summary. -/
private def unpack : L.State ⊕ (Y × R.State) → Y × R.State
  | .inl s => (L.read s, R.start)
  | .inr p => p

private def join [Fintype Y] (A : Finset X) (combine : Y → Y → Y) : Scan X Y :=
  letI := L.finite
  letI := R.finite
  { State := L.State ⊕ (Y × R.State)
    finite := inferInstance
    start := .inl L.start
    step := fun z x v =>
      if x ∈ A then z.map (fun s => L.step s x v) id
      else
        let p := unpack L R z
        .inr (p.1, R.step p.2 x v)
    read := fun z =>
      let p := unpack L R z
      combine p.1 (R.read p.2) }

private theorem fold_map {S T : Type} (xs : List X) (s : S) (p : S → T)
    (u : S → X → S) (v : T → X → T)
    (h : ∀ x ∈ xs, ∀ z, p (u z x) = v (p z) x) :
    p (xs.foldl u s) = xs.foldl v (p s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih _ (fun y hy => h y (by simp [hy])),
      h x (by simp)]

private theorem eval_join [Fintype Y] (xs ys : List X) (combine : Y → Y → Y)
    (hd : Disjoint xs.toFinset ys.toFinset) (f : X → Bool) :
    (join L R xs.toFinset combine).eval (xs ++ ys) f = combine (L.eval xs f) (R.eval ys f) := by
  let M := join L R xs.toFinset combine
  let step : L.State ⊕ (Y × R.State) → X → L.State ⊕ (Y × R.State) :=
    fun s x => M.step s x (f x)
  let result := fun (p : Y × R.State) => combine p.1 (R.read p.2)
  let left := fun s x => L.step s x (f x)
  let right := fun s x => R.step s x (f x)
  let next := fun (p : Y × R.State) x => (p.1, right p.2 x)
  have hl := fold_map xs L.start Sum.inl left step (by
    intro x hx z
    simp [step, M, join, hx, left])
  have hr (s : L.State) := fold_map ys (.inl s) (unpack L R) step next (by
    intro x hx z
    have hx' : x ∉ xs := fun hx₁ =>
      Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hx₁) (List.mem_toFinset.mpr hx)
    simp [step, M, join, hx', unpack, next, right])
  have hp (a : Y) := fold_map ys R.start (fun z => (a, z)) right next (by intros; rfl)
  change result (unpack L R ((xs ++ ys).foldl step (.inl L.start))) = _
  rw [List.foldl_append, ← hl, hr, unpack, ← hp]
  rfl

private theorem size_join [Fintype Y] (A : Finset X) (combine : Y → Y → Y)
    {l b : ℕ} (hy : Fintype.card Y ≤ 2^b)
    (hl : L.size ≤ 2^((l+1)*(b+1))) (hr : R.size ≤ 2^((l+1)*(b+1))) :
    (join L R A combine).size ≤ 2^((l+1+1)*(b+1)) := by
  let _ := L.finite
  let _ := R.finite
  have h1 : 1 ≤ 2^b := Nat.one_le_two_pow
  change Fintype.card (L.State ⊕ (Y × R.State)) ≤ _
  rw [Fintype.card_sum, Fintype.card_prod]
  calc
    _ ≤ 2^((l+1)*(b+1)) + 2^b * 2^((l+1)*(b+1)) := Nat.add_le_add hl (Nat.mul_le_mul hy hr)
    _ = (1 + 2^b) * 2^((l+1)*(b+1)) := by rw [Nat.add_mul 1, Nat.one_mul]
    _ ≤ 2^(b+1) * 2^((l+1)*(b+1)) := by
      apply Nat.mul_le_mul_right
      rw [Nat.pow_succ]
      omega
    _ = _ := by rw [← Nat.pow_add, Nat.succ_mul (l+1), Nat.add_comm (b+1)]

end Scan

variable [Fintype X] {H : Family X} {n K g b : ℕ} (B : Block H n K g b)

private theorem scan_exists (l : ℕ) (hl : l ≤ n) (xs : List X) (hd : xs.Nodup)
    (hx : xs.length = 2^l) : ∃ M : Scan X B.State,
    M.size ≤ 2^((l+1)*(b+1)) ∧ ∀ f, B.good l xs.toFinset f (M.eval xs f) := by
  let _ := B.finite
  induction l generalizing xs with
  | zero =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hx)
    refine ⟨⟨B.State, B.finite, B.leaf x false, fun _ => B.leaf, id⟩, ?_, ?_⟩
    · exact B.bound.trans (Nat.pow_le_pow_right (by decide) (by simp))
    · intro f
      simpa [Scan.eval] using B.init x f
  | succ l ih =>
    rw [Nat.pow_succ, Nat.mul_two] at hx
    let a := xs.take (2^l)
    let c := xs.drop (2^l)
    have he : a ++ c = xs := List.take_append_drop _ _
    rw [← he] at hd ⊢
    obtain ⟨ha, hc, hac⟩ := List.nodup_append.mp hd
    have hd' : Disjoint a.toFinset c.toFinset := Finset.disjoint_left.mpr fun {x} h₁ h₂ =>
      hac x (List.mem_toFinset.mp h₁) x (List.mem_toFinset.mp h₂) rfl
    obtain ⟨L, bl, gl⟩ := ih (by omega) a ha (List.length_take_of_le (by omega))
    obtain ⟨R, br, gr⟩ := ih (by omega) c hc (by simp [c, hx])
    let combine := B.merge l a.toFinset c.toFinset
    refine ⟨L.join R a.toFinset combine, L.size_join R _ _ B.bound bl br, ?_⟩
    intro f
    rw [Scan.eval_join L R a c combine hd', List.toFinset_append]
    exact B.combine _ _ _ _ _ _ hl hd' (gl f) (gr f)

@[expose] public section
include B

/-- Compile a binary summary scheme for any fixed enumeration of the addresses.
At each level the machine keeps at most one completed sibling and one phase bit. -/
theorem streaming (hX : Fintype.card X = 2^n) (order : List X) (hd : order.Nodup)
    (hc : order.toFinset = Finset.univ) :
    ∃ (S : Type) (_ : Fintype S) (M : Machine X S),
      Fintype.card S ≤ 2^((n+1)*(b+1)) ∧ Solves H K g (M.run order) := by
  have hlen : order.length = 2^n := by
    rw [← List.toFinset_card_of_nodup hd, hc, Finset.card_univ, hX]
  obtain ⟨M, bound, good⟩ := B.scan_exists n le_rfl order hd hlen
  refine ⟨M.State, M.finite, ⟨M.start, M.step, B.report ∘ M.read⟩, bound, ?_⟩
  intro f
  rw [hc] at good
  exact B.finish f _ (good f)

end
end
end Noise.Block
