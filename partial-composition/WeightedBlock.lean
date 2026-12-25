module
public import WeightedComposition

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted

variable {n : ℕ}

def parityBlock (f : Promise (Cube (Fin n))) (k : ℕ) : Promise (Cube (Fin n × Fin k)) :=
  fun x => f (fun i => parityBit k (fun j => x (i,j)))

private theorem uniform_budget {d : ℕ} {p : Cube (Fin n) → ℝ} (k : ℕ) (h : Deg bit d p) :
    Budget (fun _ => k) bit (k * d) p := by
  induction h with
  | const => exact Budget.constant _
  | var i => rw [Nat.mul_one]; exact Budget.var i
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => rw [Nat.mul_add]; exact ih.mul jh
  | mono _ le ih => exact ih.mono (Nat.mul_le_mul_left _ le)

private theorem uniform_degree {d k : ℕ} {p : Cube (Fin n) → ℝ} (hk : 0 < k)
    (h : Budget (fun _ => k) bit d p) : Deg bit (d / k) p := by
  induction h with
  | const => exact Deg.constant _
  | var i => rw [Nat.div_self hk]; exact Deg.var i
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh =>
    apply (ih.mul jh).mono
    rw [Nat.le_div_iff_mul_le hk, Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  | mono _ le ih => exact ih.mono (Nat.div_le_div_right le)

private theorem parityBlock_transport (f : Promise (Cube (Fin n))) (k : ℕ) :
    bdeg (parityBlock f k) = degree (blocks (fun _ : Fin n => Fin k))
      (composition f (fun _ => parity k)) := by
  let J := fun _ : Fin n => Fin k
  let g := composition f (fun _ => parity k)
  have eq (x : Blocks J) : g x = parityBlock f k (Function.uncurry x) := by
    have h : ∃ z, complete (fun _ => parity k) x z := ⟨fun i => parityBit k (x i), fun _ => rfl⟩
    unfold g
    rw [composition, dite_eq_left h]
    exact congrArg f (funext fun i => (Option.some.inj (h.choose_spec i)).symm)
  apply le_antisymm
  · obtain ⟨p, hp, bound, good⟩ := optimal (blocks J) g
    refine minimum (p := fun x => p (Function.curry x)) ⟨?_, fun x => bound _, ?_⟩
    · simpa only [Nat.mul_one] using! hp.subst (a := 1) (y := bit) Function.curry
        (fun i => Deg.var (i.1, i.2))
    · intro x b hb
      exact good _ b (by rw [eq]; exact hb)
  · obtain ⟨p, hp, bound, good⟩ := optimal (ordinary _) (parityBlock f k)
    refine minimum (p := fun x => p (Function.uncurry x)) ⟨?_, fun x => bound _, ?_⟩
    · simpa only [Nat.mul_one] using! hp.subst (a := 1) (y := (blocks J).coord) Function.uncurry
        (fun i => Deg.var (x := (blocks J).coord) ⟨i.1, i.2⟩)
    · intro x b hb
      exact good _ b ((eq x).symm.trans hb)

/-- Uniform disjoint parity blocks multiply bounded approximate degree exactly,
without a nonconstancy or domain assumption on the outer promise. -/
theorem parityBlock_degree (f : Promise (Cube (Fin n))) (k : ℕ) (hk : 0 < k) :
    bdeg (parityBlock f k) = k * bdeg f := by
  rw [parityBlock_transport]
  have iff := parity_degree_iff (fun _ => k) (fun _ => hk) f
  apply le_antisymm
  · obtain ⟨p, hp, bound, good⟩ := optimal (ordinary _) f
    exact (iff _).mpr ⟨p, uniform_budget k hp, bound, good⟩
  · obtain ⟨p, hp, bound, good⟩ := (iff _).mp le_rfl
    rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le hk]
    exact minimum (p := p) ⟨uniform_degree hk hp, bound, good⟩

#check parityBlock_degree
#print axioms parityBlock_degree
end PartialComposition.Weighted
end
