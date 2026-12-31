module

public import TotalOrSlice

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.TotalOr
open Finset
open scoped Classical

/-- In the convention of the slice section the weight counts negative signs. -/
def signed (k : ℕ) : Promise (Cube (Fin k)) := fun x => problem k (fun j => !(x j))

theorem signed_value {k : ℕ} (x : Cube (Fin k)) :
    signed k x = if zeros x = 0 then some false else some true := by
  have zero : zeros x = 0 ↔ ¬ ∃ j, (!(x j)) = true := by
    unfold zeros
    constructor
    · rintro h ⟨j,hj⟩
      have h0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h j (mem_univ j)
      cases e : x j <;> simp [e] at hj h0
    · intro h
      apply sum_eq_zero
      intro j _
      cases e : x j
      · exact (h ⟨j,by simp [e]⟩).elim
      · rfl
  by_cases hit : ∃ j, (!(x j)) = true
  · rw [ite_eq_right (show zeros x ≠ 0 from fun h => zero.mp h hit)]
    exact congrArg some (decide_eq_true hit)
  · rw [ite_eq_left (zero.mpr hit)]
    exact congrArg some (decide_eq_false hit)

variable {n k : ℕ}

private def reverseSigns (x : Fin n → Cube (Fin k)) : Fin n → Cube (Fin k) :=
  fun i j => !(x i j)

private lemma reverse_le (f : Promise (Fin n → Cube (Fin k))) {ε : ℝ} (he : 0 ≤ ε) :
    udeg (blocks fun _ : Fin n => Fin k) (f ∘ reverseSigns) ε ≤
      udeg (blocks fun _ : Fin n => Fin k) f ε := by
  let B := blocks fun _ : Fin n => Fin k
  obtain ⟨p,d,h⟩ := udeg_spec B f he
  have neg (i : Σ _ : Fin n, Fin k) : (fun x => B.coord i (reverseSigns x)) =
      fun x => -B.coord i x := by
    funext x
    change sgn (!(x i.1 i.2)) = -sgn (x i.1 i.2)
    cases x i.1 i.2 <;> norm_num [sgn]
  have p' := d.subst (y:=B.coord) (a:=1) reverseSigns (fun i => by
    rw [neg i]
    exact (Deg.var i).neg)
  rw [mul_one] at p'
  exact udeg_le ⟨p',fun x b hx => h _ b hx⟩

/-- Relabeling all physical signs preserves every legal-error degree, even
    when the outer promise is partial. No substitution of outputs is used. -/
theorem signed_degree (f : Promise (Cube (Fin n))) (k : ℕ) {ε : ℝ} (he : 0 ≤ ε) :
    udeg (blocks fun _ : Fin n => Fin k) (composition f fun _ => signed k) ε =
      udeg (blocks fun _ : Fin n => Fin k) (composition f fun _ => problem k) ε := by
  let q := composition f fun _ => problem k
  have invol : (q ∘ reverseSigns) ∘ reverseSigns = q := by
    funext x
    change q (reverseSigns (reverseSigns x)) = q x
    exact congrArg q (funext fun i => funext fun j => Bool.not_not (x i j))
  refine le_antisymm (reverse_le q he) ?_
  have h := reverse_le (q ∘ reverseSigns) he
  rw [invol] at h
  exact h

/-- The total-OR application with the literal orientation of the manuscript. -/
theorem signed_central {a b : ℝ} (wolf : DeWolf a b) (ha : 0 < a) (hb : 0 < b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m k : ℕ, 1 ≤ m → 1 ≤ k →
      let D := udeg (blocks fun _ : Fin (2*m-1) => Fin k)
        (composition (slice (2*m-1)) fun _ => signed k) (1/3)
      c * scale k m ≤ (D:ℝ) ∧ (D:ℝ) ≤ C * scale k m := by
  obtain ⟨c,C,lo,hi,h⟩ := central_or wolf ha hb
  refine ⟨c,C,lo,hi,fun m k hm hk => ?_⟩
  rw [signed_degree _ _ (by norm_num : (0:ℝ) ≤ 1/3)]
  exact h m k hm hk

end PartialComposition.Unbounded.TotalOr
