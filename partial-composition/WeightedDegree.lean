module
public import WeightedDelay

@[expose] public section
namespace PartialComposition.Weighted.Delay
open Finset

variable {I : Type} [Fintype I] (A : Mirror I) (r : I → ℕ) (hr : ∀ i, 0 < r i)
  {J Ω : Type} {w : J → ℕ} {coords : J → Ω → ℝ} (t : Ω → I → ℝ)
  (ht : ∀ i, Budget w coords (r i) (fun x => t x i))

/-- The hidden entries owe one delay. Before that delay elapses they must vanish,
not merely have degree zero. -/
def CellDegree (w : J → ℕ) (coords : J → Ω → ℝ) (r j : ℕ) (p : Ω → Cell) : Prop :=
  Budget w coords j (fun x => (p x).a) ∧ Budget w coords j (fun x => (p x).b) ∧
  ((fun x => (p x).c) = 0 ∨ (r ≤ j ∧ Budget w coords (j-r) (fun x => (p x).c))) ∧
  ((fun x => (p x).d) = 0 ∨ (r ≤ j ∧ Budget w coords (j-r) (fun x => (p x).d)))

include ht

theorem frame_degree (j : ℕ) :
    Budget w coords j (fun x => scalar A r hr (t x) (j+1)) ∧
    ∀ i, CellDegree w coords (r i) j (fun x => emitted A r hr (t x) i j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hs : Budget w coords j (fun x => scalar A r hr (t x) j) := by
      cases j with
      | zero => exact Budget.constant 1
      | succ k => exact (ih k (Nat.lt_succ_self k)).1.mono (Nat.le_succ k)
    have hturn (i : I) : CellDegree w coords (r i) j
        (fun x => turn (t x i) (oldest A r hr (t x) j i)) := by
      by_cases h : r i ≤ j
      · simp only [oldest, ite_eq_left h]
        have hlt : j - r i < j := by have := hr i; omega
        obtain ⟨ha, hb, hc, hd⟩ := (ih _ hlt).2 i
        obtain ⟨ha', hb', hc', hd'⟩ := Port.budget_D (ht i) ha hb hc hd
        rw [Nat.sub_add_cancel h] at ha' hb'
        exact ⟨ha', hb', .inr ⟨h, hc'⟩, .inr ⟨h, hd'⟩⟩
      · have zero (u : ℝ) : turn u 0 = 0 := by
          change turn u ⟨0,0,0,0⟩ = ⟨0,0,0,0⟩
          simp [turn]
        simp only [oldest, ite_eq_right h, zero]
        exact ⟨Budget.constant 0, Budget.constant 0, .inl rfl, .inl rfl⟩
    let u (x : Ω) := enter (t x) (scalar A r hr (t x) j) (oldest A r hr (t x) j)
    have hu : ∀ k, Budget w coords j (fun x => u x k) := by
      rintro (_ | ⟨i, _ | _⟩)
      · exact hs
      · exact (hturn i).1
      · exact (hturn i).2.1
    have active := mirror_budget A hu
    have next (x : Ω) : scalar A r hr (t x) (j+1) = A (u x) none :=
      congrArg Prod.fst (recurrence A r hr (t x) j)
    simp only [next]
    refine ⟨active none, fun i => ?_⟩
    have out (x : Ω) : emitted A r hr (t x) i j =
        (step A (t x) (scalar A r hr (t x) j) (oldest A r hr (t x) j)).2 i :=
      congrArg (fun z => z.2 i) (recurrence A r hr (t x) j)
    simp only [out]
    obtain ⟨_, _, hc, hd⟩ := hturn i
    refine ⟨active (some (i,false)), active (some (i,true)), hc, ?_⟩
    rcases hd with hd | ⟨h, hd⟩
    · left; funext x; exact (congrArg Neg.neg (congrFun hd x)).trans neg_zero
    · exact .inr ⟨h, hd.neg⟩

theorem scalar_degree (j : ℕ) : Budget w coords (j-1) (fun x => scalar A r hr (t x) j) := by
  cases j with
  | zero => exact Budget.constant 1
  | succ k => exact (frame_degree A r hr t ht k).1

theorem mean_degree (T : ℕ) :
    Budget w coords (T-1) (fun x => mean T (scalar A r hr (t x))) := by
  have divide {p : Ω → ℝ} (c : ℝ) (hp : Budget w coords (T-1) p) :
      Budget w coords (T-1) (fun x => p x / c) := by
    simpa only [div_eq_mul_inv, mul_comm _ c⁻¹] using hp.smul c⁻¹
  unfold mean
  apply divide
  refine Budget.sum (range T) (fun j x =>
    (scalar A r hr (t x) j + scalar A r hr (t x) (j+1)) / 2) ?_
  intro j hj
  have := mem_range.mp hj
  exact divide 2 (((scalar_degree A r hr t ht j).mono (by omega)).add
    ((frame_degree A r hr t ht j).1.mono (by omega)))

theorem output_degree (T : ℕ) :
    Budget w coords (2*(T-1)) (fun x => 2*(mean T (scalar A r hr (t x)))^2-1) := by
  have hm := mean_degree A r hr t ht T
  simpa only [two_mul (T-1), sq] using ((hm.mul hm).smul 2).sub (Budget.constant 1)

#check frame_degree
#print axioms frame_degree
#check scalar_degree
#print axioms scalar_degree
#check mean_degree
#print axioms mean_degree
#check output_degree
#print axioms output_degree
end PartialComposition.Weighted.Delay
