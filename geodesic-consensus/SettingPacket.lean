module

public import SettingCharge

@[expose] public section
namespace GeodesicConsensus.Reference.Switch
open Finset Equiv Settings
open scoped Classical
noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {S : Word I}

/-- Adjacent turns test the same physical edge in opposite directions.
There are n+1 turns and n+2 traversed edges, including the launch. -/
structure Packet (S : Word I) (D : Menu I A) (n : ℕ) where
  turn : ℕ → Switch S
  agree : ∀ k < n, ∀ σ, (turn k).test D (turn k).j σ = (turn (k+1)).test D (turn (k+1)).i σ

namespace Packet
variable {D : Menu I A} {n : ℕ} (P : Packet S D n)

def mass (s : Word I) : ℕ → State I A → ℝ
  | 0 => (P.turn 0).weight D s (P.turn 0).i
  | k+1 => (P.turn k).weight D s (P.turn k).j

def edge (s : Word I) (k : ℕ) := (P.turn k).settingEdge D s

def Good (s : Word I) (p : ℕ → State I A) :=
  ∀ k ≤ n, (P.turn k).Compatible s (p k).2 (p (k+1)).2

def Works (p : ℕ → State I A) := ∃ a : A, ∀ k ≤ n,
  a ∈ D.event ((P.turn k).Y ∘ (p k).2) ((p k).2.symm (P.turn k).i) ∧
  a ∈ D.event ((P.turn k).Y ∘ (p (k+1)).2) ((p (k+1)).2.symm (P.turn k).j)

def null (x : State I A) : ℝ := if x.1 = none then 1 else 0

def launch (σ : Perm I) := (P.turn 0).test D (P.turn 0).i σ none

theorem flow (s : Word I) : Transport.Flow (n+1) (P.mass s) (P.edge s) := by
  constructor
  · intro x
    rw [mass,weight]
    exact mul_nonneg (by unfold given; split <;> positivity) (law_nonneg D.nn _ _ _)
  · intro k _; exact ((P.turn k).setting_coupling D s).1
  · intro k hk x
    unfold edge
    rw [((P.turn k).setting_coupling D s).2.1]
    cases k with
    | zero => rfl
    | succ k => rw [mass,weight,weight,P.agree k (by omega)]
  · intro k _ x; exact ((P.turn k).setting_coupling D s).2.2.1 x

private lemma accepts (t : Switch S) (s : Word I) (j : I) (x : State I A) (a : A)
    (live : 0 < t.weight D s j x) (tag : x.1 = some a) :
    a ∈ D.event (t.Y ∘ x.2) (x.2.symm j) := by
  rw [weight,tag] at live
  apply supported (π := D.base) (H := D.H)
  exact pos_of_mul_pos_right live (by unfold given; split <;> positivity)

/-- If a packet has no common successful setting, charge its launch or one
actual mismatch, not the sum of the individual null probabilities. -/
theorem failure {s : Word I} {p : ℕ → State I A}
    (live : Transport.Supported (P.mass s) (P.edge s) (n+1) p) (bad : ¬ P.Works p) :
    1 ≤ null (p 0) + ∑ k ∈ range (n+1), mismatch (p k) (p (k+1)) := by
  have nn (k : ℕ) : 0 ≤ mismatch (p k) (p (k+1)) := by rw [mismatch_eq]; split <;> norm_num
  by_cases z : (p 0).1 = none
  · rw [null,ite_eq_left z]; exact le_add_of_nonneg_right (sum_nonneg fun k _ => nn k)
  rw [null,ite_eq_right z,zero_add]
  by_cases diff : ∃ k < n+1, (p k).1 ≠ (p (k+1)).1
  · obtain ⟨k,hk,ne⟩ := diff
    exact le_trans (by rw [mismatch_eq,ite_eq_right ne])
      (single_le_sum (f := fun i => mismatch (p i) (p (i+1))) (fun i _ => nn i) (mem_range.mpr hk))
  exfalso
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp z
  have fixed (k : ℕ) (hk : k ≤ n+1) : (p k).1 = some a := by
    induction k with
    | zero => exact ha
    | succ k ih =>
      have same : (p k).1 = (p (k+1)).1 := Classical.byContradiction fun h => diff ⟨k,hk,h⟩
      exact same.symm.trans (ih (by omega))
  apply bad
  refine ⟨a,fun k hk => ?_⟩
  have h := ((P.turn k).setting_coupling D s)
  have pos : 0 < (P.turn k).settingEdge D s (p k) (p (k+1)) := live.2 k (by omega)
  constructor
  · refine accepts (D := D) (P.turn k) s _ _ _ ?_ (fixed k (by omega))
    rw [← h.2.1]; exact pos.trans_le (single_le_sum (fun u _ => h.1 (p k) u) (mem_univ _))
  · refine accepts (D := D) (P.turn k) s _ _ _ ?_ (fixed (k+1) (by omega))
    rw [← h.2.2.1]; exact pos.trans_le (single_le_sum (fun x _ => h.1 x (p (k+1))) (mem_univ _))

private lemma forget (t : Switch S) (s : Word I) (i : I) (f : Perm I → ℝ) :
    ∑ x : State I A, t.weight D s i x * f x.2 = conditional S f s := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [weight,test,← sum_mul,← mul_sum,law_total,mul_one,conditional]

private lemma launch_cost (s : Word I) (c : ℝ) :
    ∑ x, P.mass s 0 x * (c * null x) = c * conditional S P.launch s := by
  rw [Fintype.sum_prod_type,sum_comm,conditional,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp [mass,weight,null,launch,mul_comm]

/-- The continuation price can depend on the final relabelling. Forget the
setting at both ends so that another packet can use a different menu. -/
theorem transfer (s : Word I) (f g : Perm I → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (ok : ∀ p, P.Good s p → P.Works p → f (p 0).2 ≤ g (p (n+1)).2)
    (fallback : ∀ p, P.Good s p → f (p 0).2 ≤ c + g (p (n+1)).2) :
    conditional S f s ≤ c * (conditional S P.launch s +
      ∑ k ∈ range (n+1), conditional S ((P.turn k).settingPrice D) s) + conditional S g s := by
  have b := (P.flow s).transfer (fun _ x y => c * mismatch x y) (fun x => c * null x)
    (fun x => f x.2) (fun x => g x.2) (by
      intro p live
      have good : P.Good s p := fun k hk =>
        ((P.turn k).setting_coupling D s).2.2.2.1 _ _ (live.2 k (Nat.lt_succ_of_le hk))
      rw [← mul_sum,← mul_add]
      by_cases works : P.Works p
      · refine (ok p good works).trans (le_add_of_nonneg_left (mul_nonneg hc (add_nonneg ?_ ?_)))
        · unfold null; split <;> norm_num
        · apply sum_nonneg; intro k _; rw [mismatch_eq]; split <;> norm_num
      · exact (fallback p good).trans (add_le_add (le_mul_of_one_le_right hc (P.failure live works)) le_rfl))
  have step (k : ℕ) : (∑ x, ∑ y, P.edge s k x y * (c * mismatch x y)) =
      c * conditional S ((P.turn k).settingPrice D) s := by
    rw [← ((P.turn k).setting_coupling D s).2.2.2.2,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => mul_left_comm _ _ _
  rw [P.launch_cost] at b
  simp only [mass,forget,step,← mul_sum,← mul_add] at b
  exact b

end Packet
end
end GeodesicConsensus.Reference.Switch
