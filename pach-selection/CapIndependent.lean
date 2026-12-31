module

public import CapSizes
public import CapMatching

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open MeasureTheory Finset Metric
variable {k : ℕ}
local notation "ι" => Fin (k+1)
local notation "E" => PachPoint k

/-- The empirical count of each Borel cell is bounded on the same
    allocation that gives the obstruction and the second moments. -/
lemma frequency {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    {w : α → ℝ} (A : Allocation w n) (enough : Fintype.card α ≤ n) (a : α) (hw : 0 ≤ w a) :
    (#{j | A.cell j = a} : ℝ) ≤ 2*(n:ℝ)*w a := by
  have h := A.charge (fun b => if b = a then 1 else 0) (by intro b; split <;> norm_num)
  have hw' : ∑ b, w b * (if b = a then 1 else 0) = w a := by simp [mul_ite]
  rw [sum_boole,hw'] at h
  have hn : (Fintype.card α : ℝ) ≤ n := by exact_mod_cast enough
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hn]) hw)

open scoped Classical in
/-- The partition and threshold are fixed before the cardinalities.
    Cells are measured under the explicit cap law, not the discrete sample. -/
theorem matching_grid (hk : 63 ≤ k) :
    ∃ (K : Set E) (α : Type) (_ : Fintype α) (P : Partition k α) (N : ℕ),
      IsCompact K ∧ (color hk).μ Kᶜ = 0 ∧
      (∀ x ∈ K, ∀ y ∈ K, P.tag x = P.tag y → dist (direction x).val (direction y).val < 1/((k:ℝ)+1)^2) ∧
      ∀ n : ι → ℕ, (∀ i, N ≤ n i) → ∃ X : ∀ i, Fin (n i) → E,
        Joint X ∧ (∀ i, Robust (X i)) ∧ Obstructs X (4 * regularSolidAngle k) ∧
        (∀ i j, X i j ∈ K ∧ 0 < P.weight (color hk).μ (P.tag (X i j))) ∧
        ∀ i a, (#{j | P.tag (X i j) = a} : ℝ) ≤ 2*(n i:ℝ)*P.weight (color hk).μ a := by
  obtain ⟨K,hc,hK,hcap⟩ := compact_support hk
  have hr := regularSolidAngle_pos (by omega : 0 < k)
  obtain ⟨α,inst,P,N,mesh,sample⟩ := sized_grid (by omega : 0 < k) (by norm_num : (0:ℝ) ≤ 3)
    (fun _ => color hk) (fun _ => density hk) (fun _ => K) (fun _ => hc) (fun _ => hK) hr
    (show 0 < (1/((k:ℝ)+1)^2)/2 by positivity)
  have tight := half_lt_self (show 0 < 1/((k:ℝ)+1)^2 by positivity)
  have near (x : E) (hx : x ∈ K) (y : E) (hy : y ∈ K) (e : P.tag x = P.tag y) :=
    (mesh 0 x hx y hy e).trans_lt tight
  refine ⟨K,α,inst,P,N + 1 + 64*(k+1)*Fintype.card α,hc,hK,near,fun n hn => ?_⟩
  obtain ⟨A,X,hx,good,upper⟩ := sample n (fun i => by have := hn i; omega)
  rw [show (3:ℝ)*regularSolidAngle k + regularSolidAngle k = 4*regularSolidAngle k by ring] at upper
  have large (i) : 64*(k+1)*Fintype.card α ≤ n i := by have := hn i; omega
  have le (i) : Fintype.card α ≤ n i :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 64*(k+1))).trans (large i)
  refine ⟨X,hx,?_,upper,?_,?_⟩
  rotate_left
  · intro i j
    exact ⟨(good i j).1,by rw [(good i j).2]; exact (A i).pos j⟩
  · intro i a
    simp only [fun j => (good i j).2]
    exact frequency (A i) (le i) a measureReal_nonneg
  intro i
  have pos : 0 < n i := by have := hn i; omega
  have close := fun x hx y hy e => (near x hx y hy e).le
  have moment := empirical_moment hk P (A i) hK close (X i) (good i) pos (by exact_mod_cast large i)
  obtain ⟨c⟩ := coupling hk P (A i) hK close (X i) (good i) pos (le i)
  refine ⟨hx.card i,fun j => hcap _ (good i j).1,moment,⟨c⟩,?_⟩
  intro s hs
  rw [← Nat.cast_succ] at moment c hs
  exact cap_volume (by omega) (fun _ => by unfold empiricalWeight; positivity) (empirical_total pos)
    (fun j => (direction_norm (X i j)).le) moment c hs

/-- The explicit cap example survives independently prescribed color
    sizes. For every deletion and every selected subfamily the same
    jointly generic sample witnesses all the conclusions. -/
theorem matching_sizes (hk : 63 ≤ k) :
    ∃ N : ℕ, ∀ n : ι → ℕ, (∀ i, N ≤ n i) → ∃ X : ∀ i, Fin (n i) → E,
      Joint X ∧ (∀ i, Robust (X i)) ∧ Obstructs X (4 * regularSolidAngle k) := by
  obtain ⟨_,_,_,_,N,_,_,_,h⟩ := matching_grid hk
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨X,generic,robust,upper,_⟩ := h n hn
  exact ⟨X,generic,robust,upper⟩

end PachSelection.LiftBound.Cap
