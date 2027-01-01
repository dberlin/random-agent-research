module

public import PromiseCodeCoherence

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset Polynomial
open scoped Classical

variable {K : Type} [_root_.Field K] [Fintype K] {d : ℕ}

def probe (m : Message K d) (x : K) : Index K :=
  (x,fun y => decide ((poly m).eval x = y))

/-- Each equality test is a single Boolean input coordinate, not a field
oracle. Distinct degree-<d messages disagree on every d-element test set
in at least one position. -/
theorem probe_indicator {S : Finset K} (size : S.card = d) (nz : 0 ∉ S)
    (m n : Message K d) :
    (∏ x ∈ S, ((1+bit (probe m x) (encode n))/2)) = if m=n then (1:ℝ) else 0 := by
  by_cases h : m=n
  · subst n
    rw [ite_eq_left rfl]
    apply prod_eq_one
    intro x hx
    have ne : x ≠ 0 := ne_of_mem_of_not_mem hx nz
    norm_num [probe,bit,sgn,encode,ne]
  rw [ite_eq_right h]
  have some_diff : ∃ x ∈ S, (poly m).eval x ≠ (poly n).eval x := by
    by_contra! same
    apply (agreement h).not_ge
    exact size.ge.trans (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _,same x hx⟩)
  obtain ⟨x,hx,diff⟩ := some_diff
  apply prod_eq_zero hx
  have ne : x ≠ 0 := ne_of_mem_of_not_mem hx nz
  norm_num [probe,bit,sgn,encode,ne,diff]

theorem exact_outer (size : d < Fintype.card K) (l : Message K d → Bool) :
    udeg (ordinary (Index K)) (outer encode l) (1/3) ≤ d := by
  have enough : d ≤ (univ.erase (0:K)).card := by rw [card_erase_of_mem (mem_univ _),card_univ]; omega
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq enough
  have nz : (0:K) ∉ S := fun h => notMem_erase _ _ (sub h)
  let f := fun (m : Message K d) x z => (1+bit (probe m x) z)/2
  have deg : Deg (ordinary (Index K)).coord d
      (fun z => ∑ m, sgn (l m) * ∏ x ∈ S, f m x z) := by
    apply Deg.sum univ (fun m z => sgn (l m) * ∏ x ∈ S, f m x z)
    intro m _
    apply Deg.smul
    exact (Deg.prod S (f m) (x:=bit) (fun x _ =>
      ((Deg.constant 1).add (Deg.var (probe m x))).div 2)).mono card.le
  refine udeg_le ⟨deg,?_⟩
  intro z b hz
  obtain ⟨n,rfl,rfl⟩ := legal_outer hz
  simp only [f,probe_indicator card nz]
  norm_num [mul_ite]

end PartialComposition.Unbounded.PromiseCode
