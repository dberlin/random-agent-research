module

public import AtomFanout

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms.Schedule
open Exec Finset

/-- `A` is the size of the deduplicated dictionary. Large tail layers
    come first, just as in the integer schedule in the entropy proof. -/
def reserved (s : ℕ) := ∑ i ∈ range (early s), quota s (i+1)

def layer (s A i : ℕ) :=
  if i ≤ early s then quota s i else
  let rem := s-A-reserved s
  rem / tail s + if i-(early s+1) < rem % tail s then 1 else 0

lemma root (s A : ℕ) : layer s A 0 = atoms s := by simp [layer,atoms]

variable {X : Type} {Γ : X → Env} {s A i : X → ℕ}

private lemma min_code (hs : N Γ s) (hi : N Γ i) : N Γ (fun y => min (i y) (early (s y))) :=
  ((hi.le (early_code hs)).ite hi (early_code hs)).congr fun _ => by
    split
    · exact (min_eq_left (by assumption)).symm
    · exact (min_eq_right (le_of_not_ge (by assumption))).symm

lemma reserved_code (hs : N Γ s) (large : ∀ x, 32 ≤ window (s x)) :
    N Γ (fun x => reserved (s x)) := by
  let a (x : X) (i : ℕ) := quota (s x) (min (i+1) (early (s x)))
  let v (x : X) (j : ℕ) := ∑ i ∈ range j, a x i
  have r := early_code hs
  have fit (x : X) (j : ℕ) (h : j < early (s x)) : v x (j+1) ≤ early (s x)*s x := by
    calc
      _ ≤ ∑ _i ∈ range (j+1), s x := sum_le_sum fun i _ => Nat.div_le_self _ _
      _ = (j+1)*s x := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ h
  have code : N Γ (fun x => v x (early (s x))) := by
    refine iterate_code r (r.mul hs) v ((N.const 0).congr fun _ => by simp [v]) fit ?_
    intro Y ρ f u h hu old
    have next := min_code (h.lift hs) (hu.add (N.const 1))
    have term := quota_code (h.lift hs) next (fun y => large (f y)) (fun _ => min_le_right ..)
    exact (old.add term).congr fun y => (sum_range_succ (a (f y)) _).symm
  exact code.congr fun x => sum_congr rfl fun i hi => by
    unfold a; rw [min_eq_left (show i+1 ≤ early (s x) from mem_range.mp hi)]

lemma layer_code (hs : N Γ s) (ha : N Γ A) (hi : N Γ i) (large : ∀ x, 32 ≤ window (s x)) :
    N Γ (fun x => layer (s x) (A x) (i x)) := by
  have r := early_code hs
  have h := tail_code hs
  have remain := (hs.sub ha).sub (reserved_code hs large)
  have u := (hi.sub (r.add (N.const 1))).lt (remain.mod h)
  have q := quota_code hs (min_code hs hi) large (fun _ => min_le_right ..)
  refine (((hi.le r).ite q ((remain.div h).add (u.ite (N.const 1) (N.const 0))))).congr fun x => ?_
  unfold layer
  split
  · rw [min_eq_left (by assumption)]
  · by_cases e : i x - (early (s x)+1) < (s x-A x-reserved (s x)) % tail (s x) <;> simp [e]

end Multi.UnorderedGap.Atoms.Schedule
