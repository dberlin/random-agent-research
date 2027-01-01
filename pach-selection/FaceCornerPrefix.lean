module

public import FaceCornerCheck

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band
open Finset

/-- A block summary carries the total and the minimum nonempty prefix.
This keeps rational summation out of the proof of the prefix condition. -/
structure Summary where
  total : ℤ
  least : ℤ
  valid : Bool

def item (i : ℕ) : Summary := ⟨coefficient i,coefficient i,topCheck i⟩

def join (x y : Summary) : Summary :=
  ⟨x.total+y.total,min x.least (x.total+y.least),x.valid && y.valid⟩

def segmentSum (i n : ℕ) := ∑ j ∈ range n, coefficient (i+j)

def Sound (s : Summary) (i n : ℕ) : Prop :=
  s.total = segmentSum i n ∧ (∀ m, 0 < m → m ≤ n → s.least ≤ segmentSum i m) ∧
  (s.valid = true → ∀ j < n, topCheck (i+j) = true)

lemma sound_item (i : ℕ) : Sound (item i) i 1 := by
  refine ⟨by simp [item,segmentSum],?_,?_⟩
  · intro m hm hm'
    rw [show m = 1 by omega]; simp [item,segmentSum]
  intro h j hj
  rw [show j = 0 by omega,add_zero]; exact h

lemma split_sum (i m n : ℕ) : segmentSum i (m+n) = segmentSum i m+segmentSum (i+m) n := by
  unfold segmentSum; rw [sum_range_add]
  simp only [add_assoc]

lemma sound_join {s t : Summary} {i m n : ℕ} (hs : Sound s i m) (ht : Sound t (i+m) n) :
    Sound (join s t) i (m+n) := by
  refine ⟨by rw [split_sum,← hs.1,← ht.1]; rfl,?_,?_⟩
  · intro k hk hk'
    rcases le_or_gt k m with h|h
    · exact (min_le_left _ _).trans (hs.2.1 k hk h)
    have he : segmentSum i k = s.total+segmentSum (i+m) (k-m) := by
      rw [hs.1,← split_sum,Nat.add_sub_of_le h.le]
    rw [he]
    exact (min_le_right _ _).trans (add_le_add le_rfl (ht.2.1 _ (by omega) (by omega)))
  intro hv j hj
  change (s.valid && t.valid) = true at hv
  rw [Bool.and_eq_true] at hv
  obtain ⟨hv₁,hv₂⟩ := hv
  rcases lt_or_ge j m with h|h
  · exact hs.2.2 hv₁ j h
  rw [show i+j = i+m+(j-m) by omega]
  exact ht.2.2 hv₂ _ (by omega)

def block : ℕ → ℕ → Summary
  | 0,i => item i
  | n+1,i => join (block n i) (block n (i+2^n))

lemma sound_block (n i : ℕ) : Sound (block n i) i (2^n) := by
  induction n generalizing i with
  | zero => exact sound_item i
  | succ n ih =>
    rw [pow_succ,mul_two,block]
    exact sound_join (ih i) (ih _)

lemma grid_of_blocks (h : SlopeTest) (hv : (block 10 0).valid = true) (hp : 0 < (block 10 0).least) :
    Grid 1024 (fun i => (coefficient i:ℝ)/1000000) := by
  have hs : Sound (block 10 0) 0 1024 := sound_block 10 0
  apply grid_checked h
  · intro j hj; simpa using hs.2.2 hv j hj
  intro j hj hj'
  simpa only [segmentSum,zero_add] using hp.trans_le (hs.2.1 j hj' hj)

end PachSelection.Orthant.Disphenoid.Band
