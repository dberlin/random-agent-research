module

public import PromiseCodeScores

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset
open scoped Classical

variable {M I K : Type} [Fintype M] [Fintype I] [_root_.Field K] {d : ℕ}

def testZero (s : M → K) (m : M) := decide (s m = 0)

def layer (s : M → K) (a : K) (p : M → ℝ) := ∑ m, if s m = a then p m else 0

/-- Conditional sums on the two secret fibres agree on every test depending
on fewer than d output coordinates. The two fibres need not exhaust the code. -/
def Private (c : M → Cube I) (s : M → K) (d : ℕ) :=
  ∀ S : Finset I, S.card < d → ∀ t : M → ℝ,
    (∀ a b, (∀ i ∈ S, c a i = c b i) → t a = t b) → layer s 0 t = layer s 1 t

omit [Fintype I] [_root_.Field K] in
lemma layer_add (s : M → K) (a : K) (f g : M → ℝ) :
    layer s a (fun x => f x + g x) = layer s a f + layer s a g := by
  unfold layer
  rw [← sum_add_distrib]
  exact sum_congr rfl fun m _ => by by_cases e : s m = a <;> simp [e]

omit [Fintype I] in
theorem private_degree {c : M → Cube I} {s : M → K} (safe : Private c s d)
    {p : Cube I → ℝ} {k : ℕ} (deg : Deg (ordinary I).coord k p) (small : k < d) :
    layer s 0 (fun a => p (c a)) = layer s 1 (fun a => p (c a)) := by
  let P := fun (m : ℕ) (q : Cube I → ℝ) => ∀ S : Finset I, m+S.card < d → ∀ t : M → ℝ,
    (∀ a b, (∀ i ∈ S, c a i = c b i) → t a = t b) →
      layer s 0 (fun a => q (c a)*t a) = layer s 1 (fun a => q (c a)*t a)
  have proof : P k p := by
    apply deg.by_var P
    · intro a S h t ht
      exact safe S (by omega) _ (fun x y eq => congrArg (a * ·) (ht x y eq))
    · intro n f g a b S h t ht
      simp only [add_mul]
      rw [layer_add,layer_add,a S h t ht,b S h t ht]
    · intro n f ih i S h t ht
      rw [Nat.add_assoc] at h
      have card : n + (insert i S).card < d := by
        have := card_insert_le i S
        omega
      have step := ih (insert i S) card (fun a => bit i (c a)*t a) (by
        intro a b eq
        unfold bit
        rw [eq i (mem_insert_self ..),ht a b (fun j hj => eq j (mem_insert_of_mem hj))])
      simp only [mul_assoc]
      exact step
    · intro m n f ih le S hn t ht
      exact ih S (by omega) t ht
  simpa only [mul_one] using proof ∅ (by simpa) (fun _ => 1) (by simp)

theorem private_lower {c : M → Cube I} {s : M → K} (safe : Private c s d)
    (attained : ∃ x, s x = 0) (inj : Function.Injective c) :
    d ≤ udeg (ordinary I) (outer c (testZero s)) (1/3) := by
  by_contra! small
  obtain ⟨p,hp,ap⟩ := udeg_spec (ordinary I) (outer c (testZero s)) (by norm_num : (0:ℝ) ≤ 1/3)
  have low (m : M) (e : s m = 0) : 0 < p (c m) := by
    have a := abs_le.mp (ap _ _ (on_word inj (testZero s) m))
    simp [sgn,testZero,e] at a
    linarith
  have pos : 0 < layer s 0 (fun m => p (c m)) := by
    obtain ⟨m,hm⟩ := attained
    apply sum_pos'
    · intro y _
      split
      · exact (low y ‹_›).le
      exact le_rfl
    exact ⟨m,mem_univ _,by rw [ite_eq_left hm]; exact low m hm⟩
  have neg : layer s 1 (fun m => p (c m)) ≤ 0 := by
    apply sum_nonpos
    intro m _
    split
    · rename_i eq
      have a := abs_le.mp (ap _ _ (on_word inj (testZero s) m))
      simp [sgn,testZero,eq] at a
      linarith
    exact le_rfl
  exact pos.not_ge ((private_degree safe hp small).le.trans neg)

end PartialComposition.Unbounded.PromiseCode
