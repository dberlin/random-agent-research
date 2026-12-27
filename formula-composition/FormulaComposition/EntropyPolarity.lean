module

public import FormulaComposition.EntropyBranch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real FormulaComposition.Count
open scoped Classical
noncomputable section

variable {Ω ι : Type} [Fintype ι] [Nonempty ι]
    {X Y : Row ι} {C : Mask ι} {A B : Data ι} {U W V V' : Part ι}

def Enough (X : Row ι) (U : Part ι) (b : Bool) :=
  1 / 10^34 < prob (fun i => U i = none ∧ X i = b)

omit [Nonempty ι] in
theorem Enough.not_span {b : Bool} (h : Enough X U b) : ¬Spans U :=
  not_le.mpr (lt_of_lt_of_le h (prob_mono (fun _ h => h.1)))

omit [Nonempty ι] in
theorem missing_few (h : Plot X Y C A B) (hw : Ground (flip C) Y W)
    (he : ∀ b, Enough Y W b) (ha : Below (ones A) X W V) (hb : Below (ones B) X W V') :
    prob (fun i => V i = none ∧ V' i = none) ≤ 1 / 10^40 := by
  let R (i j : ι) := V i = none ∧ V' i = none ∧ W j = none ∧ Y j = !X i
  let P (i j : ι) := W j = none ∧ C i j ≠ none
  let Q (F : Data ι) (v : Part ι) (i j : ι) :=
    v i = none ∧ censor (ones F) (fun j => W j = none) i j ≠ none
  let E := error X Y (put C (union A B))
  have hh : avg R ≤ avg P + (avg (Q A V) + (avg (Q B V') + avg E)) := by
    have ht (i j : ι) (hr : R i j) : P i j ∨ Q A V i j ∨ Q B V' i j ∨ E i j := by
      obtain ⟨ha,hb,hw,hy⟩ := hr
      by_cases hc : C i j = none
      · right
        cases hA : A i j
        · right
          cases hB : B i j
          · right; simp [E,error,put,union,hc,hA,hB,hy]
          exact .inl ⟨hb,by simp [censor,hw,ones,hB]⟩
        exact .inl ⟨ha,by simp [censor,hw,ones,hA]⟩
      exact .inl ⟨hw,hc⟩
    refine (avg_split ht).trans (add_le_add le_rfl ?_)
    refine (avg_split (P := Q A V) (Q := fun i j => Q B V' i j ∨ E i j) (fun _ _ h => h)).trans ?_
    exact add_le_add le_rfl (avg_split (fun _ _ h => h))
  have hp : avg P ≤ 1/10^210 := by rw [← avg_swap]; exact hw.2
  have hq : avg (Q A V) ≤ 1/10^90 := ha.2
  have hr : avg (Q B V') ≤ 1/10^90 := hb.2
  have hs : avg E ≤ 1/10^500 := h
  have hm (i : ι) : bit (V i = none ∧ V' i = none) * (1/10^34) ≤ prob (R i) := by
    by_cases hi : V i = none ∧ V' i = none
    · simpa [R,bit,hi.1,hi.2] using (show (1:ℝ)/10^34 ≤
        prob (fun j => W j = none ∧ Y j = !X i) from (he (!X i)).le)
    simpa [bit,hi] using prob_nonneg (R i)
  have ht := expUnif_mono hm
  have hv : expUnif (fun i => bit (V i = none ∧ V' i = none) * (1/10^34)) =
      (1/10^34) * prob (fun i => V i = none ∧ V' i = none) := by
    simp_rw [mul_comm _ ((1:ℝ)/10^34)]; exact expUnif_mul _ _
  rw [hv] at ht
  have hx : expUnif (fun i => prob (R i)) = avg R := avg_swap R
  rw [hx] at ht
  have hh' := hh.trans (add_le_add hp (add_le_add hq (add_le_add hr hs)))
  exact le_of_mul_le_mul_left (ht.trans (hh'.trans (by rw [split500]; norm_num))) (by norm_num)

def finish (X : Row ι) (V W : Part ι) (i : ι) :=
  if V i = none ∧ W i = none then some (X i) else V i

omit [Fintype ι] [Nonempty ι] in
theorem complete_cover (hx : Accurate X V) (hy : Accurate X W) (i : ι) (v : Bool) :
    X i ≠ v ↔ finish X V W i = some (!v) ∨ W i = some (!v) := by
  have hv : V i ≠ none → V i = some (X i) := by
    cases h : V i with
    | none => simp
    | some a => simp [hx i a h]
  have hw : W i ≠ none → W i = some (X i) := by
    cases h : W i with
    | none => simp
    | some a => simp [hy i a h]
  have he : X i ≠ v ↔ X i = !v := by cases X i <;> cases v <;> decide
  rcases eq_or_ne (V i) none with h1 | h1 <;> rcases eq_or_ne (W i) none with h2 | h2
  · simp [finish,h1,h2,he]
  · simp [finish,h1,hw h2,he]
  · simp [finish,hv h1,h2,he]
  simp [finish,hv h1,hw h2,he]

variable {s : Finset Ω} {x y : Ω → Row ι} {c : Ω → Mask ι} {a b : Ω → Data ι}
    {u w v v' : Ω → Part ι}

theorem default_cost (h : Large ι) (hc : ∀ t ∈ s, Ground (c t) (x t) (u t))
    (b : Bool) (hu : ∀ t ∈ s, ¬Enough (x t) (u t) b) : cheap s c x := by
  have hi := choose_line s u x h (fun U _ i => (U i).getD (!b)) (ε := 1/10^34) (by
    intro t ht
    refine ⟨Classical.arbitrary _,(prob_mono ?_).trans (le_of_not_gt (hu t ht))⟩
    intro i hi
    cases he : u t i with
    | none =>
      refine ⟨rfl,?_⟩
      rw [he] at hi
      cases hx : x t i <;> rw [hx] at hi <;> cases b <;> simp_all only [Option.getD_none,
        Bool.not_false,Bool.not_true,ne_eq,not_true_eq_false]
    | some v => exact (hi (by simp [he,(hc t ht).1.accurate i v he])).elim)
  have hh := cert_price s c x u (n := 10^220) (by norm_num) (under_300 (by norm_num)) h (fun t ht => (hc t ht).1)
  unfold cheap; linarith [cost_chain s c u x,volume_nn s ι]

theorem finish_cost (hm : ∀ t ∈ s, prob (fun i => v t i = none ∧ v' t i = none) ≤ 1/10^40)
    (x : Ω → Row ι) : cost s v (fun t => finish (x t) (v t) (v' t)) ≤ volume s ι / 10^35 := by
  let E (t : Ω) (i : ι) := decide (v t i = none ∧ v' t i = none)
  let F (t : Ω) (i : ι) := E t i && x t i
  have he (t) (ht : t ∈ s) : prob (fun i => E t i = true) ≤ 1/10^40 := by simpa [E] using hm t ht
  have hf (t) (ht : t ∈ s) : prob (fun i => F t i = true) ≤ 1/10^40 :=
    (prob_mono (fun i h => (Bool.and_eq_true _ _ |>.mp h).1)).trans (he t ht)
  have hh : Knows s (join v (join E F)) (fun t => finish (x t) (v t) (v' t)) := by
    intro t _ z _ h
    obtain ⟨hv,hE,hF⟩ : v t = v z ∧ E t = E z ∧ F t = F z := by simpa [join] using h
    have hi (y : Ω) (i : ι) : finish (x y) (v y) (v' y) i =
        if E y i then some (F y i) else v y i := by
      by_cases h : v y i = none ∧ v' y i = none <;> simp [finish,F,E,h]
    funext i
    change finish (x t) (v t) (v' t) i = finish (x z) (v z) (v' z) i
    rw [hi,hi,hv,hE,hF]
  have hi := (cost_out hh).trans ((cost_lt _ _ _).trans (subadd _ _ _))
  unfold volume
  linarith [H_sparse s E he,H_sparse s F hf,mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

end
end FormulaComposition.Entropy

#print axioms FormulaComposition.Entropy.missing_few
