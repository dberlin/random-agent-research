module

public import FormulaComposition.EntropyWring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real FormulaComposition.Count
open scoped Classical
noncomputable section

variable {Ω α β γ ι : Type} [Fintype ι]

structure Predict (s : Finset Ω) (c : Ω → γ) (a : Ω → α) (b : Ω → β)
    (X Y : Ω → ι → Bool) (U : γ → ι → Option Bool) (V : α → ι → Option Bool)
    (W : β → ι → Option Bool) : Prop where
  idXY : Knows s (join X Y) id
  accurate : ∀ x ∈ s, ∀ i v, U (c x) i = some v → X x i = v
  cover : ∀ x ∈ s, ∀ i v, X x i ≠ v ↔ V (a x) i = some (!v) ∨ W (b x) i = some (!v)

variable {s : Finset Ω} {c : Ω → γ} {a : Ω → α} {b : Ω → β}
    {X Y : Ω → ι → Bool} {U : γ → ι → Option Bool} {V : α → ι → Option Bool}
    {W : β → ι → Option Bool}

omit [Fintype ι] in
theorem Predict.mono {t : Finset Ω} (h : Predict s c a b X Y U V W) (ht : t ⊆ s) :
    Predict t c a b X Y U V W :=
  ⟨h.idXY.mono ht,fun x hx => h.accurate x (ht hx),
    fun x hx => h.cover x (ht hx)⟩

theorem known_sum (s : Finset Ω) (F : Ω → ι → Option Bool) :
    ∑ x ∈ s, known (F x) = ∑ i, ((s.filter fun x => F x i ≠ none).card : ℝ) := by
  have h (x) : known (F x) = ∑ i, if F x i ≠ none then (1 : ℝ) else 0 := by rw [← sum_filter]; simp [known]
  simp_rw [h]; rw [sum_comm]; simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem H_row (s : Finset Ω) (X : Ω → ι → Bool) : H s X ≤ s.card * Fintype.card ι * log 2 := by
  have h := sum_le_sum (s := univ) (fun i _ => bit_bound s (fun x => X x i))
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  exact (H_pi s X).trans (h.trans (le_of_eq (by ring)))

/-- Wring only the context. A forbidden prediction forces a gain against
at least one child; the forced labels cannot be hidden in a mixture of
very biased coordinates since the table source has high entropy. -/
theorem Predict.bound (h : Predict s c a b X Y U V W) :
    ∑ x ∈ s, known (U (c x)) ≤ s.card * (Fintype.card ι : ℝ) / 2500 +
      8 * (2 * s.card * (Fintype.card ι : ℝ) * log 2 - total s) + 150000 * deficit s c a b := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hh : ∃ (i : ι) (v : Bool),
        (s.card : ℝ)/5000 < (s.filter fun x => U (c x) i = some v).card ∧
        (s.card : ℝ)/5 < (s.filter fun x => X x i ≠ v).card
    · obtain ⟨i,v,hu,hx⟩ := hh
      let e (x : Ω) := decide (U (c x) i = some v)
      let p := s.filter fun x => U (c x) i = some v
      let q := s.filter fun x => X x i ≠ v
      have hp : 0 < (p.card : ℝ) := lt_of_le_of_lt (by positivity) hu
      have hq : 0 < (q.card : ℝ) := lt_of_le_of_lt (by positivity) hx
      obtain ⟨y,hy⟩ := card_pos.mp (Nat.cast_pos.mp hp)
      obtain ⟨z,hz⟩ := card_pos.mp (Nat.cast_pos.mp hq)
      have hy' := mem_filter.mp hy
      have hz' := mem_filter.mp hz
      have hey : e y = true := decide_eq_true hy'.2
      have hez : e z = false := decide_eq_false (fun ht => hz'.2 (h.accurate z hz'.1 i v ht))
      have hs : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨y,hy'.1⟩)
      have ht (j : Bool) : fiber s e j ⊂ s := by
        refine ⟨fun _ hx' => (mem_fiber.mp hx').1, fun he => ?_⟩
        have h1 := (mem_fiber.mp (he hy'.1)).2
        have h2 := (mem_fiber.mp (he hz'.1)).2
        rw [hey] at h1
        rw [hez] at h2
        exact Bool.false_ne_true (h2.trans h1.symm)
      have h3 : s.image e = @Finset.image Ω Bool (fun x y => Classical.propDecidable (x = y)) e s := by
        congr!
      have ha := sum_le_sum (s := s.image e) fun j _ => ih _ (ht j) (h.mono (ht j).1)
      rw [h3] at ha
      rw [sum_fibers,sum_add_distrib,sum_add_distrib,← sum_div,← sum_mul, fiber_mass,
        ← mul_sum, sum_sub_distrib,← sum_mul,← sum_mul,← mul_sum,fiber_mass,← mul_sum] at ha
      have hg := split_gain s c a b (fun c' => U c' i = some v)
        (fun a' => V a' i = some (!v)) (fun b' => W b' i = some (!v)) (fun x => X x i) v
        (fun x h' => h.accurate x h' i v) (fun x h' => h.cover x h' i v)
      have hb : (s.card : ℝ) / 25000 ≤ p.card * (q.card / (s.card : ℝ)) := by
        have hi : (1:ℝ)/5 ≤ q.card / (s.card : ℝ) := (le_div_iff₀ hs).mpr (by linarith)
        linarith [mul_le_mul_of_nonneg_left hi hp.le,show (s.card : ℝ)/5000 < p.card from hu]
      have hd := bit_bound s e
      have he := chain_total s e
      have hg' : (∑ j ∈ s.image e, deficit (fiber s e j) c a b) +
          p.card * (q.card / (s.card : ℝ)) ≤ deficit s c a b := by
        dsimp only at hg
        unfold p q e
        convert hg using 1; congr!
      rw [h3] at hg'
      linarith [mul_le_mul_of_nonneg_left log_two_lt_d9.le hs.le]
    · push Not at hh
      have ht (i : ι) : ((s.filter fun x => U (c x) i ≠ none).card : ℝ) ≤
          s.card / 2500 + 8 * (s.card * log 2 - H s (fun x => X x i)) := by
        by_cases hb : ∃ v, (s.card : ℝ)/5000 < (s.filter fun x => U (c x) i = some v).card
        · obtain ⟨v,hv⟩ := hb
          have hi := bit_charge s (fun x => X x i) v (hh i v hv)
          linarith [(Nat.cast_le (α := ℝ)).mpr (card_filter_le s (fun x => U (c x) i ≠ none)),
            Nat.cast_nonneg (α := ℝ) s.card]
        push Not at hb
        have hi : s.filter (fun x => U (c x) i ≠ none) ⊆
            s.filter (fun x => U (c x) i = some true) ∪ s.filter (fun x => U (c x) i = some false) := by
          intro x hx
          obtain ⟨hx,he⟩ := mem_filter.mp hx
          cases hv : U (c x) i with
          | none => exact (he hv).elim
          | some v => cases v <;> simp [hv,hx]
        have hj : ((s.filter fun x => U (c x) i ≠ none).card : ℝ) ≤ _ :=
          Nat.cast_le.mpr ((card_le_card hi).trans (card_union_le _ _))
        rw [Nat.cast_add] at hj
        linarith [hb true,hb false,bit_bound s (fun x => X x i)]
      have hu := sum_le_sum (s := univ) (fun i _ => ht i)
      rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,sum_const,card_univ,
        nsmul_eq_mul,nsmul_eq_mul] at hu
      have hd : 0 ≤ deficit s c a b := by
        unfold deficit; linarith [subadd s c a,subadd s c b]
      rw [known_sum s (fun x => U (c x))]
      linarith [H_pi s X,H_row s Y,h.idXY.inj,subadd s X Y]

end
end FormulaComposition.Entropy

#check FormulaComposition.Entropy.Predict.bound
#print axioms FormulaComposition.Entropy.Predict.bound
