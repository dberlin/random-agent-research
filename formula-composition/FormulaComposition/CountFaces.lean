module

public import FormulaComposition.CountStructure
public import FormulaComposition.PoorGroups
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section

namespace FormulaComposition.Count

open Finset Blocks Function
open scoped Classical
noncomputable section

variable {k u s : ℕ} {R : Tables k (Bits u)} {t : Tree k u} {δ : ℝ}

theorem live_xor (R : Tables k (Bits u)) (b : Bool) (i : Fin k) :
    Live R id (fun x => xor b (xorValue R x)) i := by
  intro x
  refine ⟨fun _ => rfl, ?_⟩
  let c := xor b (xor (xorValue R x) (R i (x i)))
  refine ⟨c, fun z => ?_⟩
  have hinj : Injective boolSign := by
    intro a b he
    cases a <;> cases b <;> first | rfl | norm_num [boolSign] at he
  have hi : ∏ j ∈ univ.erase i, boolSign (R j (update x i z j)) =
      ∏ j ∈ univ.erase i, boolSign (R j (x j)) := by
    apply prod_congr rfl
    intro j hj
    rw [update_of_ne (mem_erase.mp hj).1]
  apply hinj
  change boolSign (xor b (xorValue R (update x i z))) = _
  simp only [c, sign_xor, sign_xorValue, xorSign]
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => boolSign (R j (x j))) (mem_univ i),
    hi, update_self]
  cases R i (x i) <;> norm_num [boolSign]

theorem fits_xor (b : Bool) (he : prob (fun x => sub t x false ≠ xor b (xorValue R x)) ≤ δ) :
    Fits R δ (sub t) := fun _ _ => ⟨id, _, fun i _ => live_xor R b i, he⟩

private theorem reindex (e : Group s k) (x : Input k u) (i : Fin s) (z : Bits u) :
    update x (e i) z ∘ e = update (x ∘ e) i z := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [update_of_ne h, update_of_ne (e.injective.ne h)]

private theorem update_fill (e : Group s k) (x y : Input k u) (i : Fin s) (z : Bits u) :
    fill e y (update x (e i) z ∘ e) = update (fill e y (x ∘ e)) (e i) z := by
  funext j
  by_cases h : ∃ l, e l = j
  · obtain ⟨l, rfl⟩ := h
    by_cases hl : l = i
    · subst l; simp
    · simp [update_of_ne (e.injective.ne hl)]
  · have hn : j ≠ e i := fun he => h ⟨i, he.symm⟩
    rw [update_of_ne hn, fill_out _ _ _ _ h, fill_out _ _ _ _ h]

theorem fits_complete {h : Bits k → Bool} (hk : 3 ≤ k) (hc : Complete 3 h)
    (hs : ∀ i, Surjective (R i)) (he : ∀ x, sub t x false = h (fun i => R i (x i)))
    (hd : 0 ≤ δ) : Fits R δ (sub t) := by
  intro I hi
  obtain ⟨J, hij, _, hj⟩ := exists_subsuperset_card_eq (subset_univ I) hi (by simpa using hk)
  obtain ⟨e, heJ, hh⟩ := hc J hj
  obtain ⟨y, _, hy⟩ := hh
  have hf : Face R h e := face_of_parity ⟨y, fun i => hs i _, hy⟩
  obtain ⟨v, b, hv⟩ := hf
  refine ⟨fun x => fill e v (x ∘ e), fun x => xor b (xorValue (R ∘ e) (x ∘ e)), ?_, ?_⟩
  · intro i hI
    have hm := hij hI
    rw [← heJ] at hm
    obtain ⟨l, _, rfl⟩ := mem_image.mp hm
    intro x
    obtain ⟨_, c, hcc⟩ := live_xor (R ∘ e) b l (x ∘ e)
    refine ⟨update_fill e x v l, c, fun z => ?_⟩
    change xor b (xorValue (R ∘ e) (update x (e l) z ∘ e)) = _
    rw [reindex]; exact hcc z
  · simpa [he, hv, prob, expUnif] using hd

/-- Uniform error, with the convention that either output polarity is allowed. -/
def Noisy (δ L : ℝ) (R : Tables k (Bits u)) :=
  ∃ (f : RawFormula (Coord k u)) (b : Bool), (f.leaves : ℝ) ≤ L ∧
    prob (fun x => f.eval (flatten x) ≠ xor b (xorValue R x)) ≤ δ

theorem easy_noisy {L : ℝ} (hd : 0 ≤ δ) (he : Easy R L) : Noisy δ L R := by
  obtain ⟨f, hl, hf⟩ := he
  exact ⟨f, false, hl, by simpa [hf, prob, expUnif] using hd⟩

end
end FormulaComposition.Count

#print axioms FormulaComposition.Count.fits_complete
