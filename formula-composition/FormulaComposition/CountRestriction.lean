module

public import FormulaComposition.CountFixed
public import FormulaComposition.GrowingTheorems
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Count

open Function Finset Blocks Filter Real
open scoped Classical
noncomputable section

variable {k s u : ℕ} {R : Tables k (Bits u)} {δ L : ℝ}

private theorem mean_fill (e : Group s k) (f : Input k u → ℝ) :
    expUnif (fun y => expUnif (fun x => f (fill e y x))) = expUnif f := by
  let σ (p : Input k u × Input s u) := (fill e p.1 p.2, p.1 ∘ e)
  have hs : Involutive σ := by
    intro p
    refine Prod.ext (funext fun i => ?_) (funext fun j => fill_in e p.1 p.2 j)
    change fill e (fill e p.1 p.2) (p.1 ∘ e) i = p.1 i
    by_cases h : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := h; simp
    · rw [fill_out _ _ _ _ h, fill_out _ _ _ _ h]
  have h := mean_equiv (show Equiv.Perm _ from ⟨σ, σ, hs, hs⟩)
    (fun p => f (fill e p.1 p.2)) (fun p => f p.1) (fun _ => rfl)
  rw [mean_pair, mean_pair] at h
  refine h.trans ?_
  change expUnif (fun y => expUnif (fun _ : Input s u => f y)) = _
  simp only [expUnif_const]

private theorem fill_update (e : Group s k) (y : Input k u) (x : Input s u) (i : Fin s) (z : Bits u) :
    fill e y (update x i z) = update (fill e y x) (e i) z := by
  funext p
  by_cases h : ∃ j, e j = p
  · obtain ⟨j, rfl⟩ := h
    by_cases hj : j = i
    · subst j; simp
    · simp [update_of_ne hj, update_of_ne (e.injective.ne hj)]
  · have hn : p ≠ e i := fun ht => h ⟨i, ht.symm⟩
    rw [update_of_ne hn, fill_out _ _ _ _ h, fill_out _ _ _ _ h]

private theorem rectify (e : Group s k) {F : Input k u → Input k u} {T : Input k u → Bool}
    (h : ∀ i, Live R F T (e i)) (y : Input k u) (x : Input s u) :
    F (fill e y x) = fill e (F y) x := by
  have aux (w : Input k u) (S : Finset (Fin k)) (hs : S ⊆ univ.image e)
      (hw : ∀ j ∉ S, w j = y j) (p : Fin k) (hp : p ∉ S) : F w p = F y p := by
    induction S using Finset.induction_on generalizing w with
    | empty => rw [show w = y from funext fun j => hw j (by simp)]
    | @insert i S hi ih =>
      obtain ⟨j, _, rfl⟩ := mem_image.mp (hs (mem_insert_self i S))
      have h1 : ∀ l ∉ S, update w (e j) (y (e j)) l = y l := by
        intro l hl
        by_cases ht : l = e j
        · subst l; simp
        · rw [update_of_ne ht, hw l (by simp [ht, hl])]
      simp at hp
      have ht := ih _ ((subset_insert _ _).trans hs) h1 hp.2
      rw [(h j w).1, update_of_ne hp.1] at ht
      exact ht
  funext p
  by_cases hp : ∃ j, e j = p
  · obtain ⟨j, rfl⟩ := hp
    have he := congrFun ((h j (fill e y x)).1 (fill e y x (e j))) (e j)
    rw [update_eq_self, update_self, fill_in] at he
    rw [he, fill_in]
  · rw [fill_out _ _ _ _ hp]
    apply aux _ (univ.image e) (Subset.refl _)
    · intro j hj; exact fill_out _ _ _ _ (by simpa using hj)
    · simpa using hp

private def raw {α : Type} : Formula α → RawFormula α
  | .lit i b => if b then .var i else .not (.var i)
  | .const b => .const b
  | .and a b => .and (raw a) (raw b)
  | .or a b => .or (raw a) (raw b)

private theorem raw_eval {α : Type} (t : Formula α) (x : α → Bool) : (raw t).eval x = t.eval x := by
  induction t with
  | lit i b => cases b <;> rfl
  | _ => simp_all [raw, Formula.eval, RawFormula.eval]

private theorem raw_leaves (e : Group s k) (y : Input k u) (t : Tree k u) :
    (restrict e y (raw t)).leaves ≤ t.leaves := by
  induction t with
  | lit i b =>
    have hh : (Blocks.restrict e y (.var i)).leaves ≤ 1 := by
      rw [Blocks.restrict]; split <;> simp [RawFormula.leaves]
    cases b <;> exact hh
  | const => exact le_rfl
  | and a b ha hb | or a b ha hb => exact Nat.add_le_add ha hb

theorem Near.restrict {t : Tree k u} (e : Group s k)
    (h : Near R δ (univ.image e) (sub t)) :
    ∃ w : Tree s u, w.leaves ≤ t.leaves ∧ Fits (R ∘ e) δ (sub w) := by
  obtain ⟨F,T,hf,he⟩ := h
  have hl (j) := hf (e j) (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
  have hh := (mean_fill e (fun x => bit (sub t (F x) false ≠ T x))).le.trans he
  obtain ⟨y, hy⟩ := mean_some _ hh
  refine ⟨(Blocks.restrict e (F y) (raw t)).toNNF, by rw [RawFormula.leaves_toNNF]; exact raw_leaves _ _ _, ?_⟩
  intro I _
  refine ⟨id, fun x => T (fill e y x), ?_, ?_⟩
  · intro i _ x
    obtain ⟨_, b, hb⟩ := hl i (fill e y x)
    refine ⟨fun _ => rfl, b, fun z => ?_⟩
    change T (fill e y (update x i z)) = _
    rw [fill_update]; exact hb z
  · change prob (fun x => sub t (F (fill e y x)) false ≠ T (fill e y x)) ≤ δ at hy
    simpa only [id, sub, RawFormula.eval_toNNF, restrict_eval, raw_eval, rectify e hl] using hy

def Resistant (R : Tables k (Bits u)) (s : ℕ) (δ L : ℝ) := ∀ I : Finset (Fin k), I.card = s →
  ∀ t : Tree k u, Near R δ I (sub t) → L < (t.leaves : ℝ)

theorem resistant_rate (hs : 2 ≤ s) {ε a : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (ha : 0 ≤ a) (ha' : a < 1) :
    ∀ᶠ u : ℕ in atTop, prob (fun R : Tables k (Bits u) =>
      ¬Resistant R s (noise a u) (size (2 * s - 1 - ε) u)) ≤
      (Fintype.card (Group s k) : ℝ) * exp (-(ε / 4) * info u) := by
  filter_upwards [small_fits hs he he' ha ha'] with u h
  let P (R : Tables s (Bits u)) := ∃ t : Tree s u,
    (t.leaves : ℝ) ≤ size (2 * s - 1 - ε) u ∧ Fits R (noise a u) (sub t)
  have hb (e : Group s k) (_ : e ∈ univ) : prob (fun R => P (R ∘ e)) ≤ exp (-(ε / 4) * info u) :=
    (mean_subarray e (fun R => bit (P R))).le.trans h
  have ht := prob_union univ _ _ hb
  rw [card_univ] at ht
  refine (prob_mono ?_).trans ht
  intro R hR
  unfold Resistant at hR; push Not at hR
  obtain ⟨I, hi, t, hf, hl⟩ := hR
  let E := (Fintype.equivFinOfCardEq (show Fintype.card I = s by simpa using hi)).symm
  let e : Group s k := ⟨fun j => (E j).val, fun _ _ hh => E.injective (Subtype.ext hh)⟩
  have heq : univ.image e = I := by
    ext i
    constructor
    · intro hm; obtain ⟨j, _, rfl⟩ := mem_image.mp hm; exact (E j).property
    · intro hm
      obtain ⟨j, hj⟩ := E.surjective ⟨i,hm⟩
      exact mem_image.mpr ⟨j, mem_univ _, congrArg Subtype.val hj⟩
  rw [← heq] at hf
  obtain ⟨w, hw, ew⟩ := hf.restrict e
  exact ⟨e, mem_univ _, w, (Nat.cast_le.mpr hw).trans hl, ew⟩

end
end FormulaComposition.Count

#print axioms FormulaComposition.Count.resistant_rate
