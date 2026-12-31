module
public import BinaryBasisPrint

@[expose] public section
namespace ThresholdCounting.BinaryPowers.Basis
open Counted Sketch Sketch.Coordinates Mixed.LabelTape

variable {n : ℕ} (B : List (Row n))

/-- Pivot restriction leaves each retained variable's *total* exponent
unchanged, even for unsorted powers and repeated coordinates. -/
lemma exponent_eq (red : Reduced B) (p : Powers n) (j : Fin B.length) :
    totalExponent (restrictPowers B p) j = totalExponent p (pivot B j) := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    obtain ⟨i,k⟩ := q
    unfold restrictPowers at ih ⊢
    by_cases h : pivot B j = i
    · subst i
      simp [selector_pivot B red,totalExponent,ih]
    · cases sel : selector B i with
      | none => simp [sel,totalExponent,h,ih]
      | some t =>
        have ne : j ≠ t := fun eq => h ((congrArg (pivot B) eq).trans (selected B sel))
        simp [sel,totalExponent,h,ne,ih]

/-- Substitute the cube's false letter for every discarded coordinate.
This is zero on the bit cube and minus one on the sign cube. -/
def pin (c : Cube) (m : Monomial (Fin n)) : Monomial (Fin B.length) :=
  ⟨m.coeff * (pinnedFactor B c.letter m.powers : ℚ), restrictPowers B m.powers⟩

theorem pin_support (red : Reduced B) (c : Cube) (m : Monomial (Fin n)) :
    (pin B c m).support c = restrictScope B (m.support c) := by
  ext j
  rw [mem_scope]
  simp only [Monomial.support,Finset.mem_filter,Finset.mem_univ,true_and,pin,exponent_eq B red]

theorem pin_value (c : Cube) (m : Monomial (Fin n)) (a : Fin B.length → Bool) :
    (pin B c m).value c a = m.value c (insertBits B a) := by
  change m.coeff * (pinnedFactor B c.letter m.powers : ℚ) *
    (Coordinates.productValue c.letter (restrictPowers B m.powers) a : ℚ) =
    m.coeff * (Coordinates.productValue c.letter m.powers (insertBits B a) : ℚ)
  rw [mul_assoc,← Int.cast_mul,product_value]

private lemma score_list {k : ℕ} (c : Cube) (P : List (Monomial (Fin k))) (x : Fin k → Bool) :
    Sketch.score c P x = (P.map fun m => m.value c x).sum := by
  rw [Sketch.score,← List.sum_ofFn]
  change (List.ofFn ((fun m : Monomial (Fin k) => m.value c x) ∘ P.get)).sum = _
  rw [← List.map_ofFn,List.ofFn_get]

lemma pin_score (c : Cube) (P : List (Monomial (Fin n))) (a : Fin B.length → Bool) :
    Sketch.score c (P.map (pin B c)) a = Sketch.score c P (insertBits B a) := by
  simp only [score_list,List.map_map,Function.comp_def,pin_value]

private lemma inserted_answers (red : Reduced B) (a : Fin B.length → Bool) :
    Coordinates.answers B (insertBits B a) = a := by
  have supported (i) (h : insertBits B a i = true) : i ∈ B.map Prod.fst := by
    by_contra ne
    rw [insert_nonpivot B a i ne] at h
    contradiction
  funext j
  have atPivot : insertBits B a (B.get j).1 = a j := insert_pivot B red a j
  rw [Coordinates.answers,red.dot_supported _ supported _ (B.get_mem j),atPivot]
  cases a j <;> decide

private lemma replies_eq (x : Fin n → Bool) :
    replies (B.map encode) x = List.ofFn (Coordinates.answers B x) := by
  let read (r : Row n) := decide (dotZ r.2 x = 1)
  have eq : List.ofFn (Coordinates.answers B x) = B.map read := by
    change List.ofFn (read ∘ B.get) = _
    rw [← List.map_ofFn,List.ofFn_get]
  rw [eq]
  simp only [replies,List.map_map,Function.comp_def,label_encode,read]

/-- Every possible vector of replies, not just a distinguished input,
gives exactly the comparison on the restricted monomial list. -/
theorem read_insert (red : Reduced B) (a : Fin B.length → Bool) :
    (readWord n (B.map encode) (List.ofFn a)).val = insertBits B a := by
  have back := replies_eq B (insertBits B a)
  rw [inserted_answers B red] at back
  rw [← back,readWord_val,restore_replies,← insert_eq_place B red]
  exact congrArg (insertBits B) (inserted_answers B red a)

/-- Theorem 4's no-degree-increase statement in the reduced-support model
of Theorem 1, applied to the actual printed basis and charged decoder. -/
theorem decoder_degree {d : ℕ} (c : Cube) (P : List (Monomial (Fin n))) (θ : ℚ)
    (hd : ∀ m ∈ P, (m.support c).card ≤ d) {τ : ℚ} (ht : 0 < τ)
    (X Y : Finset (Fin n → Bool)) (δ : ℝ) (r : ℕ) (h : Promise c P θ τ X Y δ r) :
    let rows := (poweredSketch c P θ hd ht).val
    let Q := P.map (pin rows c)
    Q.length = P.length ∧ (∀ m ∈ Q, (m.support c).card ≤ d) ∧
      ∀ a : Fin rows.length → Bool,
        (answer c P θ hd (output c P θ hd ht).val (List.ofFn a)).val =
          decide (θ ≤ Sketch.score c Q a) := by
  intro rows Q
  have red : Reduced rows := (poweredSketch_spec c P θ hd ht X Y δ r h).1
  refine ⟨List.length_map (pin rows c),?_,?_⟩
  · intro m hm
    change m ∈ P.map (pin rows c) at hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    rw [pin_support rows red]
    exact (scope_bound rows red _).trans (hd q hq)
  · intro a
    have tape : (output c P θ hd ht).val = rows.map encode := publish_val _
    rw [tape,answer,bind_val,read_insert rows red,evaluate_val]
    unfold Q
    rw [pin_score]

end ThresholdCounting.BinaryPowers.Basis
