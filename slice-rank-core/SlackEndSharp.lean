module

public import SlackEnd
public import BoundedSlack
public import SlackExample

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical Finset Joint.TwoList

variable {I J F : Type} [Field F] [Fintype I] [Nonempty I] [Fintype J]
    {X : I → Type} [∀ i, Fintype (X i)] {T : J → (∀ i, X i) → F} {q e : ℕ}

/-- For a lower bound we only test the individual tables, without changing
fields or prescribing the singleton extensions. -/
def GroundTests (T : J → (∀ i, X i) → F) (q e : ℕ) (S : ∀ i, Finset (X i)) : Prop :=
  ∀ j (R : Set (Pattern I)) (hr : R.Nonempty),
    min q (rank hr (Rect.keep S (T j))) = min q (rank hr (T j)) ∧
    ∀ l < q, l ≤ rank hr (T j) + e → ∀ p : Fin l → Pattern I,
      (∀ i, p i ∈ R) → Extends S (T j) p

theorem Preserves.groundTests {A : Box F X} (h : Preserves T q e A) :
    GroundTests T q e A.letters := by
  intro j R hr
  let c : J → F := fun k => if k = j then 1 else 0
  have eq (x) : ∑ k, c k * RingHom.id F (T k x) = T j x := by simp [c, ite_mul]
  have ht := h F (RingHom.id F) c R hr
  simp only [eq] at ht
  refine ⟨ht.1, ?_⟩
  intro l hl near p ok a dep rep
  obtain ⟨u, hu, total, pins, _⟩ := (ht.2 l hl near p ok).2 a dep rep
  exact ⟨u, hu, total, pins⟩

/-- A common space for output singleton factors of the individual tables.
The remaining list has arbitrary finite index type `K`. Absorption can only
change the multiplier on the block containing the output in each term. -/
def Captures (T : J → (∀ i, X i) → F) (o : I) (q e : ℕ)
    (W : Submodule F (X o → F)) : Prop :=
  ∀ j (R : Set (Pattern I)) (hr : R.Nonempty) (K : Type) [Fintype K]
    (p : K → Pattern I) (f : K → Finset I → (∀ i, X i) → F)
    (a : X o → F) (b : (∀ i, X i) → F),
    Fintype.card K + 1 < q → Fintype.card K + 1 ≤ rank hr (T j) + e →
    (∃ P ∈ R, P.parts = {{o}, univ.erase o}) → (∀ k, p k ∈ R) →
    (∀ k B, B ∈ (p k).parts → Dep B (f k B)) →
    (∀ x y, (∀ i, i ≠ o → x i = y i) → b x = b y) →
    (∀ x, T j x = (∑ k, ∏ B ∈ (p k).parts, f k B x) + a (x o) * b x) →
    (¬ ∃ u : K → Finset I → (∀ i, X i) → F,
      (∀ k B, B ∈ (p k).parts → Dep B (u k B)) ∧
      (∀ k B, B ∈ (p k).parts → o ∉ B → u k B = f k B) ∧
      ∀ x, T j x = ∑ k, ∏ B ∈ (p k).parts, u k B x) → a ∈ W

section Small
open MonomialCover MonomialCover.Example

private theorem strict_capture {t p : ℕ} {W : Submodule F (J × Label 3 t p → F)}
    (h : Captures (data F (le_refl 3) t p) none q e W) : ContainsStrict q e W := by
  rintro j l P a b U len near ok ⟨f, dep, rep⟩ hb eq out
  refine h j _ available (Fin l) P f a b (by simpa using len) (by simpa using near)
    (MonomialCover.singleton none (some 0) (by decide)) ok dep hb ?_ ?_
  · intro x
    rw [eq, rep]
    rfl
  · rintro ⟨u, hu, _, total⟩
    exact out ⟨u, hu, total⟩
end Small

omit [Fintype J] in
private theorem Captures.cuts {o z : I} (ne : o ≠ z) {W : Submodule F (X o → F)}
    (h : Captures T o q e W) (j : J) {R : Set (Pattern I)} (hr : R.Nonempty)
    {K : Type} [Fintype K] (c : K → Cut I) (g u : K → (∀ i, X i) → F)
    (a : X o → F) (b : (∀ i, X i) → F)
    (len : Fintype.card K + 1 < q) (near : Fintype.card K + 1 ≤ rank hr (T j) + e)
    (legalOut : (single o z ne).pat ∈ R) (legalCuts : ∀ i, (c i).pat ∈ R ∧ o ∉ (c i).fixed)
    (dg : Fixed c g) (du : Free c u) (db : Dep (single o z ne).rest b)
    (eq : ∀ x, T j x = eval g u x + a (x o) * b x)
    (outOfSpan : ¬ ∃ v, Free c v ∧ ∀ x, T j x = eval g v x) : a ∈ W := by
  let f (i : K) (B : Finset I) := if B = (c i).fixed then g i else u i
  refine h j _ hr K (fun i => (c i).pat) f a b len near
    ⟨_, legalOut, ?_⟩ (fun i => (legalCuts i).1) ?_ ?_ ?_ ?_
  · change ({{o}, univ \ {o}} : Finset (Finset I)) = _
    rw [show univ \ {o} = univ.erase o by ext; simp]
  · intro i B mem
    rcases mem_insert.mp mem with rfl | eB
    · simpa only [f, ite_true] using dg i
    · rw [mem_singleton.mp eB, show f i (c i).rest = u i from ite_eq_right (c i).diff.symm]
      exact du i
  · intro x y agree
    exact db x y fun i hi => agree i fun eio => (mem_sdiff.mp hi).2 (by simp [single, eio])
  · intro x
    rw [eq]
    simp [eval, Cut.pat, f, Cut.diff, Ne.symm (Cut.diff _)]
  · rintro ⟨v, hv, same, rep⟩
    apply outOfSpan
    refine ⟨fun i => v i (c i).rest, fun i => hv i _ (by simp [Cut.pat]), ?_⟩
    intro x
    rw [rep]
    refine sum_congr rfl fun i _ => ?_
    have fix := same i (c i).fixed (by simp [Cut.pat]) (legalCuts i).2
    simp [Cut.pat, Cut.diff, fix, f]

open SlackExample FullPair in
private theorem cut_capture {t k : ℕ} {M : Markers t k} {W : Submodule F (Index J t k → F)}
    (h : Captures (data F M) out q e W) : Contains M q e W := by
  intro j K _ c g u a b
  exact h.cuts (by decide : out ≠ fst) j (allowed true) c g u a b

/-- Both lower bounds hold for the same output axis of the same family.
Only four axes are required; the alphabets may depend on the parameters. -/
def FourLower (F J : Type) [Field F] [Fintype J] (q e : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (X : I → Type) (_ : ∀ i, Fintype (X i))
    (o : I) (T : J → (∀ i, X i) → F), Fintype.card I = 4 ∧
    (∀ S, GroundTests T q e S → fourScale (Fintype.card J) q e ≤ 80000 * (S o).card) ∧
    ∀ W, Captures T o q e W → fourScale (Fintype.card J) q e ≤ 80000 * Module.finrank F W

theorem four_lower (F J : Type) [Field F] [Fintype J] (q e : ℕ) (hq : 100 ≤ q) :
    FourLower F J q e := by
  rcases lt_or_ge e 3 with he | he
  · obtain ⟨t, p, _, boxes, spaces⟩ := MonomialCover.Example.bounded_slack F J q e (by omega) he
    refine ⟨Option (Fin 3), inferInstance, inferInstance, MonomialCover.Example.Alphabet J 3 t p,
      inferInstance, none, MonomialCover.Example.data F (le_refl 3) t p, by simp, ?_, ?_⟩
    · exact fun S h => boxes S fun j => (h j _ MonomialCover.available).1
    · exact fun W h => spaces W (strict_capture h)
  · obtain ⟨t, k, M, _, _, _, _, all⟩ := SlackExample.sharp J q e hq he
    obtain ⟨_, boxes, spaces⟩ := all F
    refine ⟨FullPair.Axis, inferInstance, inferInstance, SlackExample.Grid J t k, inferInstance,
      FullPair.out, SlackExample.data F M, by simp [FullPair.Axis], ?_, ?_⟩
    · exact fun S h => boxes S fun j => h j _ (SlackExample.allowed false)
    · exact fun W h => spaces W (cut_capture h)

/-- Theorem 25 in order four. The upper bound includes joint nesting, and
its scale is identical to that forced by both lower bounds for all slacks. -/
theorem order_four_sharp_of_finiteProbe (T : J → (∀ i, X i) → F) {C : ℕ}
    (h4 : Fintype.card I = 4)
    (probes : ∀ [∀ i, Nonempty (X i)] (i j : ℕ), j ≤ i → ∀ s : I,
      FiniteProbe X s (16^i) (16^j-1)
        (C * Widths.cost (16^i) (Fintype.card I - 1) (16^j-1))) :
    (∃ D : ℕ → ℕ → Box F X,
      (∀ q e, Preserves T q e (D q e) ∧ ∀ i, ((D q e).letters i).card ≤
        4^8 * (C * Widths.constant 3) * fourScale (Fintype.card J) q e) ∧
      ∀ q e r f, q ≤ r → e ≤ f → Compatible (D q e) (D r f) ∧
        ∀ (E : Type) [Field E] (g : F →+* E), Compatible ((D q e).toField g) ((D r f).toField g)) ∧
    ∀ q e, 100 ≤ q → FourLower F J q e := by
  obtain ⟨D, good, nested⟩ := nested_of_finiteProbe T (by omega) probes
  refine ⟨⟨D, fun q e => ⟨(good q e).1, fun i => ?_⟩, nested⟩, four_lower F J⟩
  have size := (good q e).2 i
  rw [h4] at size
  exact four_budget size

#check Preserves.groundTests
#print axioms Preserves.groundTests
#check Captures
#check FourLower
#check four_lower
#print axioms four_lower
#check order_four_sharp_of_finiteProbe
#print axioms order_four_sharp_of_finiteProbe
end SliceCore.Block.Rectangular.Slack
