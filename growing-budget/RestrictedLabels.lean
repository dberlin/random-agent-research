import FirstHit
import PathEntropy

/-! A label in a common-cut family after fixing the exterior. The entropy
loss depends on the tail of the *selected* live support; long paths that
are never selected cost nothing. -/
noncomputable section
namespace GrowingBudget.Lists
open Real Finset RestrictionEnvelope
open scoped Classical
variable {m r w : ℕ} (L : Lists m r w)

def liveSupport (F : Finset (Fin m)) (j : Fin r) (y : Input m) : Finset ↥F :=
  univ.filter fun i => i.val ∈ L.support y j

/-- The conditional law may be arbitrary, provided all samples are
marked and agree outside `F`. Entropies use bits. -/
theorem restricted_label {Ω : Type} [Fintype Ω] (F : Finset (Fin m)) (z : Input m)
    (p : Ω → ℝ) (X : Ω → Input m) (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1)
    (marked : ∀ ω, X ω ∈ L.domain) (fixed : ∀ ω, ∀ i ∉ F, X ω i = z i)
    (j : Fin r) (u : ℕ) :
    entropy p (fun ω => L.first (X ω) j) ≤ (F.card : ℝ) - entropy p X +
      2*u*(log 3 / log 2) + 1 +
      (∑ ω, if (L.liveSupport F j (L.first (X ω) j)).card ≤ u then 0 else p ω) * F.card := by
  let Active := fun y => y ∈ L.domain ∧ ∀ i ∈ L.support y j, i ∉ F → z i = y i
  let J := Option (Input m)
  let key : J → ℕ := fun k => match k with
    | none => 2^m + 2^m
    | some y => if Active y then value y else value y + 2^m + 1
  have valinj : Function.Injective (value (m := m)) := by
    intro x y he
    exact (digits m).symm.injective (Fin.ext (Nat.add_left_cancel he))
  have lo (x : Input m) : 2^m ≤ value x := Nat.le_add_right ..
  have hi (x : Input m) : value x < 2^m+2^m := Nat.add_lt_add_left ((digits m).symm x).isLt _
  have kinj : Function.Injective key := by
    rintro (_|x) (_|y) h
    · rfl
    · have := hi y; have := lo y; simp only [key] at h; split at h <;> omega
    · have := hi x; have := lo x; simp only [key] at h; split at h <;> omega
    · have := hi x; have := hi y; have := lo x; have := lo y
      simp only [key] at h
      exact congrArg some (valinj (by split_ifs at h <;> omega))
  let ord := LinearOrder.lift' key kinj
  let S : J → Finset ↥F := fun k => match k with
    | none => ∅
    | some y => L.liveSupport F j y
  let b : J → Word ↥F := fun k i => (k.getD z) i.val
  let Y (ω : Ω) : Word ↥F := fun i => X ω i.val
  let fits := fun (x : Word ↥F) (k : J) => ∀ i ∈ S k, x i = b k i
  have ex (x : Word ↥F) : ∃ k, fits x k ∧ ∀ k', fits x k' → key k ≤ key k' := by
    have ok : fits x none := by simp [fits,S]
    obtain ⟨k,h,hmin⟩ := exists_min_image (univ.filter (fits x)) key
      ⟨none,mem_filter.mpr ⟨mem_univ _,ok⟩⟩
    exact ⟨k,(mem_filter.mp h).2,fun l hl => hmin _ (mem_filter.mpr ⟨mem_univ _,hl⟩)⟩
  choose name spec using ex
  have eq (ω : Ω) : name (Y ω) = some (L.first (X ω) j) := by
    obtain ⟨hmem,hagree,hmin⟩ := L.first_spec (marked ω) j
    have ha : Active (L.first (X ω) j) :=
      ⟨hmem,fun i hi hn => (fixed ω i hn).symm.trans (hagree i hi)⟩
    have ok : fits (Y ω) (some (L.first (X ω) j)) := by
      intro i hi
      exact hagree i.val (mem_filter.mp hi).2
    apply kinj
    refine le_antisymm ((spec (Y ω)).2 (some (L.first (X ω) j)) ok) ?_
    have hf := (spec (Y ω)).1
    rw [show key (some (L.first (X ω) j)) = value (L.first (X ω) j) by simp [key,ha]]
    cases he : name (Y ω) with
    | none => exact (hi _).le
    | some y =>
      rw [he] at hf
      by_cases hy : Active y
      · simp only [key,ite_eq_left hy]
        apply hmin y hy.1
        intro i h
        by_cases hiF : i ∈ F
        · exact hf ⟨i,hiF⟩ (mem_filter.mpr ⟨mem_univ _,h⟩)
        · exact (fixed ω i hiF).trans (hy.2 i h hiF)
      · simp only [key,ite_eq_right hy]
        exact (hi _).le.trans (by have := lo y; omega)
  have label : entropy p (name ∘ Y) = entropy p (fun ω => L.first (X ω) j) := by
    apply conditionalEntropy_equiv
    · intro a b'
      simp only [Function.comp_apply,eq]
      exact ⟨Option.some.inj, congrArg some⟩
    · intros; rfl
  have bits : entropy p Y = entropy p X := by
    apply conditionalEntropy_equiv
    · intro a b'
      constructor
      · intro he
        funext i
        by_cases hiF : i ∈ F
        · exact congrFun he ⟨i,hiF⟩
        · exact (fixed a i hiF).trans (fixed b' i hiF).symm
      · intro he; funext i; simp [Y,he]
    · intros; rfl
  have h := selected_width name S b u (fun x => (spec x).1) (fun x => (spec x).2) p Y hp hs
  rw [label,bits,Fintype.card_coe] at h
  simpa only [eq,S] using h

/-- Segment cost in Lemma 3. Use `a = kM/r`, so that `u ≤ 8a`.
Only the selected path needs a width bound outside a small event. -/
theorem segment_cost {Ω : Type} [Fintype Ω] (F : Finset (Fin m)) (z : Input m)
    (p : Ω → ℝ) (X : Ω → Input m) (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1)
    (marked : ∀ ω, X ω ∈ L.domain) (fixed : ∀ ω, ∀ i ∉ F, X ω i = z i)
    (j : Fin r) (u : ℕ) {a : ℝ} (base : 1 ≤ a) (width : (u:ℝ) ≤ 8*a)
    (deficit : (F.card:ℝ) - entropy p X ≤ a)
    (tail : (∑ ω, if (L.liveSupport F j (L.first (X ω) j)).card ≤ u then 0 else p ω) *
      F.card ≤ a) :
    entropy p (fun ω => L.first (X ω) j) ≤ 35*a := by
  have log3 : log 3 / log 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h := log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2^2)
    rw [log_pow] at h
    exact_mod_cast h
  apply (L.restricted_label F z p X hp hs marked fixed j u).trans
  linarith only [deficit, tail, width, base, mul_le_mul_of_nonneg_left log3
    (show 0 ≤ 2*(u:ℝ) by positivity)]

#print axioms segment_cost
#print axioms restricted_label
end GrowingBudget.Lists
