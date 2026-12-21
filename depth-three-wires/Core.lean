import Mathlib
import Words
import Rectangle
import Model
import Layout

/-!
# The circuit argument (Sections 3–5)

`core_abstract` is the circuit argument for an abstract restricted word `w x s t`, each of whose
positions depends on only one of the row label `x` and the two buffers `s`, `t`.
-/

namespace DepthThree

open Finset

/-! ### Two pigeonhole lemmas -/

theorem exists_small_fiber {α : Type} [Fintype α] (f : α → Option ℕ) (ρ : ℕ) (hρ : 0 < ρ) :
    ∃ r < ρ, ρ * (univ.filter (fun e => f e = some r)).card ≤ Fintype.card α := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : ∑ r ∈ range ρ, (univ.filter (fun e => f e = some r)).card ≤ Fintype.card α := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_univ _
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_filter]
      intro e _ h1 h2
      exact hab (Option.some.inj (h1.symm.trans h2))
  have h2 : ∑ _r ∈ range ρ, Fintype.card α <
      ∑ r ∈ range ρ, ρ * (univ.filter (fun e => f e = some r)).card :=
    Finset.sum_lt_sum_of_nonempty (by simpa using hρ.ne') (fun r hr => hcon r (mem_range.1 hr))
  rw [← Finset.mul_sum, Finset.sum_const, card_range, smul_eq_mul] at h2
  exact absurd (Nat.mul_le_mul_left ρ h1) (not_le.2 h2)

theorem exists_large_fiber {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] [Nonempty α]
    (f : α → β) :
    ∃ a₀ : α, Fintype.card α ≤ Fintype.card β * (univ.filter (fun a => f a = f a₀)).card := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a₁⟩ := ‹Nonempty α›
  have hsum : Fintype.card α = ∑ y : β, (univ.filter (fun a => f a = y)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun a _ => Finset.mem_coe.2 (Finset.mem_univ _))
  have hle : ∀ y ∈ (univ : Finset β),
      Fintype.card β * (univ.filter (fun a => f a = y)).card ≤ Fintype.card α := by
    intro y _
    by_cases hy : ∃ a, f a = y
    · obtain ⟨a, rfl⟩ := hy
      exact (hcon a).le
    · have : (univ.filter (fun a => f a = y)) = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro a _ ha
        exact hy ⟨a, ha⟩
      simp [this]
  have hlt : ∑ y : β, Fintype.card β * (univ.filter (fun a => f a = y)).card <
      ∑ _y : β, Fintype.card α :=
    Finset.sum_lt_sum hle ⟨f a₁, Finset.mem_univ _, hcon a₁⟩
  rw [← Finset.mul_sum, ← hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
  exact lt_irrefl _ hlt

theorem exists_large_fiber' {α β : Type} [Fintype α] [Fintype β] [Nonempty α] (f : α → β) :
    ∃ a₀ : α, ∃ A : Finset α, (∀ a ∈ A, f a = f a₀) ∧
      Fintype.card α ≤ Fintype.card β * A.card := by
  classical
  obtain ⟨a₀, h⟩ := exists_large_fiber f
  exact ⟨a₀, _, fun a ha => (Finset.mem_filter.1 ha).2, h⟩

/-- `rectangle_labels`, with the set of labels abstracted. -/
theorem rectangle_labels' {k q' a M : ℕ} (A B : Finset (Fin k → Fin (2 * q') → Bool))
    (hAB : 4 ^ (2 * q' * k) ≤ A.card * B.card * M ^ 2) (hM1 : 1 ≤ M)
    (hM : M * 2 ^ k ≤ 2 ^ (q' * (a + 1))) :
    ∃ T : Finset (Fin k → Bool), (∀ y ∈ T, ∃ s ∈ A, ∃ t ∈ B, label s t = y) ∧
      2 ^ k ≤ (smallSets k a + 1) * T.card := by
  refine ⟨_, fun y hy => ?_, rectangle_labels A B hAB hM1 hM⟩
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
  exact ⟨p.1, (Finset.mem_product.1 hp).1, p.2, (Finset.mem_product.1 hp).2, rfl⟩

/-! ### Additive splittings of functions of three arguments -/

section Split

variable {𝒳 𝒮 𝒯 R : Type} [CommRing R]

/-- `h x s t` is a sum of a function of `x`, a function of `s` and a function of `t`. -/
def Add3 (x₀ : 𝒳) (s₀ : 𝒮) (t₀ : 𝒯) (h : 𝒳 → 𝒮 → 𝒯 → R) : Prop :=
  ∀ x s t, h x s t + (h x₀ s₀ t₀ + h x₀ s₀ t₀) = h x s₀ t₀ + h x₀ s t₀ + h x₀ s₀ t

theorem Add3.ofX {x₀ : 𝒳} {s₀ : 𝒮} {t₀ : 𝒯} {h : 𝒳 → 𝒮 → 𝒯 → R}
    (H : ∀ x s t s' t', h x s t = h x s' t') : Add3 x₀ s₀ t₀ h := by
  intro x s t
  have e1 := H x s t s₀ t₀
  have e2 := H x₀ s t₀ s₀ t₀
  have e3 := H x₀ s₀ t s₀ t₀
  linear_combination e1 - e2 - e3

theorem Add3.ofS {x₀ : 𝒳} {s₀ : 𝒮} {t₀ : 𝒯} {h : 𝒳 → 𝒮 → 𝒯 → R}
    (H : ∀ x s t x' t', h x s t = h x' s t') : Add3 x₀ s₀ t₀ h := by
  intro x s t
  have e1 := H x s t x₀ t₀
  have e2 := H x s₀ t₀ x₀ t₀
  have e3 := H x₀ s₀ t x₀ t₀
  linear_combination e1 - e2 - e3

theorem Add3.ofT {x₀ : 𝒳} {s₀ : 𝒮} {t₀ : 𝒯} {h : 𝒳 → 𝒮 → 𝒯 → R}
    (H : ∀ x s t x' s', h x s t = h x' s' t) : Add3 x₀ s₀ t₀ h := by
  intro x s t
  have e1 := H x s t x₀ s₀
  have e2 := H x s₀ t₀ x₀ s₀
  have e3 := H x₀ s t₀ x₀ s₀
  linear_combination e1 - e2 - e3

theorem Add3.sum {x₀ : 𝒳} {s₀ : 𝒮} {t₀ : 𝒯} {ι : Type} (S : Finset ι)
    (H : ι → 𝒳 → 𝒮 → 𝒯 → R) (hH : ∀ e ∈ S, Add3 x₀ s₀ t₀ (H e)) :
    Add3 x₀ s₀ t₀ (fun x s t => ∑ e ∈ S, H e x s t) := by
  intro x s t
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun e he => hH e he x s t)

theorem Add3.fix {x₀ : 𝒳} {s₀ : 𝒮} {t₀ : 𝒯} {h : 𝒳 → 𝒮 → 𝒯 → R} (H : Add3 x₀ s₀ t₀ h)
    {s s' : 𝒮} {t t' : 𝒯} (e1 : h x₀ s t₀ = h x₀ s' t₀) (e2 : h x₀ s₀ t = h x₀ s₀ t') (x : 𝒳) :
    h x s t = h x s' t' := by
  have a1 := H x s t
  have a2 := H x s' t'
  linear_combination a1 - a2 + e1 + e2

/-- On the rectangle `A × B`, `h x s t` is a function of `x` plus a function of `(s, t)`. -/
def Split2 (x₀ : 𝒳) (s₁ : 𝒮) (t₁ : 𝒯) (A : Finset 𝒮) (B : Finset 𝒯) (h : 𝒳 → 𝒮 → 𝒯 → R) :
    Prop :=
  ∀ x, ∀ s ∈ A, ∀ t ∈ B, h x s t + h x₀ s₁ t₁ = h x s₁ t₁ + h x₀ s t

theorem Add3.split2 {x₀ : 𝒳} {s₀ : 𝒮} {t₀ : 𝒯} {h : 𝒳 → 𝒮 → 𝒯 → R} (H : Add3 x₀ s₀ t₀ h)
    (s₁ : 𝒮) (t₁ : 𝒯) (A : Finset 𝒮) (B : Finset 𝒯) : Split2 x₀ s₁ t₁ A B h := by
  intro x s _ t _
  have a1 := H x s t
  have a2 := H x s₁ t₁
  have a3 := H x₀ s t
  have a4 := H x₀ s₁ t₁
  linear_combination a1 - a2 - a3 + a4

theorem Split2.ofX {x₀ : 𝒳} {s₁ : 𝒮} {t₁ : 𝒯} {A : Finset 𝒮} {B : Finset 𝒯}
    {h : 𝒳 → 𝒮 → 𝒯 → R} (H : ∀ x, ∀ s ∈ A, ∀ t ∈ B, h x s t = h x s₁ t₁) :
    Split2 x₀ s₁ t₁ A B h := by
  intro x s hs t ht
  rw [H x s hs t ht, H x₀ s hs t ht]

theorem Split2.ofY {x₀ : 𝒳} {s₁ : 𝒮} {t₁ : 𝒯} {A : Finset 𝒮} {B : Finset 𝒯}
    {h : 𝒳 → 𝒮 → 𝒯 → R} (H : ∀ x s t, h x s t = h x₀ s t) :
    Split2 x₀ s₁ t₁ A B h := by
  intro x s _ t _
  rw [H x s t, H x s₁ t₁]
  ring

theorem Split2.const {x₀ : 𝒳} {s₁ : 𝒮} {t₁ : 𝒯} {A : Finset 𝒮} {B : Finset 𝒯} (c : R) :
    Split2 x₀ s₁ t₁ A B (fun _ _ _ => c) := by
  intro x s _ t _
  rfl

theorem Split2.add {x₀ : 𝒳} {s₁ : 𝒮} {t₁ : 𝒯} {A : Finset 𝒮} {B : Finset 𝒯}
    {h h' : 𝒳 → 𝒮 → 𝒯 → R} (H : Split2 x₀ s₁ t₁ A B h) (H' : Split2 x₀ s₁ t₁ A B h') :
    Split2 x₀ s₁ t₁ A B (fun x s t => h x s t + h' x s t) := by
  intro x s hs t ht
  have a1 := H x s hs t ht
  have a2 := H' x s hs t ht
  linear_combination a1 + a2

theorem Split2.sum {x₀ : 𝒳} {s₁ : 𝒮} {t₁ : 𝒯} {A : Finset 𝒮} {B : Finset 𝒯} {ι : Type}
    (S : Finset ι) (H : ι → 𝒳 → 𝒮 → 𝒯 → R) (hH : ∀ e ∈ S, Split2 x₀ s₁ t₁ A B (H e)) :
    Split2 x₀ s₁ t₁ A B (fun x s t => ∑ e ∈ S, H e x s t) := by
  intro x s hs t ht
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun e he => hH e he x s hs t ht)

theorem Split2.eq {x₀ : 𝒳} {s₁ : 𝒮} {t₁ : 𝒯} {A : Finset 𝒮} {B : Finset 𝒯}
    {h : 𝒳 → 𝒮 → 𝒯 → R} (H : Split2 x₀ s₁ t₁ A B h) (x : 𝒳) {s : 𝒮} (hs : s ∈ A) {t : 𝒯}
    (ht : t ∈ B) : h x s t = (h x s₁ t₁ - h x₀ s₁ t₁) + h x₀ s t := by
  have a1 := H x s hs t ht
  linear_combination a1

end Split

/-! ### The residues of a circuit on a restricted word -/

section Residues

variable {m n : ℕ} {G : Type} (Γ : Circuit m n G) {𝒳 𝒮 𝒯 : Type} (κ : Fin n → Kind)
  (w : 𝒳 → 𝒮 → 𝒯 → Fin n → G)

/-- Every position of the word `w x s t` depends on only one of the three arguments. -/
structure Dep (κ : Fin n → Kind) (w : 𝒳 → 𝒮 → 𝒯 → Fin n → G) : Prop where
  hX : ∀ p, κ p = Kind.X → ∀ x s t s' t', w x s t p = w x s' t' p
  hS : ∀ p, κ p = Kind.S → ∀ x s t x' t', w x s t p = w x' s t' p
  hT : ∀ p, κ p = Kind.T → ∀ x s t x' s', w x s t p = w x' s' t p

variable {κ w}

theorem add3_wire (hd : Dep κ w) (x₀ : 𝒳) (s₀ : 𝒮) (t₀ : 𝒯) (e : Fin Γ.nIW) (D : Prop)
    [Decidable D] :
    Add3 x₀ s₀ t₀ (fun x s t => if D then Γ.iwFn e (w x s t (Γ.iwSrc e)) else 0) := by
  by_cases hD : D
  · simp only [ite_eq_left hD]
    cases hκ : κ (Γ.iwSrc e)
    · exact Add3.ofX (fun x s t s' t' => by rw [hd.hX _ hκ x s t s' t'])
    · exact Add3.ofS (fun x s t x' t' => by rw [hd.hS _ hκ x s t x' t'])
    · exact Add3.ofT (fun x s t x' s' => by rw [hd.hT _ hκ x s t x' s'])
  · simp only [ite_eq_right hD]
    exact Add3.ofX (fun _ _ _ _ _ => rfl)

theorem add3_inputSum (hd : Dep κ w) (x₀ : 𝒳) (s₀ : 𝒮) (t₀ : 𝒯) (D : Fin Γ.nIW → Prop)
    [DecidablePred D] :
    Add3 x₀ s₀ t₀
      (fun x s t => ∑ e : Fin Γ.nIW, if D e then Γ.iwFn e (w x s t (Γ.iwSrc e)) else 0) :=
  Add3.sum _ _ (fun e _ => add3_wire Γ hd x₀ s₀ t₀ e (D e))

theorem add3_botRes (hd : Dep κ w) (x₀ : 𝒳) (s₀ : 𝒮) (t₀ : 𝒯) (j : Fin Γ.nB) :
    Add3 x₀ s₀ t₀ (fun x s t => Γ.botRes (w x s t) j) :=
  add3_inputSum Γ hd x₀ s₀ t₀ (fun e => Γ.iwDst e = Sum.inl j)

variable (κ) in
/-- The bottom gates that receive a wire from a position of kind `X`. -/
def touched : Finset (Fin Γ.nB) :=
  univ.filter (fun j => ∃ e, Γ.iwDst e = Sum.inl j ∧ κ (Γ.iwSrc e) = Kind.X)

theorem card_touched_le :
    (touched Γ κ).card ≤ (univ.filter (fun e => κ (Γ.iwSrc e) = Kind.X)).card := by
  classical
  rw [← Finset.card_image_of_injective (touched Γ κ)
    (Sum.inl_injective : Function.Injective (Sum.inl : Fin Γ.nB → Fin Γ.nB ⊕ Fin Γ.nM ⊕ Unit))]
  refine (Finset.card_le_card ?_).trans
    (Finset.card_image_le (s := univ.filter (fun e => κ (Γ.iwSrc e) = Kind.X)) (f := Γ.iwDst))
  intro z hz
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨e, he1, he2⟩ := (Finset.mem_filter.1 hj).2
  exact Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he2⟩, he1⟩

theorem botRes_untouched (hd : Dep κ w) {j : Fin Γ.nB} (hj : j ∉ touched Γ κ) (x x' : 𝒳)
    (s : 𝒮) (t : 𝒯) : Γ.botRes (w x s t) j = Γ.botRes (w x' s t) j := by
  unfold Circuit.botRes
  refine Finset.sum_congr rfl (fun e _ => ?_)
  by_cases hD : Γ.iwDst e = Sum.inl j
  · simp only [ite_eq_left hD]
    cases hκ : κ (Γ.iwSrc e)
    · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, e, hD, hκ⟩) hj
    · rw [hd.hS _ hκ x s t x' t]
    · rw [hd.hT _ hκ x s t x' s]
  · simp only [ite_eq_right hD]

variable (x₀ : 𝒳) (s₀ s₁ : 𝒮) (t₀ t₁ : 𝒯) (A : Finset 𝒮) (B : Finset 𝒯)

theorem botRes_touched (hd : Dep κ w)
    (hA : ∀ s ∈ A, ∀ j ∈ touched Γ κ, Γ.botRes (w x₀ s t₀) j = Γ.botRes (w x₀ s₁ t₀) j)
    (hB : ∀ t ∈ B, ∀ j ∈ touched Γ κ, Γ.botRes (w x₀ s₀ t) j = Γ.botRes (w x₀ s₀ t₁) j)
    {j : Fin Γ.nB} (hj : j ∈ touched Γ κ) (x : 𝒳) {s : 𝒮} (hs : s ∈ A) {t : 𝒯} (ht : t ∈ B) :
    Γ.botRes (w x s t) j = Γ.botRes (w x s₁ t₁) j :=
  (add3_botRes Γ hd x₀ s₀ t₀ j).fix (hA s hs j hj) (hB t ht j hj) x

theorem split2_bw (hd : Dep κ w)
    (hA : ∀ s ∈ A, ∀ j ∈ touched Γ κ, Γ.botRes (w x₀ s t₀) j = Γ.botRes (w x₀ s₁ t₀) j)
    (hB : ∀ t ∈ B, ∀ j ∈ touched Γ κ, Γ.botRes (w x₀ s₀ t) j = Γ.botRes (w x₀ s₀ t₁) j)
    (e : Fin Γ.nBW) (E : Prop) [Decidable E] :
    Split2 x₀ s₁ t₁ A B
      (fun x s t => if E then Γ.bwFn e (Γ.botRes (w x s t) (Γ.bwSrc e)) else 0) := by
  by_cases hj : Γ.bwSrc e ∈ touched Γ κ
  · refine Split2.ofX (fun x s hs t ht => ?_)
    simp only [botRes_touched Γ x₀ s₀ s₁ t₀ t₁ A B hd hA hB hj x hs ht]
  · refine Split2.ofY (fun x s t => ?_)
    simp only [botRes_untouched Γ hd hj x x₀ s t]

theorem split2_inputSum (hd : Dep κ w) (D : Fin Γ.nIW → Prop) [DecidablePred D] :
    Split2 x₀ s₁ t₁ A B
      (fun x s t => ∑ e : Fin Γ.nIW, if D e then Γ.iwFn e (w x s t (Γ.iwSrc e)) else 0) :=
  (add3_inputSum Γ hd x₀ s₁ t₁ D).split2 s₁ t₁ A B

theorem split2_midRes (hd : Dep κ w)
    (hA : ∀ s ∈ A, ∀ j ∈ touched Γ κ, Γ.botRes (w x₀ s t₀) j = Γ.botRes (w x₀ s₁ t₀) j)
    (hB : ∀ t ∈ B, ∀ j ∈ touched Γ κ, Γ.botRes (w x₀ s₀ t) j = Γ.botRes (w x₀ s₀ t₁) j)
    (v : Fin Γ.nM) :
    Split2 x₀ s₁ t₁ A B (fun x s t => Γ.midRes (w x s t) v) := by
  unfold Circuit.midRes
  exact (split2_inputSum Γ x₀ s₁ t₁ A B hd _).add
    (Split2.sum _ _ (fun e _ => split2_bw Γ x₀ s₀ s₁ t₀ t₁ A B hd hA hB e _))

/-- The part of the top residue that does not come from middle gates. -/
def topLow (Γ : Circuit m n G) (u : Fin n → G) : ZMod m :=
  (∑ e : Fin Γ.nIW,
      if Γ.iwDst e = Sum.inr (Sum.inr ()) then Γ.iwFn e (u (Γ.iwSrc e)) else 0) +
    (∑ e : Fin Γ.nBW,
      if Γ.bwDst e = Sum.inr () then Γ.bwFn e (Γ.botRes u (Γ.bwSrc e)) else 0) + Γ.offset

theorem topRes_eq (u : Fin n → G) :
    Γ.topRes u = topLow Γ u + ∑ e : Fin Γ.nMW, Γ.mwFn e (Γ.midRes u (Γ.mwSrc e)) := by
  unfold Circuit.topRes topLow
  ring

theorem split2_topLow (hd : Dep κ w)
    (hA : ∀ s ∈ A, ∀ j ∈ touched Γ κ, Γ.botRes (w x₀ s t₀) j = Γ.botRes (w x₀ s₁ t₀) j)
    (hB : ∀ t ∈ B, ∀ j ∈ touched Γ κ, Γ.botRes (w x₀ s₀ t) j = Γ.botRes (w x₀ s₀ t₁) j) :
    Split2 x₀ s₁ t₁ A B (fun x s t => topLow Γ (w x s t)) := by
  unfold topLow
  exact ((split2_inputSum Γ x₀ s₁ t₁ A B hd _).add
    (Split2.sum _ _ (fun e _ => split2_bw Γ x₀ s₀ s₁ t₀ t₁ A B hd hA hB e _))).add
    (Split2.const _)

end Residues

/-! ### The diagonal matrix -/

theorem diag_of_split {m n : ℕ} {G : Type} (Γ : Circuit m n G) [NeZero m] {X : Type}
    [Fintype X] (ma mb : Fin Γ.nM → X → ZMod m) (TA TB : X → ZMod m) (top : X → X → ZMod m)
    (htop : ∀ x y, top x y =
      TA x + TB y + ∑ e : Fin Γ.nMW, Γ.mwFn e (ma (Γ.mwSrc e) x + mb (Γ.mwSrc e) y))
    (hdiag : ∀ x y, top x y ≠ 0 ↔ x = y) :
    2 ^ Fintype.card X ≤ m ^ (Γ.nMW * m + 2) := by
  classical
  let u : (Fin Γ.nMW × ZMod m) ⊕ Bool → X → ZMod m := fun i x =>
    match i with
    | Sum.inl (e, ρ) => if ma (Γ.mwSrc e) x = ρ then 1 else 0
    | Sum.inr false => TA x
    | Sum.inr true => 1
  let v : (Fin Γ.nMW × ZMod m) ⊕ Bool → X → ZMod m := fun i y =>
    match i with
    | Sum.inl (e, ρ) => Γ.mwFn e (ρ + mb (Γ.mwSrc e) y)
    | Sum.inr false => 1
    | Sum.inr true => TB y
  have huv : ∀ x y, ∑ i, u i x * v i y = top x y := by
    intro x y
    rw [htop, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
    have h1 : ∀ e : Fin Γ.nMW, ∑ ρ : ZMod m, u (Sum.inl (e, ρ)) x * v (Sum.inl (e, ρ)) y =
        Γ.mwFn e (ma (Γ.mwSrc e) x + mb (Γ.mwSrc e) y) := by
      intro e
      simp only [u, v, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp
    rw [Finset.sum_congr rfl (fun e _ => h1 e)]
    simp only [u, v]
    ring
  have key := diagonal_bound u v
    (fun x y hxy => by
      rw [huv]
      by_contra h
      exact hxy ((hdiag x y).1 h))
    (fun x => by
      rw [huv]
      exact (hdiag x x).2 rfl)
  have hcard : Fintype.card ((Fin Γ.nMW × ZMod m) ⊕ Bool) = Γ.nMW * m + 2 := by
    simp [ZMod.card]
  rwa [hcard, ZMod.card] at key

/-! ### The abstract core -/

theorem xor_decide_eq_not {b : Bool} {p : Prop} [Decidable p] (h : xor b (decide p) = !b) :
    p := by
  cases b <;> simpa using h

theorem xor_decide_eq_self {b : Bool} {p : Prop} [Decidable p] (h : xor b (decide p) = b) :
    ¬ p := by
  cases b <;> simpa using h

theorem exp_bound {ℓ L k q' W : ℕ} (hq : 8 ≤ q') (hL8 : 8 * q' * L ≤ W)
    (hW : ℓ * W ≤ q' ^ 2 * k) : ℓ * L + k ≤ q' * (k / 4 + 1) := by
  have h1 : q' * (8 * (ℓ * L)) ≤ q' * (q' * k) := by
    calc q' * (8 * (ℓ * L)) = ℓ * (8 * q' * L) := by ring
      _ ≤ ℓ * W := Nat.mul_le_mul_left _ hL8
      _ ≤ q' ^ 2 * k := hW
      _ = q' * (q' * k) := by ring
  have h2 : 8 * (ℓ * L) ≤ q' * k := Nat.le_of_mul_le_mul_left h1 (by omega)
  have h3 : 8 * k ≤ q' * k := Nat.mul_le_mul_right k hq
  have h4 : k ≤ 4 * (k / 4 + 1) := by omega
  have h5 : q' * k ≤ 4 * (q' * (k / 4 + 1)) := by
    calc q' * k ≤ q' * (4 * (k / 4 + 1)) := Nat.mul_le_mul_left _ h4
      _ = _ := by ring
  omega

theorem core_abstract {m n : ℕ} (hm : 2 ≤ m) {G : Type} [Group G] (k q' : ℕ) (hq : 8 ≤ q')
    (Γ : Circuit m n G) (f : G → Bool) (hΓ : Γ.Computes f) (g c : G) (hg : f g = Γ.negate)
    (hgc : f (g * c) = !Γ.negate) (κ : Fin n → Kind)
    (w : (Fin k → Bool) → (Fin k → Fin (2 * q') → Bool) → (Fin k → Fin (2 * q') → Bool) →
      Fin n → G)
    (hd : Dep κ w)
    (hprod : ∀ x s t, (List.ofFn (w x s t)).prod = g * if x = label s t then c else 1)
    (hsel : 8 * q' * (univ.filter (fun e => κ (Γ.iwSrc e) = Kind.X)).card ≤ Γ.wires)
    (hW : Nat.clog 2 m * Γ.wires ≤ q' ^ 2 * k) :
    2 ^ k ≤ (smallSets k (k / 4) + 1) * (Nat.clog 2 m * (m * Γ.wires + 2)) := by
  classical
  have : NeZero m := ⟨by omega⟩
  have hmℓ : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by norm_num) m
  let x₀ : Fin k → Bool := fun _ => false
  let s₀ : Fin k → Fin (2 * q') → Bool := fun _ _ => false
  have hL8 : 8 * q' * (touched Γ κ).card ≤ Γ.wires :=
    (Nat.mul_le_mul_left _ (card_touched_le Γ)).trans hsel
  -- the two pigeonhole steps
  obtain ⟨s₁, A, hA', hs₁⟩ := exists_large_fiber'
    (fun (s : Fin k → Fin (2 * q') → Bool) (j : {j // j ∈ touched Γ κ}) =>
      Γ.botRes (w x₀ s s₀) j.1)
  obtain ⟨t₁, B, hB', ht₁⟩ := exists_large_fiber'
    (fun (t : Fin k → Fin (2 * q') → Bool) (j : {j // j ∈ touched Γ κ}) =>
      Γ.botRes (w x₀ s₀ t) j.1)
  have hcS : Fintype.card (Fin k → Fin (2 * q') → Bool) = 2 ^ (2 * q' * k) := by
    simp [pow_mul]
  have hcT : Fintype.card ({j // j ∈ touched Γ κ} → ZMod m) = m ^ (touched Γ κ).card := by
    simp [ZMod.card]
  rw [hcS, hcT] at hs₁ ht₁
  have hA : ∀ s ∈ A, ∀ j ∈ touched Γ κ, Γ.botRes (w x₀ s s₀) j = Γ.botRes (w x₀ s₁ s₀) j :=
    fun s hs j hj => congrFun (hA' s hs) ⟨j, hj⟩
  have hB : ∀ t ∈ B, ∀ j ∈ touched Γ κ, Γ.botRes (w x₀ s₀ t) j = Γ.botRes (w x₀ s₀ t₁) j :=
    fun t ht j hj => congrFun (hB' t ht) ⟨j, hj⟩
  -- the rectangle carries many labels
  have hAB : 4 ^ (2 * q' * k) ≤ A.card * B.card * (m ^ (touched Γ κ).card) ^ 2 := by
    calc 4 ^ (2 * q' * k) = 2 ^ (2 * q' * k) * 2 ^ (2 * q' * k) := by rw [← mul_pow]; norm_num
      _ ≤ (m ^ (touched Γ κ).card * A.card) * (m ^ (touched Γ κ).card * B.card) :=
          Nat.mul_le_mul hs₁ ht₁
      _ = _ := by ring
  have hM1 : 1 ≤ m ^ (touched Γ κ).card := Nat.one_le_pow _ _ (by omega)
  have hM : m ^ (touched Γ κ).card * 2 ^ k ≤ 2 ^ (q' * (k / 4 + 1)) := by
    calc m ^ (touched Γ κ).card * 2 ^ k
        ≤ (2 ^ Nat.clog 2 m) ^ (touched Γ κ).card * 2 ^ k :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmℓ _)
      _ = 2 ^ (Nat.clog 2 m * (touched Γ κ).card + k) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (exp_bound hq hL8 hW)
  obtain ⟨Tset, hTset, hrect⟩ := rectangle_labels' (a := k / 4) A B hAB hM1 hM
  -- the diagonal matrix
  have hch : ∀ y : {y // y ∈ Tset},
      ∃ p : (Fin k → Fin (2 * q') → Bool) × (Fin k → Fin (2 * q') → Bool),
        (p.1 ∈ A ∧ p.2 ∈ B) ∧ label p.1 p.2 = y.1 := by
    intro y
    obtain ⟨s, hs, t, ht, hst⟩ := hTset y.1 y.2
    exact ⟨(s, t), ⟨hs, ht⟩, hst⟩
  choose pσ hpσ using hch
  have hdiag : ∀ x y : {y // y ∈ Tset}, Γ.topRes (w x.1 (pσ y).1 (pσ y).2) ≠ 0 ↔ x = y := by
    intro x y
    have hout := hΓ (w x.1 (pσ y).1 (pσ y).2)
    rw [hprod, (hpσ y).2] at hout
    unfold Circuit.out at hout
    by_cases hxy : x = y
    · have hxy' : x.1 = y.1 := congrArg Subtype.val hxy
      rw [ite_eq_left hxy', hgc] at hout
      exact ⟨fun _ => hxy, fun _ => xor_decide_eq_not hout⟩
    · have hxy' : ¬ x.1 = y.1 := fun h => hxy (Subtype.ext h)
      rw [ite_eq_right hxy', mul_one, hg] at hout
      exact ⟨fun h => absurd h (xor_decide_eq_self hout), fun h => absurd h hxy⟩
  have hmid := fun v => split2_midRes Γ x₀ s₀ s₁ s₀ t₁ A B hd hA hB v
  have htopL := split2_topLow Γ x₀ s₀ s₁ s₀ t₁ A B hd hA hB
  have hfin := diag_of_split Γ (X := {y // y ∈ Tset})
    (fun v x => Γ.midRes (w x.1 s₁ t₁) v - Γ.midRes (w x₀ s₁ t₁) v)
    (fun v y => Γ.midRes (w x₀ (pσ y).1 (pσ y).2) v)
    (fun x => topLow Γ (w x.1 s₁ t₁) - topLow Γ (w x₀ s₁ t₁))
    (fun y => topLow Γ (w x₀ (pσ y).1 (pσ y).2))
    (fun x y => Γ.topRes (w x.1 (pσ y).1 (pσ y).2))
    (fun x y => by
      have e1 : topLow Γ (w x.1 (pσ y).1 (pσ y).2) =
          (topLow Γ (w x.1 s₁ t₁) - topLow Γ (w x₀ s₁ t₁)) + topLow Γ (w x₀ (pσ y).1 (pσ y).2) :=
        htopL.eq x.1 (hpσ y).1.1 (hpσ y).1.2
      have e2 : ∀ v, Γ.midRes (w x.1 (pσ y).1 (pσ y).2) v =
          (Γ.midRes (w x.1 s₁ t₁) v - Γ.midRes (w x₀ s₁ t₁) v) +
            Γ.midRes (w x₀ (pσ y).1 (pσ y).2) v :=
        fun v => (hmid v).eq x.1 (hpσ y).1.1 (hpσ y).1.2
      rw [topRes_eq, e1]
      congr 1
      exact Finset.sum_congr rfl (fun e _ => by rw [e2]))
    hdiag
  rw [Fintype.card_coe] at hfin
  have hwm : Γ.nMW * m + 2 ≤ m * Γ.wires + 2 := by
    have h1 : Γ.nMW ≤ Γ.wires := by unfold Circuit.wires; omega
    have h2 : Γ.nMW * m ≤ m * Γ.wires := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left m h1
    omega
  have h2 : 2 ^ Tset.card ≤ 2 ^ (Nat.clog 2 m * (m * Γ.wires + 2)) := by
    calc 2 ^ Tset.card ≤ m ^ (Γ.nMW * m + 2) := hfin
      _ ≤ (2 ^ Nat.clog 2 m) ^ (Γ.nMW * m + 2) := Nat.pow_le_pow_left hmℓ _
      _ = 2 ^ (Nat.clog 2 m * (Γ.nMW * m + 2)) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hwm)
  have h3 : Tset.card ≤ Nat.clog 2 m * (m * Γ.wires + 2) :=
    (Nat.pow_le_pow_iff_right (by norm_num)).1 h2
  exact hrect.trans (Nat.mul_le_mul_left _ h3)

/-- Finite core (Sections 3–5): with `k = pell h` equality bits, `P = k * 2 ^ h` reads and
slots of `8 q'` letters, a circuit with few wires forces `2 ^ k` to be small. -/
theorem core {m n : ℕ} (hm : 2 ≤ m) {G : Type} [Group G] {C : Set G} (hC : GoodClass G C)
    (h q' : ℕ) (hq : 8 ≤ q') (hn : 1 + pell h * 2 ^ h * (2 + 32 * q') ≤ n)
    (f : G → Bool) (hf : ∃ g g', f g ≠ f g') (Γ : Circuit m n G) (hΓ : Γ.Computes f)
    (hW : Nat.clog 2 m * Γ.wires ≤ q' ^ 2 * pell h) :
    2 ^ pell h ≤
      (smallSets (pell h) (pell h / 4) + 1) * (Nat.clog 2 m * (m * Γ.wires + 2)) := by
  classical
  obtain ⟨g, c, hc, hg, hgc⟩ := exists_separating hC f hf Γ.negate
  obtain ⟨word, hwlen, hwC, hword⟩ := exists_conj_word hC h c hc
  obtain ⟨reads, hrlen, hgood, hreads⟩ := exists_reads hC word hwC
  have hlen : (skel (8 * q') g reads (n - (1 + pell h * 2 ^ h * (2 + 32 * q'))) :
      List (Cell G (pell h) (2 * q'))).length = n := by
    rw [length_skel, hrlen, hwlen]
    have e : 2 + 2 * (8 * q') + 8 * (2 * q') = 2 + 32 * q' := by ring
    rw [e]
    omega
  generalize hsk : (skel (8 * q') g reads (n - (1 + pell h * 2 ^ h * (2 + 32 * q'))) :
      List (Cell G (pell h) (2 * q'))) = sk at hlen
  let cell : Fin n → Cell G (pell h) (2 * q') := fun p => sk[p.1]'(by rw [hlen]; exact p.2)
  obtain ⟨r, hr, hsel⟩ := exists_small_fiber
    (fun e : Fin Γ.nIW => (cell (Γ.iwSrc e)).rowIdx) (8 * q') (by omega)
  rw [Fintype.card_fin] at hsel
  refine core_abstract hm (pell h) q' hq Γ f hΓ g c hg hgc (fun p => (cell p).kind r)
    (fun x s t p => (cell p).eval r x s t) ⟨?_, ?_, ?_⟩ ?_ ?_ hW
  · intro p hp x s t s' t'
    exact Cell.eval_of_X hp x s t s' t'
  · intro p hp x s t x' t'
    exact Cell.eval_of_S hp x x' s t t'
  · intro p hp x s t x' s'
    exact Cell.eval_of_T hp x x' s s' t
  · intro x s t
    have e1 : List.ofFn (fun p : Fin n => (cell p).eval r x s t) =
        sk.map (Cell.eval r x s t) := ofFn_getElem_map (Cell.eval r x s t) sk hlen
    have e2 := hreads (fun i => decide (x i = label s t i))
    have e3 := hword (fun i => decide (x i = label s t i))
    show (List.ofFn (fun p : Fin n => (cell p).eval r x s t)).prod = _
    rw [e1, ← hsk, prod_skel (8 * q') r hr x s t g reads hgood, e2, e3]
    congr 1
    refine if_congr ?_ rfl rfl
    simp [funext_iff]
  · have e : (univ.filter (fun e => (cell (Γ.iwSrc e)).kind r = Kind.X)) =
        univ.filter (fun e => (cell (Γ.iwSrc e)).rowIdx = some r) :=
      Finset.filter_congr (fun e _ => Cell.kind_eq_X_iff r _)
    rw [e]
    refine hsel.trans ?_
    unfold Circuit.wires
    omega

end DepthThree
