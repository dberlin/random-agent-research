module

public import Theorem12Statement
public import Thm6_Cost
public import Thm6B_Count

/-!
# Theorem 12: the list-size consequence

`theorem12Cost : Theorem12Cost`. A consequence of the separation property
alone, for any depth-five circuit: among the tables using one description,
greedily retain tables at pairwise distance at least `t₀` (a maximal such set
`Q`); every table of the fiber lies within distance `t₀ - 1` of `Q`, so the
fiber has at most `|Q| ∑_{i<t₀} binom(M,i)` members, and `Q` obeys the
Cauchy–Schwarz bound `Thm6.fiber_bound`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

open Thm6 (cube Probe PTree Follows)

variable {X : Type}

/-- Branch sequences of a valid tree are valid probe lists no longer than the depth. -/
theorem leaves_spec (w : ℕ → ℕ) (T : PTree X) (hT : TValid w T) :
    ∀ p ∈ T.leaves, p.1.length ≤ T.depth ∧ ∀ q ∈ p.1, q.1 < 4 ∧ q.2.1 < w q.1 := by
  induction T with
  | leaf f =>
    intro p hp
    simp only [PTree.leaves, List.mem_singleton] at hp
    subst hp
    simp
  | node l i t0 t1 ih0 ih1 =>
    obtain ⟨hl, hi, h0, h1⟩ := hT
    intro p hp
    simp only [PTree.leaves, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩
    · obtain ⟨a, c⟩ := ih0 h0 p' hp'
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons, PTree.depth]
        omega
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨hl, hi⟩
        · exact c q hq
    · obtain ⟨a, c⟩ := ih1 h1 p' hp'
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons, PTree.depth]
        omega
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨hl, hi⟩
        · exact c q hq

variable {b B : ℕ}

theorem sum_le_of_pairBias (C : Circuit b B 5) (A : Finset (Fin B → Word b))
    (Y Y' : Word b → Bool) (τ : ℝ) (h : pairBias C A Y Y' ≤ τ) :
    ∑ x ∈ A, tableSign (C.eval (Y, x)) * tableSign (C.eval (Y', x)) ≤ τ * A.card := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  unfold pairBias at h
  rw [expect_eq_sum_div_card] at h
  have := (le_abs_self _).trans h
  rwa [div_le_iff₀ hn] at this

theorem hd_comm (Y Y' : Word b → Bool) : hd Y Y' = hd Y' Y := by
  unfold hd
  congr 1
  ext u
  simp [eq_comm]

/-- The Hamming ball of radius `t₀ - 1` has `ballSize b t₀` members. -/
theorem card_ball_le (Y : Word b → Bool) (t₀ : ℕ) :
    (univ.filter fun Y' : Word b → Bool => hd Y Y' < t₀).card ≤ ballSize b t₀ := by
  set f : (Word b → Bool) → (Word b → Bool) := fun Y' u => xor (Y u) (Y' u) with hf
  have hinj : Function.Injective f := by
    intro Y₁ Y₂ h
    funext u
    have := congrFun h u
    simp only [hf] at this
    cases hY : Y u <;> cases h1 : Y₁ u <;> cases h2 : Y₂ u <;> simp_all
  have hwt : ∀ Y', Thm6B.wt (f Y') = hd Y Y' := by
    intro Y'
    unfold Thm6B.wt hd
    congr 1
  calc (univ.filter fun Y' : Word b → Bool => hd Y Y' < t₀).card
      = ((univ.filter fun Y' : Word b → Bool => hd Y Y' < t₀).image f).card :=
        (card_image_of_injective _ hinj).symm
    _ ≤ (univ.filter fun z : Word b → Bool => Thm6B.wt z < t₀).card := by
        refine card_le_card fun z hz => ?_
        obtain ⟨Y', hY', rfl⟩ := mem_image.mp hz
        simp only [mem_filter, mem_univ, true_and] at hY' ⊢
        rw [hwt]
        exact hY'
    _ = ∑ i ∈ range t₀, (univ.filter fun z : Word b → Bool => Thm6B.wt z = i).card := by
        rw [card_eq_sum_card_fiberwise (f := Thm6B.wt) (t := range t₀)]
        · refine sum_congr rfl fun i hi => ?_
          have hi' := mem_range.mp hi
          congr 1
          ext z
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨_, h⟩; exact h
          · intro h; exact ⟨by omega, h⟩
        · intro z hz
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz
          simpa using hz
    _ = ballSize b t₀ := by
        unfold ballSize
        refine sum_congr rfl fun i _ => ?_
        rw [Thm6B.card_wt_eq]
        simp

/-- A maximal subfamily at pairwise distance at least `t₀` covers the family
by balls of radius `t₀ - 1`. -/
theorem fiber_cover (F : Finset (Word b → Bool)) (t₀ : ℕ) (ht : 1 ≤ t₀) :
    ∃ Q ⊆ F, (∀ Y ∈ Q, ∀ Y' ∈ Q, Y ≠ Y' → t₀ ≤ hd Y Y') ∧ F.card ≤ Q.card * ballSize b t₀ := by
  set P := F.powerset.filter fun Q => ∀ Y ∈ Q, ∀ Y' ∈ Q, Y ≠ Y' → t₀ ≤ hd Y Y' with hP
  have hne : P.Nonempty := ⟨∅, by simp [hP]⟩
  obtain ⟨Q, hQ, hmax⟩ := exists_max_image P card hne
  obtain ⟨hQF, hQsep⟩ := mem_filter.mp hQ
  have hQF' : Q ⊆ F := mem_powerset.mp hQF
  refine ⟨Q, hQF', hQsep, ?_⟩
  have hcov : F ⊆ Q.biUnion fun Y => univ.filter fun Y' => hd Y Y' < t₀ := by
    intro Y hY
    by_contra hno
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, not_exists, not_and, not_lt] at hno
    have hYQ : Y ∉ Q := by
      intro hYQ
      have := hno Y hYQ
      have h0 : hd Y Y = 0 := by simp [hd]
      rw [h0] at this
      omega
    have hins : insert Y Q ∈ P := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hY hQF'), ?_⟩
      intro Z hZ Z' hZ' hZZ'
      rcases mem_insert.mp hZ with h1 | h1 <;> rcases mem_insert.mp hZ' with h2 | h2
      · exact absurd (h1.trans h2.symm) hZZ'
      · rw [h1, hd_comm]; exact hno Z' h2
      · rw [h2]; exact hno Z h1
      · exact hQsep Z h1 Z' h2 hZZ'
    have := hmax _ hins
    rw [card_insert_of_notMem hYQ] at this
    omega
  calc F.card ≤ (Q.biUnion fun Y => univ.filter fun Y' => hd Y Y' < t₀).card := card_le_card hcov
    _ ≤ ∑ Y ∈ Q, (univ.filter fun Y' => hd Y Y' < t₀).card := card_biUnion_le
    _ ≤ ∑ _Y ∈ Q, ballSize b t₀ := sum_le_sum fun Y _ => card_ball_le Y t₀
    _ = Q.card * ballSize b t₀ := by rw [sum_const, smul_eq_mul]

/-- The counting statement behind the list bound. -/
theorem cost_aux (C : Circuit b B 5) (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b)
    (h t₀ : ℕ) (τ : ℝ) (hτ1 : τ < 1) (hsep : Separated C free pin h t₀ τ)
    (𝓛 : Finset (Finset (Fin B → Word b) × ((Fin B → Word b) → Bool))) (δ : ℝ) (hδ : 0 < δ)
    (hτδ : τ < 4 * δ ^ 2) (ht : 1 ≤ t₀) :
    ((univ.filter fun Y => Selects C free pin h 𝓛 δ Y).card : ℝ) * (4 * δ ^ 2 - τ) ≤
      𝓛.card * ballSize b t₀ * (1 - τ) := by
  set G := univ.filter fun Y => Selects C free pin h 𝓛 δ Y with hG
  let R : (Word b → Bool) → Finset (Fin B → Word b) × ((Fin B → Word b) → Bool) → Prop :=
    fun Y pr => pr ∈ 𝓛 ∧ pr.1.Nonempty ∧
      (∃ ps, ProbesValid C ps ∧ ps.length ≤ h ∧ pr.1 = pathDomain C free pin Y ps) ∧
      (1 / 2 + δ) * pr.1.card ≤ ((pr.1.filter fun x => pr.2 x = C.eval (Y, x)).card : ℝ)
  have hR : ∀ Y, Y ∈ G → ∃ pr, R Y pr := by
    intro Y hY
    obtain ⟨T, hT, hd, hleaf, hag⟩ := (mem_filter.mp hY).2
    have hcube : (cube free pin).Nonempty := ⟨pin, by simp [cube]⟩
    obtain ⟨p, hp, hne, hle⟩ :=
      PTree.exists_leaf (fun l i x => C.vals (Y, x) 5 l i) (fun x => C.eval (Y, x)) (1 / 2 + δ) T
        (cube free pin) hcube hag
    have hdom : (cube free pin).filter (Follows (fun l i x => C.vals (Y, x) 5 l i) p.1) =
        pathDomain C free pin Y p.1 := by
      ext x
      simp only [mem_filter, pathDomain, Follows]
    rw [hdom] at hne hle
    obtain ⟨hlen, hval⟩ := leaves_spec C.width T hT p hp
    exact ⟨(pathDomain C free pin Y p.1, p.2), hleaf p hp hne, hne,
      ⟨p.1, hval, hlen.trans hd, rfl⟩, hle⟩
  choose! Φ hΦ using hR
  have hmaps : ∀ Y ∈ G, Φ Y ∈ 𝓛 := fun Y hY => (hΦ Y hY).1
  have hpairs : ∀ Y ∈ G, ∀ Y' : Word b → Bool, t₀ ≤ hd Y Y' →
      ∑ x ∈ (Φ Y).1, tableSign (C.eval (Y, x)) * tableSign (C.eval (Y', x)) ≤
        τ * (Φ Y).1.card := by
    intro Y hY Y' hfar
    obtain ⟨-, -, ⟨ps, hv, hl, hdom⟩, -⟩ := hΦ Y hY
    rw [hdom]
    exact sum_le_of_pairBias C _ Y Y' τ (hsep Y ps hv hl Y Y' hfar)
  have hcorr : ∀ Y ∈ G, 2 * δ * (Φ Y).1.card ≤
      ∑ x ∈ (Φ Y).1, tableSign ((Φ Y).2 x) * tableSign (C.eval (Y, x)) :=
    fun Y hY => Thm6.corr_of_agree _ _ _ δ (hΦ Y hY).2.2.2
  have hpos : 0 < 4 * δ ^ 2 - τ := by linarith
  have hfib : ∀ pr ∈ 𝓛, ((G.filter fun Y => Φ Y = pr).card : ℝ) * (4 * δ ^ 2 - τ) ≤
      ballSize b t₀ * (1 - τ) := by
    intro pr _
    obtain ⟨Q, hQF, hQsep, hcard⟩ := fiber_cover (G.filter fun Y => Φ Y = pr) t₀ ht
    have hQ : (Q.card : ℝ) * (4 * δ ^ 2 - τ) ≤ 1 - τ := by
      rcases Q.eq_empty_or_nonempty with hz | ⟨Y₁, hY₁⟩
      · rw [hz]; simp; linarith
      have hA : pr.1.Nonempty := by
        obtain ⟨hY₁G, rfl⟩ := mem_filter.mp (hQF hY₁)
        exact (hΦ Y₁ hY₁G).2.1
      refine Thm6.fiber_bound pr.1 hA Q
        (fun Y x => tableSign (C.eval (Y, x))) (fun x => tableSign (pr.2 x))
        (fun Y x => Thm6.tableSign_mul_self _) (fun x => Thm6.tableSign_mul_self _) τ δ hτ1.le
        hδ.le ?_ ?_
      · intro Y hY Y' hY' hne
        obtain ⟨hYG, rfl⟩ := mem_filter.mp (hQF hY)
        exact hpairs Y hYG Y' (hQsep Y hY Y' hY' hne)
      · intro Y hY
        obtain ⟨hYG, rfl⟩ := mem_filter.mp (hQF hY)
        exact hcorr Y hYG
    have hc : ((G.filter fun Y => Φ Y = pr).card : ℝ) ≤ Q.card * ballSize b t₀ := by
      exact_mod_cast hcard
    calc ((G.filter fun Y => Φ Y = pr).card : ℝ) * (4 * δ ^ 2 - τ)
        ≤ Q.card * ballSize b t₀ * (4 * δ ^ 2 - τ) := mul_le_mul_of_nonneg_right hc hpos.le
      _ = ballSize b t₀ * (Q.card * (4 * δ ^ 2 - τ)) := by ring
      _ ≤ ballSize b t₀ * (1 - τ) := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg _)
  have hsum : (G.card : ℝ) = ∑ pr ∈ 𝓛, ((G.filter fun Y => Φ Y = pr).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise hmaps]
    push_cast
    rfl
  rw [hsum, sum_mul]
  calc ∑ pr ∈ 𝓛, ((G.filter fun Y => Φ Y = pr).card : ℝ) * (4 * δ ^ 2 - τ)
      ≤ ∑ _pr ∈ 𝓛, (ballSize b t₀ * (1 - τ) : ℝ) := sum_le_sum hfib
    _ = 𝓛.card * ballSize b t₀ * (1 - τ) := by rw [sum_const, nsmul_eq_mul]; ring

end Thm12

open Thm12

/-- **The list-size consequence of Theorem 12.** -/
theorem theorem12Cost : Theorem12Cost := by
  intro b B C free pin h t₀ τ _ hτ1 hsep 𝓛 α δ hδ _ hτδ hα
  have hpos : 0 < 4 * δ ^ 2 - τ := by linarith
  have h1τ : 0 < 1 - τ := by linarith
  rcases (Nat.eq_zero_or_pos (ballSize b t₀)) with hV | hV
  · rw [hV]; simp
  have hV' : (0 : ℝ) < ballSize b t₀ := by exact_mod_cast hV
  have ht : 1 ≤ t₀ := by
    rcases Nat.eq_zero_or_pos t₀ with h0 | h0
    · subst h0; simp [ballSize] at hV
    · exact h0
  have h1 := cost_aux C free pin h t₀ τ hτ1 hsep 𝓛 δ hδ hτδ ht
  have h2 : α * 2 ^ 2 ^ b * (4 * δ ^ 2 - τ) ≤ 𝓛.card * ballSize b t₀ * (1 - τ) :=
    (mul_le_mul_of_nonneg_right hα hpos.le).trans h1
  have e : α * 2 ^ 2 ^ b / (ballSize b t₀ : ℝ) * ((4 * δ ^ 2 - τ) / (1 - τ)) =
      α * 2 ^ 2 ^ b * (4 * δ ^ 2 - τ) / ((ballSize b t₀ : ℝ) * (1 - τ)) := by
    field_simp
  rw [e, div_le_iff₀ (mul_pos hV' h1τ)]
  linarith

end

end SelectiveLookup
