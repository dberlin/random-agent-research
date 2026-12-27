module

public import Thm5_Event

/-!
# Theorem 5, matching descriptions: the list of reconstructions

A list of `N + 1` reconstructions `y_j`. For the table `g` the error signs of
the `j`-th reconstruction are `g ⊕ y_j`. Search the first `N` for the event
`S`; on failure use the last one. Averaging over all lists (the paper's
independent uniform reconstructions; for a fixed table the errors are again
uniform and independent) gives a deterministic list.
-/

@[expose] public section

namespace SelectiveLookup

open Real Finset
open scoped Classical BigOperators

noncomputable section

variable {A : Type*} [Fintype A]

omit [Fintype A] in
/-- Coordinatewise product of two tables (as signs). -/
def flipTable (g y : A → Bool) : A → Bool := fun a => xor (g a) (y a)

omit [Fintype A] in
theorem flipTable_involutive (g : A → Bool) : Function.Involutive (flipTable g) :=
  fun y => funext fun a => by simp [flipTable]

theorem tableSign_xor (a b : Bool) : tableSign (xor a b) = tableSign a * tableSign b := by
  cases a <;> cases b <;> simp [tableSign]

theorem exists_list (P : (A → Bool) → ℝ) (S : Finset (A → Bool)) (c : ℝ)
    (hS : ∀ e ∈ S, c ≤ P e) (hP : 0 ≤ ∑ e, P e) (N : ℕ) :
    ∃ (Y : Fin (N + 1) → A → Bool) (pick : (A → Bool) → Fin (N + 1)),
      c * (1 - (1 - (S.card : ℝ) / Fintype.card (A → Bool)) ^ N) ≤
        Finset.expect univ fun g : A → Bool => P (flipTable g (Y (pick g))) := by
  let Z := (A → Bool) × (Fin N → A → Bool)
  let G : (Fin N → A → Bool) → Prop := fun E' => ∃ j, E' j ∈ S
  let pickE : Z → Fin (N + 1) := fun E =>
    if h : ∃ j, E.2 j ∈ S then (Classical.choose h).succ else 0
  let flipZ : (A → Bool) → Z → Z := fun g Y => (flipTable g Y.1, fun j => flipTable g (Y.2 j))
  let Q : Z → ℝ := fun E => P (Fin.cons (α := fun _ => A → Bool) E.1 E.2 (pickE E))
  have hflip : ∀ g, Function.Involutive (flipZ g) := fun g Y => by
    refine Prod.ext (flipTable_involutive g Y.1) ?_
    funext j
    exact flipTable_involutive g (Y.2 j)
  have hcons : ∀ g (Y : Z) (i : Fin (N + 1)),
      flipTable g (Fin.cons (α := fun _ => A → Bool) Y.1 Y.2 i) =
        Fin.cons (α := fun _ => A → Bool) (flipZ g Y).1 (flipZ g Y).2 i := by
    intro g Y i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [flipZ]
  let V : Z → ℝ := fun Y => Finset.expect univ fun g : A → Bool =>
    P (flipTable g (Fin.cons (α := fun _ => A → Bool) Y.1 Y.2 (pickE (flipZ g Y))))
  have hV : ∀ Y, V Y = Finset.expect univ fun g : A → Bool => Q (flipZ g Y) := fun Y =>
    expect_congr rfl fun g _ => by simp only [Q]; rw [hcons]
  have hsumV : ∑ Y, V Y = ∑ E, Q E := by
    simp only [hV]
    rw [← expect_sum_comm]
    have h1 : ∀ g : A → Bool, ∑ Y, Q (flipZ g Y) = ∑ E, Q E := fun g =>
      Equiv.sum_comp (hflip g).toPerm Q
    simp only [h1]
    exact expect_const univ_nonempty _
  have hQ : ∀ E : Z, (if G E.2 then c else P E.1) ≤ Q E := by
    intro E
    by_cases h : ∃ j, E.2 j ∈ S
    · have hpk : pickE E = (Classical.choose h).succ := by simp [pickE, h]
      simp only [G, h, ↓reduceIte, Q, hpk, Fin.cons_succ]
      exact hS _ (Classical.choose_spec h)
    · have hpk : pickE E = 0 := by simp [pickE, h]
      simp only [G, h, ↓reduceIte, Q, hpk, Fin.cons_zero]
      exact le_rfl
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card (A → Bool) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = S.card := ⟨_, rfl⟩
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have hcardF : Fintype.card (Fin N → A → Bool) = Fintype.card (A → Bool) ^ N := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hcount : ((univ.filter G).card : ℝ) = n ^ N - (n - σ) ^ N := by
    have h1 : (univ.filter fun E' => ¬ G E') = Fintype.piFinset fun _ : Fin N => Sᶜ := by
      ext E'
      simp [G, Fintype.mem_piFinset]
    have h2 := Finset.card_filter_add_card_filter_not (s := univ) G
    rw [h1, Fintype.card_piFinset_const, card_compl, card_univ, hcardF] at h2
    have h3 : ((univ.filter G).card : ℝ) +
        ((Fintype.card (A → Bool) - S.card : ℕ) : ℝ) ^ N = (Fintype.card (A → Bool) : ℝ) ^ N := by
      exact_mod_cast h2
    rw [Nat.cast_sub (card_le_univ S), ← hn, ← hσ] at h3
    linarith
  have hsumQ : n * c * (n ^ N - (n - σ) ^ N) ≤ ∑ E, Q E := by
    calc n * c * (n ^ N - (n - σ) ^ N)
        = ∑ E' : Fin N → A → Bool, (if G E' then n * c else 0) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, hcount]
          ring
      _ ≤ ∑ E' : Fin N → A → Bool, ∑ e0 : A → Bool, (if G E' then c else P e0) := by
          refine sum_le_sum fun E' _ => ?_
          by_cases h : G E'
          · simp only [h, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul, hn]
            exact le_rfl
          · simp only [h, ↓reduceIte]
            exact hP
      _ = ∑ E : Z, (if G E.2 then c else P E.1) := by
          rw [Fintype.sum_prod_type]
          exact sum_comm
      _ ≤ ∑ E, Q E := sum_le_sum fun E _ => hQ E
  by_contra hcon
  push Not at hcon
  have hlt : ∀ Y : Z, V Y < c * (1 - (1 - σ / n) ^ N) := fun Y => by
    rw [hσ, hn]
    exact hcon (Fin.cons (α := fun _ => A → Bool) Y.1 Y.2) fun g => pickE (flipZ g Y)
  have hsum_lt : ∑ Y : Z, V Y < ∑ _Y : Z, c * (1 - (1 - σ / n) ^ N) :=
    sum_lt_sum_of_nonempty univ_nonempty fun Y _ => hlt Y
  rw [sum_const, card_univ, Fintype.card_prod, hcardF, nsmul_eq_mul, hsumV] at hsum_lt
  push_cast at hsum_lt
  rw [← hn] at hsum_lt
  have e : n * n ^ N * (c * (1 - (1 - σ / n) ^ N)) = n * c * (n ^ N - (n - σ) ^ N) := by
    have h1 : (n - σ) ^ N = (1 - σ / n) ^ N * n ^ N := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [h1]
    ring
  rw [e] at hsum_lt
  exact absurd hsumQ (not_le.mpr hsum_lt)

end

end SelectiveLookup
