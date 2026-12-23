import Deterministic

/-! Least-depth formulations rather than separate existence and lower bounds. -/
namespace IntersectionProtocol
open Finset
variable {α : Type*} [DecidableEq α]

/-- Theorem 1 with an actual optimal protocol, including empty families. -/
theorem main_complexity (X Y : Finset (Finset α)) :
    let b := Nat.clog 2 (patterns X Y).card
    ∃ t : Protocol α, (∀ x ∈ X, ∀ y ∈ Y, t.eval x y = x ∩ y) ∧
      (∀ u : Protocol α, (∀ x ∈ X, ∀ y ∈ Y, u.eval x y = x ∩ y) → t.depth ≤ u.depth) ∧
      b ≤ t.depth ∧ t.depth ≤ 30*b^2+6 := by
  classical
  intro b
  have feasible : ∃ c, Solvable c X Y := ⟨_, main X Y⟩
  obtain ⟨t, ht, he⟩ := (solvable_iff_protocol _ X Y).mp (Nat.find_spec feasible)
  refine ⟨t, he, ?_, Nat.clog_le_of_le_pow (lower X Y t he), ht.trans (Nat.find_min' feasible (main X Y))⟩
  intro u hu
  exact ht.trans (Nat.find_min' feasible ((solvable_iff_protocol _ X Y).mpr ⟨u, le_rfl, hu⟩))

/-- A pair of opposite colours always witnesses order one, even when one
of the petals is empty. -/
theorem packing_pos (P : Finset (Finset α)) (col : Finset α → Bool)
    (both : ∀ c, ∃ S ∈ P, col S = c) : 1 ≤ packing P col ∧ 2 ≤ P.card := by
  obtain ⟨X, hx, hX⟩ := both false
  obtain ⟨Y, hy, hY⟩ := both true
  have hw : IsWitness P col (X ∩ Y) 1 [X,Y] := by
    refine ⟨?_, by simp [hX, hY], ?_⟩
    · intro S hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨hx, inter_subset_left⟩
      · exact ⟨hy, inter_subset_right⟩
    · refine List.Pairwise.cons ?_ (by simp)
      intro S hs
      obtain rfl := List.mem_singleton.mp hs
      exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2
        (mem_inter.mpr ⟨(mem_sdiff.mp h).1, (mem_sdiff.mp k).1⟩)
  refine ⟨packingWith_max (fun _ _ => True) hw trivial, ?_⟩
  by_contra! h
  have he := card_le_one.mp (by omega : P.card ≤ 1) _ hx _ hy
  rw [he, hY] at hX
  contradiction

/-- Explicit constants in the deterministic part of Corollary 6. -/
theorem packing_bits (d B : ℕ) (hd : 2 ≤ d) (hb : 1 ≤ B) :
    let L := Nat.clog 2 d
    (8*((B : ℝ)+1)*Real.log ((d : ℝ)/2)+1)*(2*(L : ℝ)+3) ≤ 85*B*(L : ℝ)^2 := by
  intro L
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast Nat.clog_pos one_lt_two hd
  have hb' : (1 : ℝ) ≤ B := by exact_mod_cast hb
  have log : Real.log ((d : ℝ)/2) ≤ L := by
    have hp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hc : (d : ℝ) ≤ 2^L := by exact_mod_cast Nat.le_pow_clog one_lt_two d
    have h := Real.log_le_log (by positivity : (0 : ℝ) < d/2) (by linarith : (d : ℝ)/2 ≤ 2^L)
    rw [Real.log_pow] at h
    exact h.trans (mul_le_of_le_one_right (by positivity)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]))
  have hr : 8*((B : ℝ)+1)*Real.log ((d : ℝ)/2)+1 ≤ 17*B*L := by
    have h := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 8*(B+1 : ℝ))
    nlinarith [one_le_mul_of_one_le_of_one_le hb' hl]
  calc _ ≤ 17*(B : ℝ)*L * (5*L) := mul_le_mul hr (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

/-- Theorem 5(a,b) and the deterministic part of Corollary 6, on the same
minimum-depth tree and with no supplied bound on the packing number. -/
theorem promise_complexity (P : Finset (Finset α)) (col : Finset α → Bool)
    (both : ∀ c, ∃ S ∈ P, col S = c) :
    let B := packing P col
    let L := Nat.clog 2 P.card
    ∃ t : Tree (Finset α) (Finset α) Bool,
      (∀ x y, x ∩ y ∈ P → t.eval x y = col (x ∩ y)) ∧
      (∀ u : Tree (Finset α) (Finset α) Bool,
        (∀ x y, x ∩ y ∈ P → u.eval x y = col (x ∩ y)) → t.depth ≤ u.depth) ∧
      B * Real.logb 2 (3/2) ≤ t.depth ∧
      (t.depth : ℝ) ≤ (8*((B : ℝ)+1)*Real.log ((P.card : ℝ)/2)+1)*(2*(L : ℝ)+3) ∧
      t.depth ≤ 85*B*L^2 := by
  classical
  intro B L
  obtain ⟨hb, hd⟩ := packing_pos P col both
  obtain ⟨v, dv, ev⟩ := promise_protocol P col hd
  have feasible : ∃ c, Can c (fun x y => x ∩ y ∈ P) (fun x y => col (x ∩ y)) :=
    ⟨v.depth, v, le_rfl, ev⟩
  obtain ⟨t, ht, he⟩ := Nat.find_spec feasible
  have least (u : Tree (Finset α) (Finset α) Bool) (hu : ∀ x y, x ∩ y ∈ P → u.eval x y = col (x ∩ y)) :
      t.depth ≤ u.depth := ht.trans (Nat.find_min' feasible ⟨u, le_rfl, hu⟩)
  have bound := (Nat.cast_le (α := ℝ) |>.mpr (least v ev)).trans dv
  refine ⟨t, he, least, promise_lower P col t he, bound, ?_⟩
  exact_mod_cast bound.trans (packing_bits P.card B hd hb)
end IntersectionProtocol
