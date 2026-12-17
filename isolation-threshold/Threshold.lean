import Tags
import Switching
import Boost

namespace Half
open Finset
noncomputable section

variable {d : ℕ} {U W Ω Y N : Type} [Fintype Ω]

/-- The syntactic inputs to the pruner are the ordered pool, not the pair,
    the switched positions, or the promise class of any of the sources. -/
abbrev Pruner (d : ℕ) (U W Ω : Type) := (Slot d → U) → Ω → Assignment d W → Bool

def Successful (R : U → W → Prop) (z : W) (ρ : Law Ω) (pr : Pruner d U W Ω)
    (p : ℝ) : Prop :=
  ∀ (pool : Slot d → U) (x y : Assignment d W), x ≠ y →
    (∀ t, valid (fun i => R (pool i)) z t ↔ t = x ∨ t = y) →
    p ≤ ρ.av (fun r => cut (pr pool r x) (pr pool r y))

/-- Frozen advice for two evaluations of the same pruning circuit. -/
structure Test (d : ℕ) (U W Ω : Type) where
  pool : Slot d → U
  pos : Slot d
  seed : Ω
  x : Assignment d W
  y : Assignment d W

/-- Only the instance, not its witness, enters the test. Vote for YES on agreement. -/
def vote (pr : Pruner d U W Ω) (t : Test d U W Ω) (u : U) : ℝ :=
  let f := pr (Function.update t.pool t.pos u) t.seed
  1 - cut (f t.x) (f t.y)

omit [Fintype Ω] in
theorem vote_binary (pr : Pruner d U W Ω) (t : Test d U W Ω) (u : U) :
    vote pr t u = 0 ∨ vote pr t u = 1 := by
  unfold vote cut
  dsimp only
  split <;> simp

def tally (pr : Pruner d U W Ω) (l : List (Test d U W Ω)) (u : U) :=
  (l.map fun t => vote pr t u).sum

variable [Fintype Y] [Fintype N]

/-- A sufficient gap from 1/2; no division by the tag or slot count. -/
theorem margin (d : ℕ) (ε γ : ℝ) (he' : ε ≤ 1 / 2)
    (hm : 2 < (2 : ℝ) ^ d * ε) (hg : 16 * (d : ℝ)^2 * γ ≤ ε) :
    (Fintype.card (Tag d) : ℝ)^2 / 2 +
      (Fintype.card (Tag d) : ℝ)^2 * (Fintype.card (Slot d) : ℝ) * γ <
      (Fintype.card (Tag d) : ℝ) * ((Fintype.card (Tag d) : ℝ) - 1) * (1/2 + ε) := by
  rw [card_slot]
  simp only [Tag, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  have hm' : 0 < (2 : ℝ)^d := by positivity
  linarith only [mul_lt_mul_of_pos_left hm hm', mul_le_mul_of_nonneg_left hg (sq_nonneg ((2 : ℝ)^d)),
    mul_le_mul_of_nonneg_left he' hm'.le, hm']

/-- The sharp finite reduction. Y and N index YES/NO instances; their images
    need not cover U. No test is given the answer bit or an unknown witness. -/
theorem half_threshold [Nonempty Y] [Nonempty N]
    (R : U → W → Prop) (z : W) (ρ : Law Ω) (pr : Pruner d U W Ω)
    (yes : Y → U) (no : N → U) (wit : Y → W)
    (hy : ∀ y v, R (yes y) v ↔ v = wit y) (hn : ∀ n v, ¬ R (no n) v)
    {ε γ : ℝ} {b steps : ℕ}
    (he' : ε ≤ 1 / 2) (hm : 2 < (2 : ℝ) ^ d * ε)
    (hg : 16 * (d : ℝ)^2 * γ ≤ ε) (hg0 : 0 < γ) (hg1 : γ ≤ 1)
    (hb : (Fintype.card (Y × N) : ℝ) ≤ 2 ^ b) (ht : 16 ≤ (steps : ℝ) * γ^2)
    (success : Successful R z ρ pr (1/2 + ε)) :
    ∃ l : List (Test d U W Ω), l.length ≤ steps * (b + 1) ∧
      ∀ y n, tally pr l (no n) < tally pr l (yes y) := by
  let src := fun (s : Finset (Slot d)) (q : Slot d → Y × N) (i : Slot d) =>
    if i ∈ s then no (q i).2 else yes (q i).1
  let fill := fun (q : Slot d → Y × N) => complete (fun i => wit (q i).1) z
  let color := fun s q r t => pr (src s q) r (fill q t)
  have endpoint (a b : Tag d) (hab : a ≠ b) (q : Slot d → Y × N) :
      1/2 + ε ≤ ρ.av (fun r => cut (color (switch a b) q r a) (color (switch a b) q r b)) := by
    apply success _ _ _ (complete_ne _ _ hab)
    apply valid_exact_two
    · intro i hi u
      simpa only [src, ite_eq_right hi] using hy (q i).1 u
    · intro i hi u
      simpa only [src, ite_eq_left hi] using hn (q i).2 u
  let D := fun t x => vote pr t (Sum.elim yes no x)
  apply boost D (fun t x => vote_binary pr t _) hg0 hg1 hb ht
  intro w hw hw1
  let μ : Law (Y × N) := ⟨w,hw,hw1⟩
  obtain ⟨a,b',s,i,q,r,hi,hout,_,h⟩ := switching μ ρ switch color _ γ hg0.le endpoint
    (margin d ε γ he' hm hg)
  let t : Test d U W Ω := ⟨src s q, i, r, fill q a, fill q b'⟩
  refine ⟨t, h.trans_eq ?_⟩
  apply sum_congr rfl
  intro x _
  let q' := Function.update q i x
  have eu : src s q' = Function.update (src s q) i (yes x.1) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [src, q', hout]
    · simp [src, q', hj]
  have ev : src (insert i s) q' = Function.update (src s q) i (no x.2) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [src, q']
    · simp [src, q', hj]
  have fixed (u : Tag d) (hu : u = a ∨ u = b') : fill q' u = fill q u := by
    apply complete_congr z hu
    intro j hj
    have hji : j ≠ i := by rintro rfl; contradiction
    simp [q', hji]
  change w x * (cut (color (insert i s) q' r a) (color (insert i s) q' r b') -
    cut (color s q' r a) (color s q' r b')) = _
  simp only [color, fixed a (.inl rfl), fixed b' (.inr rfl), eu, ev, D, t, vote,
    Sum.elim_inl, Sum.elim_inr]
  ring

end
end Half
