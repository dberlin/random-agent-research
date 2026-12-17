import DiscoveryCuts
import SpanScale
import SpanAsymptotics

noncomputable section
namespace Discovery
open GrowingBudget Real Finset Filter
open scoped Classical
variable {m n N : ℕ}

/-- An existential over all accepting paths. In particular a short discovery
span is not required of all the witnesses of an input, and there is no time limit. -/
def lowSpan (P : Program m N) (e : Fin n ↪ Fin m) (ε : ℝ) :=
  univ.filter fun x : Input m => ∃ l, P.Path P.source P.sink l ∧
    Program.Hits x l ∧ (span e l : ℝ) ≤ ε * m^2

/-- Theorem 1, uniformly over every prescribed set of at least `α*m` coordinates. -/
theorem discovery_span {α : ℝ} (ha : 0 < α) : ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
    ∀ᶠ m : ℕ in atTop, ∀ {n N : ℕ} (e : Fin n ↪ Fin m) (P : Program m N),
      α*m ≤ n → (N:ℝ) ≤ (2:ℝ)^(δ*m) → P.Sound N →
      ((lowSpan P e ε).card:ℝ) ≤ (2:ℝ)^((1-δ)*m) := by
  have hk : (1:ℝ) ≤ 4 := by norm_num
  obtain ⟨γ,hg,hsc⟩ := span_scale hk ha
  have hd := rate_pos hk ha hg
  refine ⟨epsilon α,rate 4 α γ,epsilon_pos ha,hd,?_⟩
  filter_upwards [hsc,large_slice ha hd] with m hq hm n N e P hn hs hsound
  have hnm : n ≤ m := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨q,hq',hg',hmap⟩ := hq n hn hnm
  obtain ⟨-,hm',hc⟩ := hm
  obtain ⟨ht,hr⟩ := hc n hn
  refine cut_bound hk e P _ ?_ hn ht hsound hs rfl hm' q hq' hg' hmap
  intro x hx
  obtain ⟨l,hp,hx',hb⟩ := (mem_filter.mp hx).2
  exact cut_of_span segments_pos hr hp hx' (span_budget ha hn hb)

/-- For a correct test, the denominator is the actual number of primes in
the binary interval, not the number of bit strings. -/
theorem prime_fraction {α : ℝ} (ha : 0 < α) : ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
    ∀ᶠ m : ℕ in atTop, ∀ {n N : ℕ} (e : Fin n ↪ Fin m) (P : Program m N),
      α*m ≤ n → (N:ℝ) ≤ (2:ℝ)^(δ*m) →
      (∀ x, P.Accept N x ↔ (value x).Prime) →
      ((lowSpan P e ε).card:ℝ) ≤ (2:ℝ)^(-(δ/2)*m) *
        (univ.filter fun x : Input m => (value x).Prime).card := by
  obtain ⟨ε,δ,he,hd,h⟩ := discovery_span ha
  refine ⟨ε,δ,he,hd,?_⟩
  filter_upwards [h,absorb_density hd,eventually_ge_atTop 20] with m hw hb hm n N e P hn hs hp
  have heq : P.accepted N = univ.filter fun x : Input m => (value x).Prime := by
    ext x
    rw [P.mem_accepted,mem_filter,hp, and_iff_right (mem_univ _)]
  rw [← heq]
  exact hb _ _ (P.accepted_density hm (fun x => (hp x).mpr))
    (hw e P hn hs (prime_sound P hm fun x => (hp x).mp))

#print axioms discovery_span
#print axioms prime_fraction
end Discovery
