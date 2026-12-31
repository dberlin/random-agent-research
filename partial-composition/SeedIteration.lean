module

public import SeedPadded
public import SeedFamily
import all IteratedLists

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Seed
open Filter Iterated
open scoped Classical

/-- The iteration after the DNF transfer. One fixed selection of the
    given source works for all heights, including the single-node tree.
    The iterated promise checks every subtree, not only certificate paths. -/
theorem iteration {ε A : ℝ} (he : ε < 1) (ha : 0 < A) (w k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, 0 < M → M ≤ n^k → ∀ F : Fin M → Finset (Fin n × Bool),
      (∀ i, (F i).card ≤ w) → Hard F (A*(n:ℝ)^(1-ε)) →
      ∃ s σ : Cube (Fin M), ∀ h : ℕ,
        let f := tree (colored (live F) s σ) h
        Fintype.card (Fin (h+1) → Fin n) = n^(h+1) ∧
        ((A/4)^(h+1)/(loss:ℝ)^h)*((n^(h+1):ℕ):ℝ)^(1-ε) ≤ (bdeg f:ℝ) ∧
        ∃ (T J : Type) (_ : Fintype T) (_ : Fintype J)
          (key : T → J → (Fin (h+1) → Fin n)) (v : T → J → Bool) (c : T → Bool),
          Fintype.card T ≤ n^(k*nodes w h) ∧ Fintype.card J = w^(h+1) ∧
          Pattern.UniqueTerms f key v c ∧
          Deg (ordinary _).coord (w^(h+1)) (Iterated.signed key v c) ∧
          ∀ x b, f x = some b → Iterated.signed key v c x = sgn b := by
  filter_upwards [large_degree he ha w k,eventually_gt_atTop 0] with n large hn
  intro M hm many F width hard
  obtain ⟨s,σ,rate⟩ := (both F (by simpa only [Fintype.card_fin] using hm) width (k:=k)
    (by simpa only [Fintype.card_fin] using many) (by simpa only [Fintype.card_fin] using large.1)
    large.2 hard).1
  rw [show A*(n:ℝ)^(1-ε)/4 = A/4*(n:ℝ)^(1-ε) by ring] at rate
  have pos : 0 < bdeg (colored (live F) s σ) :=
    Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) rate)
  refine ⟨s,σ,fun h => ?_⟩
  obtain ⟨T,J,ft,fj,key,v,c,size,ports,u⟩ := Iterated.expand (listed pos width) h
  obtain ⟨d,eq⟩ := Iterated.signed_exact u
  rw [ports] at d
  rw [Fintype.card_fin] at size
  exact ⟨by simp,Iterated.growth h (by positivity) rate,T,J,ft,fj,key,v,c,
    size.trans (by rw [pow_mul]; exact Nat.pow_le_pow_left many _),ports,u,d,eq⟩

end PartialComposition.Isolation.Seed
