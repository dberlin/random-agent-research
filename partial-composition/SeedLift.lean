module

public import SeedSigned
public import EntangledPrinted

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Seed
open Filter Finset Pattern
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

abbrev Kept (s : Cube J) := {j // s j = true}

theorem unique (F : J → Finset (I × Bool)) (s σ : Cube J) (x : Cube I) (b : Bool)
    (h : colored (live F) s σ x = some b) :
    ∃ i : Kept s, (∀ t ∈ F i.val, x t.1 = t.2) ∧ σ i.val = b ∧
      ∀ j : Kept s, (∀ t ∈ F j.val, x t.1 = t.2) → j = i := by
  unfold colored at h
  split at h
  · rename_i hit
    have mem : hit.choose ∈ hits (live F x) s :=
      (congrArg (fun t : Finset J => hit.choose ∈ t) hit.choose_spec).mpr (mem_singleton_self _)
    obtain ⟨yes,sel⟩ := mem_filter.mp mem
    refine ⟨⟨hit.choose,sel⟩,(mem_filter.mp yes).2,Option.some.inj h,fun j hj => ?_⟩
    have seen : j.val ∈ hits (live F x) s :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hj⟩,j.property⟩
    rw [hit.choose_spec,mem_singleton] at seen
    exact Subtype.ext seen
  contradiction

/-- The matrix lower bounds and rectangle complexity for the same
    partial function as the finite pure-state communication lower bound.
    The one-way cost counts every bit of the lifted input. -/
def Lifted (n c w : ℕ) (D : ℝ) (f : Promise (Cube I)) :=
  Upper f (n^(c+4*w)) ∧ Checks f (Nat.clog 2 n*(c+2*w)) ∧ Bounds f D ∧
    Entangled.Separation f (D/104) (2*Fintype.card I)

theorem lift_selected {ε A : ℝ} (he : ε < 1) (ha : 0 < A) (c w : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (U V : Type) [Fintype U] [Fintype V]
      (F : V → Finset (U × Bool)) (s σ : Cube V),
      Fintype.card V ≤ n^c → (∀ i, (F i).card ≤ Nat.clog 2 n*w) →
      A*(n:ℝ)^(1-ε) ≤ bdeg (colored (live F) s σ) →
      Lifted n c w (A*(n:ℝ)^(1-ε)) (colored (live F) s σ) := by
  filter_upwards [logarithmic_lists he ha c w (by norm_num : (0:ℝ)<2)] with n l
  intro U V _ _ F s σ many width low
  obtain ⟨u,g,b,p⟩ := l U (Kept s) (colored (live F) s σ) (fun j => F j.val) (fun j => σ j.val)
    ((Fintype.card_subtype_le _).trans many) (fun j => width _) (unique F s σ) low
  rw [show (52:ℝ)*2 = 104 by norm_num] at p
  exact ⟨u,g,b,Entangled.separation p⟩

end PartialComposition.Isolation.Seed
