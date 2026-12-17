import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fixed repair coordinates for Boolean polynomial systems. Degree is intrinsic:
all differences of order one higher vanish. All density exponents are real. -/
namespace Repair
open Module LinearMap Finset
noncomputable section
open scoped Classical

abbrev 𝔽 := ZMod 2
abbrev dim (V : Type) [AddCommGroup V] [Module 𝔽 V] := finrank 𝔽 V
abbrev D (V : Type) [AddCommGroup V] [Module 𝔽 V] := Dual 𝔽 V
variable {V U W : Type} [AddCommGroup V] [AddCommGroup U] [AddCommGroup W]
  [Module 𝔽 V] [Module 𝔽 U] [Module 𝔽 W]

section Differences
omit [Module 𝔽 V] [Module 𝔽 U] [Module 𝔽 W]

def diff (f : V → U) (h : V) := fun x => f (x + h) - f x

def Deg : ℕ → (V → U) → Prop
  | 0, f => ∀ x y, f x = f y
  | d+1, f => ∀ h, Deg d (diff f h)

variable {f g : V → U} {d e : ℕ}

theorem deg_const (d : ℕ) (u : U) : Deg d (fun _ : V => u) := by
  induction d generalizing u with
  | zero => exact fun _ _ => rfl
  | succ d ih => intro h; unfold diff; simpa [diff] using ih 0

theorem Deg.add (hf : Deg d f) (hg : Deg d g) : Deg d (fun x => f x + g x) := by
  induction d generalizing f g with
  | zero => exact fun x y => congrArg₂ (· + ·) (hf x y) (hg x y)
  | succ d ih =>
    intro h
    rw [show diff (fun x => f x + g x) h = fun x => diff f h x + diff g h x by
      funext; simp only [diff]; abel]
    exact ih (hf h) (hg h)

theorem Deg.sub (hf : Deg d f) (hg : Deg d g) : Deg d (fun x => f x - g x) := by
  induction d generalizing f g with
  | zero => exact fun x y => congrArg₂ (· - ·) (hf x y) (hg x y)
  | succ d ih =>
    intro h
    rw [show diff (fun x => f x - g x) h = fun x => diff f h x - diff g h x by
      funext; simp only [diff]; abel]
    exact ih (hf h) (hg h)

theorem Deg.shift (hf : Deg d f) (a : V) : Deg d (fun x => f (a+x)) := by
  induction d generalizing f with
  | zero => exact fun x y => hf _ _
  | succ d ih => intro h; unfold diff; simpa only [diff, add_assoc] using ih (hf h)

theorem Deg.mul {f g : V → 𝔽} (hf : Deg d f) (hg : Deg e g) :
    Deg (d + e) (fun x => f x * g x) := by
  induction d generalizing f g e with
  | zero =>
    rw [zero_add]
    induction e generalizing g with
    | zero => exact fun x y => congrArg₂ (· * ·) (hf x y) (hg x y)
    | succ e ih =>
      intro h
      rw [show diff (fun x => f x * g x) h = fun x => f x * diff g h x by
        funext x; simp only [diff]; rw [hf (x+h) x, mul_sub]]
      exact ih (hg h)
  | succ d ih =>
    induction e generalizing g with
    | zero =>
      intro h
      rw [show diff (fun x => f x * g x) h = fun x => diff f h x * g x by
        funext x; simp only [diff]; rw [hg (x+h) x, sub_mul]]
      exact ih (hf h) hg
    | succ e ih' =>
      intro h
      rw [show diff (fun x => f x * g x) h = fun x =>
          diff f h x * g (h+x) + f x * diff g h x by
        funext x; simp only [diff]; rw [add_comm h]; ring]
      have H := ih (hf h) (hg.shift h)
      rw [show d + (e+1) = d+1+e by omega] at H
      exact H.add (ih' (hg h))

end Differences

omit [Module 𝔽 V] in
theorem Deg.post {f : V → U} {d : ℕ} (hf : Deg d f) (L : U →ₗ[𝔽] W) :
    Deg d (fun x => L (f x)) := by
  induction d generalizing f with
  | zero => exact fun x y => congrArg L (hf x y)
  | succ d ih => intro h; unfold diff; simpa only [diff, map_sub] using ih (hf h)

omit [Module 𝔽 W] in
theorem Deg.pre {f : U → W} {d : ℕ} (hf : Deg d f) (L : V →ₗ[𝔽] U) :
    Deg d (fun x => f (L x)) := by
  induction d generalizing f with
  | zero => exact fun x y => hf _ _
  | succ d ih => intro h; unfold diff; simpa only [diff, map_add] using ih (hf (L h))

theorem deg_linear (L : V →ₗ[𝔽] U) : Deg 1 L := by
  intro h x y; simp [diff]

omit [Module 𝔽 V] in
theorem zero_test [FiniteDimensional 𝔽 U] {f : V → U} {d : ℕ} (hf : Deg d f) :
    ∃ p : V → 𝔽, Deg (dim U * d) p ∧ ∀ x, p x ≠ 0 ↔ f x = 0 := by
  let b := finBasis 𝔽 U
  let q := fun i x => 1 - b.coord i (f x)
  have hq (s : Finset (Fin (dim U))) : Deg (s.card*d) (fun x => ∏ i ∈ s, q i x) := by
    induction s using Finset.induction_on with
    | empty => simpa using (deg_const (V := V) 0 (1 : 𝔽))
    | @insert i s hi ih =>
      have h : Deg d (q i) := (deg_const _ _).sub (hf.post _)
      simpa only [card_insert_of_notMem hi, prod_insert hi, Nat.add_mul, one_mul,
        add_comm d] using h.mul ih
  refine ⟨_, by simpa only [card_univ, Fintype.card_fin] using hq univ, ?_⟩
  intro x
  simp only [prod_ne_zero_iff, mem_univ, true_implies, q]
  constructor
  · intro h
    have h0 (i : Fin (dim U)) : b.coord i (f x) = 0 :=
      (show ∀ a : 𝔽, 1-a ≠ 0 → a = 0 by decide) _ (h i)
    apply b.repr.injective
    ext i
    simpa using h0 i
  · intro h; simp [h]

def Repairs {n : ℕ} (S : (Fin n → 𝔽) → Prop) (b : ℝ) :=
  ∃ I : Finset (Fin n), (I.card : ℝ) ≤ b ∧
    ∀ x : Fin n → 𝔽, ∃ y, S y ∧ ∀ i ∉ I, y i = x i

/-- Differentiate in a coordinate on which the function depends. A nonzero
value of the derivative yields a nonzero endpoint on that edge. -/
theorem repairs_of_deg {n d : ℕ} {p : (Fin n → 𝔽) → 𝔽}
    (hp : Deg d p) (hne : ∃ x, p x ≠ 0) : Repairs (fun x => p x ≠ 0) d := by
  induction d generalizing p with
  | zero =>
    obtain ⟨x,hx⟩ := hne
    exact ⟨∅, by simp, fun y => ⟨y, fun he => hx ((hp x y).trans he), fun _ _ => rfl⟩⟩
  | succ d ih =>
    by_cases h : ∃ (i : Fin n) (a : 𝔽), ∃ x, diff p (Pi.single i a) x ≠ 0
    · obtain ⟨i,a,x,hx⟩ := h
      obtain ⟨I,hi,hI⟩ := ih (hp (Pi.single i a)) ⟨x,hx⟩
      refine ⟨insert i I, ?_, fun z => ?_⟩
      · exact_mod_cast (card_insert_le i I).trans (Nat.add_le_add_right (by exact_mod_cast hi) 1)
      obtain ⟨y,hy,he⟩ := hI z
      by_cases h0 : p y = 0
      · refine ⟨y + Pi.single i a, by simpa [diff,h0] using hy, ?_⟩
        intro j hj
        simp only [mem_insert, not_or] at hj
        simp [Pi.single_eq_of_ne hj.1, he j hj.2]
      · exact ⟨y,h0,fun j hj => he j (fun hj' => hj (mem_insert_of_mem hj'))⟩
    · push Not at h
      obtain ⟨x,hx⟩ := hne
      refine ⟨∅, by simp only [card_empty,Nat.cast_zero]; positivity, fun y => ⟨y, ?_, fun _ _ => rfl⟩⟩
      have inv (s : Finset (Fin n)) : p (x + ∑ i ∈ s, Pi.single i (y i - x i)) = p x := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [sum_insert hi, add_comm (Pi.single _ _), ← add_assoc, sub_eq_zero.mp (h i _ _), ih]
      have H : (∑ i, Pi.single i (y i - x i)) = y - x := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      simpa [H] using show p (x + ∑ i, Pi.single i (y i - x i)) ≠ 0 from (inv univ).symm ▸ hx

#print axioms repairs_of_deg

abbrev Form (V : Type) [AddCommGroup V] [Module 𝔽 V] := V →ₗ[𝔽] D V

def cut (L : Submodule 𝔽 V) (M : Form V) : Form L :=
  L.subtype.dualMap.comp (M.comp L.subtype)

abbrev rk (M : V →ₗ[𝔽] U) := dim M.range

/-- Image intersection and image sum give the two copies of the restricted rank. -/
theorem rank_pair [FiniteDimensional 𝔽 V] (M A : Form V) (hs : ∀ u v, A u v = A v u) :
    2 * rk (cut A.ker M) + rk A ≤ rk M + rk (M + A) := by
  let L := A.ker
  let S := M.range ⊔ (M+A).range
  let R := L.subtype.dualMap.comp S.subtype
  have hA : A.range ≤ S := by
    rintro _ ⟨x,rfl⟩
    have h₁ : (M+A) x ∈ S := (le_sup_right : (M+A).range ≤ S) (mem_range_self _ x)
    have h₂ : M x ∈ S := (le_sup_left : M.range ≤ S) (mem_range_self _ x)
    simpa using S.sub_mem h₁ h₂
  have hk : A.range ≤ R.ker.map S.subtype := by
    rintro _ ⟨x,rfl⟩
    refine ⟨⟨A x,hA (mem_range_self _ x)⟩, ?_,rfl⟩
    apply mem_ker.mpr
    ext y
    change A x y = 0
    rw [hs, show A y = 0 from y.property]; rfl
  have hr : (cut L M).range ≤ R.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨M x,(le_sup_left : M.range ≤ S) (mem_range_self _ _)⟩,rfl⟩
  have hi : (M.comp L.subtype).range ≤ M.range ⊓ (M+A).range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨mem_range_self _ _, ⟨x, by simp [show A x = 0 from x.property]⟩⟩
  have h1 := (Submodule.finrank_mono hk).trans (Submodule.finrank_map_le _ _)
  have h2 := Submodule.finrank_mono hr
  have h3 : rk (cut L M) ≤ dim (M.range ⊓ (M+A).range : Submodule 𝔽 (D V)) := by
    unfold rk dim cut
    rw [LinearMap.range_comp]
    exact (Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono hi)
  have h4 := LinearMap.finrank_range_add_finrank_ker (K := 𝔽) (V := S) (V₂ := D L) R
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq M.range (M+A).range
  unfold rk dim at *
  dsimp only [L,S] at *
  omega

/-- A single subspace annihilates a whole linear family, at twice mean rank. -/
theorem common_zero {Y : Type} [AddCommGroup Y] [Fintype Y]
    [FiniteDimensional 𝔽 V] (A : Y → Form V)
    (ha : ∀ y z, A (y+z) = A y + A z) (hs : ∀ y u v, A y u v = A y v u) :
    ∃ K : Submodule 𝔽 V, ((dim V : ℝ) - dim K) * Fintype.card Y ≤
      2 * ∑ y, (rk (A y) : ℝ) ∧ ∀ y (u v : K), A y u v = 0 := by
  generalize hn : dim V = n
  induction n using Nat.strong_induction_on generalizing V
  rename_i n ih _ _ _
  subst n
  by_cases h : ∀ y, A y = 0
  · exact ⟨⊤, by simp [dim,rk]; positivity, by simp [h]⟩
  push Not at h
  obtain ⟨z,hz⟩ := h
  let L := (A z).ker
  have ht : rk (A z) ≠ 0 := fun he => hz (range_eq_bot.mp (Submodule.finrank_eq_zero.mp he))
  have hd : rk (A z) + dim L = dim V := (A z).finrank_range_add_finrank_ker
  have hlt : dim L < dim V := by omega
  let B := fun y => cut L (A y)
  have hb (y w : Y) : B (y+w) = B y + B w := by
    dsimp [B]; rw [ha]; rfl
  obtain ⟨K,hK,hvan⟩ := ih _ hlt (V := L) B hb (fun y u v => hs y u v) rfl
  have hp (y : Y) : 2 * (rk (B y) : ℝ) + rk (A z) ≤
      (rk (A y) : ℝ) + rk (A (y+z)) := by
    rw [ha]; exact_mod_cast rank_pair (A y) (A z) (hs z)
  have hm := sum_le_sum (s := univ) fun y _ => hp y
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hm
  have he := Equiv.sum_comp (Equiv.addRight z) (fun y => (rk (A y) : ℝ))
  change ∑ y, (rk (A (y+z)) : ℝ) = _ at he
  rw [he] at hm
  refine ⟨K.map L.subtype, ?_, ?_⟩
  · have eq : dim K = dim (K.map L.subtype) :=
      (Submodule.equivMapOfInjective _ L.subtype_injective K).finrank_eq
    rw [← eq, ← hd, Nat.cast_add]
    linarith
  · rintro y ⟨_,u,hu,rfl⟩ ⟨_,v,hv,rfl⟩
    exact hvan y ⟨u,hu⟩ ⟨v,hv⟩

#print axioms common_zero

def vol (X : Type) [Fintype X] : ℝ := Fintype.card X
def wt (P : Prop) : ℝ := if P then 1 else 0
def mass {X : Type} [Fintype X] (S : X → Prop) := ∑ x, wt (S x)
def Dense {X : Type} [Fintype X] (S : X → Prop) (a : ℝ) := vol X ≤ (2:ℝ)^a * mass S
end
end Repair
