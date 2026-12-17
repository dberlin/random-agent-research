import ProjectedCounting.Walsh
import ProjectedCounting.ActiveSpans

namespace ProjectedCounting
open scoped Classical
noncomputable section

/-- L indexes linear combinations of equations; X and V are visible and hidden.
The Q and C parts may contain linear terms. -/
structure System (L X V : Type*) [AddCommGroup L] [Module Bit L]
    [AddCommGroup X] [Module Bit X] [AddCommGroup V] [Module Bit V] where
  Q : V → Dual₂ L
  P : L → V →ₗ[Bit] Dual₂ V
  polarQ : ∀ l x h, Q (x+h) l = Q x l + Q h l + P l h x
  cross : X →ₗ[Bit] L →ₗ[Bit] Dual₂ V
  linear : L →ₗ[Bit] Dual₂ V
  C : X → Dual₂ L
  R : L → X →ₗ[Bit] Dual₂ X
  polarC : ∀ l x h, C (x+h) l = C x l + C h l + R l h x
  offset : Dual₂ L

variable {L X V : Type*} [AddCommGroup L] [Module Bit L]
    [AddCommGroup X] [Module Bit X] [AddCommGroup V] [Module Bit V]

namespace System
variable (s : System L X V)

def A (x : X) := s.cross x + s.linear
def c (x : X) := s.C x + s.offset
def eval (x : X) (v : V) := s.Q v + (s.A x).flip v + s.c x
def quad (l : L) : Quad V := ⟨fun v => s.Q v l, s.P l, s.polarQ l⟩

theorem eval_degree (x : X) (l : L) : DegreeLE 2 (fun v => s.eval x v l) :=
  (s.quad l).degree (s.A x l) (s.c x l)

variable [Fintype L] [Fintype V]

theorem expansion (x : X) : density (s.eval x) =
    mean (fun l => sign (s.c x l) * (s.quad l).walsh (s.A x l)) := by
  have eq : density (s.eval x) = mean (fun v => mean (fun l => sign (s.eval x v l))) := by
    unfold density
    rw [mean]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    rw [mean_character]
    split_ifs <;> rfl
  rw [eq]
  simp only [mean, Quad.walsh, ← Finset.sum_div, ← mul_div_assoc]
  rw [Finset.sum_comm, div_right_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  change sign (s.Q v l + s.A x l v + s.c x l) = sign _ * sign (s.Q v l + s.A x l v)
  rw [sign_add, mul_comm]

variable [Fintype (Dual₂ V)]

/-- The dictionary consists of low-rank radical equation systems. -/
def dictionary : Finset (L × Dual₂ V) :=
  Finset.univ.filter fun p => (s.quad p.1).rank ≤ 4 * Module.finrank Bit L ∧
    (s.quad p.1).supported p.2

theorem dictionary_bound : s.dictionary.card ≤ 2^(5 * Module.finrank Bit L) := by
  let k := Module.finrank Bit L
  let row := fun l : L => if (s.quad l).rank ≤ 4*k then
    (Finset.univ.filter (s.quad l).supported).image (Prod.mk l) else ∅
  have he : s.dictionary = Finset.univ.biUnion row := by
    ext ⟨l,a⟩
    simp [dictionary, row, apply_ite (fun t : Finset (L × Dual₂ V) => (l,a) ∈ t), k]
  rw [he]
  have hr (l : L) (_ : l ∈ (Finset.univ : Finset L)) : (row l).card ≤ 2^(4*k) := by
    unfold row
    split
    next h => exact Finset.card_image_le.trans ((s.quad l).support_bound.trans
      (Nat.pow_le_pow_right (by decide) h))
    next => simp
  refine (Finset.card_biUnion_le_card_mul _ _ _ hr).trans ?_
  rw [Finset.card_univ, Module.card_eq_pow_finrank (K := Bit), ZMod.card, ← pow_add]
  exact le_of_eq (congrArg (fun n : ℕ => 2^n) (by unfold k; omega))

/-- Score using only the compressed state and the visible constant vector. -/
def score (b : Dual₂ L) (S : Submodule Bit (L × Dual₂ V)) : ℚ :=
  (∑ p ∈ s.dictionary, if p ∈ S then sign (b p.1) * (s.quad p.1).walsh p.2 else 0) /
    Fintype.card L

def state (x : X) := activeSpan s.dictionary (s.A x)

def kept (x : X) (l : L) : ℚ :=
  if (l,s.A x l) ∈ s.dictionary then sign (s.c x l) * (s.quad l).walsh (s.A x l) else 0

theorem score_state (x : X) : s.score (s.c x) (s.state x) = mean (s.kept x) := by
  unfold score state mean
  congr 1
  let F : L × Dual₂ V → ℚ := fun p => sign (s.c x p.1) * (s.quad p.1).walsh p.2
  calc
    _ = ∑ p ∈ s.dictionary, if s.A x p.1 = p.2 then F p else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      simp only [mem_activeSpan_iff hp, F]
    _ = ∑ p : L × Dual₂ V, if s.A x p.1 = p.2 then
        (if p ∈ s.dictionary then F p else 0) else 0 := by
      have eq : s.dictionary = Finset.univ.filter (· ∈ s.dictionary) := by ext; simp
      conv => lhs; rw [eq, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro l _
      exact Fintype.sum_ite_eq (s.A x l) (fun a => if (l,a) ∈ s.dictionary then F (l,a) else 0)

end System

def threshold (k : ℕ) : ℚ := 1 / 2^(2*k+1)

theorem threshold_pos (k : ℕ) : 0 < threshold k := by unfold threshold; positivity

namespace System
variable (s : System L X V) [Fintype L] [Fintype V] [FiniteDimensional Bit L]
  [Fintype (Dual₂ V)] [FiniteDimensional Bit V]

omit [FiniteDimensional Bit L] in
theorem tail (x : X) :
    |density (s.eval x) - s.score (s.c x) (s.state x)| < threshold (Module.finrank Bit L) := by
  let k := Module.finrank Bit L
  let f (l : L) := sign (s.c x l) * (s.quad l).walsh (s.A x l) - s.kept x l
  have hl (l : L) (h : (s.quad l).rank ≤ 4*k) : f l = 0 := by
    by_cases ha : (s.quad l).supported (s.A x l)
    · have hm : (l,s.A x l) ∈ s.dictionary := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, ha⟩
      simp [f, kept, hm]
    · have hz := not_ne_iff.mp (mt ((s.quad l).walsh_ne_zero_iff _).mp ha)
      simp [f, kept, hz]
  have hb (l : L) (_ : l ∈ (Finset.univ : Finset L)) : |f l| ≤ threshold k := by
    by_cases h : (s.quad l).rank ≤ 4*k
    · rw [hl l h, abs_zero]; exact (threshold_pos _).le
    · have hm : (l,s.A x l) ∉ s.dictionary := fun he => h (Finset.mem_filter.mp he).2.1
      simpa [f, kept, hm, abs_mul, threshold] using
        (s.quad l).high_rank (s.A x l) k (lt_of_not_ge h)
  have hz : (s.quad 0).rank = 0 := by
    have hp : (s.quad 0).polar = 0 := by
      apply LinearMap.ext
      intro h
      apply LinearMap.ext
      intro v
      have e := s.polarQ 0 v h
      simpa [quad] using e.symm
    simp [Quad.rank, hp]
  have hs : (∑ l, |f l|) < ∑ _ : L, threshold k :=
    Finset.sum_lt_sum hb ⟨0, Finset.mem_univ _, by
      rw [hl 0 (by rw [hz]; omega), abs_zero]
      exact threshold_pos _⟩
  rw [s.expansion, s.score_state, mean, mean, ← sub_div, ← Finset.sum_sub_distrib,
      abs_div, abs_of_pos (by positivity : (0:ℚ) < Fintype.card L), div_lt_iff₀ (by positivity)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at hs
  exact (Finset.abs_sum_le_sum_abs f Finset.univ).trans_lt hs

theorem decode (x : X) :
    threshold (Module.finrank Bit L) < s.score (s.c x) (s.state x) ↔ ∃ v, s.eval x v = 0 := by
  have he := abs_lt.mp (s.tail x)
  constructor
  · intro ht
    by_contra! hn
    have hz : density (s.eval x) = 0 := by simp [density, hn]
    linarith
  · intro hv
    have hb := density_lower (s.eval x) (s.eval_degree x) hv
    have ht (k : ℕ) : 1 / (2:ℚ)^(2*k) = 2 * threshold k := by
      unfold threshold
      rw [pow_succ]
      field_simp
    rw [ht] at hb
    linarith

end System
end
end ProjectedCounting
