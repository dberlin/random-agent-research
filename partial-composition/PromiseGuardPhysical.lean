module

public import PromiseGuardBudget

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard
open Unbounded.PromiseCode
open Finset
open scoped Classical

variable {G A : Type} {J : G → Type} [Fintype G] [Fintype A] [∀ i, Fintype (J i)]

variable {I : Type} [Fintype I] [Nonempty I] [∀ i, Nonempty (J i)] {d : ℕ}

variable {Ω U : Type} {w : G → ℕ} {D : ℕ}

/-- This is the physical polynomial. The signs on main wires may be
replaced by arbitrary unit-bounded scores, including legal block means. -/
theorem Frame.physical [Fintype U] [Fintype Ω] (F : Frame J I A d) (E : Bits U Ω)
    (f : Promise Ω) (y : Ω → ∀ i, J i → ℝ) (z : Ω → I → ℝ)
    (price : F.supportPrice w D) (yd : ∀ i j, Deg E.coord (w i) (fun t => y t i j))
    (zd : ∀ j, Deg E.coord 1 (fun t => z t j))
    (yu : ∀ t i j, |y t i j| ≤ 1) (zu : ∀ t j, |z t j| ≤ 1)
    (legal : ∀ t b, f t = some b → ∃ a, F.label a = b ∧ z t = word F.aux a ∧
      19/20 ≤ F.P.value (scores F.main (y t) a)) :
    degree E f ≤ 32*d+2*D := by
  let x : Wire J I → Ω → ℝ := Sum.elim (fun p t => y t p.1 p.2) (fun i t => z t i)
  have aff (j : Wire J I) : Deg E.coord (cost w j) (x j) := by
    rcases j with (⟨i,j⟩|j)
    · exact yd i j
    exact zd j
  apply minimum (p:=fun t => F.output (y t) (z t))
  refine ⟨(F.budget price x).toDeg aff,fun t => (F.uniform _ _ (yu t) (zu t)).1,?_⟩
  intro t b hb
  obtain ⟨a,rfl,h,hi⟩ := legal t b hb
  exact (F.uniform _ _ (yu t) (zu t)).2 a h hi

/-- Handles exact 1/v statistics and total majority blocks in the same
statement: a lower bound on the signed mean suffices for flat peaks. -/
theorem Frame.linear [Fintype U] [Fintype Ω] (F : Frame J I A d) (E : Bits U Ω)
    (f : Promise Ω) (y : Ω → ∀ i, J i → ℝ) (z : Ω → I → ℝ)
    (price : ∀ α ∈ F.P.support, ∑ i, α i ≤ 8*d)
    (yd : ∀ i j, Deg E.coord 1 (fun t => y t i j)) (zd : ∀ j, Deg E.coord 1 (fun t => z t j))
    (yu : ∀ t i j, |y t i j| ≤ 1) (zu : ∀ t j, |z t j| ≤ 1)
    (peak : ∀ t, (∀ i, |t i| ≤ 1) → (∀ i, 1/(F.v i:ℝ) ≤ t i) → 19/20 ≤ F.P.value t)
    (legal : ∀ t b, f t = some b → ∃ a, F.label a = b ∧ z t = word F.aux a ∧
      ∀ i j, 1/(F.v i:ℝ) ≤ word (F.main i) a j * y t i j) : degree E f ≤ 48*d := by
  have c : F.supportPrice (fun _ => 1) (8*d) := fun α h => by simpa using price α h
  rw [show 48*d = 32*d+2*(8*d) by ring]
  apply F.physical E f y z c yd zd yu zu
  intro t b h
  obtain ⟨a,l,e,v⟩ := legal _ _ h
  exact ⟨a,l,e,peak _ (fun i => Unbounded.PromiseCode.range (c:=F.main i) a (yu t i))
    (fun i => margin (c:=F.main i) (t:=y t i) a (v i))⟩

/-- The exact-mean construction does not need the flat-peak hypothesis. -/
theorem Frame.exact_mean [Fintype U] [Fintype Ω] (F : Frame J I A d) (E : Bits U Ω)
    (f : Promise Ω) (y : Ω → ∀ i, J i → ℝ) (z : Ω → I → ℝ)
    (price : ∀ α ∈ F.P.support, ∑ i, α i ≤ 8*d)
    (yd : ∀ i j, Deg E.coord 1 (fun t => y t i j)) (zd : ∀ j, Deg E.coord 1 (fun t => z t j))
    (yu : ∀ t i j, |y t i j| ≤ 1) (zu : ∀ t j, |z t j| ≤ 1)
    (peak : 19/20 ≤ F.P.value (fun i => 1/(F.v i:ℝ)))
    (legal : ∀ t b, f t = some b → ∃ a, F.label a = b ∧ z t = word F.aux a ∧
      ∀ i j, word (F.main i) a j * y t i j = 1/(F.v i:ℝ)) : degree E f ≤ 48*d := by
  have c : F.supportPrice (fun _ => 1) (8*d) := fun α h => by simpa using price α h
  rw [show 48*d = 32*d+2*(8*d) by ring]
  apply F.physical E f y z c yd zd yu zu
  intro t b h
  obtain ⟨a,l,e,v⟩ := legal _ _ h
  have hit : scores F.main (y t) a = fun i => 1/(F.v i:ℝ) := by
    funext i
    rw [scores,corr]
    simp_rw [v]
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]
  exact ⟨a,l,e,by rw [hit]; exact peak⟩

end PartialComposition.PromiseGuard
