module

public import PromiseSharpOccupied

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset ParityReset
open scoped Classical
variable {G : ℕ}

lemma bits_cap {I Ω : Type} [Fintype I] [Fintype Ω] (B : Bits I Ω) (f : Promise Ω) :
    degree B f ≤ Fintype.card I := by
  refine minimum (p:=label f) ⟨exactDegree B _,?_,?_⟩
  · intro z; unfold label; cases f z <;> simp [abs_sgn]
  intro z b e
  simp only [label,e,Option.elim_some,← sq,sgn_sq]; norm_num

lemma log_window (h : 0 < G) (E : Concrete G) :
    let M := copies G (100*G)
    let A := Fintype.card (AllSigns G M)
    40000*G ≤ Nat.log 2 (finalD E M) ∧ Nat.log 2 (finalD E M) ≤ 50600*G ∧
    40000*G ≤ Nat.log 2 A ∧ Nat.log 2 A ≤ 101200*G := by
  let q := 100*G
  let M := copies G q
  have base : 2^(40000*G) ≤ M := by
    have a := Nat.pow_le_pow_left (n_low (q:=q) (G:=G)) 4
    rw [← pow_mul,← pow_mul] at a
    rw [show 40000*G = q*(100*4) by unfold q; ring]
    exact a
  have lo : 40000*G ≤ Nat.log 2 M := by
    simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b:=2) base
  have up : finalD E M ≤ 2^(50600*G) := by
    unfold finalD
    apply (bits_cap _ _).trans
    have a := arity_bound (show G ≤ q by unfold q; omega)
    have e : ((2:ℕ)^q)^506 = 2^(50600*G) := by
      rw [← pow_mul,show q*506 = 50600*G by unfold q; ring]
    exact a.trans_eq e
  have bottom : M ≤ Fintype.card (AllSigns G M) := by
    change M ≤ Fintype.card (Fin M × Signs G (100*G))
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.le_mul_of_pos_right M (n_pos (G:=G) (q:=100*G))
  have e : ((2:ℕ)^(50600*G))^2 = 2^(101200*G) := by
    rw [← pow_mul,show 50600*G*2 = 101200*G by ring]
  have top := (outer_polynomial E h).trans ((Nat.pow_le_pow_left up 2).trans_eq e)
  exact ⟨lo.trans (Nat.log_mono_right (degree_min E h M)),
    (Nat.log_mono_right up).trans_eq (Nat.log_pow (by decide) _),
    lo.trans (Nat.log_mono_right bottom),
    (Nat.log_mono_right top).trans_eq (Nat.log_pow (by decide) _)⟩

/-- Simultaneous rates in the actual ordinary degree and the final
outer arity. This uses floor binary logs, never the one-copy arity. -/
theorem log_example (h : 0 < G) :
    ∃ E : Concrete G, let M := copies G (100*G)
      let D := finalD E M
      let A := Fintype.card (AllSigns G M)
      M ≤ D ∧ A ≤ D^2 ∧ 40000*G ≤ Nat.log 2 D ∧ 40000*G ≤ Nat.log 2 A ∧
      (D:ℝ)*Real.sqrt (max (Nat.log 2 D) (Nat.log 2 A)) ≤
        117964800000*(factor:ℝ)*(E.W M:ℝ) := by
  obtain ⟨P⟩ := filter_exists h
  obtain ⟨E,_,_,_,_,_,ratio⟩ := Sharp.compare h P
  obtain ⟨dl,du,al,au⟩ := log_window h E
  let M := copies G (100*G)
  let D := finalD E M
  let A := Fintype.card (AllSigns G M)
  let j := max (Nat.log 2 D) (Nat.log 2 A)
  have bound : j ≤ 102400*G := max_le (du.trans (by omega)) (au.trans (by omega))
  have sq : Real.sqrt j ≤ 320*Real.sqrt G := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_num
    exact_mod_cast bound
  refine ⟨E,degree_min E h M,outer_polynomial E h,dl,al,?_⟩
  rw [← Nat.cast_max]
  change (D:ℝ)*Real.sqrt j ≤ 117964800000*(factor:ℝ)*(E.W M:ℝ)
  apply (mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg D)).trans
  change (D:ℝ)*Real.sqrt G ≤ 368640000*(factor:ℝ)*(E.W M:ℝ) at ratio
  linarith only [ratio]

end PartialComposition.Sharp
