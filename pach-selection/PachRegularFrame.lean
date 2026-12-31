module

public import PachPropositionFifteen

@[expose] public section
noncomputable section
namespace PachSelection.Spherical
open Finset Real
variable {n : ℕ}

/-- A square realization with eigenvalues `b` and `n*a+b`. -/
def regularFrame (a b : ℝ) (i j : Fin n) := a + if i=j then b else 0

lemma regularFrame_eval (a b : ℝ) (i : Fin n) (x : Fin n → ℝ) :
    regularFrame a b i ⬝ᵥ x = a*(∑ j, x j) + b*x i := by
  simp [regularFrame,dotProduct,add_mul,sum_add_distrib,ite_mul,mul_sum]

lemma regularFrame_independent {a b : ℝ} (hb : 0 < b) (ha : 0 < n*a+b) :
    LinearIndependent ℝ (regularFrame (n := n) a b) := by
  rw [Fintype.linearIndependent_iff]
  intro z h
  have he (i : Fin n) : a*(∑ j, z j) + b*z i = 0 := by
    rw [← regularFrame_eval]
    have hi := congrFun h i
    simpa [Finset.sum_apply,dotProduct,regularFrame,mul_comm,eq_comm] using hi
  have hz : ∑ j, z j = 0 := by
    have hs : (∑ i, (a*(∑ j, z j) + b*z i)) = ∑ _ : Fin n, (0:ℝ) :=
      sum_congr rfl (fun i _ => he i)
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,sum_const_zero] at hs
    exact (mul_eq_zero.mp (show (n*a+b)*(∑ j, z j) = 0 by linarith only [hs])).resolve_left ha.ne'
  intro i
  have hi := he i
  rw [hz,mul_zero,zero_add] at hi
  exact (mul_eq_zero.mp hi).resolve_left hb.ne'

/-- All regular correlations in the open positive-definiteness interval
are realized by genuine independent unit normals in dimension `n`. -/
theorem exists_regular (hn : 0 < n) {r : ℝ} (hr : r < 1) (hp : 0 < 1-r+n*r) :
    ∃ S : Simplex n, S.Regular r := by
  let b := √(1-r)
  let c := √(1-r+n*r)
  let a := (c-b)/n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb : 0 < b := sqrt_pos.mpr (sub_pos.mpr hr)
  have hc : 0 < c := sqrt_pos.mpr hp
  have he : n*a+b = c := by unfold a; field_simp; ring
  have hi := regularFrame_independent (n := n) (a := a) hb (by rw [he]; exact hc)
  have hb' : b^2 = 1-r := sq_sqrt (sub_nonneg.mpr hr.le)
  have hc' : c^2 = 1-r+n*r := sq_sqrt hp.le
  have hx : n*a^2+2*a*b = r := by
    apply mul_left_cancel₀ hn'.ne'
    linarith only [congrArg (fun x : ℝ => x^2) he,hb',hc']
  have hg (i j : Fin n) : gram (regularFrame a b) i j = if i=j then 1 else r := by
    rw [gram,regularFrame_eval]
    simp only [regularFrame,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      sum_ite_eq,mem_univ,ite_true]
    by_cases h : i = j
    · subst j; simp only [ite_true]; linarith only [hx,hb']
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]; linarith only [hx]
  exact ⟨⟨regularFrame a b,hi,fun i => by simpa using hg i i⟩,hg⟩

theorem counterexample (hn : 4 ≤ n) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ S U : Simplex n, S.Regular r ∧ U.volume = S.volume ∧ S.geometricMean < U.geometricMean := by
  obtain ⟨S,hS⟩ := exists_regular (show 0 < n by omega) hr'
    (add_pos_of_pos_of_nonneg (sub_pos.mpr hr') (by positivity))
  obtain ⟨U,hU,hgt⟩ := proposition15 hn hS hr hr'
  exact ⟨S,U,hS,hU,hgt⟩

end PachSelection.Spherical
