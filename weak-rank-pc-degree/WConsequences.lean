module

public import WLower
public import WStaticLower
public import WTwo

@[expose] public section

/-! Further manuscript consequences. The published real SoS lower bound
is an input only to the SoS comparison, not to either degree theorem. -/
namespace WeakRank
noncomputable section
open MvPolynomial Finset Filter Topology
variable {m r D : ℕ}

/-- Low-degree vanishing on the determinantal variety, over any infinite field. -/
theorem rank_vanishing {K : Type*} [Field K] [Infinite K] (P : MvPolynomial (Ix m) K)
    (hd : P.totalDegree ≤ r)
    (hv : ∀ A : Matrix (Fin m) (Fin m) K, A.rank ≤ r →
      eval (fun a : Ix m => A a.1 a.2) P = 0) : P = 0 := by
  apply gram_injective P r hd
  apply MvPolynomial.funext
  intro z
  let U : Matrix (Fin m) (Fin r) K := Matrix.of fun i k => z (.inl (i,k))
  let V : Matrix (Fin r) (Fin m) K := Matrix.of fun k j => z (.inr (k,j))
  have h : (U*V).rank ≤ r := by
    simpa using (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)
  rw [map_zero,← hv (U*V) h]
  clear hd hv
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p a ih =>
    rw [map_mul,map_mul,map_mul,ih,aeval_X,eval_X]
    simp [gram,x,y,U,V,Matrix.mul_apply]

/-- With no inequalities, an SoS refutation represents one plus a sum of
squares in the equation ideal. Degree is charged before cancellation. -/
def SoS (A : Matrix (Fin m) (Fin m) ℝ) (r D : ℕ) : Prop :=
  ∃ (k : ℕ) (s : Fin k → Poly ℝ m r), (∀ i, (s i ^ 2).totalDegree ≤ D) ∧
    NS A r D (1 + ∑ i, s i ^ 2)

def KuniskyYu : Prop := ∀ {m r D : ℕ} (A : Matrix (Fin m) (Fin m) ℝ),
  1 ≤ r → r < A.rank → SoS A r D → 2*r+2 ≤ D

theorem real_separation (ky : KuniskyYu) (A : Matrix (Fin m) (Fin m) ℝ) (hr : 1 ≤ r)
    (ha : r < A.rank) : (PC A r D 1 ↔ r+2 ≤ D) ∧ r+2 < 2*r+2 ∧
      (SoS A r D ↔ 2*r+2 ≤ D) ∧ (NS A r D 1 ↔ 2*r+2 ≤ D) := by
  refine ⟨pc_exact A hr ha,by omega,⟨ky A hr ha,fun h => ?_⟩,ns_exact A hr ha⟩
  exact ⟨0,Fin.elim0,fun i => Fin.elim0 i,by simpa using (ns_exact A hr ha).mpr h⟩

theorem separation_ratio :
    Tendsto (fun r : ℕ => (2*(r : ℝ)+2)/(r+2)) atTop (𝓝 2) := by
  have h : Tendsto (fun r : ℕ => (r : ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun r => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
      tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun r : ℕ => 2 / ((r : ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h
  have ht := (tendsto_const_nhds (x := (2:ℝ)) (f := (atTop : Filter ℕ))).sub hz
  rw [sub_zero] at ht
  refine ht.congr fun r => ?_
  field_simp
  ring

theorem inverse_two_exact (K : Type*) [Field K] (a b : Fin 2) :
    PC (1 : Matrix (Fin 2) (Fin 2) K) 2 D (reverseEq K a b) ↔ 4 ≤ D :=
  ⟨inverse_lower K (by decide) a b,(inverse_two K a b).mono⟩

end
end WeakRank

#print axioms WeakRank.rank_vanishing
#print axioms WeakRank.real_separation
#print axioms WeakRank.separation_ratio
#print axioms WeakRank.inverse_two_exact
