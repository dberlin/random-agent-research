module

public import PowerPassiveBox

/-! Attainment and bounds for the fractional passive-box cover number
in Theorem 33, including empty index and empty eligibility cases. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Passive
open Classical Finset

variable {J L : Type} [Fintype J] {Y : J → Type} [∀ i, Fintype (Y i)]
  (G : SimpleGraph J) (label : ∀ i, Y i → L)

def tau : ℝ := sInf {m : ℝ | ∃ w, Fractional G label w ∧ (∑ B, w B) = m}

/-- Minimize on the compact cube bounded by the mass of a known cover.
A competitor outside the cube cannot improve the objective. -/
theorem tau_least :
    IsLeast {m : ℝ | ∃ w, Fractional G label w ∧ (∑ B, w B) = m} (tau G label) := by
  obtain ⟨w,hw,_⟩ := exists_fractional G label
  let mass := fun u : Box G label → ℝ => ∑ B, u B
  let C := {u : Box G label → ℝ | ∀ p, Valid G.Adj label p →
    1 ≤ ∑ B ∈ univ.filter (fun B => Contains G label B p), u B}
  have closed : IsClosed C := by
    unfold C
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun p => isClosed_iInter fun _ => ?_
    exact isClosed_le continuous_const (by fun_prop)
  let S := Set.Icc (0 : Box G label → ℝ) (fun _ => mass w) ∩ C
  have compact : IsCompact S := isCompact_Icc.inter_right closed
  have mem (u) (hu : Fractional G label u) (h : mass u ≤ mass w) : u ∈ S := by
    refine ⟨⟨hu.1,fun B => ?_⟩,hu.2⟩
    exact (single_le_sum (f:=u) (fun B _ => hu.1 B) (mem_univ B)).trans h
  have cont : Continuous mass := by unfold mass; fun_prop
  obtain ⟨a,ha,min⟩ := compact.exists_isMinOn ⟨w,mem w hw le_rfl⟩ cont.continuousOn
  have least : IsLeast {m : ℝ | ∃ u, Fractional G label u ∧ (∑ B, u B) = m} (mass a) := by
    refine ⟨⟨a,⟨ha.1.1,ha.2⟩,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    rcases le_total (mass u) (mass w) with h | h
    · exact min (mem u hu h)
    · exact (min (mem w hw le_rfl)).trans h
  unfold tau
  rw [least.csInf_eq]
  exact least

theorem tau_nonneg : 0 ≤ tau G label := by
  obtain ⟨w,hw,eq⟩ := (tau_least G label).1
  exact (sum_nonneg (fun B _ => hw.1 B)).trans_eq eq

theorem one_le_tau (p : ∀ i, Y i) (hp : Valid G.Adj label p) : 1 ≤ tau G label := by
  obtain ⟨w,hw,eq⟩ := (tau_least G label).1
  exact (hw.2 p hp).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun B _ _ => hw.1 B)).trans_eq eq)

theorem tau_le_prod : tau G label ≤ ∏ i, ((G.degree i : ℝ)+1) :=
  (tau_least G label).2 (exists_fractional G label)

/-- This also covers the empty product with the convention `0 ^ 0 = 1`. -/
theorem tau_le_pow : tau G label ≤ (Fintype.card J : ℝ) ^ Fintype.card J := by
  refine (tau_le_prod G label).trans ?_
  calc
    _ ≤ ∏ _ : J, (Fintype.card J : ℝ) := by
      refine prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => ?_)
      exact_mod_cast (show G.degree i + 1 ≤ Fintype.card J from G.degree_lt_card_verts i)
    _ = _ := by rw [prod_const,card_univ]

theorem tau_empty (ht : Fintype.card J = 0) : tau G label = 1 := by
  let _ : IsEmpty J := Fintype.card_eq_zero_iff.mp ht
  exact le_antisymm (by simpa only [ht,pow_zero] using tau_le_pow G label)
    (one_le_tau G label (fun i => isEmptyElim i) (fun i => isEmptyElim i))

theorem tau_no_eligible (none : ∀ p, ¬ Valid G.Adj label p) : tau G label = 0 := by
  refine le_antisymm ((tau_least G label).2 ?_) (tau_nonneg G label)
  exact ⟨0,⟨le_rfl,fun p hp => (none p hp).elim⟩,by simp⟩

#check tau_least
#print axioms tau_least
#check tau_nonneg
#print axioms tau_nonneg
#check one_le_tau
#print axioms one_le_tau
#check tau_le_prod
#print axioms tau_le_prod
#check tau_le_pow
#print axioms tau_le_pow
#check tau_empty
#print axioms tau_empty
#check tau_no_eligible
#print axioms tau_no_eligible
end SliceCore.TensorTransport.Power.Passive
