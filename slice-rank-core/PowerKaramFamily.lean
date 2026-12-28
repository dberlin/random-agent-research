module

public import PowerKaram
public import PowerPrescribedLog

/-! The singleton-bipartition case of Karam's comparison. The allowed
patterns form a set of unordered partitions, not a list of oriented cuts. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Karam
open Classical Finset Block Block.Rectangular

variable {I L F : Type} [Fintype I] {X : I → Type} [Field F]
  {R : Set (Pattern I)}

def SingletonFamily (R : Set (Pattern I)) : Prop :=
  ∀ p ∈ R, ∃ i, p.parts = {{i}, univ.erase i}

/-- Keep every permitted orientation, even when two axes give the same cut. -/
def active (R : Set (Pattern I)) : Finset I :=
  univ.filter fun i => ∃ p ∈ R, p.parts = {{i}, univ.erase i}

theorem mem_active (i : I) : i ∈ active R ↔ ∃ p ∈ R, p.parts = {{i}, univ.erase i} := by
  simp only [active,mem_filter,mem_univ,true_and]

theorem active_nonempty (hr : R.Nonempty) (hs : SingletonFamily R) : (active R).Nonempty := by
  obtain ⟨p,hp⟩ := hr
  obtain ⟨i,e⟩ := hs p hp
  exact ⟨i,(mem_active i).mpr ⟨p,hp,e⟩⟩

/-- In order two the sole unordered bipartition allows both directions. -/
theorem active_two (hd : Fintype.card I = 2) (hr : R.Nonempty) (hs : SingletonFamily R) :
    active R = univ := by
  obtain ⟨p,hp⟩ := hr
  obtain ⟨j,shape⟩ := hs p hp
  apply eq_univ_of_forall
  intro i
  refine (mem_active i).mpr ⟨p,hp,?_⟩
  by_cases ne : i = j
  · exact ne.symm ▸ shape
  have all : ({i,j} : Finset I) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [hd,ne]
  rw [shape,← all,pair_comm ({j} : Finset I),erase_insert_of_ne ne]
  simp [ne]

variable (label : ∀ i, X i → L) (T : (∀ i, X i) → F)

/-- Equality of feasible lengths, without any inhabited-alphabet assumption. -/
theorem family_iff (hs : SingletonFamily R) (n : ℕ) :
    Admits R T n ↔ Prescribed.Admits (active R) T n := by
  constructor
  · rintro ⟨p,ok,f,dep,eq⟩
    choose i shape using fun j => hs (p j) (ok j)
    let s (j : Fin n) : active R := ⟨i j,(mem_active _).mpr ⟨p j,ok j,shape j⟩⟩
    rcases isEmpty_or_nonempty (∀ i, X i) with empty | inhabited
    · exact ⟨s,fun _ _ => 0,fun _ _ => 0,fun _ _ _ _ => rfl,fun x => (empty.false x).elim⟩
    obtain ⟨x₀⟩ := inhabited
    choose b away term using fun j => extract_single (i j) (p j) (shape j) (f j) (dep j) x₀
    exact ⟨s,fun j => singleGen (i j) (f j) x₀,b,away,
      fun x => (eq x).trans (sum_congr rfl fun j _ => term j x)⟩
  · rintro ⟨s,f,g,away,eq⟩
    let U (j : Fin n) (x : ∀ i, X i) := f j (x (s j).val) * g j x
    have one (j : Fin n) : Admits R (U j) 1 :=
      admits_slice _ ((mem_active _).mp (s j).property) (f j) (g j) (away j)
    have total : (fun x => ∑ j, U j x) = T := funext fun x => (eq x).symm
    have h := admits_sum U one
    rw [total,Fintype.card_fin] at h
    exact h

variable [Nonempty I] [∀ i, Fintype (X i)]

theorem family_rank_eq (hr : R.Nonempty) (hs : SingletonFamily R) :
    Block.Rectangular.rank hr T = Prescribed.rank (active R) T (active_nonempty hr hs) := by
  apply le_antisymm
  · exact rank_le hr ((family_iff T hs _).mpr (Prescribed.ranked _ T (active_nonempty hr hs)))
  · exact Prescribed.rank_le _ T _ ((family_iff T hs _).mp (ranked hr T))

/-- If a maximizing valid box has empty product, the all-empty box
attains the same maximum and has pairwise disjoint label sets. -/
theorem family_greatest (hr : R.Nonempty) (hs : SingletonFamily R) :
    IsGreatest {n | ∃ S, DisjointSides label S ∧ Block.Rectangular.rank hr (box T S ()) = n}
      (Prescribed.maximumRank (active R) T ⊤ label (active_nonempty hr hs)) := by
  simp only [family_rank_eq _ hr hs]
  have best := Prescribed.greatest (active R) T ⊤ label (active_nonempty hr hs)
  refine ⟨?_,?_⟩
  · obtain ⟨S,ok,eq⟩ := best.1
    rcases (validBox_iff label S).mp ok with empty | sep
    · let Z : ∀ i, Finset (X i) := fun _ => ∅
      have sep : DisjointSides label Z := fun _ _ _ => by simp [Z]
      refine ⟨Z,sep,le_antisymm (best.2 ⟨Z,(validBox_iff label Z).mpr (.inr sep),rfl⟩) ?_⟩
      rw [← eq]
      refine le_trans (Prescribed.rank_le _ _ _ (n:=0) ?_) (Nat.zero_le _)
      exact ⟨Fin.elim0,fun _ _ => 0,fun _ _ => 0,fun _ _ _ _ => rfl,fun x => (empty.false x).elim⟩
    · exact ⟨S,sep,eq⟩
  · rintro _ ⟨S,sep,rfl⟩
    exact best.2 ⟨S,(validBox_iff label S).mpr (.inr sep),rfl⟩

/-- The other extremum is attained by a perturbation supported on repeated labels. -/
theorem family_least (hr : R.Nonempty) (hs : SingletonFamily R) :
    IsLeast {n | ∃ E : (∀ i, X i) → F, (∀ x, E x ≠ 0 → Repeated label x) ∧
      Block.Rectangular.rank hr (T + E) = n}
      (Prescribed.completionRank (active R) T ⊤ label (active_nonempty hr hs)) := by
  simp only [family_rank_eq _ hr hs]
  have best := Prescribed.least (active R) T ⊤ label (active_nonempty hr hs)
  refine ⟨?_,?_⟩
  · obtain ⟨W,agree,eq⟩ := best.1
    refine ⟨W - T,fun x hx => ?_,?_⟩
    · by_contra h
      exact hx (sub_eq_zero.mpr (agree x ((valid_iff label x).mpr h)))
    · rw [add_comm,sub_add_cancel,eq]
  · rintro _ ⟨E,supp,rfl⟩
    refine best.2 ⟨T + E,fun x ok => ?_,rfl⟩
    have zero : E x = 0 := by_contra fun ne => (valid_iff label x).mp ok (supp x ne)
    simp [zero]

/-- Theorem 33 for a nonempty family of singleton bipartitions on the
complete graph. Here `t` counts forbidden directions, with `0 ^ 0 = 1`. -/
theorem family_log (hr : R.Nonempty) (hs : SingletonFamily R)
    (inj : ∀ i, Function.Injective (label i)) :
    let d := (Fintype.card I : ℝ)
    let t := Fintype.card I - (active R).card
    ∃ r k : ℕ,
      IsGreatest {n | ∃ S, DisjointSides label S ∧ Block.Rectangular.rank hr (box T S ()) = n} r ∧
      IsLeast {n | ∃ E : (∀ i, X i) → F, (∀ x, E x ≠ 0 → Repeated label x) ∧
        Block.Rectangular.rank hr (T + E) = n} k ∧
      r ≤ k ∧ (k : ℝ) ≤ 514*Real.exp 1*d^6*(1+Real.log d)^2*((t : ℝ)^t*r) := by
  have h := Prescribed.theorem33 (active R) T ⊤ label (active_nonempty hr hs) inj
  refine ⟨_,_,family_greatest label T hr hs,family_least label T hr hs,h.1,h.2.trans ?_⟩
  have bound := Passive.tau_le_pow (Prescribed.passiveGraph (active R) ⊤)
    (Prescribed.passiveLabel (active R) label)
  have cnt := Fintype.card_subtype_compl (fun i => i ∈ active R)
  rw [Fintype.card_coe] at cnt
  rw [show Fintype.card (Prescribed.PassiveAxis (active R)) = _ from cnt] at bound
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _))
    (by positivity)

#check family_iff
#check family_rank_eq
#check family_greatest
#check family_least
#check family_log
#print axioms mem_active
#print axioms active_nonempty
#print axioms active_two
#print axioms family_iff
#print axioms family_rank_eq
#print axioms family_greatest
#print axioms family_least
#print axioms family_log
end SliceCore.TensorTransport.Power.Karam
