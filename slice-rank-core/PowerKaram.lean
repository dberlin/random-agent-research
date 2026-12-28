module

public import PowerIterationGraph
public import MonomialCover
public import JointExtract

/-! The complete-graph case of Theorem 32, including ordinary partition
rank in order three. Labels are compared in the common label space. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Karam
open Classical Finset

variable {I L F : Type} {X : I → Type} [Field F]
  (label : ∀ i, X i → L) (T : (∀ i, X i) → F)

def DisjointSides (S : ∀ i, Finset (X i)) : Prop :=
  Pairwise fun i j => Disjoint ((S i).image (label i)) ((S j).image (label j))

def Repeated (x : ∀ i, X i) : Prop :=
  ∃ i j, i ≠ j ∧ label i (x i) = label j (x j)

theorem valid_iff (x : ∀ i, X i) :
    Valid (⊤ : SimpleGraph I).Adj label x ↔ ¬ Repeated label x := by
  constructor
  · rintro h ⟨i,j,ne,e⟩
    exact h i j ne e
  · exact fun h i j ne e => h ⟨i,j,ne,e⟩

/-- An empty product of sides need not have disjoint label images. -/
theorem validBox_iff (S : ∀ i, Finset (X i)) :
    ValidBox (⊤ : SimpleGraph I).Adj label S ↔ IsEmpty (∀ i, S i) ∨ DisjointSides label S := by
  constructor
  · intro ok
    rcases isEmpty_or_nonempty (∀ i, S i) with empty | inhabited
    · exact Or.inl empty
    obtain ⟨x⟩ := inhabited
    right
    intro i j ne
    apply disjoint_left.mpr
    intro l hi hj
    obtain ⟨a,ha,ea⟩ := mem_image.mp hi
    obtain ⟨b,hb,eb⟩ := mem_image.mp hj
    let y := Function.update (Function.update x i ⟨a,ha⟩) j ⟨b,hb⟩
    have diff : label i a ≠ label j b := by
      simpa only [y,Function.update_of_ne ne,Function.update_self] using ok y i j ne
    exact diff (ea.trans eb.symm)
  · rintro (empty | sep) x
    · exact (empty.false x).elim
    intro i j ne e
    exact disjoint_left.mp (sep ne) (mem_image.mpr ⟨_,(x i).property,e⟩)
      (mem_image.mpr ⟨_,(x j).property,rfl⟩)

section Extrema
variable [Fintype I] [Nonempty I]

private theorem rank_empty (S : ∀ i, Finset (X i)) (empty : IsEmpty (∀ i, S i)) :
    Rect.rank (box T S ()) = 0 := by
  have eq : box T S () = 0 := funext fun x => (empty.false x).elim
  rw [eq,zero_rank]

variable [∀ i, Fintype (X i)]

/-- The maximum is attained by a box with pairwise disjoint label sets,
even when a maximizing valid box initially has an empty side. -/
theorem testRank_complete : IsGreatest
    {n | ∃ S, DisjointSides label S ∧ Rect.rank (box T S ()) = n}
    (testRank (⊤ : SimpleGraph I).Adj label T) := by
  have best := testRank_greatest (⊤ : SimpleGraph I).Adj label T
  refine ⟨?_,?_⟩
  · obtain ⟨S,ok,eq⟩ := best.1
    rcases (validBox_iff label S).mp ok with empty | sep
    · let Z : ∀ i, Finset (X i) := fun _ => ∅
      have no : IsEmpty (∀ i, Z i) :=
        ⟨fun x => notMem_empty _ (x (Classical.arbitrary I)).property⟩
      exact ⟨Z,fun _ _ _ => by simp [Z],
        (rank_empty T Z no).trans ((rank_empty T S empty).symm.trans eq)⟩
    · exact ⟨S,sep,eq⟩
  · rintro _ ⟨S,sep,rfl⟩
    exact best.2 ⟨S,(validBox_iff label S).mpr (.inr sep),rfl⟩

/-- Outside the repeated-label tuples no change is permitted. -/
theorem completionRank_complete : IsLeast
    {n | ∃ W : (∀ i, X i) → F, (∀ x, W x ≠ T x → Repeated label x) ∧ Rect.rank W = n}
    (completionRank (⊤ : SimpleGraph I).Adj label T) := by
  have best := completionRank_least (⊤ : SimpleGraph I).Adj label T
  refine ⟨?_,?_⟩
  · obtain ⟨W,agree,eq⟩ := best.1
    exact ⟨W,fun x diff => by_contra fun h => diff (agree x ((valid_iff label x).mpr h)),eq⟩
  · rintro _ ⟨W,change,rfl⟩
    exact best.2 ⟨W,fun x ok => by_contra fun h => (valid_iff label x).mp ok (change x h),rfl⟩

/-- Equivalently one adds a tensor supported on the repeated-label tuples. -/
theorem completionRank_add : IsLeast
    {n | ∃ E : (∀ i, X i) → F, (∀ x, E x ≠ 0 → Repeated label x) ∧ Rect.rank (T + E) = n}
    (completionRank (⊤ : SimpleGraph I).Adj label T) := by
  have best := completionRank_complete label T
  refine ⟨?_,?_⟩
  · obtain ⟨W,change,eq⟩ := best.1
    refine ⟨W - T,fun x hx => change x (fun h => hx (by simp [h])),?_⟩
    rw [add_comm,sub_add_cancel,eq]
  · rintro _ ⟨E,supp,rfl⟩
    exact best.2 ⟨T + E,fun x hx => supp x (fun h => hx (by simp [h])),rfl⟩

/-- Disjoint and essential slice ranks, with both extrema attained. -/
theorem slice_log (hd : 2 ≤ Fintype.card I) (inj : ∀ i, Function.Injective (label i)) :
    let d := (Fintype.card I : ℝ)
    ∃ r k : ℕ,
      IsGreatest {n | ∃ S, DisjointSides label S ∧ Rect.rank (box T S ()) = n} r ∧
      IsLeast {n | ∃ E : (∀ i, X i) → F, (∀ x, E x ≠ 0 → Repeated label x) ∧
        Rect.rank (T + E) = n} k ∧
      r ≤ k ∧ (k : ℝ) ≤ 384*Real.exp 1*d^4*(Real.log d)^2*r :=
  ⟨_,_,testRank_complete label T,completionRank_add label T,
    testRank_le_completionRank (⊤ : SimpleGraph I).Adj label T,theorem32_log ⊤ hd label inj T⟩

end Extrema

open Block Block.Rectangular
variable [Fintype I]

private theorem orient (p : Pattern I) {A B : Finset I} (ne : A ≠ B)
    (parts : p.parts = {A,B}) (one : A.card = 1) :
    ∃ i, p.parts = {{i},univ.erase i} := by
  obtain ⟨i,rfl⟩ := card_eq_one.mp one
  have rest : B = univ.erase i := by
    ext j
    simp only [mem_erase,mem_univ,and_true]
    constructor
    · intro h e
      exact ne ((p.unique j).unique ⟨by simp [parts],mem_singleton.mpr e⟩ ⟨by simp [parts],h⟩)
    · intro diff
      obtain ⟨C,⟨hC,hj⟩,_⟩ := p.unique j
      rw [parts,mem_insert,mem_singleton] at hC
      rcases hC with rfl | rfl
      · exact (diff (mem_singleton.mp hj)).elim
      · exact hj
  exact ⟨i,by rw [parts,rest]⟩

/-- Either block can be the singleton: there is no designated first block. -/
theorem two_blocks (hd : Fintype.card I = 3) (p : Pattern I) (hp : p ∈ MonomialCover.ordinary I) :
    ∃ i, p.parts = {{i},univ.erase i} := by
  obtain ⟨A,B,ne,parts⟩ := card_eq_two.mp (show p.parts.card = 2 from hp)
  have ha : A ∈ p.parts := by simp [parts]
  have hb : B ∈ p.parts := by simp [parts]
  have sep : Disjoint A B := disjoint_left.mpr fun i hi hj =>
    ne ((p.unique i).unique ⟨ha,hi⟩ ⟨hb,hj⟩)
  have bound := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint sep,hd] at bound
  have a := card_pos.mpr (p.nonempty A ha)
  have b := card_pos.mpr (p.nonempty B hb)
  rcases (show A.card = 1 ∨ B.card = 1 by omega) with one | one
  · exact orient p ne parts one
  · exact orient p ne.symm (parts.trans (pair_comm A B)) one

theorem ordinary_nonempty (hd : Fintype.card I = 3) : (MonomialCover.ordinary I).Nonempty := by
  let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact MonomialCover.available

/-- Term-by-term equivalence at every length. `Realizes` uses actual
products of functions depending only on the respective variable subsets. -/
theorem ordinary_iff (hd : Fintype.card I = 3) (n : ℕ) :
    Admits (MonomialCover.ordinary I) T n ↔ Nonempty (Rect.Decomp T n) := by
  constructor
  · rintro ⟨p,ok,f,dep,eq⟩
    choose s shape using fun j => two_blocks hd (p j) (ok j)
    rcases isEmpty_or_nonempty (∀ i, X i) with empty | inhabited
    · exact ⟨⟨s,fun _ _ => 0,fun _ _ => 0,fun _ _ _ _ => rfl,fun x => (empty.false x).elim⟩⟩
    obtain ⟨x₀⟩ := inhabited
    choose b away term using fun j => extract_single (s j) (p j) (shape j) (f j) (dep j) x₀
    exact ⟨⟨s,fun j => singleGen (s j) (f j) x₀,b,away,
      fun x => (eq x).trans (sum_congr rfl fun j _ => term j x)⟩⟩
  · rintro ⟨D⟩
    let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    let U (j : Fin n) (x : ∀ i, X i) := D.factor j (x (D.slot j)) * D.rest j x
    have one (j : Fin n) : Admits (MonomialCover.ordinary I) (U j) 1 := by
      obtain ⟨i,ne⟩ := exists_ne (D.slot j)
      exact admits_slice _ (MonomialCover.singleton _ i ne.symm) (D.factor j) (D.rest j) (D.away j)
    have total : (fun x => ∑ j, U j x) = T := funext fun x => (D.eq_sum x).symm
    have h := admits_sum U one
    rw [total,Fintype.card_fin] at h
    exact h

variable [Nonempty I] [∀ i, Fintype (X i)]

theorem partitionRank_eq (hd : Fintype.card I = 3) :
    Block.Rectangular.rank (ordinary_nonempty hd) T = Rect.rank T := by
  apply le_antisymm
  · exact rank_le _ ((ordinary_iff T hd _).mpr (Rect.has_rank T).1)
  · exact (Rect.has_rank T).2 _ ((ordinary_iff T hd _).mp (ranked (ordinary_nonempty hd) T))

/-- The disjoint versus essential partition-rank consequence in order three. -/
theorem partition_log (hd : Fintype.card I = 3) (inj : ∀ i, Function.Injective (label i)) :
    ∃ r k : ℕ,
      IsGreatest {n | ∃ S, DisjointSides label S ∧
        Block.Rectangular.rank (ordinary_nonempty hd) (box T S ()) = n} r ∧
      IsLeast {n | ∃ E : (∀ i, X i) → F, (∀ x, E x ≠ 0 → Repeated label x) ∧
        Block.Rectangular.rank (ordinary_nonempty hd) (T + E) = n} k ∧
      r ≤ k ∧ (k : ℝ) ≤ 384*Real.exp 1*3^4*(Real.log 3)^2*r := by
  simp only [partitionRank_eq _ hd]
  have h := slice_log label T (by omega) inj
  simpa only [hd,Nat.cast_ofNat] using h

#check testRank_complete
#check completionRank_complete
#check completionRank_add
#check slice_log
#check ordinary_iff
#check partitionRank_eq
#check partition_log
#print axioms valid_iff
#print axioms validBox_iff
#print axioms testRank_complete
#print axioms completionRank_complete
#print axioms completionRank_add
#print axioms slice_log
#print axioms two_blocks
#print axioms ordinary_nonempty
#print axioms ordinary_iff
#print axioms partitionRank_eq
#print axioms partition_log
end SliceCore.TensorTransport.Power.Karam
