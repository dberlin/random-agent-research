module

public import JointReorder

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m q M : ℕ} {X : Fin m → Type} [∀ a, Fintype (X a)] {K : Type} [Field K]
  {idx : ∀ a, X a → ℕ} {f : (∀ a, X a) → K}

def widths (m q M : ℕ) (i : Fin m) := width q M i.val

/-- Evidence is required only at genuine high splits of supported cells.
It concerns the whole upper table on these axes and contains no rank bounds. -/
def Tested (idx : ∀ a, X a → ℕ) (f : (∀ a, X a) → K) (q : ℕ) (T : Fin m → ℕ) : Prop :=
  ∀ c ∈ cells T idx f, ∀ d : Fin m, 0 < d.val → d.val+1 < m →
    (∀ j > d, ∀ u ∈ band T idx (Tuple.sort c j) (c (Tuple.sort c j)),
      T d < idx (Tuple.sort c j) u) →
    Nonempty (SliceTests idx f (firstAxes (Tuple.sort c) (d.val+1)) (T d) q)

/-- Derive the prefix recurrence from the original tensor and the local
tests. In particular no cell ranks, projected ranks or moves are supplied. -/
theorem table_grid {T : Fin m → ℕ} {k : ℕ} (hq : 0 < q) (hM : 0 < M)
    (pos : ∀ a u, 0 < idx a u) (inj : ∀ a, Function.Injective (idx a)) (count : m^m ≤ M)
    (mono : Monotone T) (agree : ∀ i : Fin m, i.val < k → T i = width q M i.val)
    (pack : Packed T idx f) (tests : Tested idx f q T) :
    Grid q M (fun i x y => i < k ∧ CutAt T idx f i x y) := by
  constructor
  · rintro x y ⟨hk,hm,c,hc,S,rfl,rfl⟩
    let g := cellPart T idx f c
    let σ := Tuple.sort c
    have zero (A) : sideRank g σ 0 A ≤ 1 := by
      simpa only [sideRank,firstAxes_zero,inter_empty] using fullCut_empty g
    have step : Move (Nat.sqrt q) (sideRank g σ 0 S) (sideRank g σ 0 Sᶜ)
        (sideRank g σ 1 S) (sideRank g σ 1 Sᶜ) :=
      cell_side_move ⟨0,hm⟩ S ((ordered_length mono pack hc pos inj _).trans_eq (agree _ hk))
    have low := zero S
    have high := zero Sᶜ
    have root := Nat.sqrt_pos.mpr hq
    have a := Nat.mul_le_mul_right (Nat.sqrt q) low
    have b := Nat.mul_le_mul_right (Nat.sqrt q) high
    rw [one_mul] at a b
    change min (sideRank g σ 1 S) (sideRank g σ 1 Sᶜ) ≤ 1 ∧
      max (sideRank g σ 1 S) (sideRank g σ 1 Sᶜ) ≤ Nat.sqrt q
    rcases step with ⟨l,r⟩ | ⟨l,r⟩ <;> omega
  · rintro i x y ⟨hk,hm,c,hc,S,rfl,rfl⟩
    exact ⟨_,_,⟨by omega,by omega,c,hc,S,rfl,rfl⟩,
      cell_side_move ⟨i+1,hm⟩ S ((ordered_length mono pack hc pos inj _).trans_eq (agree _ hk))⟩
  · rintro i x y ⟨hk,hm,c,hc,S,rfl,rfl⟩
    let d : Fin m := ⟨i+1,by omega⟩
    let e : Fin m := ⟨i+2,hm⟩
    have hd : T d = height q M i := agree d (by change i+1 < k; omega)
    have he : T e = height q M (i+1) := agree e hk
    rcases prefix_split mono pack hc (d:=d) (e:=e) rfl with low | ⟨_,high⟩
    · exact Or.inl ⟨_,_,⟨by omega,by omega,c,hc,S,rfl,rfl⟩,
        cell_side_move e S ((band_card_le pos inj (low e le_rfl)).trans_eq hd)⟩
    obtain ⟨witness⟩ := tests c hc d (Nat.succ_pos _) hm high
    have hp : 0 < T d := by
      rw [hd]
      have := limit_pos hq hM i
      unfold height
      positivity
    obtain ⟨w,U,charge,⟨r,proj,cap⟩,left,right⟩ :=
      upper_step mono pack pos inj count hc (i:=i) d.isLt S high hp witness
    obtain ⟨a,b,prev,pr⟩ := proj
    rw [← hd, ← he]
    refine Or.inr ⟨w,U,charge,⟨a,b,r,⟨by omega,prev⟩,pr,cap⟩,?_⟩
    rcases cell_side_move (f:=f) e S (ordered_length mono pack hc pos inj e) with
      ⟨same,step⟩ | ⟨same,step⟩
    · exact Or.inl ⟨same.trans_le left,step.trans (Nat.mul_le_mul_right _ right)⟩
    · exact Or.inr ⟨same.trans_le right,step.trans (Nat.mul_le_mul_right _ left)⟩

/-- Every flattening of this single table has the same uniform upper bound. -/
theorem table_cut_rank (hq : 0 < q) (hM : 0 < M) (hm : 0 < m)
    (pos : ∀ a u, 0 < idx a u) (inj : ∀ a, Function.Injective (idx a)) (count : m^m ≤ M)
    (pack : Packed (widths m q M) idx f) (tests : Tested idx f q (widths m q M))
    (P : Fin m → Prop) [DecidablePred P] :
    (cutMatrix P f).rank ≤ M * limit q M (m-1) := by
  let S := univ.filter P
  have grid := table_grid (T:=widths m q M) (k:=m) hq hM pos inj count
    (fun _ _ h => monotone_width hq hM h) (fun _ _ => rfl) pack tests
  refine physical_cut_rank hq hM grid pack count P ?_
  intro c hc
  dsimp only
  rw [← cell_rank, ← fullCut_rank]
  refine ⟨by omega,by omega,c,hc,S,?_,?_⟩ <;>
    simp only [sideRank,Nat.sub_add_cancel hm,firstAxes_all,inter_univ,fullCut_compl,S]

#check table_grid
#print axioms table_grid
#check table_cut_rank
#print axioms table_cut_rank
end SliceCore.Block.Joint
