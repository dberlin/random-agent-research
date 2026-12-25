module

public import GridTestIndependence

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.GridTest
open Classical Finset Module FullPair.GridRanks

variable {n t q : ℕ} {K J : Type} [Field K] [Fintype J] [LinearOrder J]
  {G : System (univ : Finset (Fin 4)) (Fin n) K t} {e : Positions 4 n ≃ J}
  {f : Table (Fin 4) (Fin n) K}

/-- The mask may include the diagonal or omit it when breaking ties. -/
def region (σ : Equiv.Perm (Fin 4)) (q : ℕ) (R : Fin n → Fin n → Prop)
    (f : Table (Fin 4) (Fin n) K) : Table (Fin 4) (Fin n) K :=
  fun x => if q ≤ (x (σ 2)).val ∧ R (x (σ 2)) (x (σ 3)) then f x else 0

def flatten (σ : Equiv.Perm (Fin 4)) (g : Table (Fin 4) (Fin n) K) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) K :=
  Matrix.of fun p r => g (pt σ p.1 r.1 r.2 p.2)

theorem full_le (σ : Equiv.Perm (Fin 4)) (g : Table (Fin 4) (Fin n) K) :
    (fullCut g {σ 0,σ 3}).rank ≤ (flatten σ g).rank := by
  let u (p : Positions 4 n) := (p (σ 0),p (σ 3))
  let v (p : Positions 4 n) := (p (σ 1),p (σ 2))
  have eq : fullCut g {σ 0,σ 3} = (flatten σ g).submatrix u v := by
    ext x y
    apply congrArg g
    funext a
    obtain ⟨i,rfl⟩ := σ.surjective a
    simp only [u,v,pt_at,mem_insert,mem_singleton,Equiv.apply_eq_iff_eq]
    fin_cases i <;> simp
  rw [eq]
  exact Matrix.rank_submatrix_le ..

private abbrev Upper (q n : ℕ) := FullPair.GridRanks.High q (n+1)

private def letter (p : Upper q n) : Fin n :=
  ⟨p.val-1,by
    have h := mem_range.mp (mem_filter.mp p.property).1
    have g := (mem_filter.mp p.property).2
    omega⟩

private theorem high_letter (p : Upper q n) : q ≤ (letter p).val ∧ (letter p).val+1 = p.val := by
  have g := (mem_filter.mp p.property).2
  simp only [letter]
  omega

/-- The exceptional nonpivot need not have a downward closed enlargement.
Its high fibre costs a single row block, already allowed by `cut_rank`. -/
structure Near (P : Set (Positions 4 n)) (f : Table (Fin 4) (Fin n) K) (q : ℕ) : Prop where
  single : {x | f x ≠ 0 ∧ x ∉ P}.Subsingleton
  low : ∀ p, f p ≠ 0 → ∀ σ : Equiv.Perm (Fin 4),
    q ≤ (p (σ 2)).val → q ≤ (p (σ 3)).val → (p (σ 0)).val < q ∧ (p (σ 1)).val < q

private theorem rank_mask (hq : 0 < q) (size : t ≤ q) (fixed : ∀ j, (G.D j).card + 2 ≤ 4)
    (down : Joint.Down positionIndex (pivots G e)) (kill : KillsProper G f)
    (supp : Near (pivots G e) f q) (σ : Equiv.Perm (Fin 4))
    (R : Fin n → Fin n → Prop) (ord : ∀ i j, R i j → i ≤ j) (h : q ≤ n) :
    (flatten σ (region σ q R f)).rank ≤ 8*q*q + q := by
  let W := space G e σ h
  let B := fun c => Module.finBasis K (W c)
  let M := fun c z => (B c z).val
  have mem (c z) : M c z ∈ W c := (B c z).property
  have li (c) : LinearIndependent K (M c) := (B c).linearIndependent.map' (W c).subtype
    (Submodule.ker_subtype _)
  let u := fun r : Fin q × Fin n => (Fin.castLE h r.1,r.2)
  let v := fun r : Fin q × Upper q n => (Fin.castLE h r.1,letter r.2)
  let A := flatten σ (region σ q R f)
  have eval (a b i j : Fin n) : A (a,j) (b,i) = if q ≤ i.val ∧ R i j then
      f (pt σ a b i j) else 0 := by simp [A,flatten,region]
  have support (r s) (ne : A r s ≠ 0) : r ∈ Set.range u ∧ s ∈ Set.range v := by
    obtain ⟨a,j⟩ := r
    obtain ⟨b,i⟩ := s
    rw [eval] at ne
    split at ne
    · rename_i hi
      have low := supp.low _ ne σ
      simp only [pt_at] at low
      obtain ⟨ha,hb⟩ := low hi.1 (hi.1.trans (ord i j hi.2))
      let p : Upper q n := ⟨i.val+1,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_lt_succ i.isLt),
        Nat.lt_succ_of_le hi.1⟩⟩
      exact ⟨⟨(⟨_,ha⟩,j),rfl⟩,⟨(⟨_,hb⟩,p),rfl⟩⟩
    · exact (ne rfl).elim
  rw [rank_on_support A u v support]
  let special (d : Fin n) := ∃ x, (f x ≠ 0 ∧ x ∉ pivots G e) ∧ x (σ 3) = d
  have one : ∀ d d', special d → special d' → d = d' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    rw [supp.single hx hy]
  refine cut_rank hq _ (grid_down down σ q) ((grid_size size fixed down σ).trans size) M
    (fun c hc => supported hc _ (mem c)) (fun c _ => tested size fixed down _ (mem c) (li c))
    (n+1) _ special one ?_
  intro d clean p
  have good (x) (ne : f x ≠ 0) (eq : x (σ 3) = d) : x ∈ pivots G e := by
    by_contra miss
    exact clean ⟨x,⟨ne,miss⟩,eq⟩
  have high := high_letter p
  have span : ∀ m ∈ W p.val, m ∈ Submodule.span K (Set.range (M p.val)) := by
    intro m hm
    let z : W p.val := ⟨m,hm⟩
    have eq := congrArg (W p.val).subtype ((B p.val).sum_repr z)
    rw [map_sum] at eq
    change _ = m at eq
    rw [← eq]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  change (fun x y => A (Fin.castLE h x,d) (Fin.castLE h y,letter p)) ∈ _
  simp only [eval,high.1,true_and]
  by_cases rel : R (letter p) d
  · simp only [ite_eq_left rel]
    have hd := ord _ _ rel
    apply span
    refine ⟨slice_local size fixed down kill σ h high.1 (high.1.trans hd) good,?_⟩
    intro x y nz
    exact ⟨letter p,d,high.2.ge,
      high.2.ge.trans (Nat.succ_le_succ hd),good _ nz (by simp)⟩
  · simp only [ite_eq_right rel]
    exact Submodule.zero_mem _

/-- Theorem 16, one ordered high region of the actual `AD | BC` cut.
Only terms with a free axis are annihilated, so the pivot space can already
include a fully fixed target. The bound needs no width or local-pivot input. -/
theorem oriented_rank (hq : 0 < q) (size : t ≤ q) (fixed : ∀ j, (G.D j).card + 2 ≤ 4)
    (down : Joint.Down positionIndex (pivots G e)) (kill : KillsProper G f)
    (supp : Near (pivots G e) f q) (σ : Equiv.Perm (Fin 4))
    (R : Fin n → Fin n → Prop) (ord : ∀ i j, R i j → i ≤ j) :
    (fullCut (region σ q R f) {σ 0,σ 3}).rank ≤ 8*q*q + q := by
  apply (full_le σ _).trans
  by_cases h : q ≤ n
  · exact rank_mask hq size fixed down kill supp σ R ord h
  have zero : flatten σ (region σ q R f) = 0 := by
    ext r s
    simp [flatten,region,not_le.mpr (s.2.isLt.trans (not_le.mp h))]
  rw [zero,Matrix.rank_zero]
  exact Nat.zero_le _

#check oriented_rank
#print axioms oriented_rank
end SliceCore.Block.Joint.GridTest
