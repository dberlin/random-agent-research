module

public import Windows

@[expose] public section
namespace MonoidRestrictions.Physical
open Finset RankScale

variable {I : Type} {R : ℕ}

/-- Two sites cannot share a child even after filling between hits and
adding one child at each end. -/
def Geometry (hit : I → ℕ → Prop) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → ∀ ⦃p q u v⦄, hit i p → hit i q → p ≤ q → hit j u → hit j v → u ≤ v →
    Disjoint (Set.Icc (p-1) (q+1)) (Set.Icc (u-1) (v+1))

/-- Take the first occupied child, then remove its owner everywhere.
Every remaining left flank must lie strictly past this owner's right flank. -/
private theorem layout_on (S : Finset I) (hit : I → ℕ → Prop)
    (support : ∀ i p, hit i p → i ∈ S)
    (inside : ∀ i p, hit i p → 0 < p ∧ p+1 < R) (sep : Geometry hit) :
    ∃ l, Layout R hit l := by
  classical
  induction S using Finset.strongInductionOn generalizing hit with
  | _ S ih =>
    by_cases active : ∃ p, ∃ i, hit i p
    case neg =>
      exact ⟨[], by simp, by simp, by simp, by simp,
        fun i p h => False.elim (active ⟨p,i,h⟩)⟩
    let p := Nat.find active
    obtain ⟨i,hp⟩ : ∃ i, hit i p := Nat.find_spec active
    have first (j u) (h : hit j u) : p ≤ u := Nat.find_min' active ⟨j,h⟩
    let A := (range R).filter (hit i)
    have mem (u) (h : hit i u) : u ∈ A :=
      mem_filter.mpr ⟨mem_range.mpr (by have := inside i u h; omega),h⟩
    have ne : A.Nonempty := ⟨p,mem p hp⟩
    let q := A.max' ne
    have hq : hit i q := (mem_filter.mp (A.max'_mem ne)).2
    have last (u) (h : hit i u) : u ≤ q := le_max' _ _ (mem u h)
    have pq := last p hp
    have pos := (inside i p hp).1
    have upper := (inside i q hq).2
    obtain ⟨l,hl⟩ := ih (S.erase i) (erase_ssubset (support i p hp))
      (fun j u => j ≠ i ∧ hit j u)
      (fun j u h => mem_erase.mpr ⟨h.1,support j u h.2⟩)
      (fun j u h => inside j u h.2)
      (fun _ _ h _ _ _ _ x y xy z w zw => sep h x.2 y.2 xy z.2 w.2 zw)
    let z : Window I := ⟨i,p-1,q+1⟩
    refine ⟨z :: l, List.pairwise_cons.mpr ⟨?_,hl.sorted⟩,
      List.nodup_cons.mpr ⟨?_,hl.distinct⟩, ?_, ?_, ?_⟩
    · intro w hw
      change q+1 < w.lo
      obtain ⟨diff,hw₁⟩ := (hl.ends w hw).1
      have le := first _ _ hw₁
      have dis := sep diff.symm hp hq pq hw₁ hw₁ le_rfl
      by_contra! bad
      have overlap : w.lo ∈ Set.Icc (p-1) (q+1) := ⟨by omega, bad⟩
      exact Set.disjoint_left.mp dis overlap ⟨by omega, by omega⟩
    · intro hi
      obtain ⟨w,hw,eq⟩ := List.mem_map.mp hi
      exact (hl.ends w hw).1.1 eq
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · change p-1+1 < q+1 ∧ q+1 < R
        omega
      · exact hl.bounds w hw
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · change hit i (p-1+1) ∧ hit i (q+1-1)
        rw [Nat.sub_add_cancel pos, Nat.add_sub_cancel]
        exact ⟨hp,hq⟩
      · exact ⟨(hl.ends w hw).1.2,(hl.ends w hw).2.2⟩
    · intro j u hu
      by_cases eq : j = i
      · subst j
        refine ⟨z,List.mem_cons_self,rfl,?_⟩
        change p-1 < u ∧ u < q+1
        have := first i u hu
        have := last u hu
        omega
      · obtain ⟨w,hw,h⟩ := hl.covers j u ⟨eq,hu⟩
        exact ⟨w,List.mem_cons_of_mem _ hw,h⟩

theorem exists_layout [Fintype I] {hit : I → ℕ → Prop}
    (inside : ∀ i p, hit i p → 0 < p ∧ p+1 < R) (sep : Geometry hit) :
    ∃ l, Layout R hit l :=
  layout_on univ hit (fun i _ _ => mem_univ i) inside sep

/-- Selected addresses in child `p` of the parent starting at `a`. -/
def locHit (S : Finset I) (loc : I → Finset ℕ) (a D R : ℕ) (i : I) (p : ℕ) : Prop :=
  i ∈ S ∧ p < R ∧ ∃ x ∈ loc i, a + p*D ≤ x ∧ x < a + (p+1)*D

variable {S : Finset I} {loc : I → Finset ℕ} {a D : ℕ}

/-- The start address of each child in the expanded interval belongs to
this site's padded span. This also handles two reads in the same child. -/
private theorem child_start_mem (hd : 0 < D) {i : I} {p q k : ℕ}
    (hp : locHit S loc a D R i p) (hq : locHit S loc a D R i q)
    (hk : k ∈ Set.Icc (p-1) (q+1)) : a + k*D ∈ padded (loc i) D (R*D) := by
  obtain ⟨_,pr,x,hx,xl,xr⟩ := hp
  obtain ⟨_,qr,y,hy,yl,yr⟩ := hq
  obtain ⟨pk,kq⟩ := hk
  have xp : (p+1)*D ≤ R*D := Nat.mul_le_mul_right D pr
  have yq : (q+1)*D ≤ R*D := Nat.mul_le_mul_right D qr
  have left := Nat.mul_le_mul_right D (show p+1 ≤ k+2 by omega)
  have right := Nat.mul_lt_mul_of_pos_right (show k < q+2 by omega) hd
  rw [Nat.add_mul k 2 D] at left
  rw [Nat.add_mul q 2 D] at right
  rcases le_total x y with xy | yx
  · exact ⟨x,hx,y,hy,xy,by omega,by omega,by omega⟩
  · exact ⟨y,hy,x,hx,yx,by omega,by omega,by omega⟩

theorem locHit_geometry (hd : 0 < D)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      Disjoint (padded (loc i) D (R*D)) (padded (loc j) D (R*D))) :
    Geometry (locHit S loc a D R) := by
  intro i j ne p q u v hp hq _ hu hv _
  apply Set.disjoint_left.mpr
  intro k hk hk'
  exact Set.disjoint_left.mp (sep i hp.1 j hu.1 ne)
    (child_start_mem hd hp hq hk) (child_start_mem hd hu hv hk')

theorem locHit_layout (hd : 0 < D)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      Disjoint (padded (loc i) D (R*D)) (padded (loc j) D (R*D)))
    (inside : ∀ i p, locHit S loc a D R i p → 0 < p ∧ p+1 < R) :
    ∃ l, Layout R (locHit S loc a D R) l :=
  layout_on S _ (fun _ _ h => h.1) inside (locHit_geometry hd sep)

end MonoidRestrictions.Physical
