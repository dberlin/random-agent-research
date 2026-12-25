module
public import CrossMask
public import CrossTurns
public import CrossNormal

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Cross
open Classical Finset Module Block Block.TensorBasis
variable {K I : Type} [Field K] [Fintype I] [LinearOrder I] {m n p q : ℕ}
  {S U : Submodule K (Grid m n p → K)}

private theorem low_sum {k : Fin p} (L : Grid m n p → K)
    (small : ∀ i j, L (i,j,k) ≠ 0 → i.val < k.val ∧ j.val < k.val)
    (P : Fin m → Fin n → K)
    (kill : (∑ t, L t * (P t.1 t.2.1 * if t.2.2 = k then 1 else 0)) = 0) :
    (∑ x : Low m k.val, ∑ y : Low n k.val, L (x.val,y.val,k) * P x.val y.val) = 0 := by
  rw [← Fintype.sum_prod_type' (fun (x : Low m k.val) (y : Low n k.val) =>
    L (x.val,y.val,k) * P x.val y.val)]
  refine Eq.trans ?_ kill
  apply Fintype.sum_of_injective (level k)
  · exact fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg (fun t => t.2.1) h))
  · rintro ⟨i,j,r⟩ h
    by_cases eq : r = k
    · subst r
      apply mul_eq_zero_of_left
      by_contra ne
      obtain ⟨a,b⟩ := small i j ne
      exact h ⟨(⟨i,a⟩,⟨j,b⟩),rfl⟩
    simp [eq]
  · intro i; simp [level]

private theorem band {a b c x y X Y Z : ℕ} (hx : X ≤ a+x) (hy : Y ≤ b+y)
    (px : 0 < x) (py : 0 < y) (hxq : a+b+c+x ≤ q) (hyq : a+b+c+y ≤ q)
    (bound : 27*(Z-2*q)^2 ≤ 4*(q+1-a-b-c-x-y)^3) :
    Band.Geometry.required 4 q (a+b+c) (Band.Geometry.pair a b c) X Y Z := by
  by_cases small : Z ≤ 2*q
  · exact .inl ⟨by omega,by omega,small⟩
  have le : a+b+c+x+y ≤ q+1 := by
    by_contra! gt
    rw [Nat.sub_eq_zero_of_le (show q+1-a-b-c-x ≤ y by omega)] at bound
    have pos : 0 < 27*(Z-2*q)^2 := by
      have : 0 < Z-2*q := by omega
      positivity
    omega
  refine .inr (.inl ⟨by omega,a+b+c+x+y,le,by omega,by omega,?_,?_⟩)
  · unfold Band.Geometry.pair; omega
  · rwa [show q+1-(a+b+c+x+y) = q+1-a-b-c-x-y by omega]

/-- Sharp arm bound on the actual quotient separator. -/
theorem high_axis [Infinite K] (H : Presentation S U q) (sub : S ≤ U) (best : Best U)
    (A : AxisCut H.X) (B : AxisCut H.Y) (C : AxisCut H.Z) (e : Grid A.size B.size C.size ≃ I)
    (order : Priority e) (down : IsLowerSet (Leads e (U.map (tripleMap A.out B.out C.out)))) :
    High H A B C e := by
  rintro L supp ann ⟨i,j,k⟩ ne hi hj X Y Z hx hy hz
  dsimp only at hi hj hx hy hz ne
  have budget := H.budget
  let O := tripleMap A.out B.out C.out
  let V := U.map O
  let J := univ.filter fun t : Fin A.size × Fin B.size => (t.1,t.2,k) ∈ Leads e V
  have mem (x y) : (x,y) ∈ J ↔ (x,y,k) ∈ Leads e V := by simp [J]
  have hit := (mem i j).mpr (supp _ ne)
  have lower : IsLowerSet (J : Set (Fin A.size × Fin B.size)) := by
    intro u v h hu
    exact (mem _ _).mpr (down (show (v.1,v.2,k) ≤ (u.1,u.2,k) from ⟨h.1,h.2,le_rfl⟩)
      ((mem _ _).mp hu))
  obtain ⟨P,Q,R,G,expand,xy,_,_⟩ := H.projected A B C
  have tr : Interpolates J P (fun l x r => Q l x (prefixLevel k r))
      (fun l y r => R l y (prefixLevel k r)) (fun l x y r => G l x y (prefixLevel k r)) := by
    intro f
    let ext (t : Grid A.size B.size C.size) := if ht : (t.1,t.2.1) ∈ J then
      if hr : t.2.2.val < k.val+1 then f ⟨_,ht⟩ ⟨_,hr⟩ else 0 else 0
    obtain ⟨_,⟨T,hT,rfl⟩,eq⟩ := interpolates V e (univ.filter fun t => t ∈ Leads e V)
      (by simp) ext
    obtain ⟨u,v,w,c,rep⟩ := expand T hT
    refine ⟨fun l r => u l (prefixLevel k r),v,w,c,?_⟩
    rintro ⟨⟨x,y⟩,ht⟩ r
    have hh := eq (x,y,prefixLevel k r) (mem_filter.mpr ⟨mem_univ _,down
      (show (x,y,prefixLevel k r) ≤ (x,y,k) from ⟨le_rfl,le_rfl,Nat.le_of_lt_succ r.isLt⟩)
      ((mem x y).mp ht)⟩)
    have lt : (prefixLevel k r).val < k.val+1 := r.isLt
    simp only [ext,dite_eq_left ht,dite_eq_left lt] at hh
    exact hh.trans (rep x y (prefixLevel k r))
  have pair := tr.pair (x := i) (y := j) (by omega) (by omega) (fun u v a b =>
    lower (show (u,v) ≤ (i,j) from ⟨a,b⟩) hit)
  have pi := (Nat.le_mul_of_pos_right (i.val+1) (Nat.succ_pos j.val)).trans pair
  have pj := (Nat.le_mul_of_pos_left (j.val+1) (Nat.succ_pos i.val)).trans pair
  by_cases tall : q < k.val+1
  swap
  · refine ⟨.inl ?_,.inl ⟨by omega,by omega,by omega⟩⟩
    have sum : X+Y+Z ≤ 2*q+1 := by nlinarith [Nat.zero_le (i.val*j.val)]
    unfold armBound
    rw [Nat.sub_eq_zero_of_le sum]
    simp
  have small := fun x y (h : (x,y) ∈ J) => low tr lower (by omega) h
  suffices charge : k.val+1 ≤ (H.h₁+H.h₂)*width J.card i.val j.val+H.g by
    obtain ⟨curve,edge⟩ := arm hit lower budget hx hy hz tall tr.volume charge
    exact ⟨.inl curve,band hx hy (by omega) (by omega) (by omega) (by omega) edge⟩
  let x : Low A.size k.val := ⟨i,(small i j hit).1⟩
  let y : Low B.size k.val := ⟨j,(small i j hit).2⟩
  let f := fun t : Low A.size k.val × Low B.size k.val => L (level k t)
  let w := width J.card i.val j.val
  apply height (masked k P) (fun l a r => Q l a.val (prefixLevel k r))
    (fun l b r => R l b.val (prefixLevel k r)) (fun l a b r => G l a.val b.val (prefixLevel k r))
    (clip x w) (clip y w) (fun a b => f (a,b))
  · apply detects order P _ mem lower x y hit
    intro l
    obtain ⟨T,hT,eq⟩ := xy l (fun r => if r = k then 1 else 0)
    exact ⟨T,sub hT,by simpa [mul_ite] using eq⟩
  · intro a b nz
    rcases (cover hit lower).2 _ ((mem _ _).mpr (supp _ nz)) with l|l
    · exact .inl (in_clip x a l)
    · exact .inr (in_clip y b l)
  · intro l
    obtain ⟨T,hT,eq⟩ := xy l (fun r => if r = k then 1 else 0)
    have kill := ann T hT
    rw [eq] at kill
    exact low_sum L (fun a b h => small a b ((mem _ _).mpr (supp _ h))) (P l) kill
  · obtain ⟨p,hp,op⟩ := lifts H sub best A B C order k f (fun _ h => supp _ h) ⟨(x,y),ne⟩
    refine ⟨p,hp,fun v hv => ?_⟩
    obtain ⟨W,nz,_,⟨T,hT,rfl⟩,eq⟩ := op v hv
    obtain ⟨u,s,t,c,rep⟩ := expand T hT
    rw [Fintype.sum_prod_type] at nz
    exact ⟨fun a b => W (a,b),nz,fun l r => u l (prefixLevel k r),fun l b => s l b.val,
      fun l a => t l a.val,c,fun a b r => (eq r (a,b)).trans (rep _ _ _)⟩

#check high_axis
#print axioms high_axis
end SliceCore.Corner.Cross
