module
public import Spectral
@[expose] public section
namespace PartialComposition.Spectral
open Finset
open scoped Classical
noncomputable section
variable {Ω I : Type} [Fintype Ω] {g : Promise Ω} {s : Bool} {p q : V Ω} {r : ℕ}

def ball (g : Promise Ω) (s : Bool) := {p : V Ω | Supported g s p ∧ dot p p ≤ 1}

theorem compact (g : Promise Ω) (b : Bool) : IsCompact (ball g b) := by
  have h : IsClosed {p : V Ω | Supported g b p} := by
    rw [show {p : V Ω | Supported g b p}=⋂ z,⋂ (_ : g z≠some b),{p : V Ω | p z=0} by
      ext; simp [Supported]]
    exact isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_eq (continuous_apply _) continuous_const
  have t : Continuous (fun p : V Ω => dot p p) := by unfold dot; fun_prop
  have e : IsClosed (ball g b) := h.inter (isClosed_le t continuous_const)
  refine (isCompact_univ_pi (s:=fun _ : Ω => Set.Icc (-1:ℝ) 1) (fun _ => isCompact_Icc)).of_isClosed_subset e ?_
  intro p l z _
  have b := (single_le_sum (s:=univ) (f:=fun i => p i*p i) (fun _ _ => mul_self_nonneg _) (mem_univ z)).trans l.2
  exact ⟨by nlinarith,by nlinarith⟩

theorem scale_dot (p : V Ω) (c : ℝ) : dot (c • p) (c • p)=c^2*dot p p := by
  unfold dot; rw [mul_sum]; apply sum_congr rfl; intro i _; simp only [Pi.smul_apply,smul_eq_mul]; ring

omit [Fintype Ω] in
theorem scale_supp (c : ℝ) (l : Supported g s p) : Supported g s (c • p) := by
  intro z h; simp [l z h]

theorem half (l : Supported g s p) (h : dot p p ≤ 4) : ((1/2:ℝ) • p) ∈ ball g s :=
  ⟨scale_supp _ l,by rw [scale_dot]; linarith⟩

theorem aligned (l : p ∈ ball g s) (a : 0<dot q p) (b : ∀ w ∈ ball g s,dot q w ≤ dot q p) :
    dot p p=1 ∧ ∀ i,p i*q i = dot q p*(p i)^2 := by
  let u := fun i => if g i=some s then q i else 0
  have d : Supported g s u := fun i h => by simp [u,h]
  have z : dot u p=dot q p := by
    apply sum_congr rfl; intro i _; unfold u; split
    · rfl
    · rename_i h; rw [l.1 i h,mul_zero,mul_zero]
  have posU : 0 < dot u u := by
    by_contra! h
    have e : u=0 := by
      funext i
      have v := (single_le_sum (s:=univ) (f:=fun j => u j*u j) (fun _ _ => mul_self_nonneg _) (mem_univ i)).trans h
      change u i=0; nlinarith
    rw [e] at z; simp [dot] at z a; linarith
  let t := Real.sqrt (dot u u)
  have tp : 0<t := Real.sqrt_pos.mpr posU
  have sqt : t^2=dot u u := Real.sq_sqrt posU.le
  have h : t⁻¹ • u ∈ ball g s := by
    refine ⟨scale_supp _ d,?_⟩; rw [scale_dot,← sqt,inv_pow,inv_mul_cancel₀ (by positivity)]
  have e : dot q (t⁻¹ • u)=t := by
    calc
      _ = t⁻¹*dot u u := by
        unfold dot; rw [mul_sum]; apply sum_congr rfl; intro i _
        simp only [Pi.smul_apply,smul_eq_mul,u]; split <;> ring
      _ = _ := by rw [← sqt]; field_simp
  have g' := b _ h; rw [e] at g'
  let R := dot q p
  have r : dot u u ≤ R^2 := by rw [← sqt]; exact pow_le_pow_left₀ tp.le g' _
  let v := fun i => u i-R*p i
  have t1 : dot v v=dot u u-2*R*dot u p+R^2*dot p p := by
    unfold dot v; rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl; intro i _; ring
  rw [z] at t1
  have eq : dot v v≤0 := by
    change dot v v = dot u u-2*R*R+R^2*dot p p at t1
    linarith [mul_le_mul_of_nonneg_left l.2 (sq_nonneg R)]
  have eq' (i : Ω) : u i=R*p i := by
    have u' := (single_le_sum (s:=univ) (f:=fun i => v i*v i) (fun _ _ => mul_self_nonneg _) (mem_univ i)).trans eq
    unfold v at u'; nlinarith
  have k : dot u p=R*dot p p := by
    unfold dot; rw [mul_sum]; apply sum_congr rfl; intro i _; rw [eq',mul_assoc]
  constructor
  · rw [z] at k; exact mul_left_cancel₀ a.ne' (by rw [mul_one]; exact k.symm)
  · intro i; by_cases g' : g i=some s
    · have y := eq' i; simp only [u,ite_eq_left g'] at y; rw [y]; unfold R; ring
    · rw [l.1 i g']; ring

structure Pair (x : I → Ω → ℝ) (g : Promise Ω) (r : ℕ) where
  v : V Ω
  plus : V Ω
  minus : V Ω
  rate : ℝ
  bound : 5*r/128 ≤ rate
  left : Supported g true plus
  right : Supported g false minus
  unitL : dot plus plus=1
  unitR : dot minus minus=1
  eigenL : ∀ i,plus i*A x v r minus i=rate*(plus i)^2
  eigenR : ∀ i,minus i*A x v r plus i=rate*(minus i)^2

theorem pair [Fintype I] (B : Bits I Ω) (g : Promise Ω) (l : 0<r) (h : 3^12*(r-1)<degree B g) :
    Nonempty (Pair B.coord g r) := by
  obtain ⟨v,p,q,a,b,t,s⟩ := coupled r B g l h
  let f := fun z : V Ω × V Ω => dot (A B.coord v r z.1) z.2
  have c : Continuous f := by
    have d := (A B.coord v r).continuous_of_finiteDimensional
    unfold f dot; fun_prop
  have y := half a (by linarith [pos q])
  have z := half b (by linarith [pos p])
  obtain ⟨⟨u,w⟩,⟨g1,g2⟩,e⟩ := ((compact g true).prod (compact g false)).exists_isMaxOn
    ⟨(_, _),y,z⟩ c.continuousOn
  let L := bilin B.coord v r u w
  have d : 5*r/128 ≤ L := by
    have k : bilin B.coord v r ((1/2:ℝ) • p) ((1/2:ℝ) • q) ≤ L := e (show (_,_) ∈ _ from ⟨y,z⟩)
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at k; linarith
  have lp : 0<L := by
    have : (0:ℝ)<r := by exact_mod_cast l
    linarith
  have p1 : dot (A B.coord v r w) u=L := symmetric B.coord v r w u
  have p2 : dot (A B.coord v r u) w=L := rfl
  obtain ⟨u1,e1⟩ := aligned g1 (p1.symm ▸ lp : 0<dot (A B.coord v r w) u) (by
    intro m t; rw [p1]; exact (symmetric B.coord v r w m).le.trans (e (a:=(m,w)) ⟨t,g2⟩))
  obtain ⟨u2,e2⟩ := aligned g2 (p2.symm ▸ lp : 0<dot (A B.coord v r u) w) (fun m t => e (a:=(u,m)) ⟨g1,t⟩)
  rw [p1] at e1; rw [p2] at e2
  exact ⟨⟨v,u,w,L,d,g1.1,g2.1,u1,u2,e1,e2⟩⟩

#print axioms pair
end
end PartialComposition.Spectral
