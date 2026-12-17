module
public import UpperComposition
public import Mathlib.Analysis.Normed.Module.HahnBanach
@[expose] public section
namespace PartialComposition
open Finset Round
open scoped Classical
noncomputable section
variable {Ω I : Type} {d : ℕ}

def space (x : I → Ω → ℝ) (d : ℕ) : Submodule ℝ (Ω → ℝ) where
  carrier := {p | Deg x d p}
  add_mem' a b := Deg.add a b
  smul_mem' c _ h := Deg.smul c h
  zero_mem' := Deg.constant 0

def label (g : Promise Ω) (z : Ω) : ℝ := (g z).elim 0 sgn

theorem signs (g : Promise Ω) (z : Ω) : label g z=0 ∨ label g z=1 ∨ label g z= -1 := by
  unfold label; cases g z with
  | none => simp
  | some b => cases b <;> simp [sgn]

theorem boost {t : ℝ} (a : 1/32≤t) (b : t≤1) : 1/3 ≤ iter 12 t := by
  have p : 0≤t := by linarith
  have q (k : ℕ) : 1/3 ≤ iter k t ∨ (4/3:ℝ)^k*t ≤ iter k t := by
    induction k with
    | zero => right; simp [iter]
    | succ k ih =>
      rw [iter,pow_succ]; have b := bounded p b k; have s := step (p.trans b.1) b.2
      by_cases e : 1/3 ≤ iter k t
      · exact Or.inl (e.trans s.1)
      · right; have l := ih.resolve_left e; unfold cubic
        nlinarith [mul_nonneg (show 0≤1/3-(iter k t)^2 by nlinarith) (p.trans b.1)]
  rcases q 12 with h|h <;> linarith

namespace Witness
variable [Fintype Ω] [Fintype I]

def box (g : Promise Ω) := {p : Ω → ℝ | ∀ z, |p z|<1 ∧ (label g z=0 ∨ 1/32<label g z*p z)}

omit [Fintype Ω] in
theorem convex (g : Promise Ω) : Convex ℝ (box g) := by
  intro p hp q hq a b ha hb e z
  have l {x y c : ℝ} (u : x<c) (v : y<c) : a*x+b*y<c := by
    rcases lt_or_eq_of_le ha with h|h
    · linarith [mul_lt_mul_of_pos_left u h,mul_le_mul_of_nonneg_left v.le hb,congrArg (·*c) e]
    · subst a; simp at e; subst b; simpa
  have s := abs_lt.mp (hp z).1; have r := abs_lt.mp (hq z).1
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; constructor
  · rw [abs_lt]; exact ⟨by linarith [l (show -p z<1 by linarith) (show -q z<1 by linarith)],l s.2 r.2⟩
  · by_cases h : label g z=0
    · exact Or.inl h
    have u := (hp z).2.resolve_left h; have v := (hq z).2.resolve_left h
    right; linarith [l (show -(label g z*p z)< -(1/32) by linarith) (show -(label g z*q z)< -(1/32) by linarith)]

theorem isOpen (g : Promise Ω) : IsOpen (box g) := by
  rw [show box g=⋂ z,{p : Ω → ℝ | |p z|<1 ∧ (label g z=0 ∨ 1/32<label g z*p z)} by ext; simp [box]]
  apply isOpen_iInter_of_finite; intro z; by_cases h : label g z=0
  · simp only [h,true_or,and_true]; exact isOpen_lt (continuous_apply z).abs continuous_const
  · simp only [h,false_or]
    exact (isOpen_lt (continuous_apply z).abs continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.mul (continuous_apply z)))

theorem disjoint (B : Bits I Ω) (g : Promise Ω) (l : 3^12*d<degree B g) :
    Disjoint (box g) (space B.coord d : Set (Ω → ℝ)) := by
  rw [Set.disjoint_left]; intro p h b
  apply l.not_ge; apply minimum (p:=fun z => iter 12 (p z))
  refine ⟨iter_deg b 12,fun z => preserves (h z).1.le _,?_⟩
  intro z w a
  have t := (h z).2; rw [label,a,Option.elim_some] at t
  have u := abs_lt.mp (h z).1
  cases w <;> simp only [sgn,Bool.false_eq_true,ite_true,ite_false,one_mul,neg_one_mul] at t ⊢
  · rw [← odd]; apply boost <;> rcases t with r|r <;> linarith
  · apply boost <;> rcases t with r|r <;> linarith

theorem separate (B : Bits I Ω) (g : Promise Ω) (l : 3^12*d<degree B g) :
    ∃ ψ : Ω → ℝ,(∀ p,Deg B.coord d p → ∑ z, ψ z * p z=0) ∧
      ∀ p ∈ box g,0 < ∑ z, ψ z * p z := by
  obtain ⟨L,a,u,v⟩ := geometric_hahn_banach_open (convex g) (isOpen g) (space B.coord d).convex (disjoint B g l)
  have b := v 0 (space B.coord d).zero_mem; rw [map_zero] at b
  let ψ := fun z : Ω => -L (Pi.single z 1)
  have val (p : Ω → ℝ) : ∑ z,ψ z*p z= -L p := by
    have q : (∑ z,p z • Pi.single z (1:ℝ))=p := by
      funext t; simp [Finset.sum_apply,Pi.single_apply]
    conv_rhs => rw [← q]
    simp [ψ,map_sum,mul_comm,Finset.sum_neg_distrib]
  refine ⟨ψ,fun p h => ?_,fun p h => by rw [val]; linarith [u p h]⟩
  rw [val,neg_eq_zero]
  by_contra r
  have q := v (((a-1)/L p) • p) ((space B.coord d).smul_mem _ h)
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ r] at q; linarith

def test (y t : ℝ) := if 0<t*y then y/16 else if t=0 then y/2 else if 0<t then -1/2 else 1/2

theorem legal {y t : ℝ} (h : y=0 ∨ y=1 ∨ y= -1) :
    |test y t|<1 ∧ (y=0 ∨ 1/32<y*test y t) := by
  rcases h with rfl|rfl|rfl <;> unfold test <;> split_ifs <;> norm_num <;> grind

def good (y t : ℝ) := if 0<t*y then |t| else 0

theorem estimate {y t : ℝ} (h : y=0 ∨ y=1 ∨ y= -1) :
    t*test y t=good y t/16-|good y t*y-t|/2 := by
  rcases h with rfl|rfl|rfl <;> unfold test good <;> split_ifs <;> rcases le_total 0 t with p|p <;>
    simp_all only [abs_of_nonneg,abs_of_nonpos,mul_zero,zero_mul,zero_sub,abs_neg,mul_one,mul_neg,
      sub_self,abs_zero,neg_zero,neg_neg,not_true_eq_false] <;> linarith

theorem signed (B : Bits I Ω) (g : Promise Ω) (l : 3^12*d<degree B g) :
    ∃ μ ψ : Ω → ℝ,(∀ z,0≤μ z) ∧ ∑ z,μ z=1 ∧ (∀ z,label g z=0 → μ z=0) ∧
      ∑ z,|μ z*label g z-ψ z| ≤ 1/8 ∧ ∀ p,Deg B.coord d p → ∑ z,ψ z*p z=0 := by
  obtain ⟨ψ,t,a⟩ := separate B g l
  let w := fun z => good (label g z) (ψ z)
  let m := ∑ z,w z
  have e := a (fun z => test (label g z) (ψ z)) (fun z => legal (signs g z))
  have q : 0 < m/16-(∑ z,|w z*label g z-ψ z|)/2 := by
    simpa only [estimate (signs g _),sum_sub_distrib,← sum_div,w,m] using e
  have h : 0<m := by linarith [show 0≤∑ z,|w z*label g z-ψ z| from sum_nonneg fun _ _ => abs_nonneg _]
  refine ⟨fun z => w z/m,fun z => ψ z/m,fun z => div_nonneg ?_ h.le,?_,?_,?_,?_⟩
  · unfold w good; split; exact abs_nonneg _; exact le_rfl
  · rw [← sum_div,div_self h.ne']
  · intro z b; simp [w,good,b]
  · simp only [div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos h,← sum_div]; rw [div_le_iff₀ h]; linarith
  · intro p b; simp only [div_mul_eq_mul_div,← sum_div,t p b,zero_div]

#print axioms signed
end Witness
end
end PartialComposition
