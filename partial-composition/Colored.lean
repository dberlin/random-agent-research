module
public import Shuffle
@[expose] public section
namespace PartialComposition.Secret
open Finset

/-- `used` filters the finite enumeration of candidate conjunctions. Each kept
conjunction reads the positive literals listed by `key`. -/
structure Family (I L W : Type) where
  used : W → Bool
  color : W → Bool
  key : W → L → I

variable {I L W R A K T : Type}
namespace Family
variable (F : Family I L W)

def Hits (x : Cube I) (w : W) := F.used w=true ∧ ∀ j,x (F.key w j)=true

def Unique (x : Cube I) (b : Bool) := ∃ w,F.Hits x w ∧ F.color w=b ∧ ∀ v,F.Hits x v → v=w

open scoped Classical in
noncomputable def promise : Promise (Cube I) := fun x =>
  if t : ∃ b,F.Unique x b then some t.choose else none

theorem legal {x : Cube I} {b : Bool} : F.promise x=some b ↔ F.Unique x b := by
  unfold promise; split
  · rename_i h; rw [Option.some.injEq]; constructor
    · exact fun e => e ▸ h.choose_spec
    · rintro ⟨v,a,t,_⟩; obtain ⟨w,_,s,u⟩ := h.choose_spec
      rw [← t,u v a,s]
  · rename_i h; exact ⟨by simp,fun l => (h ⟨_,l⟩).elim⟩

variable [Fintype L] [Fintype W]

noncomputable def signed (x : Cube I) : ℝ :=
  ∑ w,if F.used w then sgn (F.color w)*(∏ j,if x (F.key w j) then (1:ℝ) else 0) else 0

theorem exact_degree : Deg (ordinary I).coord (Fintype.card L) F.signed ∧
    ∀ x b,F.promise x=some b → F.signed x=sgn b := by
  classical
  constructor
  · apply Deg.sum; intro w _; by_cases a : F.used w=true
    · simp only [ite_eq_left a]; apply Deg.smul; apply Deg.prod; intro j _
      convert (Deg.constant (d:=1) (1/2)).add ((Deg.var (x:=(ordinary I).coord) (F.key w j)).smul (1/2)) using 1
      funext x; change _=_+_*sgn (x (F.key w j)); cases x (F.key w j) <;> norm_num [sgn]
    · simp only [ite_eq_right a]; exact Deg.constant _
  · intro x b t; obtain ⟨w,⟨a,h⟩,r,k⟩ := F.legal.mp t
    unfold signed; rw [sum_eq_single w]
    · simp [a,h,r]
    · intro v _ l; split
      · rename_i u
        obtain ⟨j,d⟩ := not_forall.mp (fun q => l (k v ⟨u,q⟩))
        rw [prod_eq_zero (mem_univ j) (ite_eq_right d),mul_zero]
      · rfl
    · simp

variable [Fintype I]

def Hard (θ d : ℕ) (m : ℝ) := ∀ e (p : Cube I → ℝ),Deg (ordinary I).coord e p →
  (∀ x,weight x≤θ → |p x|≤1) →
  (∀ x,weight x≤θ → ∀ b,F.Unique x b → m≤sgn b*p x) → d≤e

omit [Fintype L] [Fintype W] in
theorem full {d θ : ℕ} (h : F.Hard θ d (1/3)) : d≤bdeg F.promise := by
  classical
  obtain ⟨p,t,b,l⟩ := optimal (ordinary I) F.promise
  exact h _ p t (fun x _ => b x) (fun x _ s e => l _ _ (F.legal.mpr e))

def remap {J : Type} (u : I → J) : Family J L W := ⟨F.used,F.color,fun w j => u (F.key w j)⟩

omit [Fintype W] [Fintype L] in
theorem remap_hard {J : Type} [Fintype J] {d θ θ' : ℕ} {m : ℝ} (h : F.Hard θ d m)
    (u : I ↪ J) (l : θ≤θ') : (F.remap u).Hard θ' d m := by
  classical
  let f := fun (x : Cube I) j => if e : ∃ i,u i=j then x e.choose else false
  have e (x : Cube I) (i) : f x (u i)=x i := by
    have k : ∃ y,u y=u i := ⟨i,rfl⟩; rw [show f x (u i)=_ from dite_eq_left k,u.injective k.choose_spec]
  have w (x) : weight (f x)=weight x := by
    symm; exact Fintype.sum_of_injective u u.injective _ _ (fun j t => by simp [f,show ¬∃ i,u i=j from t])
      (fun i => by rw [e])
  intro a p t b v
  have r : ∀ j,Deg (ordinary I).coord 1 (fun x => (ordinary J).coord j (f x)) := by
    intro j; by_cases g : ∃ i,u i=j
    · obtain ⟨i,rfl⟩ := g; simp only [Bits.coord,ordinary,bit,id_eq,e]; exact Deg.var (x:=(ordinary I).coord) i
    · simp only [Bits.coord,ordinary,bit,id_eq,f,dite_eq_right g]; exact Deg.constant _
  have y := t.subst f r; rw [mul_one] at y
  apply h _ _ y (fun x g => b _ ((w x).le.trans (g.trans l)))
  intro x g s z; apply v _ ((w x).le.trans (g.trans l)) _
  simpa only [Unique,Hits,remap,e] using z

abbrev Witness (L W R K T A : Type) := W × (L → R) × (L → K → T → A)
abbrev Bits (R K T A : Type) := (R × K) × T × A

variable {S : Type} [Fintype K] [DecidableEq S]

def expand (R : Type) (decode : (T → A) → S) (w : Option I → K → S) :
    Family (Bits R K T A) (L × K × T) (Witness L W R K T A) where
  used z := F.used z.1 && decide (∀ l k,decode (z.2.2 l k)=w (some (F.key z.1 l)) k)
  color z := F.color z.1
  key z i := ((z.2.1 i.1,i.2.1),i.2.2,z.2.2 i.1 i.2.1 i.2.2)

omit [Fintype W] [Fintype I] in
theorem expand_unique {x : Cube I} {y : R → Option I} {b : Bool} {w : Option I → K → S}
    (decode : (T → A) → S) (inj : Function.Injective w) (c : Codes x y) (g : F.Unique x b)
    (a : R × K → T → A) (u : ∀ i,decode (a i)=w (y i.1) i.2) :
    (F.expand R decode w).Unique (joint fun i => single (a i)) b := by
  obtain ⟨v,⟨q,h⟩,r,l⟩ := g
  choose p e using fun j => (c.1 _).mpr (h j)
  let m : Witness L W R K T A := (v,p,fun j k => a (p j,k))
  refine ⟨m,⟨?_,?_⟩,r,?_⟩
  · simp [m,expand,q,u,e]
  · intro i; simp [m,expand,joint,single]
  · rintro ⟨z,s,t⟩ ⟨d,f⟩
    simp only [expand,Bool.and_eq_true,decide_eq_true_eq] at d
    have k (i j) : t i j=a (s i,j) := by
      funext h; exact @of_decide_eq_true _ (Classical.propDecidable _) (f (i,j,h))
    have n (i) : y (s i)=some (F.key z i) := by
      apply inj; funext j; rw [← d.2 i j,k]; exact (u (s i,j)).symm
    have zv := l z ⟨d.1,fun i => (c.1 _).mp ⟨_,n i⟩⟩; subst z
    have sp : s=p := funext fun i => c.2 _ _ _ (n i) (e i)
    subst s; exact congrArg (fun t => (v,p,t)) (funext fun i => funext fun j => k i j)

#print axioms expand_unique
#print axioms exact_degree
end Family
end PartialComposition.Secret
