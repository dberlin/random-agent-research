module
public import LinkedFirstBase
public import LinkedFirstKernel
public import LinkedFirstGuard
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Linked.First
open Classical Finset PrimaryBuild
variable {O F : Type} [Field F] {k : ℕ}

abbrev cost (k : ℕ) := (4*t k - 1) + (2*t k + 1) + 1 + t k
abbrev Slots (k : ℕ) := Fin (cost k) ⊕ Extra k

theorem costs (hk : 2 ≤ k) : cost k = 7*t k+1 ∧ Fintype.card (Slots k) = 10*t k+6 := by
  have kt : 0 < t k := Nat.mul_pos (by omega) (by omega)
  simp only [cost,Slots,Extra,B,Fintype.card_sum,Fintype.card_fin]
  omega

section Core
-- Use the same equality as the abstract link on its active sets.
local instance (priority := high) : DecidableEq Axis := fun _ _ => propDecidable _

private theorem triple : ({c,y,x} : Finset Axis) = A := by
  ext i; simp only [A,mem_insert,mem_singleton]

private theorem full : insert d A = univ.erase o := by
  ext i; rcases i with _|⟨_|_,_|_⟩ <;> simp [A,x,y,c,d,o]

variable [NeZero (t k+k)] [NeZero (t k)]

/-- Intrinsic first link with the indicated rank-t axis, actual basis rows,
zero extensions and a specific normal vector replacing the full-prefix link. -/
theorem core (F : Type) [Field F] (hk : 2 ≤ k) (j : O) :
    ∃ (L : Fin (cost k) → Cut Axis) (R : BasisRow k → (∀ i, Left k i) → F),
      (∀ i, o ∉ (L i).fixed) ∧ (∀ p, point A F p ∈ Submodule.span F (Set.range R)) ∧
      PrimaryOn (univ.erase o) F L (rows A R (left j) letter) ∧
      LinkedOn A R (left j) (right j) letter L := by
  obtain ⟨l,R,el,old,span⟩ := base (Y := Left k) (a := x) (b := y) (c := c) F
    (by simp [x,y]) (by simp [x,c]) (by simp [y,c]) hk
    (Fintype.card_fin _) (Fintype.card_fin _) (Fintype.card_fin _)
  obtain ⟨b,eb,aux⟩ := pencil (Z := Right k) (a := x) (b := y) (c := c) F
    (by simp [x,y]) (by simp [x,c]) (by simp [y,c]) (NeZero.pos (t k))
    (Fintype.card_fin _) (Fintype.card_fin _) (Fintype.card_fin _)
  rw [triple] at el old span eb aux
  have ne : A.Nonempty := ⟨c,by simp [A]⟩
  have hd : d ∉ A := by simp [A,x,y,c,d]
  have sub : ({c} : Finset Axis) ⊆ A := by simp [A]
  have fresh : ∃ i, i ∉ insert d A := ⟨o,by simp [full]⟩
  obtain ⟨sys,linked⟩ := step (t := t k) old aux el eb ne hd sub fresh (NeZero.pos (t k))
    (left j) (right j) (left_inj j) (right_inj j) (sep j) (same j) letter
  have early := Primary.stepCuts_early el eb (t k) ne hd sub fresh
  rw [full] at sys early
  exact ⟨_,R,fun i hi => (mem_erase.mp (early i hi)).1 rfl,span,sys,linked⟩

end Core

/-- All marked equations and both realizations of the same list. In the
second realization no slot other than the XYZ link changes. -/
def Witness (L : Lab k) (j : O) (R : P k → (∀ i, Space k O i) → F) (cuts : Slots k → Cut Axis) :=
  ∀ s, ∃ (g h : Slots k → (∀ i, Space k O i) → F) (φ : ((∀ i, Space k O i) → F) →ₗ[F] F),
    Fixed cuts g ∧ (∀ p, p ≠ s → Gen cuts g (R p)) ∧
    (∀ p r, Gen cuts g (point (univ.erase o) F (L.mark j p r))) ∧ ¬ Gen cuts g (R s) ∧
    φ (R s) = 1 ∧ (∀ u, Free cuts u → φ (eval g u) = 0) ∧
    (∀ f ∈ Submodule.span F (Set.range R), Gen cuts g f ↔ φ f = 0) ∧
    Fixed cuts h ∧ (∀ p, Gen cuts h (R p)) ∧
    (∀ p r, Gen cuts h (point (univ.erase o) F (L.mark j p r))) ∧
    ∃ i, (cuts i).fixed = A ∧ ∀ l, l ≠ i → h l = g l

variable [NeZero (t k+k)]

theorem system (F : Type) [Field F] (hk : 2 ≤ k) (L : Lab k) (j : O) :
    ∃ (cuts : Slots k → Cut Axis) (R : P k → (∀ i, Space k O i) → F),
      (∀ i, o ∉ (cuts i).fixed) ∧ (∀ p, Dep (univ.erase o) (R p)) ∧
      (L.guard j).Rich R ∧ (∀ p q, ¬ (L.guard j).good (q x,q y) → R p q = 0) ∧
      Witness L j R cuts := by
  let : NeZero (t k) := ⟨(Nat.mul_pos (by omega : 0 < k) (by omega : 0 < k)).ne'⟩
  obtain ⟨cuts,R,early,span,dep,linked⟩ := core F hk j
  let M := Sum.elim cuts (extra (k := k))
  let v := marker (k := k) F j
  refine ⟨M,rows A R (left j) letter,?_,?_,rich j L span,supported j L,?_⟩
  · rintro (i|i)
    · exact early i
    · exact fun h => (mem_erase.mp (extra_early i h)).1 rfl
  · intro p u w h
    exact dep.1 p u w (fun i hi => h i (by simpa only [mem_erase,mem_univ] using hi))
  · intro s
    obtain ⟨g,h,φ,dg,other,kill,one,zero,dh,all,i,normal,hi,_,_,same'⟩ := linked s
    have killed (u) (du : Free M u) : φ (eval (Sum.elim g v) u) = 0 := by
      rw [eval_split,map_add,kill _ (fun k => du (.inl k)),zero_add]
      apply zero
      · funext y
        simp [restrictAt,eval,v,off_left]
      · funext y
        simp [restrictAt,eval,v,off_right]
    have fixed' (f) (df : Fixed cuts f) : Fixed M (Sum.elim f v) := by
      rintro (i|i)
      · exact df i
      · exact fixed j i
    have gen := fun p ne => (other p ne).left (extra (k := k)) v
    refine ⟨Sum.elim g v,Sum.elim h v,φ,fixed' g dg,gen,fun p r => (cover j L p r).right cuts g,
      ?_,one,killed,fun _ hf => exact_on_span gen killed one hf,fixed' h dh,
      fun p => (all p).left extra v,fun p r => (cover j L p r).right cuts h,.inl i,hi,?_⟩
    · rintro ⟨u,du,eq⟩
      rw [eq,killed _ du] at one; exact zero_ne_one one
    · rintro (l|l) ne
      · exact same' l (fun h => ne (congrArg Sum.inl h))
      · rfl

#check costs
#print axioms costs
#check core
#print axioms core
#check system
#print axioms system
end SliceCore.Block.Joint.TwoList.Linked.First
