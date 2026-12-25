module

public import LevelMatchBudget

@[expose] public section
noncomputable section
namespace SliceCore.LevelMatch
open Finset Classical

variable {r L v n : ℕ}

def baseRow : Cell v n → Box v
  | .inl x => univ.erase x
  | .inr _ => univ

def posRow : Cell v n → ℕ → Box n
  | .inl _, _ => ∅
  | .inr (a,x), b => if b < a then univ else if b = a then univ.erase x else ∅

def isolate (x : Point r v n) : Selection r v n where
  zero i := baseRow (x i)
  pos g := posRow (x g.1) g.2

lemma isolated_iff (x : Point r v n) (i : Fin r) (y : Cell v n) :
    (isolate x).omits i y ↔ y = x i ∨ level (x i) < level y := by
  rcases y with u | ⟨b,u⟩ <;> rcases h : x i with z | ⟨a,z⟩ <;>
    simp [isolate, Selection.omits, h,baseRow,posRow,level]
  split_ifs <;> simp_all <;> omega

private lemma costRow (hv : 0 < v) (x : Cell v n) (hx : level x ≤ L) :
    #(baseRow x) + (∑ b ∈ range L, #(posRow x b)) = (v-1)+level x*n := by
  rcases x with z | ⟨a,z⟩
  · simp [baseRow,posRow,level]
  rw [level] at hx
  have h : ∑ b ∈ range L, #(posRow (.inr (a,z) : Cell v n) b) = a*n+(n-1) := by
    let f := fun b => #(posRow (.inr (a,z) : Cell v n) b)
    have e : (∑ b ∈ range L, f b) = ∑ b ∈ range (a+1), f b := by
      symm
      apply sum_subset (range_mono hx)
      intro b hb hb'
      have : a < b := by simp at hb'; omega
      simp [f,posRow,this.ne',this.not_gt]
    rw [e,sum_range_succ]
    have h' : (∑ b ∈ range a, f b) = a*n := by
      calc
        _ = ∑ _ ∈ range a, n := sum_congr rfl fun b hb => by simp [f,posRow,mem_range.mp hb]
        _ = _ := by simp
    rw [h']
    simp [f,posRow]
  rw [h,baseRow,card_univ,Fintype.card_fin,level,add_mul,one_mul]
  have := z.isLt
  omega

lemma isolated_cost (hv : 0 < v) (x : Mark r v n L) :
    (isolate x.val).cost L = budget r v n L := by
  unfold Selection.cost groups budget
  rw [sum_product, ← sum_add_distrib]
  calc
    _ = ∑ i, ((v-1)+level (x.val i)*n) := by
      apply sum_congr rfl
      intro i hi
      apply costRow hv
      exact (single_le_sum (f := fun j => level (x.val j)) (fun _ _ => Nat.zero_le _) hi).trans
        x.property.le
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, show (∑ i, level (x.val i)) = L from x.property]
      simp

theorem isolation (hv : 0 < v) (P : Pack r n) (x : Mark r v n L) :
    (isolate x.val).cost L = budget r v n L ∧ (isolate x.val).Feasible L P ∧
    ∀ y : Mark r v n L, (isolate x.val).uncovered y.val ↔ y = x := by
  have le (y : Point r v n) (hy : (isolate x.val).uncovered y) (i : Fin r) :
      level (x.val i) ≤ level (y i) := by
    rcases (isolated_iff _ i _).mp (hy i) with e | e
    · rw [e]
    · exact e.le
  refine ⟨isolated_cost hv x,⟨?_,?_,?_⟩,?_⟩
  · intro y hy
    exact x.property.ge.trans (sum_le_sum fun i _ => le y hy i)
  · intro i
    change v-1 ≤ #(baseRow (x.val i))
    cases x.val i <;> simp [baseRow]
  · intro a ha p _
    have someAxis : ∃ i, a i < level (x.val i) := by
      by_contra! h
      have b := sum_le_sum (s := univ) (fun i _ => h i)
      have := x.property
      unfold weight at this
      omega
    obtain ⟨i,hi⟩ := someAxis
    have pinned (u : Fin n) (hu : u ∈ misses p (fun j => (isolate x.val).pos (j,a j))) :
        Sum.inr (a i,p i u) = x.val i := by
      have e := (isolated_iff x.val i (.inr (a i,p i u))).mp ((mem_filter.mp hu).2 i)
      exact e.resolve_right (by rw [level]; omega)
    apply card_le_one.mpr
    intro u hu w hw
    exact (p i).injective (congrArg Prod.snd (Sum.inr.inj ((pinned u hu).trans (pinned w hw).symm)))
  · intro y
    constructor
    · intro hy
      apply Subtype.ext
      funext i
      rcases (isolated_iff _ i _).mp (hy i) with e | e
      · exact e
      have strict : weight x.val < weight y.val :=
        sum_lt_sum (fun j _ => le _ hy j) ⟨i,mem_univ _,e⟩
      rw [x.property,y.property] at strict
      exact (lt_irrefl _ strict).elim
    · rintro rfl i
      exact (isolated_iff _ _ _).mpr (Or.inl rfl)

#check isolation
#print axioms isolation
end SliceCore.LevelMatch
