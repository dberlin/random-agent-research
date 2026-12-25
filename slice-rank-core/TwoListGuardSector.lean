module

public import TwoListGuardBase

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList
open Classical Finset

variable {I F J K : Type} {X : I → Type} [Field F]

/-- A prefix sector. The target is the first axis after the prefix (possibly
output); `pt` selects point rows and may repeat across output groups. -/
structure Sector (X : I → Type) (J : Type) (a c : I) where
  target : I
  past : Finset I
  ax : a ∈ past
  ac : c ∈ past
  later : target ∉ past
  region : X a → Prop
  pt : X target → ∀ i, X i
  live : J → X target → Prop
  owner : ∀ w, ∃ j, live j w
  n : ℕ
  cuts : Fin n → Cut I
  early : ∀ k, (cuts k).fixed ⊆ past

variable {a c : I}

def Sector.good (D : Sector X J a c) (star : X c) (x : ∀ i, X i) :=
  D.region (x a) ∧ x c ≠ star

def Sector.row (D : Sector X J a c) (F : Type) [Field F] (w : X D.target) (x : ∀ i, X i) : F :=
  if ∀ i ∈ D.past, x i = D.pt w i then 1 else 0

variable [Fintype I]

/-- Only the unmarked separating-point interface. The multipliers need only
produce the row on its copied sector, not on mixed or marker sectors. -/
def Sector.Separates (D : Sector X J a c) (F : Type) [Field F] (star : X c) : Prop :=
  ∀ j w, D.live j w → ∃ g : Fin D.n → (∀ i, X i) → F, Fixed D.cuts g ∧
    (∀ z, D.live j z → z ≠ w → ∃ u, Free D.cuts u ∧
      ∀ x, D.good star x → D.row F z x = eval g u x) ∧
    ¬ ∃ u, Free D.cuts u ∧ ∀ x, D.good star x → D.row F w x = eval g u x

def Sector.Shows (D : Sector X J a c) (star : X c) (T : J → (∀ i, X i) → F) : Prop :=
  ∀ j x, D.good star x → T j x =
    if D.live j (x D.target) then D.row F (x D.target) x else 0

omit [Field F] in
/-- A singleton correction can be filled by taking a coordinate slice. -/
theorem slice_free {a b : I} (ne : a ≠ b) (T : (∀ i, X i) → F) (v : X a) :
    Dep (single a b ne).rest (fun x => T (Function.update x a v)) := by
  intro x y e
  apply congrArg T
  funext i
  by_cases h : i = a
  · subst i; simp
  · simp only [Function.update_of_ne h,e i (by simp [Cut.rest,single,h])]

omit [Field F] [Fintype I] in
theorem slice_fixed {a b : I} (ne : a ≠ b) (f : X a → F) :
    Dep (single a b ne).fixed (fun x => f (x a)) :=
  fun _ _ e => congrArg f (e a (mem_singleton_self a))

namespace Sector
variable (D : Sector X J a c)

abbrev Slot := Fin D.n ⊕ X a ⊕ Unit

def list : D.Slot → Cut I := Sum.elim D.cuts (Sum.elim
  (fun _ => single a D.target (by intro e; exact D.later (e ▸ D.ax)))
  (fun _ => single c D.target (by intro e; exact D.later (e ▸ D.ac))))

variable [Fintype (X a)]

/-- Singleton corrections are zero on the unmarked prefix. Elsewhere they
pay the residual of the prefix terms, even if a multiplier leaks outside. -/
private theorem correct (ac : a ≠ c) (star : X c) (T : (∀ i, X i) → F)
    (g u : Fin D.n → (∀ i, X i) → F)
    (dg : Fixed D.cuts g) (du : Free D.cuts u) :
    ∃ G U : D.Slot → (∀ i, X i) → F, Fixed D.list G ∧ Free D.list U ∧
      (∀ x, ¬ D.good star x → T x = eval G U x) ∧
      ∀ V : D.Slot → (∀ i, X i) → F, ∀ x, D.good star x →
        eval G V x = eval g (fun k => V (.inl k)) x ∧
        eval G U x = eval g u x := by
  let R (x : ∀ i, X i) := T x - eval g u x
  let G : D.Slot → (∀ i, X i) → F := Sum.elim g (Sum.elim
    (fun v x => if x a = v then if D.region v then 0 else 1 else 0)
    (fun _ x => if x c = star then 1 else 0))
  let U : D.Slot → (∀ i, X i) → F := Sum.elim u (Sum.elim
    (fun v x => R (Function.update x a v))
    (fun _ x => if D.region (x a) then R (Function.update x c star) else 0))
  have ca : c ≠ D.target := fun e => D.later (e ▸ D.ac)
  have aa : a ≠ D.target := fun e => D.later (e ▸ D.ax)
  refine ⟨G,U,?_,?_,?_,?_⟩
  · rintro (k | v | r)
    · exact dg k
    · exact slice_fixed aa (fun z => if z = v then if D.region v then 0 else 1 else 0)
    · exact slice_fixed ca (fun z => if z = star then 1 else 0)
  · rintro (k | v | r)
    · exact du k
    · exact slice_free aa R v
    · intro x y e
      change (if D.region (x a) then R (Function.update x c star) else 0) = _
      have er : R (Function.update x c star) = R (Function.update y c star) := slice_free ca R star x y e
      rw [e a (by simp [list,Cut.rest,single,ac]),er]
      rfl
  · intro x bad
    simp only [eval,Fintype.sum_sum_type,G,U,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
      ite_mul,zero_mul,one_mul,sum_ite_eq,mem_univ,ite_true,Function.update_eq_self]
    by_cases h : D.region (x a)
    · have e : x c = star := by by_contra ne; exact bad ⟨h,ne⟩
      simp [h,← e,R,eval]
    · simp [h,R,eval]
  · intro V x hx
    have lift (W : D.Slot → (∀ i, X i) → F) :
        eval G W x = eval g (fun k => W (.inl k)) x := by
      simp [eval,Fintype.sum_sum_type,G,ite_mul,hx.1,hx.2]
    exact ⟨lift V,lift U⟩

/-- Force a later letter, or an output label, once its prefix is retained. -/
theorem force [Fintype K] {S : ∀ i, Finset (X i)} {T : J → (∀ i, X i) → F}
    {L : K → Cut I} (ac : a ≠ c) (star : X c) (sep : D.Separates F star)
    (rows : D.Shows star T) (e : D.Slot → K) (inj : Function.Injective e)
    (part : ∀ k, L (e k) = D.list k) (ext : ∀ j, Extends S (T j) (patterns L))
    (base : ∀ i, (S i).Nonempty) (early : ∀ i ∈ D.past, ∀ v, v ∈ S i) :
    ∀ w, w ∈ S D.target := by
  intro w
  by_contra miss
  obtain ⟨j,hj⟩ := D.owner w
  obtain ⟨g,dg,rep,out⟩ := sep j w hj
  have cover (z : X D.target) : ∃ u, Free D.cuts u ∧
      ∀ x, D.good star x → x D.target = z → z ∈ S D.target → T j x = eval g u x := by
    by_cases h : D.live j z ∧ z ≠ w
    · obtain ⟨u,du,eq⟩ := rep z h.1 h.2
      refine ⟨u,du,fun x hx hz _ => ?_⟩
      rw [rows j x hx,hz,ite_eq_left h.1,eq x hx]
    · refine ⟨0,fun _ _ _ _ => rfl,fun x hx hz mem => ?_⟩
      have no : ¬ D.live j z := fun yes => h ⟨yes,fun eq => miss (eq ▸ mem)⟩
      simp [rows j x hx,hz,no,eval]
  choose u du hu using cover
  let v (k : Fin D.n) (x : ∀ i, X i) := u (x D.target) k x
  have dv : Free D.cuts v := by
    intro k x y same
    have ht := same D.target (mem_sdiff.mpr ⟨mem_univ _,fun h => D.later (D.early k h)⟩)
    unfold v
    rw [ht]; exact du _ _ x y same
  obtain ⟨G,U,dG,dU,off,on⟩ := D.correct ac star (T j) g v dg dv
  have fit (x) (hx : ∀ i, x i ∈ S i) : T j x = eval G U x := by
    by_cases h : D.good star x
    · rw [(on U x h).2]
      exact hu _ x h rfl (hx _)
    · exact off x h
  have pin : ∀ k i, i ∈ (D.list k).fixed → ∀ z, z ∈ S i := by
    rintro (k | z | r) i hi
    · exact early i (D.early k hi)
    · exact early i (by obtain rfl := mem_singleton.mp (show i ∈ ({a} : Finset I) from hi); exact D.ax)
    · exact early i (by obtain rfl := mem_singleton.mp (show i ∈ ({c} : Finset I) from hi); exact D.ac)
  obtain ⟨V,dV,eq⟩ := (ext j).sublist e inj part dG dU fit pin D.target
  choose y hy using base
  let z := Function.update y D.target w
  let read (x : ∀ i, X i) (i : I) := if i ∈ D.past then x i else z i
  apply out
  refine ⟨fun k x => V (.inl k) (read x),?_,fun x good => ?_⟩
  · intro k x x' same
    apply dV
    intro i hi
    simp only [read,same i hi]
  · have hg : D.good star (read x) := by simpa [Sector.good,read,D.ax,D.ac] using good
    have hr : read x D.target = w := by simp [read,D.later,z]
    have ok (i) (hi : i ≠ D.target) : read x i ∈ S i := by
      by_cases h : i ∈ D.past
      · exact early i h _
      · simpa [read,h,z,hi] using hy i
    have same : D.row F w (read x) = D.row F w x := by
      have iff : (∀ i ∈ D.past, read x i = D.pt w i) ↔ (∀ i ∈ D.past, x i = D.pt w i) :=
        forall_congr' fun i => forall_congr' fun hi => by simp [read,hi]
      by_cases h : ∀ i ∈ D.past, x i = D.pt w i
      · rw [row,row,ite_eq_left (iff.mpr h),ite_eq_left h]
      · rw [row,row,ite_eq_right (mt iff.mp h),ite_eq_right h]
    have hit := eq (read x) ok
    rw [rows j _ hg,hr,ite_eq_left hj,same,(on V _ hg).1] at hit
    rw [hit]
    refine sum_congr rfl fun k _ => ?_
    exact congrArg (· * V (.inl k) (read x)) (dg k _ _ fun i hi => by simp [read,D.early k hi])

#check Separates
#check force
#print axioms force
end Sector
end SliceCore.Block.Joint.TwoList
