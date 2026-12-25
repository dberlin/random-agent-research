module
public import ExactCost
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.AuxPencil
open Classical Finset OrbitRows

variable {I K R F : Type} [Fintype I] [Fintype K] [Field F] {X : I → Type}
    {A C : Finset I} {i : I} {c : K → Cut I} {t : ℕ}
local notation "Pt" => Tuple X

namespace ExactOdd

private def layer {Z : Type} (hi : i ∉ A) (e : X i ≃ Z) : Layer X A (insert i A) Z where
  sub := subset_insert _ _
  get := fun x => e (x i)
  put := fun z x => Function.update x i (e.symm z)
  old := fun _ _ k hk => Function.update_of_ne (show k ≠ i from fun h => hi (h ▸ hk)) _ _
  cell := by intros; simp
  localGet := fun _ _ h => congrArg e (h i (by simp [hi]))
  localPut := by
    intro z x y k h
    by_cases hk : k = i
    · subst k; simp
    · simp [hk,h]
  restrict := by
    intro z x y h k hk
    rcases mem_insert.mp hk with rfl | hk
    · simp
    have ne : k ≠ i := fun a => hi (a ▸ hk)
    simp [ne,h k hk]
  back := by intros; simp

variable (P : Frame X A C c Unit R F) (G : Layer X A (insert i A) (Option (Fin t × R)))

/-- The extra letter `none` is reserved for the surviving form. -/
private def batch (j : Fin t) (x : Pt) : F :=
  match G.get x with
  | none => 0
  | some (k,r) => if k = j then P.v () r x else 0

private theorem fixed (j : Fin t) : Dep (insert i C) (batch P G j) := by
  intro x y h
  have e := G.localGet x y fun k hk => h k (mem_insert.mpr (.inl
    ((mem_insert.mp (mem_sdiff.mp hk).1).resolve_right (mem_sdiff.mp hk).2)))
  unfold batch
  rw [e]
  cases G.get y with
  | none => rfl
  | some a =>
    rcases a with ⟨k,r⟩
    simp only [P.dv () r x y (fun m hm => h m (mem_insert_of_mem hm))]

private theorem reserved (u : Fin t → Pt → F) : project P G (eval (batch P G) u) () none = 0 := by
  have h : (fun x => eval (batch P G) u (G.put none x)) = 0 := by
    funext x; simp [eval,batch,G.cell]
  rw [project_apply,h,map_zero]

/-- Interpolate all other projected letters independently with the old dual functions. -/
private theorem interpolate [Fintype R] (y : Unit → Option (Fin t × R) → F) (zero : y () none = 0) :
    ∃ u : Fin t → Pt → F, (∀ j, Dep (A \ C) (u j)) ∧ project P G (eval (batch P G) u) = y := by
  let u (j : Fin t) (x : Pt) := ∑ r, y () (some (j,r)) * P.w r x
  have du (j : Fin t) : Dep (A \ C) (u j) := fun x z h =>
    sum_congr rfl fun r _ => congrArg (_ * ·) (P.dw r x z h)
  refine ⟨u,du,?_⟩
  funext l z
  cases l
  rcases z with _ | ⟨j,r⟩
  · exact (reserved P G u).trans zero.symm
  let a := some (j,r)
  have slice : (fun x => eval (batch P G) u (G.put a x)) = fun x => P.v () r x * u j x := by
    funext x
    have v := P.dv () r (G.put a x) x fun k hk => G.old a x k (P.sub hk)
    have w := du j (G.put a x) x fun k hk => G.old a x k (mem_sdiff.mp hk).1
    simp [eval,batch,G.cell,ite_mul,a] at v w ⊢
    rw [v,w]
  have free : Dep (univ \ C) (u j) := fun x z h => du j x z fun k hk =>
    h k (mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hk).2⟩)
  rw [project_apply,slice,P.read () () r _ free]
  simp [u,P.dual]

variable [∀ i, Fintype (X i)]

private theorem price (hi : i ∉ A) (all : insert i A = univ)
    (early : ∀ k, (c k).fixed ⊆ A) (old : charge X A (fun k => (c k).fixed) + 1 = volume X A)
    (sz : Fintype.card (X i) = t * volume X (A \ C) + 1) :
    charge X univ (Sum.elim (fun k => (c k).fixed) (fun _ : Fin t => insert i C)) < volume X univ := by
  have scale (B : Finset I) (h : B ⊆ A) :
      volume X (univ \ B) = Fintype.card (X i) * volume X (A \ B) := by
    have ne : i ∉ B := fun m => hi (h m)
    have eq : univ \ B = insert i (A \ B) := by
      rw [← all]; ext k; by_cases e : k = i <;> simp [e,ne]
    rw [eq,volume,prod_insert (by simp [hi])]; rfl
  have rest : univ \ insert i C = A \ C := by
    rw [← all]; ext k; by_cases e : k = i <;> simp [e,hi]
  have total : volume X univ = Fintype.card (X i) * volume X A := by
    rw [← all,volume,prod_insert hi]; rfl
  rw [total,← old,charge,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,rest,fun k => scale _ (early k),← mul_sum,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,charge,mul_add,mul_one]
  omega

end ExactOdd

/-- Append the final axis of Theorem 15, using one full batch for each of the `t`
new generators. Every realization is proper, and the chosen one spans a hyperplane. -/
theorem Tight.odd [∀ i, Fintype (X i)] {r b : ℕ} (p : Tight X A Unit r b F)
    (hi : i ∉ A) (all : insert i A = univ) (sz : Fintype.card (X i) = t * r + 1) :
    Critical X (b + t) F := by
  obtain ⟨K,R,fK,fR,C,c,fee,cardR,vol,old,⟨P⟩⟩ := p
  rw [Fintype.card_unit] at old
  let e : X i ≃ Option (Fin t × R) := Fintype.equivOfCardEq (by simp [cardR,sz])
  let G := ExactOdd.layer hi e
  let D : K ⊕ Fin t → Finset I := Sum.elim (fun k => (c k).fixed) (fun _ => insert i C)
  let g := Sum.elim P.g (ExactOdd.batch P G)
  let φ := (P.φ ()).comp (LinearMap.funLeft F F (G.put none))
  have small : charge X univ D < volume X univ :=
    ExactOdd.price hi all P.early old (by rw [vol,sz])
  refine ⟨K ⊕ Fin t,inferInstance,D,g,φ,?_,?_,?_,?_,fun u _ => proper_of_charge small u⟩
  · rw [Fintype.card_sum,Fintype.card_fin]; omega
  · rintro (k|j)
    · exact (c k).ne
    · exact insert_nonempty _ _
  · rintro (k|j)
    · exact P.fixed k
    · exact ExactOdd.fixed P G j
  have splitEval (u : K ⊕ Fin t → Pt → F) : eval g u =
      eval P.g (fun k => u (.inl k)) + eval (ExactOdd.batch P G) (fun j => u (.inr j)) := by
    funext x; simp only [eval,Fintype.sum_sum_type,Pi.add_apply]; rfl
  ext f
  rw [LinearMap.mem_ker]
  change _ ↔ project P G f () none = 0
  constructor
  · rintro ⟨u,du,rfl⟩
    rw [splitEval,map_add,old_kill P G _ (fun k => du (.inl k)),zero_add,ExactOdd.reserved]
  · intro h
    obtain ⟨v,dv,ev⟩ := ExactOdd.interpolate P G (project P G f) h
    let y := eval (ExactOdd.batch P G) v
    have df : Dep (insert i A) (f - y) := by
      rw [all]; exact fun x z eq => congrArg (f - y) (funext fun k => eq k (mem_univ _))
    obtain ⟨w,dw,ew⟩ := old_cover P G (f - y) df (by rw [map_sub,show project P G y = _ from ev,sub_self])
    refine ⟨Sum.elim w v,?_,?_⟩
    · rintro (k|j)
      · exact dw k
      · intro x z eq
        apply dv j
        intro k hk
        exact eq k (mem_sdiff.mpr ⟨mem_univ _,fun m => (mem_insert.mp m).elim
          (fun a => hi (a ▸ (mem_sdiff.mp hk).1)) (mem_sdiff.mp hk).2⟩)
    · rw [splitEval]; exact sub_eq_iff_eq_add.mp ew

#check Tight.odd
#print axioms Tight.odd
end SliceCore.Block.Joint.TwoList.AuxPencil
