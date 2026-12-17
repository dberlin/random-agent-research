module
public import FacetGadget
import Mathlib.Tactic.Abel

@[expose] public section
namespace CorrelationFacets
open Finset
variable {V H A : Type} [DecidableEq V] [DecidableEq H] {g : Graph V}
    (P : Helpers g H) {k : ℤ} {D : Finset V}

def completes (k : ℤ) (x y z : Item V H) :=
  x ≠ z ∧ y ≠ z ∧ charge P k x z = 0 ∧ charge P k y z = 0 ∧
  wt k x + wt k y + wt k z - charge P k x y = k

omit [DecidableEq H] in
theorem completes_swap {x y z : Item V H} (h : completes P k x y z) : completes P k y x z := by
  exact ⟨h.2.1,h.1,h.2.2.2.1,h.2.2.1,by rw [add_comm (wt k y), charge_swap]; exact h.2.2.2.2⟩

omit [DecidableEq H] in
theorem completes_cross (k : ℤ) (i : V) (a : H) (hc : charge P k (ord i) (aux a) ≠ 0) :
    ∃ z, completes P k (ord i) (aux a) z := by
  have hi : i ∉ P.block a := fun h => hc (ite_eq_left h)
  obtain ⟨j,hj,hij⟩ := P.maximal a i hi
  have hn : i ≠ j := by rintro rfl; contradiction
  refine ⟨ord j, ?_⟩
  simp [completes, ord, aux, charge, wt, hi, hj, hij, hn]

omit [DecidableEq H] in
theorem completion (k : ℤ) (x y : Item V H) (hc : charge P k x y ≠ 0) :
    ∃ z, completes P k x y z := by
  rcases x with i|a <;> rcases y with j|b
  · have hij : g.adj i j = false := Bool.eq_false_iff.mpr (fun h => hc (ite_eq_left h))
    obtain ⟨a,hi,hj⟩ := P.extend i j hij
    refine ⟨aux a, ?_⟩
    simp [completes, aux, charge, wt, hi, hj, hij]; omega
  · exact completes_cross P k i b hc
  · obtain ⟨z,h⟩ := completes_cross P k j a hc
    exact ⟨z,completes_swap P h⟩
  · refine ⟨ord P.star, ?_⟩
    simp [completes, ord, charge, wt, P.hub]; omega

/-- `none` denotes the one extra equation prescribing the star coefficient. -/
abbrev Test (X : Type) := Option (Finset X)

def tieTest : Item V H → Test (Bit V H)
  | .inl i => if i = P.star then none else some (both {aux (P.cover i), ord i})
  | .inr a => some (both {aux a, ord P.star})

def task (k : ℤ) (D : Finset V) : Bit V H → Bit V H → Test (Bit V H) → Prop
  | .inl a, .inl b, t => t = some (if a = b then {ctl a} else both (vertices D))
  | .inl b, .inr i, t | .inr i, .inl b, t => t = some (mix b {i})
  | .inr i, .inr j, t =>
    if i = j then t = tieTest P i else if charge P k i j = 0 then t = some (mix false {i,j})
    else ∃ z, completes P k i j z ∧ t = some (both {i,j,z})

theorem task_swap {x y : Bit V H} {t} (h : task P k D x y t) : task P k D y x t := by
  cases x with
  | inl a =>
    cases y with
    | inl b => by_cases he : a = b <;> simp_all [task,Ne.symm]
    | inr => exact h
  | inr i =>
    cases y with
    | inl => exact h
    | inr j =>
      by_cases he : i = j
      · subst j; exact h
      simp only [task,ite_eq_right he,ite_eq_right (Ne.symm he),charge_swap P k j i] at h ⊢
      split at h <;> rename_i hc
      · rw [ite_eq_left hc, pair_comm]; exact h
      · obtain ⟨z,hz,ht⟩ := h
        rw [ite_eq_right hc]
        exact ⟨z, completes_swap P hz, by rw [insert_comm]; exact ht⟩

def Schedule (k : ℤ) (D : Finset V) (Z : Form (Bit V H) (Test (Bit V H))) :=
  Z none = some ∅ ∧ ∀ x y, task P k D x y (coeff Z x y)

theorem schedule_exists (k : ℤ) (D : Finset V) : ∃ Z, Schedule P k D Z := by
  have hp (e : Sym2 (Bit V H)) : ∃ t, ∀ x y, e = s(x,y) → task P k D x y t := by
    induction e using Sym2.ind with
    | _ i j =>
      have ht : ∃ t, task P k D i j t := by
        cases i <;> cases j <;> simp only [task]
        · exact ⟨_,rfl⟩
        · exact ⟨_,rfl⟩
        · exact ⟨_,rfl⟩
        · split
          · exact ⟨_,rfl⟩
          · split
            · exact ⟨_,rfl⟩
            · rename_i hc; obtain ⟨z,hz⟩ := completion P k _ _ hc
              exact ⟨_,z,hz,rfl⟩
      obtain ⟨t,ht⟩ := ht
      refine ⟨t, fun x y h => ?_⟩
      rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ht
      · exact task_swap P ht
  choose f hf using hp
  exact ⟨fun c => c.elim (some ∅) f,rfl,fun x y => hf _ x y rfl⟩

def starCol : Col (Bit V H) := some s(item (ord P.star),item (ord P.star))

variable [AddCommGroup A]

def act (f : Form (Bit V H) A) : Test (Bit V H) → A
  | none => f (starCol P)
  | some S => eval f S

theorem single_base (f : Form (Bit V H) A) (x : Item V H) :
    eval f (base {x}) = f none + coeff f (item x) (item x) := by simp [base]

theorem pair_base (f : Form (Bit V H) A) {x y : Item V H} (h : x ≠ y) :
    eval f (base {x,y}) = f none + coeff f (item y) (item y) + coeff f (item x) (item x) +
      coeff f (item x) (item y) := by
  rw [eval_base_insert _ (by simpa only [mem_singleton] using h), single_base, sum_singleton]

theorem pair_score (k : ℤ) {x y : Item V H} (h : x ≠ y) :
    score P k {x,y} = wt k y + wt k x - charge P k x y := by
  rw [score_insert _ _ (by simpa only [mem_singleton] using h), sum_singleton,
    free_score P k {y} (by simp), sum_singleton]

theorem tight_pair {x y : Item V H} (h : x ≠ y) (hc : charge P k x y = 0)
    (hw : wt k y + wt k x = k) : eval (normal P k) (both {x,y}) = 0 := by
  have hs := pair_score P k h
  unfold score at hs; omega

theorem tight_task (hd : Clique g D) (he : (D.card : ℤ) = k)
    {x y : Bit V H} {S} (h : task P k D x y (some S)) : eval (normal P k) S = 0 := by
  rcases x with a|i <;> rcases y with b|j
  · simp only [task, Option.some.injEq] at h; subst S; split
    · simp [ctl, entry]
    · have hs := clique_score P k hd; unfold score at hs; omega
  · simp only [task, Option.some.injEq] at h; subst S
    simp [eval_mix, single_base, item, ctl, entry]
  · simp only [task, Option.some.injEq] at h; subst S
    simp [eval_mix, single_base, item, ctl, entry]
  · simp only [task] at h
    split at h
    · cases i with
      | inl v =>
        simp only [tieTest] at h
        split at h
        · contradiction
        · obtain rfl := Option.some.inj h
          exact tight_pair P (by simp [ord,aux]) (ite_eq_left (P.tie v)) (by simp [wt])
      | inr a =>
        obtain rfl := Option.some.inj h
        exact tight_pair P (by simp [ord,aux]) (ite_eq_left (P.hub a)) (by simp [wt])
    · rename_i hij
      split at h
      · rename_i hc; obtain rfl := Option.some.inj h
        rw [eval_mix, pair_base _ hij, sum_insert (by simpa only [mem_singleton] using hij), sum_singleton]
        simp only [normal_const, normal_coeff, item, ctl, entry, ite_true, ite_eq_right hij, hc]; abel
      · obtain ⟨z,⟨hiz,hjz,hiz',hjz',hw⟩,ht⟩ := h
        obtain rfl := Option.some.inj ht
        have hs : score P k {i,j,z} = k := by
          rw [score_insert P k (show i ∉ ({j,z} : Finset _) by simp [hij,hiz]),
            pair_score _ _ hjz, sum_insert (by simpa only [mem_singleton] using hjz), sum_singleton]
          omega
        unfold score at hs; omega

theorem schedule_tight (hd : Clique g D) (he : (D.card : ℤ) = k)
    {Z} (hz : Schedule P k D Z) (c : Col (Bit V H)) {S} (h : Z c = some S) :
    eval (normal P k) S = 0 := by
  cases c with
  | none => rw [hz.1] at h; cases h; simp
  | some e =>
    induction e using Sym2.ind with
    | _ x y => exact tight_task P hd he (x := x) (y := y) (h ▸ hz.2 x y)

/-- Elimination works with coefficients in any abelian group, including
    the cokernel of the transpose over the integers. -/
theorem schedule_kernel (hd : Clique g D) {Z} (hz : Schedule P k D Z)
    (f : Form (Bit V H) A) (hf : ∀ c, act P f (Z c) = 0) : f = 0 := by
  have h0 := hf none
  rw [hz.1,act,eval_empty] at h0
  have test (x y : Bit V H) : ∃ t, task P k D x y t ∧ act P f t = 0 :=
    ⟨_,hz.2 x y,hf _⟩
  have hctl (b : Bool) : coeff f (ctl b) (ctl b) = 0 := by
    obtain ⟨t,ht,ht'⟩ := test (ctl b) (ctl b)
    simp only [task,ctl,ite_true] at ht
    simpa only [ht,act,eval_one,h0,zero_add] using ht'
  have hm (b : Bool) (x : Item V H) :
      coeff f (ctl b) (item x) = -coeff f (item x) (item x) := by
    obtain ⟨t,ht,ht'⟩ := test (ctl b) (item x)
    rw [show t = some (mix b {x}) from ht, act, eval_mix, hctl, single_base, sum_singleton,
      add_zero] at ht'
    exact mixed_layer _ _ _ h0 ht'
  have free (x y : Item V H) (hne : x ≠ y) (hq : charge P k x y = 0) :
      coeff f (item x) (item y) = 0 := by
    obtain ⟨t,ht,ht'⟩ := test (item x) (item y)
    simp only [task,ite_eq_right hne,ite_eq_left hq] at ht
    rw [ht,act,eval_mix, hctl, pair_base _ hne,
      sum_insert (by simpa only [mem_singleton] using hne),sum_singleton,hm,hm,h0] at ht'
    convert ht' using 1; abel
  let l (x : Item V H) := coeff f (item x) (item x)
  let c := coeff f (ctl true) (ctl false)
  have reduc (S : Finset (Item V H)) :
      eval f (both S) = eval f (base S) - ∑ i ∈ S, l i + (c - ∑ i ∈ S, l i) := by
    simp only [eval_both,eval_mix,hm,hctl,sum_neg_distrib,l,c]; abel
  have tie (i : Item V H) : act P f (tieTest P i) = 0 := by
    obtain ⟨t,ht,ht'⟩ := test (item i) (item i)
    simp only [task,ite_true] at ht; rwa [← ht]
  have star : l (ord P.star) = 0 := by
    have hs := tie (ord P.star)
    simp only [ord,tieTest,ite_true,act] at hs
    exact hs
  have link (a : H) (i : V) (hi : i ∈ P.block a)
      (ht : eval f (both {aux a,ord i}) = 0) : c - l (aux a) - l (ord i) = 0 := by
    have hn : (aux a : Item V H) ≠ ord i := by simp [aux,ord]
    rw [reduc,pair_base _ hn,free _ _ hn (ite_eq_left hi),h0,
      sum_insert (by simpa only [mem_singleton] using hn),sum_singleton] at ht
    unfold l at *
    convert ht using 1; abel
  have hub (a : H) : l (aux a) = c := by
    have h := link a P.star (P.hub a) (tie (aux a))
    rw [star,sub_zero] at h
    exact (sub_eq_zero.mp h).symm
  have ordinary (i : V) : l (ord i) = 0 := by
    by_cases hi : i = P.star
    · rwa [hi]
    have h := tie (ord i)
    simp only [ord,tieTest,ite_eq_right hi,act] at h
    have hh := link _ _ (P.tie i) h
    rwa [hub,sub_self,zero_sub,neg_eq_zero] at hh
  have hc : c = 0 := by
    obtain ⟨t,ht,ht'⟩ := test (ctl true) (ctl false)
    have hv (x : Item V H) (hx : x ∈ vertices D) : l x = 0 := by
      obtain ⟨v,_,rfl⟩ := mem_image.mp hx; exact ordinary v
    have hb : eval f (base (vertices D)) = 0 := by
      rw [eval_free, h0, sum_base, sum_eq_zero hv, zero_add]
      intro x hx y hy hxy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
      exact free _ _ (fun e => hxy (congrArg item e))
        (ite_eq_left (hd v hv w hw (fun e => hxy (congrArg (fun u => item (ord u)) e))))
    rw [show t = some (both (vertices D)) from ht,act,reduc,hb,sum_eq_zero hv] at ht'
    simpa using ht'
  have hl (i : Item V H) : coeff f (item i) (item i) = 0 := by
    cases i with
    | inl v => exact ordinary v
    | inr a => exact (hub a).trans hc
  have pairs (i j : Item V H) : coeff f (item i) (item j) = 0 := by
    by_cases he : i = j
    · rw [he,hl]
    by_cases hq : charge P k i j = 0
    · exact free i j he hq
    obtain ⟨t,ht,ht'⟩ := test (item i) (item j)
    simp only [task,ite_eq_right he,ite_eq_right hq] at ht
    obtain ⟨z,⟨hiz,hjz,hiz',hjz',_⟩,rfl⟩ := ht
    rw [act,reduc,hc,eval_base_insert _ (show i ∉ ({j,z} : Finset _) by simp [he,hiz]),
      pair_base _ hjz, sum_insert (by simpa only [mem_singleton] using hjz),sum_singleton,
      free _ _ hiz hiz',free _ _ hjz hjz'] at ht'
    simpa only [h0,l,hl,sum_const_zero,sub_zero,add_zero,zero_add] using ht'
  funext q
  cases q with
  | none => exact h0
  | some e =>
    induction e using Sym2.ind with
    | _ x y =>
      change coeff f x y = 0
      rcases x with a|i <;> rcases y with b|j
      · cases a <;> cases b
        · exact hctl _
        · rw [swap]; exact hc
        · exact hc
        · exact hctl _
      · rw [hm,hl,neg_zero]
      · rw [swap,hm,hl,neg_zero]
      · exact pairs _ _

#print axioms schedule_exists
#print axioms schedule_tight
#print axioms schedule_kernel
end CorrelationFacets
