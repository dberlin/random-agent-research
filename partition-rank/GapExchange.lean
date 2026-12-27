module

public import GapRect
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
noncomputable section
namespace PureWords.Gap
open Classical Finset

variable {D : Type} [DecidableEq D] {K : Type*} [Field K]
    {t : ℕ} {L : Finset D} {w : Finset D → K}

def put (x : D) (w : Finset D → K) (s : Finset D) := if x ∈ s then w (s.erase x) else 0

def slice (x : D) (w : Finset D → K) (s : Finset D) := if x ∈ s then 0 else w (insert x s)

inductive Exchange : Finset D → ℕ → (Finset D → K) → Prop
  | empty : Exchange ∅ 0 (fun s => if s = ∅ then 1 else 0)
  | pair {x y : D} {T : Finset D} {n : ℕ} {f : Finset D → K} (h : Exchange T n f)
      (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y) :
      Exchange (insert x (insert y T)) (n+1) (put x f - put y f)

theorem Exchange.size (h : Exchange L t w) : L.card = 2*t := by
  induction h with
  | empty => simp
  | pair _ hx hy ne ih => rw [card_insert_of_notMem (by simp [hx,ne]),card_insert_of_notMem hy,ih]; omega

def Layer (L : Finset D) (t : ℕ) (w : Finset D → K) := ∀ s, w s ≠ 0 → s ⊆ L ∧ s.card = t

theorem Layer.put {x : D} (h : Layer L t w) : Layer (insert x L) (t+1) (Gap.put x w) := by
  intro s hs
  unfold Gap.put at hs
  split_ifs at hs with hx
  · obtain ⟨sub,sz⟩ := h _ hs
    have eq := insert_erase hx
    exact ⟨eq ▸ insert_subset_insert x sub,by rw [← sz,card_erase_add_one hx]⟩
  · contradiction

theorem Exchange.layer (h : Exchange L t w) : Layer L t w := by
  induction h with
  | empty => intro s h; by_cases e : s = ∅ <;> simp_all
  | @pair x y T n f _ hx hy ne ih =>
    intro s hs
    by_cases e : put x f s = 0
    · have nz : put y f s ≠ 0 := by intro hz; simp [hz,e] at hs
      obtain ⟨sub,sz⟩ := ih.put _ nz
      exact ⟨sub.trans (subset_insert ..),sz⟩
    · obtain ⟨sub,sz⟩ := ih.put _ e
      exact ⟨sub.trans (insert_subset_insert _ (subset_insert ..)),sz⟩

variable [Fintype D]

def moment (a : Finset D) (w : Finset D → K) := ∑ s, if a ⊆ s then w s else 0

def Vanish (t : ℕ) (w : Finset D → K) := ∀ a : Finset D, a.card < t → moment a w = 0

private theorem split_sum (x : D) (f : Finset D → K) :
    ∑ s, f s = (∑ s ∈ (univ.erase x).powerset, f s) +
      ∑ s ∈ (univ.erase x).powerset, f (insert x s) := by
  have eq : (insert x (univ.erase x)).powerset = (univ : Finset (Finset D)) := by
    ext; simp
  rw [← eq,sum_powerset_insert (notMem_erase _ _)]

private theorem miss {x : D} {s : Finset D} (h : s ∈ (univ.erase x).powerset) : x ∉ s :=
  notMem_mono (mem_powerset.mp h) (notMem_erase _ _)

private theorem moment_put {x : D} (h : Layer L t w) (hx : x ∉ L) (a : Finset D) :
    moment a (put x w) = moment (a.erase x) w := by
  unfold moment
  rw [split_sum x,split_sum x (fun s => if a.erase x ⊆ s then w s else 0),
    sum_eq_zero (fun s hs => by simp [put,miss hs]),zero_add]
  have zero (s : Finset D) : w (insert x s) = 0 := by
    by_contra ne; exact hx ((h _ ne).1 (mem_insert_self ..))
  simp only [zero,ite_self,sum_const_zero,add_zero]
  apply sum_congr rfl; intro s hs
  have eq : a ⊆ insert x s ↔ a.erase x ⊆ s := by simp only [subset_iff,mem_insert,mem_erase]; grind
  simp [put,eq,erase_insert (miss hs)]

theorem moment_slice (x : D) (w : Finset D → K) (a : Finset D) (hx : x ∉ a) :
    moment a (slice x w) = moment (insert x a) w := by
  unfold moment
  rw [split_sum x,split_sum x (fun s => if insert x a ⊆ s then w s else 0)]
  have z (s : Finset D) (hs : s ∈ (univ.erase x).powerset) : ¬ insert x a ⊆ s :=
    fun h => miss hs (h (mem_insert_self ..))
  simp only [slice,mem_insert_self,↓reduceIte,ite_self,sum_const_zero,add_zero]
  rw [sum_eq_zero (s := (univ.erase x).powerset) (f := fun s => if insert x a ⊆ s then w s else 0)
    (fun s hs => ite_eq_right (z s hs)),zero_add]
  apply sum_congr rfl; intro s hs
  have e : insert x a ⊆ insert x s ↔ a ⊆ s := by simp only [subset_iff,mem_insert]; grind
  simp [miss hs,e]

theorem Exchange.vanish (h : Exchange L t w) : Vanish t w := by
  induction h with
  | empty => intro a ha; omega
  | @pair x y T n f h hx hy ne ih =>
    intro a ha
    have eq : moment a (put x f - put y f) = moment (a.erase x) f - moment (a.erase y) f := by
      rw [← moment_put h.layer hx,← moment_put h.layer hy]
      simp only [moment,Pi.sub_apply,← sum_sub_distrib]
      apply sum_congr rfl; intro s _; split <;> simp
    rw [eq]
    by_cases ax : x ∈ a
    · have z : moment (a.erase y) f = 0 := by
        apply sum_eq_zero; intro s _
        split_ifs with e
        · by_contra nz; exact hx ((h.layer _ nz).1 (e (mem_erase.mpr ⟨ne,ax⟩)))
        · rfl
      rw [z,ih _ (by have := card_erase_add_one ax; omega),sub_zero]
    by_cases ay : y ∈ a
    · have z : moment (a.erase x) f = 0 := by
        apply sum_eq_zero; intro s _
        split_ifs with e
        · by_contra nz; exact hy ((h.layer _ nz).1 (e (mem_erase.mpr ⟨ne.symm,ay⟩)))
        · rfl
      rw [z,ih _ (by have := card_erase_add_one ay; omega),sub_zero]
    rw [erase_eq_of_notMem ax,erase_eq_of_notMem ay,sub_self]

end PureWords.Gap
end
