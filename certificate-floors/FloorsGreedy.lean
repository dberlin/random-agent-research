import FloorsExample
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Floors.Matching
open Finset
open scoped Classical
noncomputable section
variable {k j : ℕ}
abbrev Word (k : ℕ) := Fin k → Bool
abbrev Task (k : ℕ) := Finset (Fin k) × Finset (Fin k)

def small (k j : ℕ) := (range (j+1)).biUnion fun t => powersetCard t (univ : Finset (Fin k))
lemma small_le : #(small k j) ≤ ∑ i ∈ range (j+1), k.choose i := by
  unfold small; refine card_biUnion_le.trans ?_; simp

@[simp] lemma small_mem (S : Finset (Fin k)) : S ∈ small k j ↔ #S ≤ j := by
  simp [small,mem_powersetCard]

def tasks (k j : ℕ) : Finset (Task k) :=
  (small k j).biUnion fun S => S.powerset.image fun T => (S,T)

lemma tasks_le : #(tasks k j) ≤ #(small k j) * 2^j := by
  unfold tasks
  refine card_biUnion_le.trans ?_
  rw [← smul_eq_mul,← sum_const]
  refine sum_le_sum fun S h => card_image_le.trans ?_
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) ((small_mem S).mp h)

def avoid (j : ℕ) (x : Word k) := univ.filter fun y => #(diff y x) ≤ j
lemma avoid_le (x : Word k) : #(avoid j x) ≤ #(small k j) := by
  refine card_le_card_of_injOn (fun y => diff y x) ?_ ?_
  · exact fun _ hy => (small_mem _).mpr (mem_filter.mp hy).2
  · intro y _ z _ eq
    funext i
    change diff y x = diff z x at eq
    have iff : i ∈ diff y x ↔ i ∈ diff z x := by rw [eq]
    simp [diff] at iff
    cases h : x i <;> cases a : y i <;> cases b : z i <;> simp [h,a,b] at iff ⊢

def Hits (p : Task k) (x : Word k) := ∀ i ∈ p.1, x i = decide (i ∈ p.2)

def extend (p : Task k) (r : Fin k) (U : Finset (Fin k)) : Word k :=
  fun i => decide (i ∈ (if (#(p.2 ∪ U)) % 2 = 0 then p.2 ∪ U else insert r (p.2 ∪ U)))

lemma enough (p : Task k) (hp : p ∈ tasks k j) (hj : j < k) :
    2^(k-(j+1)) ≤ #(univ.filter fun x : Word k => Hits p x ∧ #(ones x) % 2 = 0) := by
  obtain ⟨S,hS,ht⟩ := mem_biUnion.mp hp
  obtain ⟨T,hT,rfl⟩ := mem_image.mp ht
  have ts := mem_powerset.mp hT
  have sj := (small_mem _).mp hS
  obtain ⟨r,hr⟩ := exists_mem_notMem_of_card_lt_card (s := S) (t := univ) (by simp; omega)
  have rs : r ∉ S := hr.2
  let free := univ \ insert r S
  have bigger : 2^(k-(j+1)) ≤ #(free.powerset) := by
    rw [card_powerset]
    apply Nat.pow_le_pow_right (by decide)
    unfold free; rw [card_sdiff_of_subset (subset_univ _),card_insert_of_notMem rs]; simp; omega
  have ht' : r ∉ T := fun h => rs (ts h)
  have clean {U} (h : U ∈ free.powerset) {i} (hi : i ∈ U) : i ≠ r ∧ i ∉ S := by
    have := (mem_sdiff.mp (mem_powerset.mp h hi)).2
    simpa using this
  have outside {U} (h : U ∈ free.powerset) (i : Fin k) (hi : i ∈ free) :
      extend (S,T) r U i = decide (i ∈ U) := by
    have a := (mem_sdiff.mp hi).2
    simp at a
    have b : i ∉ T := fun h => a.2 (ts h)
    unfold extend; split <;> simp [b,a.1]
  refine bigger.trans (card_le_card_of_injOn (extend (S,T) r) ?_ ?_)
  · intro U hU; refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro i hi
      have a : i ≠ r := fun h => rs (h ▸ hi)
      have b : i ∉ U := fun h => (clean hU h).2 hi
      unfold extend; split <;> simp [a,b]
    · have ru : r ∉ T ∪ U := fun h => (mem_union.mp h).elim ht' (fun m => (clean hU m).1 rfl)
      simp only [ones, extend,decide_eq_true_eq,filter_mem_eq_inter,univ_inter]
      split
      · assumption
      · rw [card_insert_of_notMem ru]; omega
  · intro U hU V hV eq
    ext i
    by_cases h : i ∈ free
    · have e := congrFun eq i; rw [outside hU i h, outside hV i h] at e
      simpa using e
    · exact iff_of_false (fun a => h (mem_powerset.mp hU a)) (fun a => h (mem_powerset.mp hV a))

/-- There is no need to union bound over pairs of prospective codewords:
each new assignment loses only a single ball per already chosen witness. -/
theorem greedy (hj : j < k) (bound : (#(tasks k j) + 2) * #(small k j) < 2^(k-(j+1))) :
    ∃ P : Gate (Fin k), RowOK j P := by
  have build (R : Finset (Task k)) (sub : R ⊆ tasks k j) :
      ∃ C : Finset (Word k), #C ≤ #R ∧ (∀ p ∈ R, ∃ x ∈ C, Hits p x) ∧
        (∀ x ∈ C, #(ones x) % 2 = 0 ∧ j ≤ #(ones x) ∧ #(ones x) ≤ k-j) ∧
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → j ≤ #(diff x y)) := by
    induction R using Finset.induction_on with
    | empty => exact ⟨∅,by simp⟩
    | @insert p R hp ih =>
      obtain ⟨C,size,covered,valid,sep⟩ := ih (fun _ h => sub (mem_insert_of_mem h))
      let F := insert (fun _ => false) (insert (fun _ => true) C)
      have price : #(F.biUnion (avoid j)) < 2^(k-(j+1)) := by
        refine lt_of_le_of_lt (card_biUnion_le.trans ?_) bound
        have cap : #F ≤ #(tasks k j)+2 := by
          have := card_le_card sub
          rw [card_insert_of_notMem hp] at this
          unfold F; exact (card_insert_le _ _).trans (by have := card_insert_le (fun _ => true) C; omega)
        refine (sum_le_sum (s := F) (fun x _ => avoid_le (j := j) x)).trans ?_
        simpa using Nat.mul_le_mul_right #(small k j) cap
      obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_card_lt_card
        (price.trans_le (enough p (sub (mem_insert_self _ _)) hj))
      have far (y) (hy : y ∈ F) : j < #(diff x y) :=
        lt_of_not_ge fun le => out (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,le⟩⟩)
      obtain ⟨hit,even⟩ := (mem_filter.mp hx).2
      have lo := far (fun _ => false) (by simp [F])
      have hi := far (fun _ => true) (by simp [F])
      have e : diff x (fun _ => true) = univ \ ones x := by ext i; simp [diff,ones]
      rw [e,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at hi
      have lo' : j < #(ones x) := by simpa [diff,ones] using lo
      refine ⟨insert x C, ?_, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hp]; exact (card_insert_le _ _).trans (Nat.succ_le_succ size)
      · intro q hq
        rcases mem_insert.mp hq with rfl | h
        · exact ⟨x,mem_insert_self _ _,hit⟩
        · obtain ⟨y,hy,he⟩ := covered q h
          exact ⟨y,mem_insert_of_mem hy,he⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl | h
        · exact ⟨even,lo'.le,by omega⟩
        · exact valid y h
      · intro a ha b hb n
        rcases mem_insert.mp ha with rfl | h <;> rcases mem_insert.mp hb with rfl | t
        · contradiction
        · exact (far b (by simp [F,t])).le
        · rw [show diff a b = diff b a by ext i; simp [diff,ne_comm]]
          exact (far a (by simp [F,h])).le
        · exact sep a h b t n
  obtain ⟨C,_,covered,valid,sep⟩ := build _ (Subset.refl (tasks k j))
  refine ⟨fun x => decide (x ∈ C), ?_⟩
  constructor
  · intro x y hx hy; exact sep x (of_decide_eq_true hx) y (of_decide_eq_true hy)
  · intro x hx; exact (valid x (of_decide_eq_true hx)).2
  · intro x y hx hy; exact (valid x (of_decide_eq_true hx)).1.trans (valid y (of_decide_eq_true hy)).1.symm
  · intro S x hS
    let T := S.filter fun i => x i = true
    have task : (S,T) ∈ tasks k j := mem_biUnion.mpr ⟨S,(small_mem _).mpr hS,
      mem_image.mpr ⟨T,mem_powerset.mpr (filter_subset _ _),rfl⟩⟩
    obtain ⟨y,hy,hit⟩ := covered _ task
    refine ⟨y,decide_eq_true hy,fun i hi => ?_⟩
    simpa [T,hi] using hit i hi
end
end Floors.Matching
