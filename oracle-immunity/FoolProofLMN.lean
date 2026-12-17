module
public import FoolProofSlice

@[expose] public section
noncomputable section
namespace Oracle.PH.Fool
open Finset
open scoped Classical
variable {n w d t : ℕ}

def nor (s : Finset (Test n)) : Test n := fun x => decide (∀ g ∈ s, g x = false)

def Form (w : ℕ) : ℕ → Test n → Prop
  | 0, f => Tree 1 f
  | d+1, f => ∃ s : Finset (Test n), s.card ≤ w ∧ (∀ g ∈ s, Form w d g) ∧ f = nor s

def colors (t : ℕ) := 16*t+1
instance (t : ℕ) : NeZero (colors t) := ⟨by unfold colors; omega⟩

def run (t : ℕ) : ℕ → (Test n → ℚ) → Test n → ℚ
  | 0, cost, f => cost f
  | d+1, cost, f => ∑ j : Fin (colors t), avg (fun r : Mask n (colors t) =>
    run t d cost (fun x => f (slice j r x)))

theorem Tree.pad {k : ℕ} {f : Test n} (h : Tree k f) (ht : k ≤ t) : Tree t f := by
  induction h generalizing t with
  | const => exact .const ..
  | query i g _ ih =>
    cases t with
    | zero => omega
    | succ t => exact .query i g (fun b => ih b (by omega))

theorem tail_run (f : Test n) (t d : ℕ) :
    tail (colors t ^ d * t) (val f) ≤
      run t d (fun g => if Tree t g then 0 else 1) f := by
  induction d generalizing f with
  | zero =>
    simp only [run,pow_zero,one_mul]
    split
    · next h => exact (h.tail_zero le_rfl).le
    exact tail_le_one ..
  | succ d ih =>
    rw [pow_succ',mul_assoc]
    refine (partition_tail (q := colors t) (val f) _).trans ?_
    exact sum_le_sum (fun _ _ => avg_mono (fun _ => ih _))


def miss (t : ℕ) (f : Test n) : ℚ := if Tree t f then 0 else 1

theorem sum_image_bound {α : Type} [DecidableEq α] (f : α → α) (s : Finset α) (g : α → ℚ)
    (hg : ∀ x, 0 ≤ g x) : ∑ y ∈ s.image f, g y ≤ ∑ x ∈ s, g (f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [image_insert,sum_insert ha]
    by_cases h : f a ∈ s.image f
    · rw [insert_eq_of_mem h]; exact ih.trans (le_add_of_nonneg_left (hg _))
    rw [sum_insert h]; exact add_le_add le_rfl ih

set_option maxHeartbeats 900000 in
theorem run_nor (s : Finset (Test n)) (t d : ℕ) :
    run t (d+1) (miss t) (nor s) ≤ (colors t : ℚ) *
      ((colors t : ℚ)^d * reserve t + ∑ g ∈ s, run t d (miss t) g) := by
  induction d generalizing s with
  | zero =>
    have hn (g : Test n) : 0 ≤ miss t g := by unfold miss; split <;> norm_num
    have hh (j : Fin (colors t)) : avg (fun r : Mask n (colors t) =>
        miss t (fun x => nor s (slice j r x))) ≤ reserve t + ∑ g ∈ s, miss t g := by
      by_cases hgood : ∀ g ∈ s, Tree t g
      · have hc : Cert t false (nor s) := by
          intro x hx
          simp [nor] at hx
          obtain ⟨g,hg,he⟩ := hx
          obtain ⟨z,hz,ht⟩ := (hgood _ hg).cert true x he
          exact ⟨z,hz,fun y hy => by simp [nor]; exact ⟨g,hg,ht y hy⟩⟩
        apply le_trans _ (le_add_of_nonneg_right (sum_nonneg (fun g _ => hn g)))
        have hh := switching j hc t
        refine le_trans (avg_mono ?_) hh
        intro r
        unfold miss bad
        split_ifs <;> first | contradiction | norm_num
      · push Not at hgood
        obtain ⟨g,hg,he⟩ := hgood
        apply le_trans _ (le_add_of_nonneg_left (reserve_pos t).le)
        apply le_trans _ (single_le_sum (f := miss t) (fun g _ => hn g) hg)
        rw [show miss t g = 1 by simp [miss,he]]
        apply le_trans _ (avg_const (α := Mask n (colors t)) 1).le
        exact avg_mono (fun _ => by unfold miss; split <;> norm_num)
    simp only [run,pow_zero,one_mul]
    simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_card_nsmul univ _ _ (fun j _ => hh j)
  | succ d ih =>
    have aux (j : Fin (colors t)) (r : Mask n (colors t)) :
        run t (d+1) (miss t) (fun x => nor s (slice j r x)) ≤ (colors t : ℚ) *
          ((colors t : ℚ)^d * reserve t +
            ∑ g ∈ s, run t d (miss t) (fun x => g (slice j r x))) := by
      let shift := fun (g : Test n) x => g (slice j r x)
      have e : (fun x => nor s (slice j r x)) = nor (s.image shift) := by
        funext x; simp [nor,shift]
      rw [e]
      apply (ih _).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add_right
      have hn (d : ℕ) (f : Test n) : 0 ≤ run t d (miss t) f := by
        induction d generalizing f with
        | zero => simp only [run,miss]; split <;> norm_num
        | succ d hi =>
          apply sum_nonneg
          intro j _
          exact (avg_const (α := Mask n (colors t)) 0).symm.le.trans (avg_mono (fun _ => hi _))
      exact sum_image_bound shift s (run t d (miss t)) (hn d)
    rw [run]
    apply le_trans (sum_le_sum (fun j _ => avg_mono (aux j)))
    have hadd {α : Type} [Fintype α] [Nonempty α] (a : ℚ) (g : α → ℚ) :
        avg (fun x => a + g x) = a + avg g := by
      have he : avg (fun x : α => a + g x) = avg (fun _ : α => a) + avg g := by
        unfold avg; rw [sum_add_distrib,add_div]
      rw [he,avg_const]
    simp_rw [avg_mul,hadd,avg_sum]
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      sum_comm,pow_succ',mul_assoc]
    exact le_rfl

theorem lmn (ht : 1 ≤ t) {f : Test n} (h : Form w d f) :
    tail (colors t ^ d * t) (val f) ≤ ((colors t : ℚ)*(w+1))^d * reserve t := by
  apply (tail_run f t d).trans
  change run t d (miss t) f ≤ _
  induction d generalizing f with
  | zero =>
    change Tree 1 f at h
    have he := h.pad ht
    simpa [run,miss,he] using (reserve_pos t).le
  | succ d ih =>
    obtain ⟨s,hs,hg,rfl⟩ := h
    apply (run_nor s t d).trans
    let B := ((colors t : ℚ)*(w+1))^d * reserve t
    have hb : 0 ≤ B := mul_nonneg (by positivity) (reserve_pos t).le
    have hc : (colors t : ℚ)^d * reserve t ≤ B := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (le_mul_of_one_le_right (by positivity) (by simp)) _) (reserve_pos t).le
    have hsum : (∑ g ∈ s, run t d (miss t) g) ≤ w * B := by
      have hh := sum_le_card_nsmul s _ B (fun g h => ih (hg g h))
      rw [nsmul_eq_mul] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hb)
    apply (mul_le_mul_of_nonneg_left (add_le_add hc hsum) (by positivity : 0 ≤ (colors t : ℚ))).trans
    unfold B
    rw [pow_succ]; exact le_of_eq (by ring)

#print axioms lmn
end Oracle.PH.Fool
