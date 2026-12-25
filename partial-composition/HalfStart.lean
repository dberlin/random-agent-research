module
public import ParityStage
import all ParityExtend
import all ParityDistance
import all ParityPadding
import all LinearGreedy

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead Greedy
open scoped Classical
noncomputable section
variable {m N : ℕ}

/-- A constant positive column triples the total positive weight, whereas
    the greedy choice costs at most twice that weight. -/
private theorem run_negative (z : Fin m) (k : ℕ) (w : Finset (Fin m) → ℕ)
    (pos : ∀ v, 0 < w v) (j : Fin k) :
    ∃ i, run (Equiv.refl _) k (Greedy.pack w) j i = false := by
  induction k generalizing w with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [run, Fin.cons_zero]
      by_contra! h
      have allTrue (i : Fin m) : pick (Equiv.refl _) (Greedy.pack w) i = true := by simpa using h i
      have bound := Greedy.step (Equiv.refl _) w
      rw [cost_pack] at bound
      have triple (v : Finset (Fin m)) : Greedy.factor v (pick (Equiv.refl _) (Greedy.pack w)) = 3 := by
        norm_num [Greedy.factor, allTrue]
      simp_rw [triple] at bound
      rw [← sum_mul] at bound
      have nz : 0 < ∑ v ∈ rows (Fin m), w v :=
        sum_pos (fun v _ => pos v) ⟨{z}, by simp [rows]⟩
      omega
    · rw [run, Fin.cons_succ, advance_pack]
      apply ih
      intro v
      apply Nat.mul_pos (pos v)
      unfold Greedy.factor
      split <;> decide

private theorem mask_ext {f g : Mask m} (h : ∀ x, f.val x = g.val x) : f = g := by
  cases f; cases g
  congr 1
  exact funext h

private theorem recover_bits (U : Finset (Fin m)) : support (bitMask U) = U := by
  ext i
  have eval (j : Fin m) : -sgn ((2^i.val : ℕ).testBit j.val) =
      if j = i then -1 else 1 := by
    by_cases h : j = i
    · subst j; simp [sgn]
    · have ne : i.val ≠ j.val := fun e => h (Fin.ext e.symm)
      simp [sgn, ne, h]
  rw [support, Finset.mem_filter, and_iff_right (mem_univ i)]
  have eq : (bitMask U).val (2^i.val) = ∏ j ∈ U, if j = i then (-1 : ℝ) else 1 :=
    prod_congr rfl (fun j _ => eval j)
  rw [eq, prod_ite_eq']
  by_cases hi : i ∈ U <;> norm_num [hi]

private theorem all_masks (g : Mask m) : bitMask (support g) = g := by
  apply mask_ext
  intro x
  rw [mask_bits g]
  change (∏ i ∈ support g, -sgn (x.testBit i.val)) = _
  apply prod_congr rfl
  intro i _
  cases x.testBit i.val <;> simp [sgn]

private theorem mask_family (hm : 0 < m) :
    ∃ S : Finset (Mask m), (∀ g, g ∈ S ↔ g.val 1 = -1) ∧ 2^(m - 1) ≤ S.card := by
  let z : Fin m := ⟨0, hm⟩
  let T := (univ.erase z).powerset
  let f := fun U => bitMask (insert z U)
  have out (U) (h : U ∈ T) : z ∉ U := fun hz => notMem_erase z univ (mem_powerset.mp h hz)
  have inv (U) (h : U ∈ T) : (support (f U)).erase z = U := by
    unfold f
    rw [recover_bits, erase_insert (out U h)]
  have low (g : Mask m) : z ∈ support g ↔ g.val 1 = -1 := by simp [support, z]
  refine ⟨T.image f, fun g => ?_, ?_⟩
  · rw [← low, mem_image]
    constructor
    · rintro ⟨U, _, rfl⟩
      simp [f, recover_bits]
    · intro hg
      refine ⟨(support g).erase z, mem_powerset.mpr (erase_subset_erase z (subset_univ _)), ?_⟩
      simp only [f, insert_erase hg, all_masks]
  · have inj : Set.InjOn f T := by
      intro U hu V hv e
      rw [← inv U hu, e, inv V hv]
    rw [card_image_of_injOn inj]
    simp [T, card_erase_of_mem]

private theorem flip_twice (f g : Mask m) : joinMask f (joinMask f g) = g := by
  apply mask_ext
  intro x
  simp only [joinMask, ← mul_assoc, f.sq, one_mul]

private theorem column_average (z : Fin (labels N))
    (S : Finset (Mask (labels N))) (mem : ∀ g, g ∈ S ↔ g.val 1 = -1) (j : Group N) :
    (S.card : ℝ) / 2 ≤ ∑ g ∈ S, if g.val (column N j) = -1 then (1 : ℝ) else 0 := by
  by_cases h : ∀ g ∈ S, g.val (column N j) = -1
  · rw [sum_congr rfl (g := fun _ => (1 : ℝ)) (fun g hg => ite_eq_left (h g hg))]
    simp
  push Not at h
  obtain ⟨g,hg,pos⟩ := h
  obtain ⟨i,hi⟩ := run_negative z (groups N) (fun _ => 1) (fun _ => by decide) j
  change greedyColumns (Equiv.refl _) (groups N) j i = false at hi
  let a := bitMask {i}
  have neg : a.val (column N j) = -1 := by simp [a, bitMask_column, hi, sgn]
  obtain ⟨f,low,flip⟩ : ∃ f : Mask (labels N), f.val 1 = 1 ∧ f.val (column N j) = -1 := by
    by_cases e : a.val 1 = -1
    · exact ⟨joinMask a g, by simp [joinMask, e, (mem g).mp hg],
        by simp [joinMask, neg, g.sign _ pos]⟩
    · exact ⟨a, a.sign _ e, neg⟩
  have maps (b) (hb : b ∈ S) : joinMask f b ∈ S := by
    rw [mem]; simp [joinMask, low, (mem b).mp hb]
  let p (b : Mask (labels N)) : ℝ := if b.val (column N j) = -1 then 1 else 0
  have eq : (∑ b ∈ S, p b) = ∑ b ∈ S, (1 - p b) := by
    refine sum_bij' (fun b _ => joinMask f b) (fun b _ => joinMask f b) maps maps
      (fun b _ => flip_twice f b) (fun b _ => flip_twice f b) ?_
    intro b _
    by_cases e : b.val (column N j) = -1
    · norm_num [p, joinMask, flip, e]
    · norm_num [p, joinMask, flip, b.sign _ e]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at eq
  change _ ≤ ∑ b ∈ S, p b
  linarith

theorem initial_masks {N : ℕ} (large : 16 ≤ depth N) :
    ∃ S : Finset (Mask (labels N)), (∀ g, g ∈ S ↔ g.val 1 = -1) ∧
      2^(labels N - 1) ≤ S.card ∧
      (S.card : ℝ) * (groups N / 2 : ℝ) ≤ ∑ g ∈ S, ((active N g).card : ℝ) := by
  have hm : 0 < labels N := by
    have h := (base_size large).trans ((Nat.le_self_pow (by decide : 8 ≠ 0) N).trans (label_bound N))
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e] at h
    norm_num at h
  obtain ⟨S,mem,size⟩ := mask_family hm
  refine ⟨S,mem,size,?_⟩
  calc
    _ = ∑ _ : Group N, (S.card : ℝ) / 2 := by simp [Group]; ring
    _ ≤ ∑ j : Group N, ∑ g ∈ S, if g.val (column N j) = -1 then (1 : ℝ) else 0 :=
      sum_le_sum fun j _ => column_average ⟨0,hm⟩ S mem j
    _ = _ := by rw [sum_comm]; simp [active]

#check initial_masks
#print axioms initial_masks
end
end PartialComposition.Secret.Linear.ParityPrice
