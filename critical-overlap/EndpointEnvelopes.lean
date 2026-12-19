module
public import KilledKernel

@[expose] public section
namespace CriticalOverlap.Walk
noncomputable section
open Real Finset
open scoped Classical
variable {α : Type} [Fintype α] (p : Walk α)

private lemma avg_unit {n : ℕ} {f : (Fin n → α) → ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : 0 ≤ p.avg n f ∧ p.avg n f ≤ 1 := by
  constructor
  · simpa using p.avg_mono (f := fun _ => 0) (fun x => (hf x).1)
  · simpa using p.avg_mono (g := fun _ => 1) (fun x => (hf x).2)

private lemma hit_unit (u x : ℝ) : 0 ≤ hit u x ∧ hit u x ≤ 1 := by
  unfold hit
  split <;> simp

private lemma run_unit {m : ℕ} {f : ℝ → ℝ} (h : ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : 0 ≤ p.run m f h ∧ p.run m f h ≤ 1 := by
  apply p.avg_unit
  intro x
  unfold alive
  split <;> simp [hf]

lemma lowerTest_bounds (m T : ℕ) (A D u : ℝ) :
    0 ≤ p.lowerTest m T A D u ∧ p.lowerTest m T A D u ≤ 1 :=
  p.run_unit A fun _ => p.avg_unit fun _ => hit_unit _ _

lemma upperTest_bounds (m T : ℕ) (A K D u : ℝ) :
    0 ≤ p.upperTest m T A K D u ∧ p.upperTest m T A K D u ≤ 1 :=
  p.run_unit (A+K) fun _ => p.avg_unit fun _ => hit_unit _ _

private lemma run_compare {m : ℕ} {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ y, 0 ≤ g y) (hfg : ∀ x y, x ≤ y → f x ≤ g y) :
    p.run m f a ≤ p.run m g b := by
  apply p.avg_mono
  intro z
  by_cases ha : p.above m a z
  · have hb : p.above m b z := fun i => (ha i).trans (add_le_add_left hab _)
    simpa [alive, ha, hb] using hfg (a + p.pos m z) (b + p.pos m z) (by linarith)
  simp only [alive, ite_eq_right ha, zero_mul]
  split <;> simp [hg]

private lemma pad_avg (t n : ℕ) (f : (Fin (t+n) → α) → ℝ) :
    p.avg (t+n) f = p.avg t (fun x => p.avg n (fun y => f (Fin.append x y))) := by
  rw [avg, ← Equiv.sum_comp (Fin.appendEquiv t n), Fintype.sum_prod_type, avg]
  refine sum_congr rfl fun x _ => ?_
  rw [avg, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  change (∏ i, p.w (Fin.append x y i)) * f (Fin.append x y) = _
  rw [Fin.prod_univ_add]
  simp [mul_assoc]

private lemma padded_prefix {t n : ℕ} (x : Fin t → α) (y : Fin n → α) (s : Fin (t+1)) :
    (∑ i : Fin t with i.val < s.val, p.z (x i)) ≤ p.maxPos (t+n) (Fin.append x y) := by
  have h (i : Fin n) : ¬ t + i.val < s.val := by omega
  have he := (p.maxPos_le_iff (t+n) (Fin.append x y) _).mp le_rfl ⟨s.val, by omega⟩
  rw [sum_filter, Fin.sum_univ_add] at he
  rw [sum_filter]
  simpa [h] using he

private lemma padded_pos {t n : ℕ} (x : Fin t → α) (y : Fin n → α) :
    p.pos t x ≤ p.maxPos (t+n) (Fin.append x y) := by
  simpa [pos] using p.padded_prefix x y (Fin.last t)

theorem test_envelopes (m T t : ℕ) (ht : t ≤ T) (A K D u d x : ℝ)
    (hd : |d| ≤ D) (hu : 0 ≤ u) (hx : A ≤ x) (hx' : x ≤ A+K) :
    p.lowerTest m T A D u ≤ p.run (m+t) (fun z => hit u (z+d)) x ∧
    p.run (m+t) (fun z => hit u (z+d)) x ≤ p.upperTest m T A K D u := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [run_add]
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  constructor
  · apply p.run_compare hx (fun b => (p.run_unit b (fun _ => hit_unit _ _)).1)
    intro a b hab
    rw [pad_avg, run]
    apply p.avg_mono
    intro z
    refine le_trans ?_ (p.avg_const n _).le
    apply p.avg_mono
    intro y
    by_cases h : u ≤ a - D - p.reversedSign.maxPos (t+n) (Fin.append z y)
    · have hb : p.above t b z := by
        intro s
        have hs := p.reversedSign.padded_prefix z y s
        simp only [reversedSign, sum_neg_distrib] at hs
        change -(∑ i : Fin t with i.val < s.val, p.z (z i)) ≤
          p.reversedSign.maxPos (t+n) (Fin.append z y) at hs
        linarith
      have he := p.reversedSign.padded_pos z y
      rw [show p.reversedSign.pos t z = -p.pos t z by simp [pos, reversedSign]] at he
      have hh : u ≤ b + p.pos t z + d := by linarith
      simp [alive, hb, hit, h, hh]
    simp only [hit, ite_eq_right h, alive]
    split_ifs <;> norm_num
  · apply p.run_compare hx' (fun _ => (p.avg_unit fun _ => hit_unit _ _).1)
    intro a b hab
    rw [run, pad_avg]
    apply p.avg_mono
    intro z
    refine le_trans (p.avg_const n _).symm.le ?_
    apply p.avg_mono
    intro y
    have he := p.padded_pos z y
    unfold alive hit
    split_ifs <;> first | norm_num1; done | linarith

end
end CriticalOverlap.Walk
