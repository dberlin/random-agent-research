import WidthOne

/-! The order-four Walsh reflection and sign rounding on an eight-entry packet. -/
namespace AffineCoverRank.Octet
open Finset
noncomputable section
abbrev Four := Fin 4 → ℝ

def reflect4 (x : Four) : Four := fun i => (∑ j, x j) / 2 - x i

def signs (x : Four) : Four := fun i => Real.sign (x i)

def count (x : Four) : ℝ := ∑ i, if x i ≠ 0 then (1:ℝ) else 0

def mass (x : Four) : ℝ := ∑ i, x i ^ 2

def l1 (x : Four) : ℝ := ∑ i, |x i|

lemma invol (x : Four) : reflect4 (reflect4 x) = x := by
  funext i
  unfold reflect4
  rw [sum_sub_distrib]
  simp; ring

lemma adjoint (a b : Four) : ∑ i, reflect4 a i * b i = ∑ i, a i * reflect4 b i := by
  unfold reflect4
  simp_rw [sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul]
  ring

lemma iso (x : Four) : mass (reflect4 x) = mass x := by
  simp only [mass, sq, adjoint, invol]

lemma bound (a : Four) (i : Fin 4) : 2 * |reflect4 a i| ≤ l1 a := by
  have eq : 2 * reflect4 a i = ∑ j, if j = i then -a j else a j := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    unfold reflect4
    rw [← add_sum_erase _ _ (mem_univ i), ite_eq_left rfl]
    have h : ∑ j ∈ univ.erase i, (if j = i then -a j else a j) = ∑ j ∈ univ.erase i, a j :=
      sum_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
    rw [h]; ring
  rw [← abs_of_pos (show (0:ℝ) < 2 by norm_num), ← abs_mul, eq]
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun j _ => ?_)
  split <;> simp

private lemma classify (x : Four) (h : ∀ i, x i = 1 ∨ x i = -1) :
    (∀ i, reflect4 x i = 1 ∨ reflect4 x i = -1) ∨
    ∃ i, (reflect4 x i = 2 ∨ reflect4 x i = -2) ∧ ∀ j, j ≠ i → reflect4 x j = 0 := by
  rcases h 0 with a|a <;> rcases h 1 with b|b <;> rcases h 2 with c|c <;>
    rcases h 3 with d|d <;>
    norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, reflect4, Fin.sum_univ_succ, a,b,c,d]

private lemma sign_cases (x : ℝ) :
    (x < 0 ∧ Real.sign x = -1) ∨ (x = 0 ∧ Real.sign x = 0) ∨ (0 < x ∧ Real.sign x = 1) := by
  rcases lt_trichotomy x 0 with h|h|h
  · exact Or.inl ⟨h, by simp [Real.sign,h]⟩
  · exact Or.inr (Or.inl ⟨h, by simp [h]⟩)
  · exact Or.inr (Or.inr ⟨h, by simp [Real.sign,h,h.not_gt]⟩)

private lemma two_positive (z : Four) (hp : 0 < ∑ i, z i) (hb : ∀ i, 2 * z i ≤ ∑ j, z j) :
    2 ≤ ∑ i, Real.sign (z i) := by
  have b₀ := hb 0
  have b₁ := hb 1
  have b₂ := hb 2
  have b₃ := hb 3
  norm_num [Fin.sum_univ_succ] at hp b₀ b₁ b₂ b₃ ⊢
  have e₀ := sign_cases (z 0)
  have e₁ := sign_cases (z 1)
  have e₂ := sign_cases (z 2)
  have e₃ := sign_cases (z 3)
  grind

private lemma completed (x B : Four) (hx : x ≠ 0) (hb : ∀ i, B i = 1 ∨ B i = -1)
    (hit : ∀ i, B i * reflect4 x i = |reflect4 x i|) :
    2 ≤ ∑ i, B i * reflect4 (signs x) i := by
  have val : ∑ i, reflect4 B i * x i = l1 (reflect4 x) := by
    rw [adjoint]; exact sum_congr rfl fun i _ => hit i
  have big (i : Fin 4) : 2 * |x i| ≤ l1 (reflect4 x) := by simpa [invol] using bound (reflect4 x) i
  have pos : 0 < l1 (reflect4 x) := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    change x i ≠ 0 at hi
    exact lt_of_lt_of_le (mul_pos (by norm_num) (abs_pos.mpr hi)) (big i)
  rw [← adjoint]
  rcases classify B hb with unit|⟨i,hi,hrest⟩
  · have bh (i : Fin 4) : 2 * (reflect4 B i * x i) ≤ ∑ j, reflect4 B j * x j := by
      rw [val]
      rcases unit i with e|e <;> rw [e] <;> linarith [big i, le_abs_self (x i), neg_le_abs (x i)]
    have two := two_positive (fun i => reflect4 B i * x i) (val.symm ▸ pos) bh
    refine two.trans_eq (sum_congr rfl fun j _ => ?_)
    rcases unit j with e|e <;> simp [signs,e,Real.sign_neg]
  · have at_i (g : Four) : ∑ j, reflect4 B j * g j = reflect4 B i * g i := by
      apply sum_eq_single_of_mem i (mem_univ _)
      intro j _ hji
      rw [hrest j hji, zero_mul]
    rw [at_i] at val ⊢
    unfold signs
    rcases hi with e|e <;> rw [e] at val ⊢ <;> rcases sign_cases (x i) with ⟨_,hs⟩|⟨_,hs⟩|⟨_,hs⟩ <;> linarith

/-- Complete the zero signs against the rounded image, so removing them can
only increase the pairing. No general-position assumption is needed. -/
theorem alignment (x : Four) (hx : x ≠ 0) :
    2 ≤ ∑ i, signs (reflect4 x) i * reflect4 (signs x) i := by
  let y := reflect4 (signs x)
  let B : Four := fun i => if reflect4 x i = 0 then (if y i ≤ 0 then 1 else -1) else signs (reflect4 x) i
  have facts (i : Fin 4) : (B i = 1 ∨ B i = -1) ∧ B i * reflect4 x i = |reflect4 x i| ∧
      B i * y i ≤ signs (reflect4 x) i * y i := by
    unfold B signs
    rcases sign_cases (reflect4 x i) with ⟨h,hs⟩|⟨h,hs⟩|⟨h,hs⟩
    · simp [h.ne,hs,abs_of_neg h]
    · by_cases hy : y i ≤ 0 <;> simp [h,hy]
      linarith
    · simp [h.ne',hs,abs_of_pos h]
  exact (completed x B hx (fun i => (facts i).1) (fun i => (facts i).2.1)).trans
    (sum_le_sum fun i _ => (facts i).2.2)

lemma mass_signs (x : Four) : mass (signs x) = count x := by
  apply sum_congr rfl
  intro i _
  unfold signs
  rcases sign_cases (x i) with ⟨h,hs⟩|⟨h,hs⟩|⟨h,hs⟩
  · simp [hs,h.ne]
  · simp [h]
  · simp [hs,h.ne']

private lemma bounded (x : Four) : count x ≤ 4 := by
  calc
    _ ≤ ∑ _ : Fin 4, (1 : ℝ) := sum_le_sum fun i _ => by split <;> norm_num
    _ = 4 := by simp

private lemma l1_bound (x : Four) : 2 * l1 (reflect4 x) ≤ count (reflect4 x) * l1 x := by
  unfold count
  rw [sum_mul]
  unfold l1
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs with h
  · rw [one_mul]; exact bound x i
  · simp [not_ne_iff.mp h]

private lemma uncertainty (x : Four) (hx : x ≠ 0) : 4 ≤ count x + count (reflect4 x) := by
  have h := l1_bound (reflect4 x)
  rw [invol] at h
  have hp : 0 < l1 x := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact sum_pos' (fun _ _ => abs_nonneg _) ⟨i, mem_univ _, abs_pos.mpr hi⟩
  have hn : 0 ≤ count x := sum_nonneg fun _ _ => by split <;> norm_num
  have hn' : 0 ≤ count (reflect4 x) := sum_nonneg fun _ _ => by split <;> norm_num
  have e : 4 ≤ count x * count (reflect4 x) := by
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [h, mul_le_mul_of_nonneg_left (l1_bound x) hn]
  nlinarith [sq_nonneg (count x - count (reflect4 x))]

private lemma energy (a b : Four) :
    mass (a - reflect4 b) + mass (b - reflect4 a) =
      2 * (mass a + mass b) - 4 * ∑ i, b i * reflect4 a i := by
  have ex (x y : Four) : mass (x - y) = mass x + mass y - 2 * ∑ i, y i * x i := by
    unfold mass
    rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]; ring
  rw [ex,ex,iso,iso,adjoint]
  have e : ∑ i, reflect4 a i * b i = ∑ i, b i * reflect4 a i :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [e]; ring

private lemma sign_bound (a : Four) (i : Fin 4) : |signs a i| ≤ 1 := by
  unfold signs
  rcases sign_cases (a i) with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩ <;> norm_num [h]

private lemma top_two (a : Four) (s : Finset (Fin 4)) (hs : s.card ≤ 2) :
    ∑ i ∈ s, |reflect4 (signs a) i| ≤ 2 := by
  have small (t : Finset (Fin 4)) : |∑ i ∈ t, signs a i| ≤ (t.card : ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using (sum_le_sum (s := t) (fun i _ => sign_bound a i))
  have hc : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hc with h|h|h
  · simp [card_eq_zero.mp h]
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    have h' : l1 (signs a) ≤ 4 := by
      simpa [l1] using (sum_le_sum (s := univ) (fun i _ => sign_bound a i))
    rw [sum_singleton]
    linarith [bound (signs a) i]
  · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h
    rw [sum_pair hij]
    have less : |reflect4 (signs a) i - reflect4 (signs a) j| ≤ 2 := by
      unfold reflect4
      rw [sub_sub_sub_cancel_left]
      linarith [abs_sub (signs a j) (signs a i), sign_bound a i, sign_bound a j]
    have more : |reflect4 (signs a) i + reflect4 (signs a) j| ≤ 2 := by
      have e := small ((univ.erase i).erase j)
      have hj : j ∈ (univ : Finset (Fin 4)).erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
      rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ _)] at e
      norm_num at e
      unfold reflect4
      rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ hj]
      convert e using 2
      ring
    rw [abs_le] at less more
    cases le_total 0 (reflect4 (signs a) i) with
    | inl hi => rw [abs_of_nonneg hi]; exact (abs_le.mpr (by constructor <;> linarith) : |reflect4 (signs a) j| ≤ 2 - reflect4 (signs a) i) |> fun e => by linarith
    | inr hi => rw [abs_of_nonpos hi]; exact (abs_le.mpr (by constructor <;> linarith) : |reflect4 (signs a) j| ≤ 2 + reflect4 (signs a) i) |> fun e => by linarith

private lemma sparse_side (a b : Four) (hs : count (b - reflect4 a) < 3) :
    -2 ≤ ∑ i, signs b i * reflect4 (signs a) i := by
  by_cases ha : a = 0
  · norm_num [ha,signs,reflect4]
  let s := univ.filter fun i => (b - reflect4 a) i ≠ 0
  have card : s.card ≤ 2 := by
    unfold count at hs
    rw [← sum_filter] at hs
    have c : (s.card : ℝ) < 3 := by simpa only [sum_const,nsmul_eq_mul,mul_one] using hs
    have : s.card < 3 := by exact_mod_cast c
    omega
  let d := fun i => signs (reflect4 a) i * reflect4 (signs a) i - signs b i * reflect4 (signs a) i
  have gap : ∑ i, d i ≤ 4 := by
    have e : ∑ i ∈ s, d i = ∑ i, d i := by
      refine sum_subset (filter_subset _ _) ?_
      intro i hi hni
      have hi' : b i = reflect4 a i := by simpa [s,Pi.sub_apply,sub_eq_zero] using hni
      simp [d,signs,hi']
    rw [← e]
    calc
      _ ≤ ∑ i ∈ s, 2 * |reflect4 (signs a) i| := by
        refine sum_le_sum fun i _ => ?_
        unfold d
        rw [← sub_mul]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        linarith [abs_sub (signs (reflect4 a) i) (signs b i), sign_bound (reflect4 a) i, sign_bound b i]
      _ ≤ 4 := by rw [← mul_sum]; linarith [top_two a s card]
  unfold d at gap
  rw [sum_sub_distrib] at gap
  linarith [alignment a ha]

/-- Four times the normalized masked energy. Completely cancelled packets
cost at most a quarter of their support; a live packet pays for its excess. -/
theorem charge (a b : Four) :
    mass (signs a - reflect4 (signs b)) + mass (signs b - reflect4 (signs a)) ≤
    count a + count b + 4 * (count (a - reflect4 b) + count (b - reflect4 a)) := by
  have cap : count a + count b ≤ 8 := by linarith [bounded a,bounded b]
  by_cases hz : a - reflect4 b = 0
  · have hb : b = reflect4 a := by rw [sub_eq_zero.mp hz,invol]
    by_cases ha : a = 0
    · subst b
      simp [ha, signs, reflect4, mass, count]
    rw [energy,mass_signs,mass_signs]
    have ec : count (a - reflect4 b) + count (b - reflect4 a) = 0 := by simp [hb,count,invol]
    have ea := alignment a ha
    rw [ec, hb]
    rw [hb] at cap
    linarith
  · have hit : 4 ≤ count (a - reflect4 b) + count (b - reflect4 a) := by
      have e : reflect4 (a - reflect4 b) = -(b - reflect4 a) := by
        have h' (x y : Four) : reflect4 (x-y) = reflect4 x - reflect4 y := by
          funext i
          simp only [reflect4,Pi.sub_apply,sum_sub_distrib]; ring
        rw [h',invol,neg_sub]
      have u := uncertainty _ hz
      rwa [e, show ∀ z : Four, count (-z) = count z by intro z; simp [count]] at u
    by_cases hm : count (a - reflect4 b) + count (b - reflect4 a) < 6
    · have cross : -2 ≤ ∑ i, signs b i * reflect4 (signs a) i := by
        by_cases hb : count (b - reflect4 a) < 3
        · exact sparse_side a b hb
        · rw [← adjoint]
          simpa only [mul_comm] using sparse_side b a (by linarith)
      rw [energy, mass_signs, mass_signs]
      linarith
    have hsub (x y : Four) : mass (x-y) ≤ 2 * (mass x + mass y) := by
      unfold mass
      rw [← sum_add_distrib,mul_sum]
      exact sum_le_sum fun i _ => by simp only [Pi.sub_apply]; nlinarith [sq_nonneg (x i + y i)]
    have h₁ := hsub (signs a) (reflect4 (signs b))
    have h₂ := hsub (signs b) (reflect4 (signs a))
    simp only [iso,mass_signs] at h₁ h₂
    linarith

end
end AffineCoverRank.Octet
