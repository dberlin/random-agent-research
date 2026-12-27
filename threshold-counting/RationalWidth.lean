module

public import RationalProduct
public import RationalInput

@[expose] public section

namespace ThresholdCounting

/-- Binary length after reduction, including the possible numerator zero. -/
lemma scalarBits_le_of_abs {q : ℚ} {b : ℕ} (den : q.den ≤ 2^b) (h : |q| ≤ 1) :
    scalarBits q ≤ 2 * (b+1) := by
  have hnum : q.num.natAbs ≤ q.den := by
    have hh := h
    conv_lhs at hh => rw [← Rat.num_div_den q,abs_div,abs_of_nonneg (show 0 ≤ (q.den : ℚ) by positivity)]
    rw [div_le_iff₀ (by exact_mod_cast q.den_pos),one_mul,← Int.cast_abs,← Int.natCast_natAbs] at hh
    exact_mod_cast hh
  have hd := (Nat.log_mono_right (b := 2) den).trans_eq (Nat.log_pow (by decide) _)
  have hn := (Nat.log_mono_right (b := 2) hnum).trans hd
  unfold scalarBits; omega

namespace ProductPanel

variable {I : Type} {A : I → Type} {l : Test A} {d D E : ℕ}

def Over (z : ℚ × ℚ) (D : ℕ) := z.1.den ∣ D ∧ z.2.den ∣ D

lemma over_mul {z w : ℚ × ℚ} (hz : Over z D) (hw : Over w E) : Over (mul z w) (D*E) := by
  have p {a b : ℚ} (ha : a.den ∣ D) (hb : b.den ∣ E) : (a*b).den ∣ D*E :=
    (Rat.mul_den_dvd ..).trans (mul_dvd_mul ha hb)
  exact ⟨(Rat.sub_den_dvd_lcm ..).trans (Nat.lcm_dvd (p hz.1 hw.1) (p hz.2 hw.2)),
    (Rat.add_den_dvd_lcm ..).trans (Nat.lcm_dvd (p hz.1 hw.2) (p hz.2 hw.1))⟩

/-- One denominator per factor occurrence, not per evaluation. Unused
factors may still be charged. This certificate is not run by the solver. -/
inductive Clears : Test A → ℕ → Prop where
  | nil : Clears [] 1
  | cons {t : RationalFactor A} {ts : Test A} {m n : ℕ} (hm : 0 < m)
      (all : ∀ x, Over (t.eval x) m) (rest : Clears ts n) : Clears (t :: ts) (m*n)
  | pad {ts : Test A} {m n : ℕ} (hm : 0 < m) (rest : Clears ts n) : Clears ts (m*n)

lemma Clears.pos (h : Clears l D) : 0 < D := by induction h <;> positivity

lemma Clears.eval_over (h : Clears l D) (x : Word A) : Over (eval x l) D := by
  induction h with
  | nil => simp [eval,Over]
  | cons _ all _ ih => exact over_mul (all x) ih
  | pad _ _ ih => exact ⟨dvd_mul_of_dvd_right ih.1 _, dvd_mul_of_dvd_right ih.2 _⟩

lemma Clears.append {r : Test A} (h : Clears l D) (g : Clears r E) : Clears (l ++ r) (D*E) := by
  induction h with
  | nil => simpa
  | cons hm all _ ih => rw [mul_assoc,List.cons_append]; exact .cons hm all ih
  | pad hm _ ih => rw [mul_assoc]; exact .pad hm ih

lemma Clears.conj (h : Clears l D) : Clears (l.map bar) D := by
  induction h with
  | nil => exact .nil
  | cons hm all _ ih =>
    rw [List.map_cons]
    exact .cons hm (fun x => by simpa [Over,bar] using all x) ih
  | pad hm _ ih => exact .pad hm ih

section
variable [DecidableEq I]

lemma Clears.restrict (h : Clears l D) (S : Finset I) (x : Word A) : Clears (active S x l) D := by
  induction h with
  | nil => exact .nil
  | cons hm all _ ih =>
    rw [active]; split
    · exact .pad hm ih
    · exact .cons hm (fun y => all (pin S x y)) ih
  | pad hm _ ih => exact .pad hm ih

lemma Clears.child (h : Clears l D) (S : Finset I) (x y : Word A) :
    Clears (ProductPanel.child l S x y) (D^2) := by
  rw [sq]; exact (h.restrict S y).append (h.restrict S x).conj

/-- Arbitrary history of Gram descents, including repeated prefixes. -/
inductive Descends (root : Test A) : ℕ → Test A → Prop where
  | root : Descends root 0 root
  | step {j : ℕ} {t : Test A} (h : Descends root j t) (S : Finset I) (x y : Word A) :
      Descends root (j+1) (child t S x y)

lemma Descends.width {r : Test A} {j : ℕ} (path : Descends r j l) (h : Clears r D) :
    Clears l (D^(2^j)) := by
  induction path with
  | root => simpa
  | step _ S x y ih => rw [pow_succ (2:ℕ),pow_mul]; exact ih.child S x y

end

lemma eval_norm (h : Valid l d) (x : Word A) : ‖value l x‖ ≤ 1 := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [value_cons,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ih fun s hs => h s (List.mem_cons_of_mem _ hs))).trans
      ((h t (by simp)).2.1 x)

lemma eval_abs (h : Valid l d) (x : Word A) :
    |(eval x l).1| ≤ 1 ∧ |(eval x l).2| ≤ 1 := by
  have a := (Complex.abs_re_le_norm (value l x)).trans (eval_norm h x)
  have b := (Complex.abs_im_le_norm (value l x)).trans (eval_norm h x)
  simp [value,phaseValue] at a b
  constructor
  · exact_mod_cast a
  · exact_mod_cast b

lemma eval_bits (h : Valid l d) (c : Clears l D) {b : ℕ} (hb : D ≤ 2^b) (x : Word A) :
    scalarBits (eval x l).1 ≤ 2*(b+1) ∧ scalarBits (eval x l).2 ≤ 2*(b+1) := by
  have e := c.eval_over x
  have f := eval_abs h x
  exact ⟨scalarBits_le_of_abs ((Nat.le_of_dvd c.pos e.1).trans hb) f.1,
    scalarBits_le_of_abs ((Nat.le_of_dvd c.pos e.2).trans hb) f.2⟩

lemma sum_den {α : Type} (f : α → ℚ) (u : List α) (h : ∀ i, (f i).den ∣ D) :
    (u.map f).sum.den ∣ D := by
  induction u with
  | nil => simp
  | cons i u ih =>
    rw [List.map_cons,List.sum_cons]
    exact (Rat.add_den_dvd_lcm ..).trans (Nat.lcm_dvd (h i) ih)

/-- Each child returns its own fresh average. There is no denominator
contribution from any deeper score or matrix. -/
lemma mean_bits (h : Valid l d) (c : Clears l D) {b m : ℕ} (hb : D ≤ 2^b) (hm : 0 < m)
    (words : Fin m → Word A) : scalarBits (realMean l words) ≤ 2*(b + (Nat.log 2 m + 1) + 1) := by
  let f := fun i => (eval (words i) l).1
  have hs := sum_den f (List.finRange m) (fun i => (c.eval_over (words i)).1)
  apply scalarBits_le_of_abs
  · have e : ((m : ℚ)⁻¹).den = m := by rw [Rat.den_inv_of_ne_zero (by positivity)]; simp
    rw [realMean,div_eq_mul_inv,pow_add]
    refine (Nat.le_of_dvd (Nat.mul_pos c.pos hm) ((Rat.mul_den_dvd ..).trans (mul_dvd_mul hs (dvd_of_eq e)))).trans ?_
    exact Nat.mul_le_mul hb (Nat.lt_pow_succ_log_self (by decide) m).le
  · rw [realMean,abs_div,abs_of_nonneg (show 0 ≤ (m : ℚ) by positivity),div_le_iff₀ (by positivity),
      one_mul,← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    have bound := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (eval_abs h (words j)).1)
    simpa using bound

/-- A literal table may omit repeated rows. The denominator product charges
only the two binary payloads of each displayed entry. -/
def tableCost (rows : List (ℚ × ℚ)) := (rows.map fun z => scalarBits z.1 + scalarBits z.2).sum

lemma table_clears (rows : List (ℚ × ℚ)) :
    ∃ D, 0 < D ∧ D ≤ 2^tableCost rows ∧ ∀ z ∈ rows, Over z D := by
  induction rows with
  | nil => exact ⟨1,by decide,by simp [tableCost],by simp⟩
  | cons z rows ih =>
    obtain ⟨D,hD,hd,r⟩ := ih
    have den (q : ℚ) : q.den ≤ 2^scalarBits q :=
      (Nat.le_mul_of_pos_right q.den (Nat.succ_pos _)).trans (scalarBits_bound q)
    refine ⟨(z.1.den*z.2.den)*D,by positivity,?_,?_⟩
    · change _ ≤ 2^(scalarBits z.1 + scalarBits z.2 + tableCost rows)
      rw [pow_add,pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul (den _) (den _)) hd
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact ⟨dvd_mul_of_dvd_left (dvd_mul_right ..) _,dvd_mul_of_dvd_left (dvd_mul_left ..) _⟩
      · exact ⟨dvd_mul_of_dvd_right (r w hw).1 _,dvd_mul_of_dvd_right (r w hw).2 _⟩

def payload (rows : RationalFactor A → List (ℚ × ℚ)) (l : Test A) :=
  (l.map fun t => tableCost (rows t)).sum

lemma root_clears (rows : RationalFactor A → List (ℚ × ℚ))
    (hr : ∀ t ∈ l, ∀ x, t.eval x ∈ rows t) :
    ∃ D, Clears l D ∧ D ≤ 2^payload rows l := by
  induction l with
  | nil => exact ⟨1,.nil,by simp [payload]⟩
  | cons t l ih =>
    obtain ⟨D,c,hD⟩ := ih (fun u hu => hr u (List.mem_cons_of_mem _ hu))
    obtain ⟨E,p,hE,s⟩ := table_clears (rows t)
    refine ⟨E*D,.cons p (fun x => s _ (hr t (by simp) x)) c,?_⟩
    change _ ≤ 2^(tableCost (rows t) + payload rows l)
    rw [pow_add]; exact Nat.mul_le_mul hE hD

theorem Descends.mean_payload [DecidableEq I] {r : Test A} {j m : ℕ}
    (path : Descends r j l) (rows : RationalFactor A → List (ℚ × ℚ))
    (hr : ∀ t ∈ r, ∀ x, t.eval x ∈ rows t) (hv : Valid r (d+j)) (hm : 0 < m)
    (words : Fin m → Word A) :
    scalarBits (realMean l words) ≤ 2*(payload rows r * 2^j + (Nat.log 2 m + 1) + 1) := by
  obtain ⟨D,c,hD⟩ := root_clears rows hr
  have valid : Valid l d := by
    clear words
    induction path generalizing d with
    | root => exact hv
    | step _ S x y ih =>
      exact child_valid (ih (d := d+1) (by simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hv)) S x y
  exact mean_bits valid (path.width c) (by rw [pow_mul (2:ℕ)]; gcongr) hm words

end ProductPanel
end ThresholdCounting
