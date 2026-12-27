module

public import JumpCharge
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace SignedPairing
open Finset Function

/-- `none` is live, `some s` is pinned to sign `s`. -/
abbrev State (I : Type*) := I → Option Bool
abbrev Test (I : Type*) := State I → ℝ

def weight (a : ℝ) : Option Bool → ℝ
  | none => a
  | some _ => (1 - a) / 2

variable {I : Type*} [DecidableEq I] {i j : I} {a : ℝ} {R S H : Finset I}

def avg (a : ℝ) (i : I) (f : Test I) : Test I := fun x =>
  ∑ s, weight a s * f (update x i s)

def contrast (i : I) (f : Test I) : Test I := fun x =>
  (f (update x i (some true)) - f (update x i (some false))) / 2

def Supported (i : I) (b : Test I) := ∀ x, x i ≠ none → b x = 0

private theorem avg_apply (a : ℝ) (i : I) (f : Test I) (x : State I) :
    avg a i f x = a * f (update x i none) + (1-a)/2 * f (update x i (some true)) +
      (1-a)/2 * f (update x i (some false)) := by
  simp only [avg, Fintype.sum_option, Fintype.sum_bool, weight]; ring

private theorem avg_sub (a : ℝ) (i : I) (f g : Test I) :
    avg a i (f - g) = avg a i f - avg a i g := by
  funext x; simp only [avg, Pi.sub_apply, mul_sub, sum_sub_distrib]

private theorem avg_update (a : ℝ) (i : I) (f : Test I) (x : State I) (s : Option Bool) :
    avg a i f (update x i s) = avg a i f x := by simp only [avg, update_idem]

private theorem avg_invariant {f : Test I} (hf : ∀ x s, f (update x i s) = f x) :
    avg a i f = f := by
  funext x; rw [avg_apply]; simp only [hf]; ring

private theorem avg_avg (a : ℝ) (i : I) (f : Test I) : avg a i (avg a i f) = avg a i f :=
  avg_invariant (avg_update a i f)

private theorem avg_comm (h : i ≠ j) (f : Test I) :
    avg a i (avg a j f) = avg a j (avg a i f) := by
  funext x
  simp only [avg, mul_sum, update_comm h]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem contrast_comm (h : i ≠ j) (f : Test I) :
    contrast i (avg a j f) = avg a j (contrast i f) := by
  funext x
  simp only [contrast, avg, update_comm h, ← sum_sub_distrib, sum_div]
  exact sum_congr rfl fun _ _ => by ring

def step (a : ℝ) (S : Finset I) (i : I) : Function.End (Test I) :=
  fun f => if i ∈ S then f - avg a i f else avg a i f

theorem step_comm (a : ℝ) (S H : Finset I) :
    (H : Set I).Pairwise (Function.onFun Commute (step a S)) := by
  intro i _ j _ hij
  change step a S i * step a S j = step a S j * step a S i
  funext f
  change step a S i (step a S j f) = step a S j (step a S i f)
  simp only [step]
  split_ifs <;> simp only [avg_sub, avg_comm hij]
  abel

/-- Project only in the coordinates of `H`: center those in `S`, average the others. -/
def part (a : ℝ) (H S : Finset I) (f : Test I) : Test I :=
  (H.noncommProd (step a S) (step_comm a S H)) f

private theorem part_insert (hi : i ∉ H) (a : ℝ) (S : Finset I) (f : Test I) :
    part a (insert i H) S f = if i ∈ S then part a H S f - avg a i (part a H S f)
      else avg a i (part a H S f) := by
  unfold part
  rw [noncommProd_insert_of_notMem _ _ _ _ hi]; rfl

private theorem part_empty (a : ℝ) (S : Finset I) (f : Test I) : part a ∅ S f = f := by
  unfold part; rw [noncommProd_empty]; rfl

private theorem part_ignore (hi : i ∉ H) (a : ℝ) (S : Finset I) (f : Test I) :
    part a H (insert i S) f = part a H S f := by
  induction H using Finset.induction_on with
  | empty => rw [part_empty, part_empty]
  | insert j H hj ih =>
    have ⟨hne, h⟩ : i ≠ j ∧ i ∉ H := by simpa only [mem_insert, not_or] using hi
    rw [part_insert hj, part_insert hj, ih h]
    simp only [mem_insert, Ne.symm hne, false_or]

private theorem part_sum (a : ℝ) (H : Finset I) (f : Test I) :
    ∑ S ∈ H.powerset, part a H S f = f := by
  induction H using Finset.induction_on with
  | empty => simp [part_empty]
  | insert i H hi ih =>
    rw [sum_powerset_insert hi, ← sum_add_distrib]
    refine Eq.trans ?_ ih
    apply sum_congr rfl
    intro S hS
    rw [part_insert hi, part_insert hi, part_ignore hi, ite_eq_left (mem_insert_self ..),
      ite_eq_right (notMem_mono (mem_powerset.mp hS) hi), add_sub_cancel]

private theorem part_avg (hi : i ∉ H) (a : ℝ) (S : Finset I) (f : Test I) :
    part a H S (avg a i f) = avg a i (part a H S f) := by
  induction H using Finset.induction_on with
  | empty => rw [part_empty, part_empty]
  | insert j H hj ih =>
    have ⟨hne, h⟩ : i ≠ j ∧ i ∉ H := by simpa only [mem_insert, not_or] using hi
    rw [part_insert hj, part_insert hj, ih h]
    split <;> simp only [avg_sub, avg_comm hne]

private theorem part_contrast (hi : i ∉ H) (a : ℝ) (S : Finset I) (f : Test I) :
    part a H S (contrast i f) = contrast i (part a H S f) := by
  have sub (u v : Test I) : contrast i (u - v) = contrast i u - contrast i v := by
    funext x; simp only [contrast, Pi.sub_apply]; ring
  induction H using Finset.induction_on with
  | empty => rw [part_empty, part_empty]
  | insert j H hj ih =>
    have ⟨hne, h⟩ : i ≠ j ∧ i ∉ H := by simpa only [mem_insert, not_or] using hi
    rw [part_insert hj, part_insert hj, ih h]
    split <;> simp only [sub, contrast_comm hne]

private theorem part_supported (hi : i ∉ H) (a : ℝ) (S : Finset I) {b : Test I}
    (hb : Supported i b) : Supported i (part a H S b) := by
  induction H using Finset.induction_on with
  | empty => rwa [part_empty]
  | insert j H hj ih =>
    have ⟨hne, h⟩ : i ≠ j ∧ i ∉ H := by simpa only [mem_insert, not_or] using hi
    intro x hx
    have ha : avg a j (part a H S b) x = 0 := sum_eq_zero fun s _ => by
      rw [ih h _ (by rwa [update_of_ne hne]), mul_zero]
    rw [part_insert hj]
    split <;> simp only [Pi.sub_apply, ih h x hx, ha, sub_zero]

variable [Fintype I]

def prob (a : ℝ) (x : State I) := ∏ i, weight a (x i)
def mean (a : ℝ) (f : Test I) := ∑ x, prob a x * f x
def pair (a : ℝ) (f g : Test I) := mean a (fun x => f x * g x)
def energy (a : ℝ) (f : Test I) := pair a f f

def proj (a : ℝ) (S : Finset I) (f : Test I) := part a univ S f

private theorem prob_update (a : ℝ) (i : I) (x : State I) (s : Option Bool) :
    prob a (update x i s) * weight a (x i) = prob a x * weight a s := by
  have he : (∏ j ∈ univ.erase i, weight a (update x i s j)) =
      ∏ j ∈ univ.erase i, weight a (x j) := prod_congr rfl fun j hj => by
    rw [update_of_ne (mem_erase.mp hj).1]
  unfold prob
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun j => weight a (x j))
    (mem_univ i), he, update_self]; ring

theorem mean_avg (a : ℝ) (i : I) (f : Test I) : mean a (avg a i f) = mean a f := by
  let swap : State I × Option Bool → State I × Option Bool := fun p =>
    (update p.1 i p.2, p.1 i)
  have hinv : Involutive swap := by intro p; simp [swap]
  have he := Equiv.sum_comp hinv.toPerm (fun p => prob a p.1 * (weight a p.2 * f p.1))
  change (∑ p : State I × Option Bool, prob a (update p.1 i p.2) *
    (weight a (p.1 i) * f (update p.1 i p.2))) = _ at he
  simp only [Fintype.sum_prod_type, ← mul_assoc, prob_update] at he
  unfold mean avg
  simp only [mul_sum, ← mul_assoc]
  rw [he]
  apply sum_congr rfl
  intro x _
  simp only [Fintype.sum_option, Fintype.sum_bool, weight]; ring

theorem reconstruction (a : ℝ) (f : Test I) : (∑ S, proj a S f) = f := by
  simpa only [powerset_univ, proj] using part_sum a univ f

private theorem proj_out (hi : i ∉ S) (a : ℝ) (f : Test I) :
    proj a S f = avg a i (part a (univ.erase i) S f) := by
  have h := part_insert (notMem_erase i (univ : Finset I)) a S f
  rwa [insert_erase (mem_univ i), ite_eq_right hi] at h

private theorem proj_in (hi : i ∉ S) (a : ℝ) (f : Test I) :
    proj a (insert i S) f = part a (univ.erase i) S f - proj a S f := by
  have h := part_insert (notMem_erase i (univ : Finset I)) a (insert i S) f
  rw [insert_erase (mem_univ i), ite_eq_left (mem_insert_self ..), part_ignore (notMem_erase _ _)] at h
  rw [proj_out hi]; exact h

private theorem centered (hi : i ∈ S) (a : ℝ) (f : Test I) : avg a i (proj a S f) = 0 := by
  rw [← insert_erase hi, proj_in (notMem_erase _ _), proj_out (notMem_erase _ _),
    avg_sub, avg_avg, sub_self]

private theorem orthogonal_one (hi : i ∈ S) (hj : i ∉ R) (a : ℝ) (f g : Test I) :
    pair a (proj a S f) (proj a R g) = 0 := by
  have h (x : State I) : avg a i (fun y => proj a S f y * proj a R g y) x = 0 := by
    rw [proj_out hj]
    simp only [avg, update_idem, ← mul_assoc, ← sum_mul]
    have hz := congrFun (centered hi a f) x
    unfold avg at hz
    rw [hz, Pi.zero_apply, zero_mul]
  unfold pair
  rw [← mean_avg a i]
  simp only [mean, h, mul_zero, sum_const_zero]

theorem orthogonal (hne : S ≠ R) (a : ℝ) (f g : Test I) :
    pair a (proj a S f) (proj a R g) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ R) := by
    by_contra! h; exact hne (Finset.ext h)
  by_cases h : i ∈ S
  · exact orthogonal_one h (fun e => hi (iff_of_true h e)) a f g
  · have hr : i ∈ R := by by_contra e; exact hi (iff_of_false h e)
    simpa only [pair, mul_comm] using orthogonal_one hr h a g f

private theorem pair_sum {J : Type*} [Fintype J] (a : ℝ) (u : J → Test I) (v : Test I) :
    pair a (∑ j, u j) v = ∑ j, pair a (u j) v := by
  unfold pair mean
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have h : (∑ j, u j) x = ∑ j, u j x :=
    Finset.sum_apply (M := fun _ : State I => ℝ) x univ u
  change prob a x * ((∑ j, u j) x * v x) = ∑ j, prob a x * (u j x * v x)
  rw [h, sum_mul, mul_sum]

private theorem pair_comm (a : ℝ) (f g : Test I) : pair a f g = pair a g f := by
  simp only [pair, mul_comm]

theorem parseval (a : ℝ) (f g : Test I) :
    pair a f g = ∑ S, pair a (proj a S f) (proj a S g) := by
  conv_lhs => rw [← reconstruction a f, pair_sum]
  apply sum_congr rfl
  intro S _
  conv_lhs => rw [pair_comm, ← reconstruction a g, pair_sum]
  rw [sum_eq_single S, pair_comm]
  · intro R _ h; exact orthogonal h a g f
  · simp

omit [DecidableEq I] in
private theorem prob_nonneg (ha : 0 ≤ a) (ha' : a ≤ 1) (x : State I) : 0 ≤ prob a x := by
  apply prod_nonneg
  intro i _
  have : 0 ≤ 1-a := sub_nonneg.mpr ha'
  cases x i <;> simp only [weight] <;> positivity

private theorem energy_nonneg (ha : 0 ≤ a) (ha' : a ≤ 1) (f : Test I) :
    0 ≤ energy a f :=
  sum_nonneg fun x _ => mul_nonneg (prob_nonneg ha ha' x) (mul_self_nonneg _)

private theorem energy_avg (a : ℝ) (f : Test I) (i : I) :
    energy a f = mean a (avg a i (fun x => f x * f x)) := (mean_avg a i _).symm

private theorem energy_supported {b : Test I} (hb : Supported i b) (a : ℝ) :
    energy a (avg a i b) = a * energy a b := by
  rw [energy_avg a b i]
  unfold energy pair mean
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  have hp (s : Bool) : b (update x i (some s)) = 0 := hb _ (by simp)
  simp only [avg_apply, hp]; ring

private theorem proj_avg (hi : i ∉ R) (a : ℝ) (b : Test I) :
    proj a R (avg a i b) = proj a R b := by
  rw [proj_out hi, part_avg (notMem_erase _ _), avg_avg, proj_out hi]

/-- The two adjacent components together retain the live-state support. -/
theorem live_block (hi : i ∉ R) {b : Test I} (hb : Supported i b) (a : ℝ) :
    Supported i (proj a R b + proj a (insert i R) b) := by
  rw [proj_in hi, add_sub_cancel]
  exact part_supported (notMem_erase _ _) a R hb

/-- Exact gain `a`, not just a bound on the unconditional average. -/
theorem live_identity (hi : i ∉ R) {b : Test I} (hb : Supported i b) (a : ℝ) :
    energy a (proj a R (avg a i b)) =
      a * (energy a (proj a R b) + energy a (proj a (insert i R) b)) := by
  have h := energy_supported (live_block hi hb a) a
  have h' : avg a i (proj a R b + proj a (insert i R) b) = proj a R b := by
    rw [proj_in hi, add_sub_cancel, proj_out hi]
  rw [h'] at h
  conv_lhs => rw [proj_avg hi, h]
  have hne : insert i R ≠ R := fun he => hi (he ▸ mem_insert_self i R)
  have ho := orthogonal hne a b b
  have ho' := orthogonal (Ne.symm hne) a b b
  unfold energy pair mean
  unfold pair mean at ho ho'
  simp only [Pi.add_apply, mul_add, add_mul, sum_add_distrib, ho, ho', zero_add, add_zero]

theorem contrast_proj (hi : i ∉ R) (a : ℝ) (f : Test I) :
    proj a R (contrast i f) = contrast i (proj a (insert i R) f) := by
  have hav (g : Test I) : avg a i (contrast i g) = contrast i g :=
    avg_invariant (by intros; simp only [contrast, update_idem])
  rw [proj_out hi, part_contrast (notMem_erase _ _), hav, proj_in hi, proj_out hi]
  funext x
  simp only [contrast, Pi.sub_apply, avg_update]; ring

private theorem contrast_zero (hi : i ∈ S) (a : ℝ) (f : Test I) :
    proj a S (contrast i f) = 0 := by
  have hav (g : Test I) : avg a i (contrast i g) = contrast i g :=
    avg_invariant (by intros; simp only [contrast, update_idem])
  rw [← insert_erase hi, proj_in (notMem_erase _ _), proj_out (notMem_erase _ _),
    part_contrast (notMem_erase _ _), hav, sub_self]

/-- Contrast cost before using the rate cutoff `a ≤ 1/2`. -/
theorem contrast_bound (ha : 0 ≤ a) (ha' : a ≤ 1) (i : I) (g : Test I) :
    (1-a) * energy a (contrast i g) ≤ energy a g := by
  rw [energy_avg a g i]
  unfold energy pair mean
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_left_comm, avg_apply]
  apply mul_le_mul_of_nonneg_left _ (prob_nonneg ha ha' x)
  unfold contrast
  nlinarith only [mul_nonneg ha (sq_nonneg (g (update x i none))),
    mul_nonneg (sub_nonneg.mpr ha') (sq_nonneg
      (g (update x i (some true)) + g (update x i (some false))))]

/-- Square-root Fourier moment on the actual product space. -/
def fractional (a : ℝ) (f : Test I) : ℝ :=
  ∑ S : Finset I, Real.sqrt S.card * energy a (proj a S f)

def avoiding (i : I) : Finset (Finset I) := univ.filter fun R => i ∉ R

private theorem avoid {R : Finset I} (h : R ∈ avoiding i) : i ∉ R := (mem_filter.mp h).2

/-- Orient the edges at their upper endpoints. -/
theorem reindex (i : I) (g : Finset I → ℝ) :
    (∑ R ∈ avoiding i, g (insert i R)) = ∑ S : Finset I with i ∈ S, g S := by
  refine sum_bij' (fun R _ => insert i R) (fun S _ => S.erase i)
    (by simp) (by simp [avoiding]) ?_ ?_ (by intros; rfl)
  · intro R h; exact erase_insert (avoid h)
  · intro S h; exact insert_erase (mem_filter.mp h).2

private theorem partition (i : I) (g : Finset I → ℝ) :
    (∑ R ∈ avoiding i, (g R + g (insert i R))) = ∑ S, g S := by
  rw [sum_add_distrib, reindex, add_comm]
  exact sum_filter_add_sum_filter_not _ _ _

def level (R : Finset I) := Real.sqrt ((R.card : ℝ) + 1)

omit [DecidableEq I] [Fintype I] in
private theorem level_pos (R : Finset I) : 0 < level R := by unfold level; positivity

omit [DecidableEq I] [Fintype I] in
private theorem level_le (R : Finset I) : level R ≤ 1 + Real.sqrt R.card := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) R.card),
    Real.sqrt_nonneg (R.card : ℝ)]

omit [Fintype I] in
private theorem level_eq (hi : i ∉ R) : level R = Real.sqrt (insert i R).card := by
  simp only [level, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]

theorem first_array (ha : 0 ≤ a) (ha' : a ≤ 1) {b : Test I} (hb : Supported i b) :
    (∑ R ∈ avoiding i, level R * energy a (proj a R b)) ≤
      a * (energy a b + fractional a b) := by
  let g (S : Finset I) := (1 + Real.sqrt S.card) * energy a (proj a S b)
  have hg : energy a b + fractional a b = ∑ S, g S := by
    unfold energy fractional g
    rw [parseval a b b]
    simp only [add_mul, one_mul, sum_add_distrib, energy]
  rw [hg, ← partition i g, mul_sum]
  apply sum_le_sum
  intro R hR
  have hi := avoid hR
  have he := live_identity hi hb a
  rw [proj_avg hi] at he
  conv_lhs => rw [he, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (level_le _) (energy_nonneg ha ha' _))
    (mul_le_mul_of_nonneg_right (by rw [level_eq hi]; linarith) (energy_nonneg ha ha' _))

/-- Each nonempty `S` occurs `|S|` times; the empty summand vanishes. -/
theorem edge_sum (g : Finset I → ℝ) :
    (∑ i, ∑ R ∈ avoiding i, g (insert i R) / level R) =
      ∑ S : Finset I, Real.sqrt S.card * g S := by
  let k (S : Finset I) := g S / Real.sqrt S.card
  have he (i : I) : (∑ R ∈ avoiding i, g (insert i R) / level R) =
      ∑ S : Finset I with i ∈ S, k S := by
    rw [← reindex]
    exact sum_congr rfl fun R hR => by rw [level_eq (avoid hR)]
  simp only [he, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← sum_filter, show univ.filter (fun i => i ∈ S) = S by ext; simp, sum_const,
    nsmul_eq_mul]
  by_cases h : S.card = 0
  · simp [k, h]
  have hp : 0 < Real.sqrt S.card := by positivity
  unfold k
  field_simp
  rw [Real.sq_sqrt (by positivity), mul_comm]

theorem second_array (ha : 0 ≤ a) (ha' : a ≤ 1/2) (f : Test I) :
    (∑ i, ∑ R ∈ avoiding i, energy a (proj a R (contrast i f)) / level R) ≤
      2 * fractional a f := by
  have ha1 : a ≤ 1 := by linarith
  unfold fractional
  rw [← edge_sum (fun S => energy a (proj a S f)), mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro R hR
  rw [contrast_proj (avoid hR), ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (level_pos _).le
  have h := contrast_bound ha ha1 i (proj a (insert i R) f)
  nlinarith only [h, mul_le_mul_of_nonneg_right ha'
    (energy_nonneg ha ha1 (contrast i (proj a (insert i R) f)))]

private theorem cs_sum {J : Type*} (s : Finset J) (p x y : J → ℝ)
    (hx : ∀ j ∈ s, 0 ≤ x j) (hy : ∀ j ∈ s, 0 ≤ y j)
    (hp : ∀ j ∈ s, p j ^ 2 ≤ x j * y j) :
    (∑ j ∈ s, p j) ^ 2 ≤ (∑ j ∈ s, x j) * ∑ j ∈ s, y j := by
  have h : |∑ j ∈ s, p j| ≤ ∑ j ∈ s, Real.sqrt (x j) * Real.sqrt (y j) := by
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj => ?_)
    rw [← Real.sqrt_mul (hx j hj), ← Real.sqrt_sq_eq_abs (p j)]
    exact Real.sqrt_le_sqrt (hp j hj)
  have he (u : J → ℝ) (hu : ∀ j ∈ s, 0 ≤ u j) :
      (∑ j ∈ s, Real.sqrt (u j) ^ 2) = ∑ j ∈ s, u j :=
    sum_congr rfl fun j hj => Real.sq_sqrt (hu j hj)
  have hc := sum_mul_sq_le_sq_mul_sq s (fun j => Real.sqrt (x j)) (fun j => Real.sqrt (y j))
  rw [he x hx, he y hy] at hc
  exact (sq_le_sq.mpr (h.trans (le_abs_self _))).trans hc

private theorem cs_pair (ha : 0 ≤ a) (ha' : a ≤ 1) (u v : Test I) :
    pair a u v ^ 2 ≤ energy a u * energy a v := by
  unfold energy pair mean
  apply cs_sum
  · exact fun x _ => mul_nonneg (prob_nonneg ha ha' _) (mul_self_nonneg _)
  · exact fun x _ => mul_nonneg (prob_nonneg ha ha' _) (mul_self_nonneg _)
  · intro x _; exact le_of_eq (by ring)

private theorem diagonal (a : ℝ) (i : I) (u f : Test I) :
    pair a u (contrast i f) =
      ∑ R ∈ avoiding i, pair a (proj a R u) (proj a R (contrast i f)) := by
  rw [parseval]
  symm
  apply sum_subset (subset_univ _)
  intro S _ hS
  have hi : i ∈ S := by simpa [avoiding] using hS
  rw [contrast_zero hi]
  simp [pair, mean]

/-- Signed pairing, prior to inserting either fractional estimate. -/
theorem signed_pairing (ha : 0 ≤ a) (ha' : a ≤ 1/2) (b : I → Test I)
    (hb : ∀ i, Supported i (b i)) (f : Test I) :
    mean a (fun x => ∑ i, b i x * contrast i f x) ^ 2 ≤
      (a * (∑ i, (energy a (b i) + fractional a (b i)))) * (2 * fractional a f) := by
  have ha1 : a ≤ 1 := by linarith
  let X (i : I) (R : Finset I) := level R * energy a (proj a R (b i))
  let Y (i : I) (R : Finset I) := energy a (proj a R (contrast i f)) / level R
  have hx (i : I) (R : Finset I) : 0 ≤ X i R :=
    mul_nonneg (level_pos _).le (energy_nonneg ha ha1 _)
  have hy (i : I) (R : Finset I) : 0 ≤ Y i R :=
    div_nonneg (energy_nonneg ha ha1 _) (level_pos _).le
  have he : mean a (fun x => ∑ i, b i x * contrast i f x) =
      ∑ i, pair a (b i) (contrast i f) := by
    simp only [mean, pair, mul_sum]; rw [sum_comm]
  rw [he]
  refine (cs_sum univ _ (fun i => ∑ R ∈ avoiding i, X i R) (fun i => ∑ R ∈ avoiding i, Y i R)
    (fun i _ => sum_nonneg fun R _ => hx i R)
    (fun i _ => sum_nonneg fun R _ => hy i R) ?_).trans ?_
  · intro i _
    rw [diagonal]
    apply cs_sum _ _ _ _ (fun R _ => hx i R) (fun R _ => hy i R)
    intro R _
    refine (cs_pair ha ha1 _ _).trans_eq ?_
    unfold X Y
    have h := level_pos R
    field_simp
  · have hX : (∑ i, ∑ R ∈ avoiding i, X i R) ≤
        a * (∑ i, (energy a (b i) + fractional a (b i))) := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => first_array ha ha1 (hb i)
    exact mul_le_mul hX (second_array ha ha' f)
      (sum_nonneg fun i _ => sum_nonneg fun R _ => hy i R)
      ((sum_nonneg fun i _ => sum_nonneg fun R _ => hx i R).trans hX)

theorem mean_const (a c : ℝ) : mean (I := I) a (fun _ => c) = c := by
  have hw : (∑ s, weight a s) = 1 := by
    simp only [Fintype.sum_option, Fintype.sum_bool, weight]; ring
  have hp := Fintype.prod_sum (κ := fun _ : I => Option Bool) (fun _ => weight a)
  simp only [hw, prod_const_one] at hp
  unfold mean prob
  rw [← sum_mul, ← hp, one_mul]

private theorem total_energy (ha : 0 ≤ a) (ha' : a ≤ 1) (b : I → Test I)
    {c : ℝ} (hc : ∀ x, (∑ i, b i x ^ 2) ≤ c) : (∑ i, energy a (b i)) ≤ c := by
  unfold energy pair mean
  rw [sum_comm]
  conv_rhs => rw [← mean_const (I := I) a c]
  apply sum_le_sum
  intro x _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (by simpa only [sq] using hc x) (prob_nonneg ha ha' _)

/-- Display (14) with explicit constants: `d * √d` is `d^(3/2)`.
`B` and `F` are the constants in the two input fractional Fourier estimates. -/
theorem tilt_cost (ha : 0 ≤ a) (ha' : a ≤ 1/2) {d B F : ℝ} (hd : 1 ≤ d)
    (hB : 0 ≤ B) (hF : 0 ≤ F) (b : I → Test I) (f : Test I)
    (hb : ∀ i, Supported i (b i)) (hsize : ∀ x, (∑ i, b i x ^ 2) ≤ 4*d)
    (hbf : (∑ i, fractional a (b i)) ≤ B*d^2) (hff : fractional a f ≤ F*d) :
    |mean a (fun x => ∑ i, b i x * contrast i f x)| ≤
      Real.sqrt (2 * (4+B) * F) * (d * Real.sqrt d) * Real.sqrt a := by
  have hd0 : 0 ≤ d := by linarith
  have ha1 : a ≤ 1 := by linarith
  have hf : 0 ≤ fractional a f := sum_nonneg fun S _ =>
    mul_nonneg (Real.sqrt_nonneg _) (energy_nonneg ha ha1 _)
  have he : (∑ i, (energy a (b i) + fractional a (b i))) ≤ (4+B)*d^2 := by
    rw [sum_add_distrib]
    nlinarith only [total_energy ha ha1 b hsize, hbf, mul_nonneg hd0 (sub_nonneg.mpr hd)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine (signed_pairing ha ha' b hb f).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left he ha) (mul_le_mul_of_nonneg_left hff (by norm_num : (0:ℝ) ≤ 2))
    (by positivity) (by positivity)).trans_eq ?_)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hd0, Real.sq_sqrt (by positivity)]
  ring

section Polynomial
open JumpCharge
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] {P : Cube I → E} {d : ℕ}

/-- Supply independent fair signs to the live coordinates only. -/
def fill (x : State I) (z : Cube I) : Cube I := fun j => (x j).getD (z j)

def mass (P : Cube I → E) (x : State I) := 𝔼 z, ‖P (fill x z)‖ ^ 2

/-- Bias of the mass-weighted pin law. Division by zero selects fair pins. -/
def bias (P : Cube I → E) (i : I) (x : State I) : ℝ :=
  if x i = none then contrast i (mass P) x / mass P x else 0

omit [Fintype I] in
private theorem fill_pin (x : State I) (hi : x i = none) (s : Bool) (z : Cube I) :
    fill (update x i (some s)) z = fill x (update z i s) := by
  funext j
  by_cases h : j = i
  · subst j; simp [fill, hi]
  · simp [fill, h]

private theorem cs_expect (p u v : Cube I → ℝ) (hu : ∀ z, 0 ≤ u z)
    (hv : ∀ z, 0 ≤ v z) (hp : ∀ z, p z ^ 2 ≤ u z * v z) :
    (𝔼 z, p z) ^ 2 ≤ (𝔼 z, u z) * (𝔼 z, v z) := by
  simp only [expect_eq_sum_div_card, div_mul_div_comm, sq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [sq] using cs_sum univ p u v (fun z _ => hu z) (fun z _ => hv z) (fun z _ => hp z)

private theorem difference_sq (u v : E) :
    ((‖u‖ ^ 2 - ‖v‖ ^ 2) / 2) ^ 2 ≤ ((‖u‖ ^ 2 + ‖v‖ ^ 2) / 2) * ‖u - v‖ ^ 2 := by
  have h := sq_le_sq.mpr ((abs_norm_sub_norm_le u v).trans (le_abs_self _))
  calc
    _ = ((‖u‖ + ‖v‖) / 2) ^ 2 * (‖u‖ - ‖v‖) ^ 2 := by ring
    _ ≤ _ := mul_le_mul (by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]) h (sq_nonneg _) (by positivity)

private theorem pin_sq (g : Cube I → E) (i : I) :
    (((𝔼 z, ‖g (update z i true)‖ ^ 2) - (𝔼 z, ‖g (update z i false)‖ ^ 2)) / 2) ^ 2 ≤
      (𝔼 z, ‖g z‖ ^ 2) * (𝔼 z, ‖g z - g (toggle i z)‖ ^ 2) := by
  let p (z : Cube I) := (‖g (update z i true)‖ ^ 2 - ‖g (update z i false)‖ ^ 2) / 2
  let u (z : Cube I) := (‖g z‖ ^ 2 + ‖g (toggle i z)‖ ^ 2) / 2
  have ht (z : Cube I) : toggle i z = update z i (!z i) := by
    funext j
    by_cases hj : j = i <;> simp [toggle, hj]
  have hp (z : Cube I) : p z ^ 2 ≤ u z * ‖g z - g (toggle i z)‖ ^ 2 := by
    unfold p u
    rw [ht]
    cases hz : z i with
    | false =>
      have he : update z i false = z := by rw [← hz, update_eq_self]
      rw [he, Bool.not_false]
      convert difference_sq (g z) (g (update z i true)) using 1
      ring
    | true =>
      have he : update z i true = z := by rw [← hz, update_eq_self]
      rw [he, Bool.not_true]
      exact difference_sq _ _
  have h := cs_expect p u (fun z => ‖g z - g (toggle i z)‖ ^ 2)
    (fun _ => by unfold u; positivity) (fun _ => sq_nonneg _) hp
  have he := expect_toggle i (fun z => ‖g z‖ ^ 2)
  have hu : (𝔼 z, u z) = 𝔼 z, ‖g z‖ ^ 2 := by
    unfold u; rw [← expect_div, expect_add_distrib, he]; ring
  rw [hu] at h
  simpa only [p, ← expect_div, expect_sub_distrib] using h

variable [InnerProductSpace ℝ E]

omit [DecidableEq I] in
theorem poly_fill (hP : Poly univ d P) (x : State I) : Poly univ d (fun z => P (fill x z)) := by
  induction hP with
  | add _ _ hu hv => exact .add hu hv
  | term t _ ht c =>
    let U := t.filter fun j => x j = none
    let V := t.filter fun j => x j ≠ none
    let w : Cube I := fun j => (x j).getD false
    have hw (z : Cube I) : walsh t (fill x z) = walsh U z * walsh V w := by
      unfold walsh
      rw [← prod_filter_mul_prod_filter_not t (fun j => x j = none)]
      congr 1
      · apply prod_congr rfl
        intro j hj
        simp [fill, (mem_filter.mp hj).2]
      · apply prod_congr rfl
        intro j hj
        have h := (mem_filter.mp hj).2
        cases he : x j with
        | none => exact (h he).elim
        | some s => simp [fill, w, he]
    simp only [hw, mul_smul]
    exact .term U (subset_univ U) ((card_le_card (filter_subset ..)).trans ht) (walsh V w • c)

/-- Pointwise control of the actual mass biases by the live edge energy. -/
theorem bias_size (hP : Poly univ d P) (x : State I) : (∑ i, bias P i x ^ 2) ≤ 4 * d := by
  let g := fun z => P (fill x z)
  have hm : 0 ≤ mass P x := expect_nonneg fun _ _ => sq_nonneg _
  rcases hm.eq_or_lt with hm | hm
  · simp [bias, ← hm]
  apply le_of_mul_le_mul_right _ hm
  rw [sum_mul]
  refine le_trans ?_ (poly_fill hP x).estimates.1
  apply sum_le_sum
  intro i _
  by_cases hi : x i = none
  · rw [bias, ite_eq_left hi, div_pow]
    have h : (contrast i (mass P) x) ^ 2 ≤
        mass P x * (𝔼 z, ‖g z - g (toggle i z)‖ ^ 2) := by
      unfold contrast mass
      simp only [fill_pin x hi]
      exact pin_sq g i
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right h hm.le).trans_eq (by ring)
  · rw [bias, ite_eq_right hi, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact expect_nonneg fun _ _ => sq_nonneg _

/-- Display (14) for restrictions of a degree-`d` Hilbert-valued Walsh polynomial.
Only the two fractional moment bounds are inputs beyond the parameter conditions
and polynomial hypothesis. The test can be either of the paper's scores. -/
theorem polynomial_tilt_cost (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hd : 1 ≤ d)
    {B F : ℝ} (hB : 0 ≤ B) (hF : 0 ≤ F) (hP : Poly univ d P) (f : Test I)
    (hbf : (∑ i, fractional a (bias P i)) ≤ B*(d : ℝ)^2)
    (hff : fractional a f ≤ F*d) :
    |mean a (fun x => ∑ i, bias P i x * contrast i f x)| ≤
      Real.sqrt (2 * (4+B) * F) * (d * Real.sqrt d) * Real.sqrt a := by
  exact tilt_cost ha ha' (by exact_mod_cast hd : (1 : ℝ) ≤ d) hB hF (bias P) f
    (fun i x hx => by simp [bias, hx]) (bias_size hP) hbf hff

end Polynomial
end SignedPairing
