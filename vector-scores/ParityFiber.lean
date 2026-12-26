module
public import Mathlib

@[expose] public section
namespace VectorScores.ParityFiber

variable {ι : Type} {d e : ℕ} {f g : (ι → Bool) → ZMod 3}

def sign (b : Bool) : ZMod 3 := if b then -1 else 1

def chi (S : Finset ι) (x : ι → Bool) : ZMod 3 := ∏ i ∈ S, sign (x i)

/-- Finite linear combinations of characters of weight at most `d`. -/
inductive Low (d : ℕ) : ((ι → Bool) → ZMod 3) → Prop where
  | term (S : Finset ι) (a : ZMod 3) (h : S.card ≤ d) : Low d (fun x => a * chi S x)
  | add {f g : (ι → Bool) → ZMod 3} : Low d f → Low d g → Low d (fun x => f x + g x)

theorem Low.const (a : ZMod 3) : Low (ι := ι) d (fun _ => a) := by
  simpa [chi] using Low.term (d := d) (∅ : Finset ι) a (by simp)

theorem Low.mono (hf : Low d f) (h : d ≤ e) : Low e f := by
  induction hf with
  | term S a hs => exact .term S a (hs.trans h)
  | add _ _ ih ig => exact ih.add ig

theorem Low.sum {κ : Type} (s : Finset κ) (F : κ → (ι → Bool) → ZMod 3)
    (h : ∀ i ∈ s, Low d (F i)) : Low d (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem chi_self (S : Finset ι) (x : ι → Bool) : chi S x * chi S x = 1 := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => by cases x i <;> simp [sign]

private theorem chi_mul [DecidableEq ι] (S T : Finset ι) (x : ι → Bool) :
    chi S x * chi T x = chi ((S \ T) ∪ (T \ S)) x := by
  have dis : Disjoint (S \ T) (T \ S) := by
    simp only [Finset.disjoint_left, Finset.mem_sdiff]
    exact fun _ h k => h.2 k.1
  have split (A B : Finset ι) : chi A x = chi (A ∩ B) x * chi (A \ B) x :=
    (Finset.prod_inter_mul_prod_sdiff A B _).symm
  rw [split S T, split T S, Finset.inter_comm T S, mul_mul_mul_comm, chi_self, one_mul]
  exact (Finset.prod_union dis).symm

theorem Low.mul (hf : Low d f) (hg : Low e g) : Low (d + e) (fun x => f x * g x) := by
  classical
  induction hf with
  | add _ _ ih ig => simp only [add_mul]; exact ih.add ig
  | term S a hs =>
    induction hg with
    | add _ _ ih ig => simp only [mul_add]; exact ih.add ig
    | term T b ht =>
      simp only [mul_mul_mul_comm a _ b, chi_mul]
      exact .term _ _ ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_le_card Finset.sdiff_subset).trans hs)
        ((Finset.card_le_card Finset.sdiff_subset).trans ht)))

theorem Low.scale (hf : Low d f) (a : ZMod 3) : Low d (fun x => a * f x) := by
  simpa only [zero_add] using (Low.const (d := 0) a).mul hf

theorem Low.affine {κ : Type} (s : Finset κ) (F : κ → (ι → Bool) → ZMod 3)
    (a : κ → ZMod 3) (b : ZMod 3) (h : ∀ i ∈ s, Low d (F i)) :
    Low d (fun x => b + ∑ i ∈ s, a i * F i x) :=
  (Low.const b).add (Low.sum s (fun i x => a i * F i x) fun i hi => (h i hi).scale _)

private theorem selector (i : ι) (b : Bool) :
    Low 1 (fun x : ι → Bool => if x i = b then (1 : ZMod 3) else 0) := by
  have eq : (fun x : ι → Bool => if x i = b then (1 : ZMod 3) else 0) =
      fun x => 2 + (2 * sign b) * chi {i} x := by
    funext x
    simp only [chi, Finset.prod_singleton]
    cases b <;> cases x i <;> decide
  rw [eq]
  exact (Low.const _).add (.term _ _ (by simp))

theorem Low.junta (S : Finset ι) (hs : S.card ≤ d)
    (h : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) : Low d f := by
  classical
  suffices Low S.card f from this.mono hs
  clear hs
  induction S using Finset.induction_on generalizing f with
  | empty =>
    rw [show f = fun _ => f (fun _ => false) from funext fun x => h x _ (by simp)]
    exact .const _
  | @insert i S hi ih =>
    let F (b : Bool) (x : ι → Bool) := f (Function.update x i b)
    have step (b : Bool) : Low S.card (F b) := by
      apply ih
      intro x y he
      apply h
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp
      · have hji : j ≠ i := by rintro rfl; contradiction
        simp [Function.update_of_ne hji, he j hj]
    have eq : f = fun x => F false x * (if x i = false then 1 else 0) +
        F true x * (if x i = true then 1 else 0) := by
      funext x
      have H : F (x i) x = f x := by simp [F]
      cases hx : x i <;> simp [hx] at H <;> simp [H]
    rw [Finset.card_insert_of_notMem hi, eq]
    exact ((step false).mul (selector i false)).add ((step true).mul (selector i true))

private theorem delta_formula : ∀ a b : ZMod 3,
    (if a = b then (1 : ZMod 3) else 0) = 1 + (-1) * ((a + -b) * (a + -b)) := by
  decide

theorem Low.delta (hf : Low d f) (b : ZMod 3) :
    Low (d + d) (fun x => if f x = b then (1 : ZMod 3) else 0) := by
  have h := hf.add (Low.const (-b))
  simp only [delta_formula]
  exact (Low.const 1).add ((h.mul h).scale (-1))

theorem Low.ternary (hf : Low d f) (P : ZMod 3 → ZMod 3) :
    Low (d + d) (fun x => P (f x)) := by
  have h := Low.sum Finset.univ
    (fun b x => P b * (if f x = b then (1 : ZMod 3) else 0))
    (fun b _ => (hf.delta b).scale (P b))
  simpa [mul_ite] using h

/-- An affine score of arbitrary ternary predicates on affine forms in juntas.
Direct signals can use the identity predicate and a coordinate projection. -/
theorem Low.score {B M : Type} [Fintype B] [Fintype M]
    (F : B → (ι → Bool) → ZMod 3) (S : B → Finset ι)
    (hs : ∀ j, (S j).card ≤ d)
    (hj : ∀ j x y, (∀ i ∈ S j, x i = y i) → F j x = F j y)
    (a : M → B → ZMod 3) (b : M → ZMod 3) (P : M → ZMod 3 → ZMod 3)
    (u : M → ZMod 3) (v : ZMod 3) :
    Low (d + d) (fun x => v + ∑ k, u k * P k (b k + ∑ j, a k j * F j x)) := by
  apply Low.affine Finset.univ (fun k x => P k (b k + ∑ j, a k j * F j x)) u v
  intro k _
  exact (Low.affine Finset.univ F (a k) (b k)
    (fun j _ => Low.junta (S j) (hs j) (hj j))).ternary (P k)

theorem Low.prod {κ : Type} (s : Finset κ) (F : κ → (ι → Bool) → ZMod 3)
    (h : ∀ i ∈ s, Low d (F i)) : Low (s.card * d) (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul,
      Nat.add_comm (s.card * d)]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

variable [Fintype ι]

section
variable [DecidableEq ι]

private theorem chi_sum_zero (S : Finset ι) (hs : S.Nonempty) :
    ∑ x : ι → Bool, chi S x = 0 := by
  classical
  obtain ⟨i, hi⟩ := hs
  let flip (x : ι → Bool) := Function.update x i (!x i)
  apply Finset.sum_involution (fun x _ => flip x)
  · intro x _
    have same : chi (S.erase i) (flip x) = chi (S.erase i) x := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [show flip x j = x j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
    have split (y : ι → Bool) : chi S y = chi (S.erase i) y * sign (y i) :=
      (Finset.prod_erase_mul S _ hi).symm
    rw [split x, split (flip x), same, ← mul_add]
    simp only [flip, Function.update_self]
    cases x i <;> simp [sign]
  · intro x _ _ he
    have h := congrFun he i
    simp [flip] at h
  · intros; exact Finset.mem_univ _
  · intro x _
    simp [flip]

private theorem Low.orthogonal (hf : Low d f) (T : Finset ι) (ht : d < T.card) :
    ∑ x, f x * chi T x = 0 := by
  classical
  induction hf with
  | add _ _ ih ig => simp only [add_mul, Finset.sum_add_distrib, ih, ig, add_zero]
  | term S a hs =>
    obtain ⟨i, hi, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (hs.trans_lt ht)
    have h : ((S \ T) ∪ (T \ S)).Nonempty :=
      ⟨i, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, hn⟩)⟩
    simp only [mul_assoc, chi_mul, ← Finset.mul_sum, chi_sum_zero _ h, mul_zero]

/-- Orthogonality against all characters suffices: expand a point indicator. -/
private theorem zero_of_orthogonal (h : ∀ T, ∑ x, f x * chi T x = 0) (y : ι → Bool) :
    f y = 0 := by
  classical
  have test {g : (ι → Bool) → ZMod 3} (hg : Low (Fintype.card ι) g) :
      ∑ x, f x * g x = 0 := by
    induction hg with
    | add _ _ ih ig => simp only [mul_add, Finset.sum_add_distrib, ih, ig, add_zero]
    | term S a _ => simp only [mul_left_comm (f _) a, ← Finset.mul_sum, h, mul_zero]
  have hd : Low (Fintype.card ι) (fun x => if x = y then (1 : ZMod 3) else 0) := by
    apply Low.junta Finset.univ (by simp)
    intro x z hx
    rw [show x = z from funext fun i => hx i (Finset.mem_univ i)]
  simpa [mul_ite] using test hd

end

/-- On a single parity class, complementary characters agree up to a fixed sign. -/
theorem parity_obstruction (hf : Low d f) (hd : 2 * d < Fintype.card ι)
    (b : Bool) (hs : ∀ x, f x ≠ 0 → chi Finset.univ x = sign b) :
    ∀ x, f x = 0 := by
  classical
  apply zero_of_orthogonal
  intro T
  by_cases ht : d < T.card
  · exact hf.orthogonal T ht
  have hc : d < Tᶜ.card := by rw [Finset.card_compl]; omega
  have eq (x : ι → Bool) : f x * chi T x = sign b * (f x * chi Tᶜ x) := by
    by_cases hz : f x = 0
    · simp [hz]
    have hp : chi Tᶜ x * chi T x = chi Finset.univ x :=
      Finset.prod_sdiff (Finset.subset_univ T)
    rw [← hs x hz, ← hp]
    calc
      _ = (chi Tᶜ x * chi Tᶜ x) * (f x * chi T x) := by rw [chi_self, one_mul]
      _ = _ := by ring
  simp only [eq, ← Finset.mul_sum, hf.orthogonal _ hc, mul_zero]

/-- The product of coordinate signs is negative exactly for odd parity. -/
def parity (x : ι → Bool) : Bool := decide (chi Finset.univ x = -1)

theorem parity_eq_odd (x : ι → Bool) :
    parity x = decide ((Finset.univ.filter fun i => x i = true).card % 2 = 1) := by
  have h (n : ℕ) : decide ((-1 : ZMod 3) ^ n = -1) = decide (n % 2 = 1) := by
    induction n using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more n ih _ => simpa [pow_add, Nat.add_mod] using ih
  simpa [parity, chi, sign, Finset.prod_ite] using
    h (Finset.univ.filter fun i => x i = true).card

theorem sign_parity (x : ι → Bool) : sign (parity x) = chi Finset.univ x := by
  have h : ∀ a : ZMod 3, a * a = 1 → sign (decide (a = -1)) = a := by decide
  exact h _ (chi_self _ _)

variable {κ : Type} [Fintype κ] {t : (ι → Bool) → κ → ZMod 3}

omit [Fintype ι] in
theorem Low.fiber [DecidableEq κ] (ht : ∀ i, Low d (fun x => t x i)) (v : κ → ZMod 3) :
    Low (Fintype.card κ * (d + d)) (fun x => if t x = v then (1 : ZMod 3) else 0) := by
  have h := Low.prod Finset.univ
    (fun i x => if t x i = v i then (1 : ZMod 3) else 0)
    (fun i _ => (ht i).delta (v i))
  simpa [Finset.prod_ite_zero, funext_iff] using h

variable {p : (ι → Bool) → Bool} {A : Bool → (κ → ZMod 3) → Bool} {c : Bool}

/-- No restriction on the binary score. The constant absorbs every pinned bit. -/
theorem no_constant_column (ht : ∀ i, Low d (fun x => t x i))
    (hd : 2 * (Fintype.card κ * (d + d)) < Fintype.card ι)
    (ha : ∀ x, A (p x) (t x) = (parity x ^^ c)) (y : ι → Bool) :
    A false (t y) ≠ A true (t y) := by
  classical
  intro he
  have hz := parity_obstruction (Low.fiber ht (t y)) hd (A false (t y) ^^ c)
  have h := hz (by
    intro x hx
    have eq : t x = t y := by by_contra hn; simp [hn] at hx
    have hxy := ha x
    rw [eq] at hxy
    have hc : A false (t y) = (parity x ^^ c) := by
      rw [← hxy]
      cases p x
      · rfl
      · exact he
    rw [hc, ← sign_parity x]
    cases parity x <;> cases c <;> rfl) y
  simp at h

/-- The same function `A false` works at every reached column, independently
of the nonauxiliary assignment and the remaining auxiliary bits. -/
theorem table_normal_form (ht : ∀ i, Low d (fun x => t x i))
    (hd : 2 * (Fintype.card κ * (d + d)) < Fintype.card ι)
    (ha : ∀ x, A (p x) (t x) = (parity x ^^ c)) (y : ι → Bool) :
    A (p y) (t y) = (p y ^^ A false (t y)) := by
  have h := no_constant_column ht hd ha y
  revert h
  cases p y <;> cases A false (t y) <;> cases A true (t y) <;> decide

end VectorScores.ParityFiber
