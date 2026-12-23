import GateProduct

/-! Deterministic part of Floors §3. Each coordinate of a product is an actual
input bit. P is the Boolean membership function of the row; no linearity or
existence assumption beyond the three stated finite properties is needed. -/
namespace Floors.Matching
open Finset
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev Gate (I : Type) := (I → Bool) → Bool
abbrev Block (k : ℕ) := Fin k × Fin k
abbrev Scope (k : ℕ) := Block k × Block k

def row (x : I × J → Bool) (i : I) := fun l => x (i,l)
def outputs (q : Gate J) (x : I × J → Bool) := fun i => q (row x i)
def plug (p : Gate I) (q : Gate J) : Gate (I × J) := fun x => p (outputs q x)
def either : Gate I := fun x => decide (∃ i, x i = true)
omit [DecidableEq I] in
@[simp] theorem either_true (x : I → Bool) : either x = true ↔ ∃ i, x i = true := by
  simp [either]
omit [DecidableEq I] in
@[simp] theorem either_false (x : I → Bool) : either x = false ↔ ∀ i, x i = false := by
  simp [either]

def pins (S : Finset (I × J)) (i : I) := univ.filter fun l => (i,l) ∈ S
omit [Fintype I] in
@[simp] theorem mem_pins {S : Finset (I × J)} {i : I} {l : J} : l ∈ pins S i ↔ (i,l) ∈ S := by
  simp [pins]

theorem count_pins (S : Finset (I × J)) : ∑ i, #(pins S i) = #S := by
  simp only [pins, card_filter, ← Fintype.sum_prod_type (fun z => if z ∈ S then 1 else 0)]
  simp

theorem pay {S : Finset (I × J)} (T : Finset I) (c : ℕ)
    (h : ∀ i ∈ T, c ≤ #(pins S i)) : #T * c ≤ #S := by
  calc
    _ = ∑ _i ∈ T, c := by simp
    _ ≤ ∑ i ∈ T, #(pins S i) := sum_le_sum h
    _ ≤ ∑ i, #(pins S i) := sum_le_sum_of_subset (subset_univ T)
    _ = _ := count_pins S

/-- Extract exactly the children whose outputs are determined by the pins.
Every completion on the remaining children can be simultaneously realized. -/
theorem extract {p : Gate I} {q : Gate J} {x : I × J → Bool} {S : Finset (I × J)}
    (h : Forces (plug p q) x S) : ∃ T, Forces p (outputs q x) T ∧
      ∀ i ∈ T, Forces q (row x i) (pins S i) := by
  classical
  let T := univ.filter fun i => Forces q (row x i) (pins S i)
  refine ⟨T, ?_, fun _ hi => (mem_filter.mp hi).2⟩
  intro y hy
  have lift (i : I) : ∃ u, q u = y i ∧ ∀ l ∈ pins S i, u l = row x i l := by
    by_cases e : outputs q x i = y i
    · exact ⟨row x i, e, fun _ _ => rfl⟩
    have nf : ¬ Forces q (row x i) (pins S i) := fun a =>
      e (hy i (mem_filter.mpr ⟨mem_univ _,a⟩)).symm
    unfold Forces at nf
    push Not at nf
    obtain ⟨u,hu,ne⟩ := nf
    refine ⟨u, ?_, hu⟩
    change q (row x i) ≠ y i at e
    cases e₁ : q (row x i) <;> simp [e₁] at ne e <;> simp [ne,e]
  choose u hu agree using lift
  have eq : outputs q (fun z => u z.1 z.2) = y := funext hu
  rw [← eq]
  exact h _ fun ⟨i,l⟩ hi => agree i l (mem_pins.mpr hi)

variable {k j : ℕ} {P : Gate (Fin k)}
def diff (x y : I → Bool) := univ.filter fun i => x i ≠ y i
def ones (x : I → Bool) := univ.filter fun i => x i = true
structure RowOK (j : ℕ) (P : Gate (Fin k)) : Prop where
  separated : ∀ x y, P x = true → P y = true → x ≠ y → j ≤ #(diff x y)
  weight : ∀ x, P x = true → j ≤ #(ones x) ∧ #(ones x) ≤ k - j
  parity : ∀ x y, P x = true → P y = true → #(ones x) % 2 = #(ones y) % 2
  project : ∀ (S : Finset (Fin k)) (x : Fin k → Bool), #S ≤ j →
    ∃ y, P y = true ∧ ∀ i ∈ S, y i = x i

def G (P : Gate (Fin k)) : Gate (Block k) := plug either P
def inner (P : Gate (Fin k)) : Gate (Block k) := fun x => !(G P x)
def f (P : Gate (Fin k)) : Gate (Scope k) := plug (G P) (inner P)

theorem RowOK.word (a : RowOK j P) : ∃ w, P w = true := by
  obtain ⟨w,h,_⟩ := a.project ∅ (fun _ => false) (by simp)
  exact ⟨w,h⟩

theorem RowOK.size (a : RowOK j P) : j ≤ k := by
  obtain ⟨w,h⟩ := a.word
  exact (a.weight w h).1.trans (by simpa using card_le_univ (ones w))

theorem RowOK.reject (a : RowOK j P) (hj : 3 ≤ j) (b : Bool) : P (fun _ => b) = false := by
  by_contra! he
  simp at he
  have h := a.weight _ he
  have := a.size
  cases b <;> simp [ones] at h <;> omega

def toggle (x : I → Bool) (i : I) := fun l => if l = i then !(x l) else x l
omit [Fintype I] in
@[simp] theorem toggle_self (x : I → Bool) (i) : toggle x i i = !(x i) := by simp [toggle]
omit [Fintype I] in
@[simp] theorem toggle_twice (x : I → Bool) (i) : toggle (toggle x i) i = x := by
  funext l; by_cases h : l = i <;> simp [toggle,h]
@[simp] theorem diff_toggle (x : I → Bool) (i) : diff x (toggle x i) = {i} := by
  ext l; by_cases h : l = i <;> simp [diff,toggle,h]

theorem RowOK.isolated (a : RowOK j P) (hj : 3 ≤ j) {x} (hx : P x = true) (i) :
    P (toggle x i) = false := by
  by_contra! e
  simp at e
  have sep := a.separated x _ hx e (fun eq => by simpa using congrFun eq i)
  rw [diff_toggle,card_singleton] at sep
  omega

theorem G_false {x} : G P x = false ↔ ∀ i, P (row x i) = false := either_false _
theorem G_true {x} : G P x = true ↔ ∃ i, P (row x i) = true := either_true _

theorem G_zero_pins (a : RowOK j P) {x S} (h : Forces (G P) x S) (hx : G P x = false)
    (i : Fin k) : j + 1 ≤ #(pins S i) := by
  obtain ⟨T,hT,ht⟩ := extract h
  have hi : i ∈ T := by
    by_contra hn
    let y := fun l => if l = i then true else outputs P x l
    have e := hT y (fun l hl => ite_eq_right (show l ≠ i from fun he => hn (he ▸ hl)))
    exact Bool.false_ne_true (hx.symm.trans (e.symm.trans ((either_true _).mpr ⟨i,ite_eq_left rfl⟩)))
  by_contra! le
  obtain ⟨w,hw,agree⟩ := a.project _ (row x i) (Nat.le_of_lt_succ le)
  exact Bool.false_ne_true ((G_false.mp hx i).symm.trans ((ht i hi w agree).symm.trans hw))

theorem G_zero (a : RowOK j P) {x S} (h : Forces (G P) x S) (hx : G P x = false) :
    k * (j + 1) ≤ #S := by
  simpa using pay (S := S) univ (j+1) (fun i _ => G_zero_pins a h hx i)

theorem G_one_row (a : RowOK j P) (hj : 3 ≤ j) {x S} (h : Forces (G P) x S)
    (hx : G P x = true) : ∃ i, P (row x i) = true ∧ ∀ l, (i,l) ∈ S := by
  obtain ⟨T,hT,ht⟩ := extract h
  let y := fun i => if i ∈ T then outputs P x i else false
  have e := hT y (fun i hi => ite_eq_left hi)
  obtain ⟨i,hi⟩ := (either_true y).mp (e.trans hx)
  simp [y,outputs] at hi
  refine ⟨i,hi.2,?_⟩
  intro l
  by_contra hn
  have eq := ht i hi.1 (toggle (row x i) l) (fun t hh => ite_eq_right
    (show t ≠ l from fun he => hn (he ▸ mem_pins.mp hh)))
  rw [a.isolated hj hi.2,hi.2] at eq
  contradiction

theorem G_one (a : RowOK j P) (hj : 3 ≤ j) {x S} (h : Forces (G P) x S)
    (hx : G P x = true) : k ≤ #S := by
  obtain ⟨i,_,hi⟩ := G_one_row a hj h hx
  have e : pins S i = univ := eq_univ_of_forall fun l => mem_pins.mpr (hi l)
  simpa using pay (S := S) {i} k (by simp [e])

theorem inner_price (a : RowOK j P) (hj : 3 ≤ j) {x S} (h : Forces (inner P) x S) :
    k ≤ #S ∧ (inner P x = true → k * (j + 1) ≤ #S) := by
  have hg : Forces (G P) x S := fun y hy => by simpa [inner] using h y hy
  cases e : G P x with
  | false =>
    have l := G_zero a hg e
    exact ⟨(Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans l,fun _ => l⟩
  | true => exact ⟨G_one a hj hg e,by simp [inner,e]⟩

theorem f_zero (a : RowOK j P) (hj : 3 ≤ j) {x S} (h : Forces (f P) x S)
    (hx : f P x = false) : k * (j + 1) * k ≤ #S := by
  obtain ⟨T,hT,ht⟩ := extract h
  exact (Nat.mul_le_mul_right k (G_zero a hT hx)).trans
    (pay T k fun i hi => (inner_price a hj (ht i hi)).1)

theorem f_one (a : RowOK j P) (hj : 3 ≤ j) {x S} (h : Forces (f P) x S)
    (hx : f P x = true) : j * (k * (j + 1)) ≤ #S := by
  obtain ⟨T,hT,ht⟩ := extract h
  obtain ⟨i,hi,full⟩ := G_one_row a hj hT hx
  let w := row (outputs (inner P) x) i
  let U := (ones w).image (fun l => (i,l))
  have eu : #U = #(ones w) := card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2)
  apply le_trans _ (pay (S := S) U (k * (j+1)) ?_)
  · rw [eu]; exact Nat.mul_le_mul_right _ (a.weight _ hi).1
  · intro z hz
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
    exact (inner_price a hj (ht _ (full l))).2 (mem_filter.mp hl).2

theorem f_lower (a : RowOK j P) (hj : 3 ≤ j) {x S} (h : Forces (f P) x S) :
    k * j ^ 2 < #S := by
  have hk : 0 < k := by have := a.size; omega
  have hl : k * j^2 < j * (k * (j+1)) := by
    rw [show j * (k * (j+1)) = k * j^2 + k * j by ring]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hk (by omega))
  cases e : f P x with
  | true => exact hl.trans_le (f_one a hj h e)
  | false =>
    apply hl.trans_le
    rw [mul_comm j]
    exact (Nat.mul_le_mul_left _ a.size).trans (f_zero a hj h e)

theorem scope_card : Fintype.card (Scope k) = k^4 := by
  simp [Scope,Block]; ring

theorem f_upper_all (x : Scope k → Bool) (P : Gate (Fin k)) :
    ∃ S, Forces (f P) x S ∧ #S = k^4 :=
  ⟨univ,fun _ h => congrArg _ (funext fun i => h i (mem_univ _)),scope_card⟩

theorem f_hard (a : RowOK j P) (hj : 3 ≤ j) :
    ∃ x, f P x = false ∧ ∀ S, Forces (f P) x S → k^2 * j^2 < #S := by
  let x : Scope k → Bool := fun _ => false
  have he (i : Block k) : inner P (row x i) = true := by
    have h : G P (row x i) = false := G_false.mpr fun _ => a.reject hj false
    simp [inner,h]
  have e : outputs (inner P) x = fun _ => true := funext he
  have hx : f P x = false := by
    unfold f plug; rw [e]; exact G_false.mpr fun _ => a.reject hj true
  refine ⟨x,hx,?_⟩
  intro S h
  obtain ⟨T,hT,ht⟩ := extract h
  have hl := G_zero a hT hx
  have hp := pay T (k*(j+1)) (S := S) fun i hi => (inner_price a hj (ht i hi)).2 (he i)
  have hk : 0 < k := by have := a.size; omega
  calc
    _ = (k*j)^2 := (mul_pow _ _ _).symm
    _ < (k*(j+1))^2 := Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left (by omega) hk) (by decide)
    _ ≤ _ := by rw [sq]; exact (Nat.mul_le_mul_right _ hl).trans hp

theorem f_upper (a : RowOK j P) (hj : 3 ≤ j) (b : Bool) :
    ∃ x S, f P x = b ∧ Forces (f P) x S ∧ #S = k^3 := by
  obtain ⟨w,hw⟩ := a.word
  have hk : 0 < k := by have := a.size; omega
  let r : Fin k := ⟨0,hk⟩
  cases b with
  | false =>
    let x : Scope k → Bool := fun z => w z.2.2
    let S : Finset (Scope k) := univ.image (fun z : Block k × Fin k => (z.1,r,z.2))
    have e (y) (h : ∀ i ∈ S, y i = x i) : f P y = false := by
      have hy : outputs (inner P) y = fun _ => false := by
        funext i
        have e : row (row y i) r = w :=
          funext fun l => h _ (mem_image.mpr ⟨(i,l),mem_univ _,rfl⟩)
        have g : G P (row y i) = true := G_true.mpr ⟨r,by rw [e,hw]⟩
        simp [outputs,inner,g]
      unfold f plug; rw [hy]; exact G_false.mpr fun _ => a.reject hj false
    have ex := e x (fun _ _ => rfl)
    refine ⟨x,S,ex,fun y h => (e y h).trans ex.symm,?_⟩
    unfold S
    rw [card_image_of_injective _ (by intro u v h; simpa [Prod.ext_iff] using h)]
    simp [Block]; ring
  | true =>
    let x : Scope k → Bool := fun z => if w z.1.2 then false else w z.2.2
    let S : Finset (Scope k) := univ.image (fun z : Fin k × Block k => ((r,z.1),z.2))
    have e (y) (h : ∀ i ∈ S, y i = x i) : f P y = true := by
      apply G_true.mpr
      refine ⟨r,?_⟩
      have hy : row (outputs (inner P) y) r = w := by
        funext l
        change inner P (row y (r,l)) = w l
        have he : row y (r,l) = fun u => if w l then false else w u.2 :=
          funext fun u => h _ (mem_image.mpr ⟨(l,u),mem_univ _,rfl⟩)
        rw [he]
        cases hw' : w l with
        | false =>
          have g : G P (fun u => w u.2) = true := G_true.mpr ⟨r,hw⟩
          simpa [inner] using g
        | true =>
          have g : G P (fun _ => false) = false := G_false.mpr fun _ => a.reject hj false
          simpa [inner] using g
      rw [hy,hw]
    have ex := e x (fun _ _ => rfl)
    refine ⟨x,S,ex,fun y h => (e y h).trans ex.symm,?_⟩
    unfold S
    rw [card_image_of_injective _ (by intro u v h; simpa [Prod.ext_iff] using h)]
    simp [Block]; ring

end
end Floors.Matching
