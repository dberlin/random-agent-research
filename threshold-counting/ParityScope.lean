module

public import RationalLocal

@[expose] public section

namespace ThresholdCounting.ParityScope
open Finset
open scoped ComplexConjugate

variable {I J M : Type}
abbrev Bits (I : Type) := Word (fun _ : I => Bool)

/-- A character as an integer, so the comparison still has an integer score. -/
def chi (a : Finset I) (x : Bits I) : ℤ := ∏ i ∈ a, if x i then -1 else 1

lemma chi_sign (a : Finset I) (x : Bits I) : chi a x = 1 ∨ chi a x = -1 := by
  classical
  induction a using Finset.induction_on with
  | empty => simp [chi]
  | insert i a h ih =>
    unfold chi at *
    rw [prod_insert h]
    rcases ih with e | e <;> cases x i <;> simp [e]

variable [DecidableEq I]

lemma chi_pin (a S : Finset I) (x y : Bits I) :
    chi a (pin S x y) = chi (a ∩ S) x * chi (a \ S) y := by
  unfold chi
  rw [← prod_inter_mul_prod_sdiff a S]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [pin, (mem_inter.mp hi).2]
  · exact prod_congr rfl fun i hi => by simp [pin, (mem_sdiff.mp hi).2]

/-- Turns for rotations are in units of π; `turn` and local tables use full circles. -/
structure Rotation (I : Type) where
  mask : Finset I
  u : ℚ

def Rotation.angle (r : Rotation I) (x : Bits I) : ℚ := r.u / 2 * chi r.mask x

def Rotation.child (r : Rotation I) (S : Finset I) (p q : Bits I) : Rotation I :=
  ⟨r.mask \ S, r.u * (chi (r.mask ∩ S) p - (chi (r.mask ∩ S) q : ℚ))⟩

theorem Rotation.child_turn (r : Rotation I) (S : Finset I) (p q : Bits I) :
    (r.child S p q).u = 0 ∨ (r.child S p q).u = 2 * r.u ∨
      (r.child S p q).u = -(2 * r.u) := by
  rcases chi_sign (r.mask ∩ S) p with hp | hp <;>
    rcases chi_sign (r.mask ∩ S) q with hq | hq <;>
    simp [child, hp, hq] <;> ring_nf <;> simp

lemma Rotation.child_angle (r : Rotation I) (S : Finset I) (p q y : Bits I) :
    (r.child S p q).angle y = r.angle (pin S p y) - r.angle (pin S q y) := by
  simp only [angle, child, chi_pin, Int.cast_mul]
  ring

structure Table (I : Type) where
  scope : Finset I
  angle : Bits I → ℚ
  locality : ∀ x y, (∀ i ∈ scope, x i = y i) → angle x = angle y

/-- Both restrictions of the same table have identical suffix scope. Store their
    difference there, never taking a union with another table. Unread terms cancel. -/
def Table.child (f : Table I) (S : Finset I) (p q : Bits I) : Table I where
  scope := if Disjoint f.scope S then ∅ else f.scope \ S
  angle y := f.angle (pin S p y) - f.angle (pin S q y)
  locality := by
    intro y z h
    by_cases e : Disjoint f.scope S
    · have a (x : Bits I) : f.angle (pin S p x) = f.angle (pin S q x) :=
        f.locality _ _ fun i hi => by simp [pin, disjoint_left.mp e hi]
      rw [a, a, sub_self, sub_self]
    · rw [ite_eq_right e] at h
      have a (x : Bits I) : f.angle (pin S x y) = f.angle (pin S x z) := by
        apply f.locality
        intro i hi
        by_cases t : i ∈ S
        · simp [pin, t]
        · simp [pin, t, h i (mem_sdiff.mpr ⟨hi, t⟩)]
      rw [a, a]

lemma Table.child_scope (f : Table I) (S : Finset I) (p q : Bits I) :
    (f.child S p q).scope.card ≤ f.scope.card - 1 := by
  simp only [child]
  split
  · simp
  · next h =>
      obtain ⟨i, hi, hs⟩ := not_disjoint_iff.mp h
      rw [← card_erase_of_mem hi]
      apply card_le_card
      intro j hj
      obtain ⟨hj, hn⟩ := mem_sdiff.mp hj
      exact mem_erase.mpr ⟨by rintro rfl; contradiction, hj⟩

structure Test (I J M : Type) where
  tab : J → Table I
  rot : M → Rotation I

structure Query (I : Type) where
  fixed : Finset I
  left : Bits I
  right : Bits I

def Test.child (F : Test I J M) (z : Query I) : Test I J M :=
  ⟨fun j => (F.tab j).child z.fixed z.left z.right,
   fun a => (F.rot a).child z.fixed z.left z.right⟩

variable [Fintype M]

/-- Count even zero turns and repeated suffix masks, without relying on consolidation. -/
def Test.read (F : Test I J M) (i : I) : ℕ := #{a | i ∈ (F.rot a).mask}

theorem Test.descent (F : Test I J M) (path : List (Query I)) :
    (∀ i, (path.foldl child F).read i ≤ F.read i) ∧
    ∀ j, ((path.foldl child F).tab j).scope.card ≤ (F.tab j).scope.card - path.length := by
  induction path generalizing F with
  | nil => simp
  | cons z path ih =>
    obtain ⟨hr, hd⟩ := ih (F.child z)
    constructor
    · intro i
      refine (hr i).trans (card_le_card ?_)
      intro a ha
      exact mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp (mem_filter.mp ha).2).1⟩
    · intro j
      simp only [List.foldl_cons, List.length_cons]
      refine (hd j).trans ?_
      have h : ((F.child z).tab j).scope.card ≤ (F.tab j).scope.card - 1 :=
        Table.child_scope _ _ _ _
      omega

variable [Fintype J]

def Test.angle (F : Test I J M) (x : Bits I) : ℚ :=
  (∑ j, (F.tab j).angle x) + ∑ a, (F.rot a).angle x

noncomputable def Test.value (F : Test I J M) (x : Bits I) := turn (F.angle x)

theorem Test.child_value (F : Test I J M) (z : Query I) (y : Bits I) :
    (F.child z).value y = F.value (pin z.fixed z.left y) * conj (F.value (pin z.fixed z.right y)) := by
  have h : (F.child z).angle y = F.angle (pin z.fixed z.left y) - F.angle (pin z.fixed z.right y) := by
    simp only [angle, child, Table.child, Rotation.child_angle, sum_sub_distrib]
    ring
  unfold value
  rw [h, Rat.cast_sub, sub_eq_add_neg, turn_add]
  congr 1
  simp [turn, ← Complex.exp_conj, map_ofNat]

noncomputable def gram (f : Bits I → ℂ) (z : Query I) (y : Bits I) :=
  f (pin z.fixed z.left y) * conj (f (pin z.fixed z.right y))

theorem Test.iterated_value (F : Test I J M) (path : List (Query I)) :
    (path.foldl child F).value = path.foldl gram F.value := by
  induction path generalizing F with
  | nil => rfl
  | cons z path ih =>
    have e : (F.child z).value = gram F.value z := funext (F.child_value z)
    rw [List.foldl_cons, List.foldl_cons, ih, e]

omit [DecidableEq I] in

theorem Test.terminal (F : Test I J M) (h : ∀ j, (F.tab j).scope.card = 0) (x : Bits I) :
    F.value x = turn (↑(∑ j, (F.tab j).angle (fun _ => false)) : ℝ) *
      ∏ a, turn ((F.rot a).angle x) := by
  have e (j : J) : (F.tab j).angle x = (F.tab j).angle (fun _ => false) :=
    (F.tab j).locality _ _ (by simp [card_eq_zero.mp (h j)])
  simp only [value, angle, e, Rat.cast_add, Rat.cast_sum, turn_add, turn_sum]

section Packing
variable {K : Type} [Fintype K] [DecidableEq K] {b : K → ℕ} {d : ℕ}
    {L : K → Type} [∀ i, Fintype (L i)]
    (f : ∀ i, L i → LocalScore (fun _ : I => Bool) d)
    (mask : M → Finset I) (c : K → M → ℤ)

/-- One index per distinct original parity mask across all comparisons. -/
def mixedScore (x : Bits I) (i : K) : ℤ := scores f x i + ∑ a, c i a * chi (mask a) x

noncomputable def panelTest (p : Box b) (t : ℕ) : Test I (Σ i, L i) M :=
  let r := fun i => rationalFreq (p i) (slot p univ.toList t i)
  ⟨fun j => ⟨(f j.1 j.2).scope, fun x => r j.1 * (f j.1 j.2).value x,
    fun x y h => by rw [(f j.1 j.2).localValue x y h]⟩,
   fun a => ⟨mask a, 2 * ∑ i, r i * c i a⟩⟩

omit [DecidableEq I] in
theorem packed_value (p : Box b) (o : K → Bool) (t : ℕ) (x : Bits I) :
    packed (digits p o (mixedScore f mask c x)) t =
      weight p o t * (panelTest f mask c p t).value x := by
  rw [packed_phases, Test.value, ← turn_sum]
  congr 2
  simp only [Test.angle, panelTest, Rotation.angle, Fintype.sum_sigma, mixedScore, scores,
    Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_intCast,
    rationalFreq_cast, frequency, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add,
    mul_sum, sum_add_distrib]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← mul_sum, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), sum_mul]
  simp only [mul_assoc]

/-- After any sufficiently long path the actual iterated Gram function is a
    constant phase times a rotation product with the original aggregate read bound. -/
theorem packed_terminal (p : Box b) (t R : ℕ)
    (hr : ∀ i, #{a | i ∈ mask a} ≤ R) (path : List (Query I)) (hd : d ≤ path.length) :
    ∃ (u : ℚ) (r : M → Rotation I), (∀ i, #{a | i ∈ (r a).mask} ≤ R) ∧
      ∀ x, path.foldl gram (panelTest f mask c p t).value x =
        turn u * ∏ a, turn ((r a).angle x) := by
  let F := panelTest f mask c p t
  let G := path.foldl Test.child F
  obtain ⟨hread, hscope⟩ := F.descent path
  have hz (j : Σ i, L i) : (G.tab j).scope.card = 0 := by
    have h : (F.tab j).scope.card ≤ path.length := (f j.1 j.2).size.trans hd
    exact Nat.eq_zero_of_le_zero ((hscope j).trans (Nat.sub_eq_zero_of_le h).le)
  refine ⟨∑ j, (G.tab j).angle (fun _ => false), G.rot, fun i => (hread i).trans (hr i), ?_⟩
  intro x
  rw [← Test.iterated_value]
  exact G.terminal hz x

/-- Grid depth counts fractional bits of a turn in units of π. -/
def Grid (q : ℕ) (u : ℚ) := ∃ z : ℤ, (2 : ℚ)^q * u = z

lemma Grid.child {q : ℕ} {r : Rotation I} (h : Grid (q+1) r.u)
    (S : Finset I) (p q' : Bits I) : Grid q (r.child S p q').u := by
  obtain ⟨z,hz⟩ := h
  rw [pow_succ, mul_assoc] at hz
  rcases r.child_turn S p q' with e|e|e
  · exact ⟨0, by simp [e]⟩
  · exact ⟨z, by rw [e,hz]⟩
  · exact ⟨-z, by rw [e,mul_neg,hz,Int.cast_neg]⟩

omit [DecidableEq I] in
lemma Grid.constant {r : Rotation I} (h : Grid 0 r.u) (x : Bits I) :
    turn (r.angle x) = turn (r.u / 2 : ℚ) := by
  obtain ⟨z,hz⟩ := h
  rw [pow_zero,one_mul] at hz
  rcases chi_sign r.mask x with e|e
  · simp [Rotation.angle,e]
  · have eq : (r.angle x : ℝ) = ((r.u / 2 : ℚ) : ℝ) + ((-z : ℤ) : ℝ) := by
      simp [Rotation.angle,e,hz]
      ring
    rw [eq,turn_period]

omit [Fintype J] [Fintype M] in
lemma Test.grid_terminal (F : Test I J M) (path : List (Query I)) (a : M) {q : ℕ}
    (hg : Grid q (F.rot a).u) (long : q ≤ path.length) :
    Grid 0 ((path.foldl child F).rot a).u := by
  induction path generalizing F q with
  | nil =>
    have eq : q = 0 := Nat.eq_zero_of_le_zero long
    subst q
    exact hg
  | cons z path ih =>
    cases q with
    | zero =>
      have up : Grid (0+1) (F.rot a).u := by
        obtain ⟨b,hb⟩ := hg
        rw [pow_zero,one_mul] at hb
        exact ⟨2*b,by simp [hb]⟩
      exact ih (F.child z) (up.child z.fixed z.left z.right) (Nat.zero_le _)
    | succ q =>
      exact ih (F.child z) (hg.child z.fixed z.left z.right) (Nat.le_of_succ_le_succ long)

private lemma freq_num {b : ℕ} (p : Block b) (j : ℕ) :
    ∃ z : ℤ, rationalFreq p j = (z : ℚ) / (2 * half b) := by
  cases p with
  | none => exact ⟨0,by simp [rationalFreq]⟩
  | some p =>
    refine ⟨(if p.1 then 1 else -1) * (2 * ((start p.2.val : ℤ) + j) + 1),?_⟩
    cases h : p.1 <;> simp [rationalFreq,h]
    ring

omit [DecidableEq I] [Fintype M] [∀ i, Fintype (L i)] in
theorem panel_grid (p : Box b) (t : ℕ) (a : M) (q : ℕ)
    (hg : ∀ i, Grid q (2 * (c i a : ℚ) / (2 * half (b i)))) :
    Grid q ((panelTest f mask c p t).rot a).u := by
  choose n hn using hg
  choose z hz using fun i => freq_num (p i) (slot p univ.toList t i)
  refine ⟨∑ i, z i * n i, ?_⟩
  simp only [panelTest,mul_sum,Int.cast_sum,Int.cast_mul]
  apply sum_congr rfl
  intro i _
  rw [hz,← hn]
  ring

/-- The unlimited-incidence grid masks become scalar phases. The final
read count includes only the other masks, even when suffixes coincide. -/
theorem packed_grid_terminal [DecidableEq M] (p : Box b) (t R q : ℕ) (exempt : Finset M)
    (hg : ∀ a ∈ exempt, ∀ i, Grid q (2 * (c i a : ℚ) / (2 * half (b i))))
    (hr : ∀ i, #{a | a ∉ exempt ∧ i ∈ mask a} ≤ R)
    (path : List (Query I)) (long : max d q ≤ path.length) :
    ∃ (u : ℚ) (r : M → Rotation I), (∀ i, #{a | i ∈ (r a).mask} ≤ R) ∧
      ∀ x, path.foldl gram (panelTest f mask c p t).value x =
        turn u * ∏ a, turn ((r a).angle x) := by
  classical
  let F := panelTest f mask c p t
  let G := path.foldl Test.child F
  let r : M → Rotation I := fun a => if a ∈ exempt then ⟨∅,(G.rot a).u⟩ else G.rot a
  have sub (a : M) : (G.rot a).mask ⊆ mask a := by
    suffices ∀ Y : Test I (Σ i, L i) M, ((path.foldl Test.child Y).rot a).mask ⊆ (Y.rot a).mask
      from this F
    clear r G long
    induction path with
    | nil => exact fun _ => Subset.rfl
    | cons z path ih => exact fun Y => (ih (Y.child z)).trans sdiff_subset
  have zero (j : Σ i, L i) : (G.tab j).scope.card = 0 := by
    have le : (F.tab j).scope.card ≤ path.length := (f j.1 j.2).size.trans ((le_max_left _ _).trans long)
    exact Nat.eq_zero_of_le_zero (((F.descent path).2 j).trans (Nat.sub_eq_zero_of_le le).le)
  refine ⟨∑ j, (G.tab j).angle (fun _ => false),r,?_,?_⟩
  · intro i
    refine (card_le_card ?_).trans (hr i)
    intro a ha
    have hi : i ∈ (r a).mask := (mem_filter.mp ha).2
    by_cases e : a ∈ exempt
    · simp [r,e] at hi
    · rw [show r a = G.rot a from ite_eq_right e] at hi
      exact mem_filter.mpr ⟨mem_univ _,e,sub a hi⟩
  · intro x
    rw [← Test.iterated_value,G.terminal zero]
    congr 1
    apply prod_congr rfl
    intro a _
    by_cases e : a ∈ exempt
    · have onGrid : Grid 0 (G.rot a).u := F.grid_terminal path a
        (panel_grid f mask c p t a q (hg a e)) ((le_max_right _ _).trans long)
      rw [onGrid.constant]
      simp [r,e,Rotation.angle,chi]
    · simp [r,e]

end Packing
end ThresholdCounting.ParityScope
