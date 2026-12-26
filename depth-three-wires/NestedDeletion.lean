import LabelMass
import Release

/-! Finite transcript counts. Each slot is one bit; replies see only the earlier
slots, even on a supplied transcript that would not occur in a real run. -/
namespace DepthThree.Nested
open Finset Classical
noncomputable section

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Reply (n : ℕ) := Fin n → Bits n → Bool
variable {n k q : ℕ} {C E : Type*}

def past (t : Bits n) (i : Fin n) : Bits n := fun j => if j < i then t j else false

theorem exists_run (f : Reply n) : ∃ t, ∀ i, t i = f i (past t i) := by
  suffices h : ∀ m : ℕ, m ≤ n → ∃ t : Bits n, ∀ i : Fin n, i.val < m → t i = f i (past t i) by
    obtain ⟨t, ht⟩ := h n le_rfl
    exact ⟨t, fun i => ht i i.isLt⟩
  intro m
  induction m with
  | zero => exact fun _ => ⟨fun _ => false, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ m ih =>
    intro hm
    obtain ⟨t, ht⟩ := ih (by omega)
    let j : Fin n := ⟨m, hm⟩
    let u := Function.update t j (f j (past t j))
    refine ⟨u, fun i hi => ?_⟩
    have e : past u i = past t i := by
      funext a
      by_cases ha : a < i
      · have hne : a ≠ j := ne_of_lt (show a.val < m by omega)
        simp [past, u, hne]
      · simp [past, ha]
    rw [e]
    by_cases hij : i = j
    · subst i; exact Function.update_self ..
    · rw [show u i = t i from Function.update_of_ne hij ..]
      apply ht
      simp only [j, Fin.ext_iff] at hij
      omega

/-- Supply the deleted bits. For fixed data two compatible transcripts cannot
first differ in a retained slot, regardless of intervening feedback. -/
theorem deletion_mass (X : Finset C) (A : Bits n → Finset C) (D : Finset (Fin n))
    (f : C → Reply n) (sub : ∀ t, A t ⊆ X)
    (ok : ∀ t, ∀ c ∈ A t, ∀ i ∉ D, t i = f c i (past t i)) :
    ∑ t, (A t).card ≤ 2 ^ D.card * X.card := by
  have point (c : C) : (univ.filter fun t => c ∈ A t).card ≤ 2 ^ D.card := by
    have sz : (univ : Finset (↥D → Bool)).card = 2 ^ D.card := by simp
    rw [← sz]
    refine card_le_card_of_injOn (fun t i => t i) (fun _ _ => mem_univ _) ?_
    intro t ht u hu he
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases hi : i ∈ D
      · exact congrFun he ⟨i, hi⟩
      have eq : past t i = past u i := by
        funext j
        by_cases hj : j < i
        · simp [past, hj, ih j hj]
        · simp [past, hj]
      rw [ok t c (mem_filter.mp ht).2 i hi, ok u c (mem_filter.mp hu).2 i hi, eq]
  calc
    _ = ∑ t, ∑ c ∈ X, if c ∈ A t then 1 else 0 := by
      apply sum_congr rfl
      intro t _
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (sub t)]
    _ = ∑ c ∈ X, (univ.filter fun t => c ∈ A t).card := by
      rw [sum_comm]; simp only [card_filter]
    _ ≤ ∑ _c ∈ X, 2 ^ D.card := sum_le_sum fun c _ => point c
    _ = _ := by simp [mul_comm]

/-- Multiplicities count distinct full witnesses, not distinct labels. -/
def mass [DecidableEq E] (X : Finset C) (y : C → E) (z : E) : ℕ := (X.filter fun c => y c = z).card

lemma push_mass [Fintype E] [DecidableEq E] (X : Finset C) (y : C → E) (g : E → ℕ) :
    ∑ z, mass X y z * g z = ∑ c ∈ X, g (y c) := by
  rw [← sum_fiberwise X y (fun c => g (y c))]
  refine sum_congr rfl fun z _ => ?_
  unfold mass
  rw [← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun c hc => congrArg g (mem_filter.mp hc).2.symm

lemma total_mass [Fintype E] [DecidableEq E] (X : Finset C) (y : C → E) : ∑ z, mass X y z = X.card := by
  simpa using push_mass X y (fun _ => 1)

/-- One blocked inner product. `W` may filter on the entire pair of witnesses.
`loss` bounds the inverse conditional density of this filter given its children. -/
theorem conditional_label {a U V loss : ℕ} (X : Finset C) (Z : Finset E)
    (x : C → Fin k → Bits q) (y : E → Fin k → Bits q)
    (hx : ∀ u, 2 ^ (k*q) * mass X x u ≤ U * X.card)
    (hy : ∀ v, 2 ^ (k*q) * mass Z y v ≤ V * Z.card)
    (budget : 2 ^ (2*k) * U * V ≤ 2 ^ ((a+1)*q))
    (W : Finset (C × E)) (sub : W ⊆ X ×ˢ Z) (dense : X.card * Z.card ≤ loss * W.card)
    (r : Bits k) :
    2 ^ k * mass W (fun p => label (x p.1) (y p.2)) r ≤ (smallSets k a + 1) * loss * W.card := by
  let u := mass X x
  let v := mass Z y
  let L := 2 ^ (k*q)
  let M := U * X.card / L
  let N := V * Z.card / L
  have lp : 0 < L := by unfold L; positivity
  have bu : ∀ i, u i ≤ M := fun i => (Nat.le_div_iff_mul_le lp).mpr (by rw [mul_comm]; exact hx i)
  have bv : ∀ j, v j ≤ N := fun j => (Nat.le_div_iff_mul_le lp).mpr (by rw [mul_comm]; exact hy j)
  have pay : 2 ^ (2 * (k*q) + 2*k) * M * N ≤ 2 ^ ((a+1)*q) * (∑ i, u i) * ∑ j, v j := by
    rw [show ∑ i, u i = X.card from total_mass X x, show ∑ j, v j = Z.card from total_mass Z y]
    calc
      _ = 2 ^ (2*k) * (M * L) * (N * L) := by
        rw [pow_add, mul_comm 2 (k*q), pow_mul]; unfold L; ring
      _ ≤ 2 ^ (2*k) * (U * X.card) * (V * Z.card) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) (Nat.div_mul_le_self _ _)
      _ = 2 ^ (2*k) * U * V * X.card * Z.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ budget)
  have h := weighted_label_atom u v bu bv pay (fun i j => u i * v j) (fun _ _ => le_rfl) r
  rw [show ∑ i, u i = X.card from total_mass X x, show ∑ j, v j = Z.card from total_mass Z y] at h
  let g := fun (i j : Fin k → Bits q) => if label i j = r then 1 else (0 : ℕ)
  have count : mass (X ×ˢ Z) (fun p => label (x p.1) (y p.2)) r =
      ∑ i, ∑ j, if label i j = r then u i * v j else 0 := by
    unfold mass
    rw [card_filter, sum_product]
    change (∑ c ∈ X, ∑ e ∈ Z, g (x c) (y e)) = _
    rw [← push_mass X x (fun i => ∑ e ∈ Z, g i (y e))]
    refine sum_congr rfl fun i _ => ?_
    rw [← push_mass Z y (g i), mul_sum]
    simp [g, u, v, mul_ite]
  refine (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ sub))).trans ?_
  rw [← count] at h
  exact h.trans (by rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left _ dense)

/-- One subtree of senders. `raw` is the pre-transcript sample space. -/
structure Bank (n k : ℕ) (C : Type*) where
  raw : Finset C
  slots : Finset (Fin n)
  answer : C → Reply n
  output : C → Bits k

namespace Bank
variable (A : Bank n k C)

def live (t : Bits n) (D : Finset (Fin n)) : Finset C :=
  A.raw.filter fun c => ∀ i ∈ A.slots, i ∉ D → t i = A.answer c i (past t i)

def Good (l : ℕ) (cuts : Finset (Finset (Fin n))) (t : Bits n) : Prop :=
  ∀ D ∈ cuts, (A.live t D).card ≤ 2 ^ (D.card + l) * (A.live t ∅).card

/-- A compositional invariant. Each cut deletes a node together with all its
ancestors; `l` includes the extra bits for ancestors outside this subtree. -/
def Bound (l nodes loss : ℕ) : Prop :=
  ∃ cuts : Finset (Finset (Fin n)), cuts.card ≤ nodes ∧
    ∀ t, A.Good l cuts t → ∀ r, 2 ^ k * mass (A.live t ∅) A.output r ≤ loss * (A.live t ∅).card

/-- No density charge when no bits are sent (notably the final label). -/
def cost (R : Finset (Fin n)) (l : ℕ) := if R = ∅ then 1 else (2 : ℕ) ^ (R.card + l)

lemma leaf {U l : ℕ} (h : ∀ r, 2 ^ k * mass A.raw A.output r ≤ U * A.raw.card) :
    A.Bound l 1 (U * cost A.slots l) := by
  refine ⟨{A.slots}, by simp, fun t good r => ?_⟩
  have charge : A.raw.card ≤ cost A.slots l * (A.live t ∅).card := by
    by_cases he : A.slots = ∅
    · simp [cost, he, live]
    · have all : A.live t A.slots = A.raw := filter_true_of_mem fun _ _ i hi h => (h hi).elim
      rw [cost, ite_eq_right he]
      exact all.symm ▸ good A.slots (mem_singleton_self _)
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ (filter_subset _ _)))).trans
    ((h r).trans (Nat.mul_le_mul_left _ charge))

/-- A fresh owner or the initial set of attained base labels, one sample per label. -/
def source (X : Finset (Bits k)) (R : Finset (Fin n)) (f : Bits k → Reply n) : Bank n k (Bits k) :=
  ⟨X, R, f, id⟩

lemma source_bound {l U : ℕ} (X : Finset (Bits k)) (R : Finset (Fin n)) (f : Bits k → Reply n)
    (size : 2 ^ k ≤ U * X.card) : (source X R f).Bound l 1 (U * cost R l) := by
  apply leaf
  intro r
  have hs : mass X id r ≤ 1 := by
    refine le_trans ?_ (card_singleton r).le
    exact card_le_card fun _ h => mem_singleton.mpr (mem_filter.mp h).2
  exact (Nat.mul_le_mul_left _ hs).trans (by rw [mul_one]; exact size)

/-- The split into `k` ordered blocks of `q` bits. -/
def blocks (z : Bits (k*q)) (i : Fin k) (j : Fin q) := z (finProdFinEquiv (i,j))

private lemma block_cap {X : Finset C} {y : C → Bits (k*q)} {U : ℕ}
    (h : ∀ r, 2 ^ (k*q) * mass X y r ≤ U * X.card) (z : Fin k → Bits q) :
    2 ^ (k*q) * mass X (fun c => blocks (y c)) z ≤ U * X.card := by
  let r : Bits (k*q) := fun i => Function.uncurry z (finProdFinEquiv.symm i)
  refine le_trans ?_ (h r)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro c hc
  obtain ⟨hc, eq⟩ := mem_filter.mp hc
  refine mem_filter.mpr ⟨hc, ?_⟩
  funext i
  obtain ⟨⟨a,b⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [r, Equiv.symm_apply_apply]
  exact congrFun (congrFun eq a) b

section Join
variable (L : Bank n (k*q) C) (B : Bank n (k*q) E)
  (R : Finset (Fin n)) (f : C × E → Reply n)

/-- The new messages are allowed to see the whole pair, not just the child labels. -/
def join : Bank n k (C × E) where
  raw := L.raw ×ˢ B.raw
  slots := L.slots ∪ B.slots ∪ R
  answer p i := if i ∈ L.slots then L.answer p.1 i else
    if i ∈ B.slots then B.answer p.2 i else f p i
  output p := label (blocks (L.output p.1)) (blocks (B.output p.2))

private lemma kept (dis : Disjoint L.slots B.slots) (t : Bits n) :
    (join L B R f).live t ∅ ⊆ (L.live t ∅) ×ˢ (B.live t ∅) := by
  intro p hp
  obtain ⟨hp, ok⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  refine mem_product.mpr ⟨mem_filter.mpr ⟨h₁, ?_⟩, mem_filter.mpr ⟨h₂, ?_⟩⟩
  · intro i hi h
    simpa [join, hi] using ok i (by simp [join, hi]) h
  · intro i hi h
    have no : i ∉ L.slots := fun h' => disjoint_left.mp dis h' hi
    simpa [join, no, hi] using ok i (by simp [join, hi]) h

private lemma dropped (t : Bits n) (I J : Finset (Fin n)) :
    L.live t I ×ˢ B.live t J ⊆ (join L B R f).live t (R ∪ (I ∪ J)) := by
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  obtain ⟨h₁,ok₁⟩ := mem_filter.mp h₁
  obtain ⟨h₂,ok₂⟩ := mem_filter.mp h₂
  refine mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩, ?_⟩
  intro i hi hd
  simp only [mem_union, not_or] at hd
  by_cases hi₁ : i ∈ L.slots
  · simpa [join, hi₁] using ok₁ i hi₁ hd.2.1
  have hi₂ : i ∈ B.slots := by simpa [join, hi₁, hd.1] using hi
  simpa [join, hi₁, hi₂] using ok₂ i hi₂ hd.2.2

/-- Recursive step for arbitrary depth. A cut inside either child also deletes
all parent slots. The child conditional bound follows by cancelling the other
child's count *before* the joint restriction. -/
theorem join_bound {l a m₁ m₂ U V : ℕ} (dis : Disjoint L.slots B.slots)
    (left : L.Bound (R.card + l) m₁ U) (right : B.Bound (R.card + l) m₂ V)
    (budget : 2 ^ (2*k) * U * V ≤ 2 ^ ((a+1)*q)) :
    (join L B R f).Bound l (m₁ + m₂ + 1) ((smallSets k a + 1) * cost R l) := by
  obtain ⟨I,hI,li⟩ := left
  obtain ⟨J,hJ,rj⟩ := right
  let lift := fun D => R ∪ D
  refine ⟨insert R ((I ∪ J).image lift), (card_insert_le ..).trans (Nat.add_le_add_right
    ((card_image_le.trans (card_union_le ..)).trans (Nat.add_le_add hI hJ)) _), ?_⟩
  intro t good z
  let W := (join L B R f).live t ∅
  let X := L.live t ∅
  let Y := B.live t ∅
  have sub : W ⊆ X ×ˢ Y := kept L B R f dis t
  have small : W.card ≤ X.card * Y.card := (card_le_card sub).trans_eq (card_product ..)
  by_cases pos : 0 < W.card
  · have xp : 0 < X.card := Nat.pos_of_mul_pos_right (pos.trans_le small)
    have yp : 0 < Y.card := Nat.pos_of_mul_pos_left (pos.trans_le small)
    have cut (D) (hD : D ∈ I ∪ J) :
        ((join L B R f).live t (R ∪ D)).card ≤ 2 ^ (D.card + (R.card + l)) * (X.card * Y.card) := by
      have h := good (R ∪ D) (mem_insert_of_mem (mem_image_of_mem lift hD))
      exact h.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
        (by have := card_union_le R D; omega)) small)
    have gl : L.Good (R.card + l) I t := by
      intro D hD
      have h := card_le_card (dropped L B R f t D ∅)
      rw [card_product, union_empty] at h
      apply Nat.le_of_mul_le_mul_right _ yp
      rw [mul_assoc]
      exact h.trans (cut D (mem_union_left _ hD))
    have gr : B.Good (R.card + l) J t := by
      intro D hD
      have h := card_le_card (dropped L B R f t ∅ D)
      rw [card_product, empty_union] at h
      apply Nat.le_of_mul_le_mul_left _ xp
      rw [mul_left_comm]
      exact h.trans (cut D (mem_union_right _ hD))
    have dense : X.card * Y.card ≤ cost R l * W.card := by
      have h := card_le_card (dropped L B R f t ∅ ∅)
      rw [card_product, union_empty, union_empty] at h
      by_cases he : R = ∅
      · rw [cost, ite_eq_left he, one_mul]
        simpa only [W, he] using h
      · rw [cost, ite_eq_right he]
        exact h.trans (good R (mem_insert_self ..))
    exact conditional_label X Y _ _ (block_cap (li t gl)) (block_cap (rj t gr)) budget W sub dense z
  · have he : W = ∅ := card_eq_zero.mp (by omega)
    change 2 ^ k * mass W _ z ≤ _ * W.card
    simp [he, mass]

end Join
section Protocol
abbrev Program (k : ℕ) := Fin k → Fin 16
abbrev Outer (n k : ℕ) := Bits k → Program k → Reply n
variable (o : Outer n k)

/-- Column slots and outer slots may interleave arbitrarily. -/
def protocol (c : C) (r : Bits k) (p : Program k) : Reply n :=
  fun i => if i ∈ A.slots then A.answer c i else o r p i

def programs (t : Bits n) (r : Bits k) : Finset (Program k) :=
  univ.filter fun p => ∀ i ∉ A.slots, t i = o r p i (past t i)

def pairs (t : Bits n) : Finset (Bits k × Program k) :=
  univ.filter fun rp => rp.2 ∈ A.programs o t rp.1

theorem run_iff {t : Bits n} {c : C} (hc : c ∈ A.raw) (r : Bits k) (p : Program k) :
    (∀ i, t i = A.protocol o c r p i (past t i)) ↔
      c ∈ A.live t ∅ ∧ p ∈ A.programs o t r := by
  constructor
  · intro h
    exact ⟨mem_filter.mpr ⟨hc, fun i hi _ => by simpa [protocol, hi] using h i⟩,
      mem_filter.mpr ⟨mem_univ _, fun i hi => by simpa [protocol, hi] using h i⟩⟩
  · rintro ⟨h₁,h₂⟩ i
    by_cases hi : i ∈ A.slots
    · simpa [protocol, hi] using (mem_filter.mp h₁).2 i hi (notMem_empty _)
    · simpa [protocol, hi] using (mem_filter.mp h₂).2 i hi

/-- Deleting only the joint outer sender bounds total column multiplicity. -/
theorem column_total : ∑ t, (A.live t ∅).card ≤ 2 ^ A.slotsᶜ.card * A.raw.card := by
  apply deletion_mass _ _ _ A.answer (fun _ => filter_subset _ _)
  exact fun _ _ hc i hi => (mem_filter.mp hc).2 i (notMem_compl.mp hi) (notMem_empty _)

theorem product_total (D : Finset (Fin n)) :
    ∑ t, (A.live t D).card * (A.pairs o t).card ≤
      2 ^ D.card * (A.raw.card * (2 ^ k * 16 ^ k)) := by
  let all := (univ : Finset (Bits k × Program k))
  have h := deletion_mass (A.raw ×ˢ all) (fun t => A.live t D ×ˢ A.pairs o t) D
    (fun x => A.protocol o x.1 x.2.1 x.2.2) (by
      intro t p hp
      exact mem_product.mpr ⟨(mem_filter.mp (mem_product.mp hp).1).1, mem_univ _⟩)
    (by
      intro t p hp i hi
      obtain ⟨hc,ho⟩ := mem_product.mp hp
      by_cases hs : i ∈ A.slots
      · simpa [protocol, hs] using (mem_filter.mp hc).2 i hs hi
      · simpa [protocol, hs] using (mem_filter.mp (mem_filter.mp ho).2).2 i hs)
  simpa [all, Bits, Program] using h

/-- The diagonal uses the computed label of each full column witness. -/
def diagonal (t : Bits n) := ∑ c ∈ A.live t ∅, (A.programs o t (A.output c)).card

theorem diagonal_total : A.raw.card * 16 ^ k ≤ ∑ t, A.diagonal o t := by
  let I := fun (t : Bits n) (c : C) (p : Program k) =>
    if c ∈ A.live t ∅ ∧ p ∈ A.programs o t (A.output c) then 1 else (0 : ℕ)
  have step (t : Bits n) : A.diagonal o t = ∑ c ∈ A.raw, ∑ p, I t c p := by
    unfold diagonal
    rw [← show A.raw.filter (fun c => c ∈ A.live t ∅) = A.live t ∅ by
      rw [filter_mem_eq_inter]
      exact inter_eq_right.mpr (show A.live t ∅ ⊆ A.raw from filter_subset _ _), sum_filter]
    refine sum_congr rfl fun c _ => ?_
    by_cases h : c ∈ A.live t ∅
    · simp only [I, h, true_and, ite_true, ← card_filter, filter_mem_eq_inter, univ_inter]
    · simp [I, h]
  simp_rw [step]
  rw [sum_comm]
  calc
    _ = ∑ _c ∈ A.raw, ∑ _p : Program k, 1 := by simp [Program]
    _ ≤ _ := by
      refine sum_le_sum fun c hc => ?_
      rw [sum_comm (s := univ) (t := (univ : Finset (Program k))) (f := fun t p => I t c p)]
      refine sum_le_sum fun p _ => ?_
      obtain ⟨t,ht⟩ := exists_run (A.protocol o c (A.output c) p)
      have h : I t c p = 1 := ite_eq_left ((A.run_iff o hc _ _).mp ht)
      exact h.ge.trans (single_le_sum (f := fun u => I u c p) (fun _ _ => Nat.zero_le _) (mem_univ t))

lemma diagonal_le (t : Bits n) : A.diagonal o t ≤ (A.live t ∅).card * (A.pairs o t).card := by
  unfold diagonal
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun c _ => card_le_card_of_injOn (fun p => (A.output c, p))
    (fun _ hp => mem_filter.mpr ⟨mem_univ _, hp⟩) ?_
  exact fun _ _ _ _ h => congrArg Prod.snd h

/-- A failure for one deletion has independent mass at most `2^(-l)`. -/
theorem rare (D : Finset (Fin n)) (l : ℕ) :
    2 ^ l * (∑ t : Bits n with 2 ^ (D.card + l) * (A.live t ∅).card < (A.live t D).card,
      (A.live t ∅).card * (A.pairs o t).card) ≤ A.raw.card * (2 ^ k * 16 ^ k) := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℕ) ^ D.card)
  rw [← mul_assoc, ← pow_add, mul_sum]
  refine le_trans ?_ (A.product_total o D)
  refine le_trans ?_ (sum_le_sum_of_subset (filter_subset
    (fun t => 2 ^ (D.card + l) * (A.live t ∅).card < (A.live t D).card) _))
  refine sum_le_sum fun t ht => ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (mem_filter.mp ht).2.le

/-- `l = 2k` leaves a factor `2^k` even after imposing `row = output`. -/
theorem bad_diagonal (cuts : Finset (Finset (Fin n))) :
    2 ^ k * (∑ t : Bits n with ¬ A.Good (2*k) cuts t, A.diagonal o t) ≤
      cuts.card * (A.raw.card * 16 ^ k) := by
  let bad := fun (D : Finset (Fin n)) (t : Bits n) =>
    2 ^ (D.card + 2*k) * (A.live t ∅).card < (A.live t D).card
  have one (D : Finset (Fin n)) :
      2 ^ k * (∑ t with bad D t, A.diagonal o t) ≤ A.raw.card * 16 ^ k := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℕ) ^ k)
    rw [← mul_assoc, ← pow_add, ← two_mul, mul_left_comm (2 ^ k) A.raw.card]
    exact (Nat.mul_le_mul_left _ (sum_le_sum fun t _ => A.diagonal_le o t)).trans
      (A.rare o D (2*k))
  calc
    _ ≤ 2 ^ k * (∑ t, ∑ D ∈ cuts, if bad D t then A.diagonal o t else 0) := by
      apply Nat.mul_le_mul_left
      rw [sum_filter]
      refine sum_le_sum fun t _ => ?_
      split
      · rename_i h
        unfold Good at h
        push Not at h
        obtain ⟨D,hD,hd⟩ := h
        exact (ite_eq_left (show bad D t from hd) (t := A.diagonal o t) (e := 0)).ge.trans
          (single_le_sum (f := fun d => if bad d t then A.diagonal o t else 0)
            (fun _ _ => Nat.zero_le _) hD)
      · exact Nat.zero_le _
    _ = ∑ D ∈ cuts, 2 ^ k * (∑ t with bad D t, A.diagonal o t) := by
      rw [sum_comm, mul_sum]; simp only [sum_filter]
    _ ≤ ∑ _D ∈ cuts, A.raw.card * 16 ^ k := sum_le_sum fun D _ => one D
    _ = _ := by simp

/-- Per-column count needed by the two shattering bounds, scaled by `2^k`. -/
def price (k s loss : ℕ) : ℕ :=
  2 ^ k * (∑ S ∈ (univ : Finset (Finset (Fin k))).filter (fun S => S.card ≤ k / 32),
    15 ^ (k - S.card)) +
  2 ^ (k - (k / 32 + 1)) * smallSets (k / 32 + 1) s * loss * 16 ^ k

private lemma quarter_tail (j : ℕ) :
    2 ^ (j / 8) * smallSets j (j / 4) ≤ 2 ^ j := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℕ) ^ j)
  rw [mul_left_comm, ← mul_pow]
  refine (Nat.mul_le_mul_left _ (smallSets_tail j (j / 4) 2 (by decide))).trans ?_
  rw [← mul_assoc, ← pow_add]
  by_contra! h
  apply (Nat.pow_lt_pow_left h (show (8 : ℕ) ≠ 0 by decide)).not_ge
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm j 8, pow_mul 3 8 j]
  calc
    _ ≤ 2 ^ (3*j) * (2 ^ 13) ^ j := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_left (by norm_num) j)
    _ = (2*2) ^ (8*j) := by rw [← pow_mul, ← pow_add, mul_pow, ← pow_add]; congr 1; omega

/-- Sufficient bit budget for `|J| > |S|/4`. `b` is the outer bit bill.
The two tails and the union of bad cuts each consume at most one quarter. -/
theorem room_of_bits {b nodes loss : ℕ} (positive : 1 ≤ loss)
    (few : 4 * nodes ≤ 2 ^ k) (bits : 4 * 2 ^ b * loss ≤ 2 ^ (k / 256)) :
    nodes * 16 ^ k + 2 ^ b * price k ((k / 32 + 1) / 4) loss < 2 ^ k * 16 ^ k := by
  let j := k / 32 + 1
  have h₁ : 4 * 2 ^ b ≤ 2 ^ (k / 96) :=
    (Nat.le_mul_of_pos_right _ positive).trans
      (bits.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have h₂ : 4 * 2 ^ b * loss ≤ 2 ^ (j / 8) :=
    bits.trans (Nat.pow_le_pow_right (by decide) (by unfold j; omega))
  have hj : j ≤ k := by
    have hpos : 0 < k := by
      by_contra! h
      rw [show k = 0 by omega] at h₁
      have : 0 < (2 : ℕ) ^ b := by positivity
      norm_num at h₁
      omega
    unfold j; omega
  let tail := ∑ S ∈ (univ : Finset (Finset (Fin k))).filter (fun S => S.card ≤ k / 32),
    15 ^ (k - S.card)
  have p : 4 * (2 ^ b * (2 ^ k * tail)) ≤ 2 ^ k * 16 ^ k := by
    rw [← mul_assoc, mul_left_comm]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right tail h₁).trans (sauer_tail_geometric k))
  have d : 4 * (2 ^ b * (2 ^ (k-j) * smallSets j (j / 4) * loss * 16 ^ k)) ≤
      2 ^ k * 16 ^ k := by
    calc
      _ = 2 ^ (k-j) * (4 * 2 ^ b * loss * smallSets j (j / 4)) * 16 ^ k := by ring
      _ ≤ 2 ^ (k-j) * 2 ^ j * 16 ^ k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        ((Nat.mul_le_mul_right _ h₂).trans (quarter_tail j)))
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hj]
  have small : 4 * (nodes * 16 ^ k) ≤ 2 ^ k * 16 ^ k := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ few
  have total : 0 < (2 : ℕ) ^ k * 16 ^ k := by positivity
  unfold price
  rw [mul_add]
  change nodes * 16 ^ k + (2 ^ b * (2 ^ k * tail) +
    2 ^ b * (2 ^ (k-j) * smallSets j (j / 4) * loss * 16 ^ k)) < _
  omega

theorem select {nodes loss s : ℕ} (h : A.Bound (2*k) nodes loss) (hne : A.raw.Nonempty)
    (room : nodes * 16 ^ k + 2 ^ A.slotsᶜ.card * price k s loss < 2 ^ k * 16 ^ k) :
    ∃ t, (∀ r, 2 ^ k * mass (A.live t ∅) A.output r ≤ loss * (A.live t ∅).card) ∧
      price k s loss * (A.live t ∅).card < 2 ^ k * A.diagonal o t := by
  obtain ⟨cuts,sz,cap⟩ := h
  by_contra! no
  let G := A.Good (2*k) cuts
  have small : 2 ^ k * (∑ t with G t, A.diagonal o t) ≤
      price k s loss * (2 ^ A.slotsᶜ.card * A.raw.card) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ t with G t, price k s loss * (A.live t ∅).card :=
        sum_le_sum fun t ht => no t (cap t (mem_filter.mp ht).2)
      _ = price k s loss * ∑ t with G t, (A.live t ∅).card := (mul_sum ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (filter_subset G univ)).trans
        A.column_total)
  have big := Nat.mul_lt_mul_of_pos_right room (card_pos.mpr hne)
  apply big.not_ge
  calc
    _ = 2 ^ k * (A.raw.card * 16 ^ k) := by ring
    _ ≤ 2 ^ k * ∑ t, A.diagonal o t := Nat.mul_le_mul_left _ (A.diagonal_total o)
    _ = 2 ^ k * (∑ t with G t, A.diagonal o t) +
        2 ^ k * (∑ t with ¬ G t, A.diagonal o t) := by
      rw [← mul_add, sum_filter_add_sum_filter_not]
    _ ≤ _ := (Nat.add_le_add small ((A.bad_diagonal o cuts).trans
      (Nat.mul_le_mul_right _ sz))).trans_eq (by ring)

/-- These constructors require only an initial number of distinct base labels,
disjoint child slots, and numerical cutoffs. No transcript or output atom
bound is a premise. `l` increases by the parent bill on the way down. -/
inductive Built (n : ℕ) : {k : ℕ} → {T : Type} → Bank n k T → ℕ → ℕ → ℕ → Prop
  | input {k l U : ℕ} (X : Finset (Bits k)) (R : Finset (Fin n)) (f : Bits k → Reply n)
      (size : 2 ^ k ≤ U * X.card) :
      Built n (source X R f) l 1 (U * cost R l)
  | layer {k q l a m₁ m₂ U V : ℕ} {T H : Type} {L : Bank n (k*q) T} {B : Bank n (k*q) H}
      (R : Finset (Fin n)) (f : T × H → Reply n) (dis : Disjoint L.slots B.slots)
      (left : Built n L (R.card + l) m₁ U) (right : Built n B (R.card + l) m₂ V)
      (budget : 2 ^ (2*k) * U * V ≤ 2 ^ ((a+1)*q)) :
      Built n (join L B R f) l (m₁ + m₂ + 1) ((smallSets k a + 1) * cost R l)

theorem Built.bound {T : Type} {B : Bank n k T} {l m U : ℕ} (b : Built n B l m U) :
    B.Bound l m U ∧ B.raw.Nonempty := by
  induction b with
  | input X R f size =>
    refine ⟨source_bound X R f size, card_pos.mp ?_⟩
    exact Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) size)
  | layer R f dis _ _ budget ih jh =>
    exact ⟨join_bound _ _ R f dis ih.1 jh.1 budget, ih.2.product jh.2⟩

/-- One actual tape works simultaneously for every released row and column.
The program realizing a pattern can depend on the row, never on the column. -/
theorem nested_release {T : Type} (B : Bank n k T) {nodes loss s : ℕ}
    (built : Built n B (2*k) nodes loss)
    (room : nodes * 16 ^ k + 2 ^ B.slotsᶜ.card * price k s loss < 2 ^ k * 16 ^ k) :
    ∃ (t : Bits n) (S : Finset (Fin k)), S.card = k / 32 + 1 ∧
      ∃ J ⊆ S, J.card = s + 1 ∧ ∃ Γ : Finset (Bits k), ShattersB Γ J ∧
        (∀ r ∈ Γ, ∃ c ∈ B.live t ∅, B.output c = r) ∧
        (∀ r ∈ Γ, ∀ pat : Program k, ∃ p : Program k, (∀ i ∈ S, p i = pat i) ∧
          ∀ c ∈ B.live t ∅, ∀ i, t i = B.protocol o c r p i (past t i)) ∧
        ∀ v ∈ Γ, ∀ w ∈ Γ, ∀ i ∉ S, v i = w i := by
  obtain ⟨hb,ne⟩ := built.bound
  obtain ⟨t,cap,rich⟩ := B.select o hb ne room
  let X := B.live t ∅
  let μ := fun r => 2 ^ k * mass X B.output r
  have total : ∑ r, μ r = 2 ^ k * X.card := by
    unfold μ; rw [← mul_sum, total_mass]
  have diag : ∑ r, μ r * (B.programs o t r).card = 2 ^ k * B.diagonal o t := by
    unfold μ diagonal
    simp only [mul_assoc, ← mul_sum]
    rw [push_mass X B.output (fun r => (B.programs o t r).card)]
  obtain ⟨S,hS,J,hJ,len,Γ,sh,rows,pin⟩ := diagonal_release s μ (B.programs o t) cap (by
    rw [total, diag]
    refine lt_of_eq_of_lt ?_ rich
    unfold price X
    ring)
  refine ⟨t,S,hS,J,hJ,len,Γ,sh,?_,?_,pin⟩
  · intro r hr
    have h := Nat.pos_of_mul_pos_left (rows r hr).1
    obtain ⟨c,hc⟩ := card_pos.mp h
    exact ⟨c,mem_filter.mp hc⟩
  · intro r hr pat
    obtain ⟨p,hp,hpat⟩ := (rows r hr).2 pat
    exact ⟨p,hpat,fun _ hc => (B.run_iff o (mem_filter.mp hc).1 r p).mpr ⟨hc,hp⟩⟩

/-- For separate row and program senders, one program works across the entire
row family: every nonempty fiber of the outer transcript is the same. -/
theorem separate_programs (R : Finset (Fin n)) (row : Bits k → Reply n)
    (control : Program k → Reply n) (t : Bits n) (r u : Bits k)
    (hu : (A.programs (fun x p i => if i ∈ R then row x i else control p i) t u).Nonempty) :
    A.programs (fun x p i => if i ∈ R then row x i else control p i) t r ⊆
      A.programs (fun x p i => if i ∈ R then row x i else control p i) t u := by
  obtain ⟨p,hp⟩ := hu
  intro q hq
  refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
  by_cases h : i ∈ R
  · simpa only [ite_eq_left h] using (mem_filter.mp hp).2 i hi
  · simpa only [ite_eq_right h] using (mem_filter.mp hq).2 i hi

/-- The separate-outer specialization moves the program choice outside the
row quantifier. In both versions column witnesses are chosen independently. -/
theorem separate_release {T : Type} (B : Bank n k T) {nodes loss : ℕ}
    (built : Built n B (2*k) nodes loss) (positive : 1 ≤ loss)
    (few : 4 * nodes ≤ 2 ^ k) (bits : 4 * 2 ^ B.slotsᶜ.card * loss ≤ 2 ^ (k / 256))
    (R : Finset (Fin n)) (row : Bits k → Reply n) (control : Program k → Reply n) :
    ∃ (t : Bits n) (S : Finset (Fin k)), S.card = k / 32 + 1 ∧
      ∃ J ⊆ S, J.card = S.card / 4 + 1 ∧ ∃ Γ : Finset (Bits k), ShattersB Γ J ∧
        (∀ r ∈ Γ, ∃ c ∈ B.live t ∅, B.output c = r) ∧
        (∀ pat : Program k, ∃ p : Program k, (∀ i ∈ S, p i = pat i) ∧
          ∀ r ∈ Γ, ∀ c ∈ B.live t ∅, ∀ i, t i =
            B.protocol (fun x u j => if j ∈ R then row x j else control u j) c r p i (past t i)) ∧
        ∀ v ∈ Γ, ∀ w ∈ Γ, ∀ i ∉ S, v i = w i := by
  let out : Outer n k := fun x u j => if j ∈ R then row x j else control u j
  obtain ⟨t,S,hS,J,hJ,len,Γ,sh,wit,prog,pin⟩ :=
    nested_release out B built (room_of_bits positive few bits)
  refine ⟨t,S,hS,J,hJ,by rw [hS]; exact len,Γ,sh,wit,?_,pin⟩
  intro pat
  obtain ⟨r,hr,_⟩ := sh (fun _ => false)
  obtain ⟨p,hp,run⟩ := prog r hr pat
  obtain ⟨d,hd,_⟩ := wit r hr
  have pr := ((B.run_iff out (mem_filter.mp hd).1 r p).mp (run d hd)).2
  refine ⟨p,hp,fun u hu c hc => ?_⟩
  obtain ⟨q,_,run'⟩ := prog u hu pat
  have raw := (mem_filter.mp hc).1
  have qu := ((B.run_iff out raw u q).mp (run' c hc)).2
  exact (B.run_iff out raw u p).mpr ⟨hc, B.separate_programs R row control t r u ⟨q,qu⟩ pr⟩

end Protocol
end Bank

#check deletion_mass
#check conditional_label
#check Bank.join_bound
#check Bank.rare
#check Bank.bad_diagonal
#check Bank.nested_release
#check Bank.room_of_bits
#check Bank.separate_release
#print axioms deletion_mass
#print axioms conditional_label
#print axioms Bank.join_bound
#print axioms Bank.rare
#print axioms Bank.bad_diagonal
#print axioms Bank.nested_release
#print axioms Bank.room_of_bits
#print axioms Bank.separate_release
end
end DepthThree.Nested
