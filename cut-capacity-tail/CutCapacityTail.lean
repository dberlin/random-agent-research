module
public import Dictionary
public import Exchange
public import Nested
public import Signs
public import Mathlib.Data.Nat.Size

@[expose] public section
noncomputable section
namespace CutTail
open Finset
variable {V : Type} [DecidableEq V] [Fintype V]

/-- On any set of at least `4*k` coordinates, the absent marginal values
    already distinguish an exponential family on the parameter plane. -/
theorem marginal_bound {F : Finset V → ℝ} {a r : V → ℝ} (ha : ∀ i, 0 < a i)
    (hs : Submod F) (allW : ∀ S, ∃ p, Wins F a r S p)
    (L : Finset V) (k : ℕ) (hk : 4*k ≤ L.card) (D : V → Finset ℝ)
    (cover : ∀ i ∈ L, ∀ S, i ∉ S → marginal F i S ∈ D i) :
    2^k ≤ ((∑ i ∈ L, (D i).card) + 1)^2 := by
  classical
  obtain ⟨S,sub,sep⟩ := nested r L k hk
  choose q win using fun x => allW (S x)
  let A (i : V) := if i ∈ L then D i else ∅
  have use_line (x y) (br : Bracket r (S x) (S y))
      (h : ∀ i, ∀ d ∈ A i, price a r (q x) i ≤ d ↔ price a r (q y) i ≤ d) : False := by
    apply exchange ha hs allW (win x) (win y) br
    intro i hi
    obtain ⟨hx,hy⟩ := mem_sdiff.mp hi
    have hL := sub x hx
    exact h i _ (by rw [show A i = D i from ite_eq_left hL]; exact cover i hL _ hy)
  have key := signatures a r ha A q (by
    intro x y h
    by_contra ne
    rcases sep x y ne with br | br
    · exact use_line x y br h
    · exact use_line y x br (fun i d hd => (h i d hd).symm))
  have eq : (∑ i, (A i).card) = ∑ i ∈ L, (D i).card := by
    apply (sum_subset (subset_univ L) (f := fun i => (A i).card)
      (fun i _ hi => by simp [A,hi])).symm.trans
    exact sum_congr rfl fun i hi => by simp [A,hi]
  rw [eq] at key
  simpa [Fintype.card_fun] using key

/-- For `b = floor(n/64)` and `b ≥ 16` the polynomial overhead is small. -/
private theorem overhead {n b : ℕ} (hb : 16 ≤ b) (hn : n < 64*(b+1)) : n ≤ 2^b := by
  suffices 64*(b+1) ≤ 2^b by omega
  clear hn
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih => rw [pow_succ]; omega

private theorem gap {n b : ℕ} (hb : 16 ≤ b) (hn : n ≤ 2^b) :
    (n * (2^b * (2*n*2^b + 1)) + 1)^2 < 2^(9*b) := by
  let x := 2^b
  have hx : 0 < x := Nat.pow_pos (by decide)
  have bound : n * (2^b * (2*n*2^b + 1)) + 1 ≤ 2^(4*b+2) := by
    calc
      _ ≤ x * (x * (2*x*x+1)) + 1 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul hn (Nat.mul_le_mul_left _
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn)) 1))) 1
      _ ≤ x^4*4 := by
        have h1 : 1 ≤ x^2 := Nat.pow_pos hx
        have h2 : x^2 ≤ x^4 := Nat.pow_le_pow_right hx (by decide)
        nlinarith only [h1,h2]
      _ = _ := by rw [pow_add, Nat.mul_comm 4 b, pow_mul]; rfl
  apply (Nat.pow_le_pow_left bound 2).trans_lt
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

private theorem few_light (w : V → V → ℕ) (c a r : V → ℝ) (ha : ∀ i, 0 < a i)
    (allW : ∀ S, ∃ p, Wins (fixed w c) a r S p) (b : ℕ)
    (hb : 16 ≤ b) (hn : Fintype.card V ≤ 2^b) :
    (univ.filter fun i => (heavy w b i).card ≤ b).card < 36*b := by
  let L := univ.filter fun i => (heavy w b i).card ≤ b
  choose D lim contains using dictionary w c b
  by_contra! h
  have hk : 4*(9*b) ≤ L.card := by change 36*b ≤ L.card at h; omega
  have lower := marginal_bound ha (fixed_submod w c) allW L (9*b) hk D (fun i _ => contains i)
  have upper : (∑ i ∈ L, (D i).card) ≤ Fintype.card V * (2^b * (2*Fintype.card V*2^b+1)) := by
    apply le_trans _ (Nat.mul_le_mul_right _ (card_le_univ L))
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => (lim i).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (mem_filter.mp hi).2))
  exact (gap hb hn).not_ge (lower.trans (Nat.pow_le_pow_left (Nat.add_le_add_right upper 1) 2))

/-- Number of directed nonloop arcs of capacity at least `2^b`. -/
def largeArcs (w : V → V → ℕ) (b : ℕ) : ℕ :=
  ∑ i, ∑ j, if i ≠ j ∧ 2^b ≤ w i j then 1 else 0

/-- Ordinary separate binary entries; absent arcs cost zero. -/
def bits (w : V → V → ℕ) : ℕ :=
  ∑ i, ∑ j, if i = j then 0 else (w i j).size

private theorem count_arcs (w : V → V → ℕ) (b : ℕ) (hn : 64*b ≤ Fintype.card V)
    (few : (univ.filter fun i => (heavy w b i).card ≤ b).card < 36*b) :
    14*b^2 ≤ largeArcs w b := by
  let H := univ.filter fun i => b < (heavy w b i).card
  have many : 28*b ≤ H.card := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset V))
      (fun i => (heavy w b i).card ≤ b)
    simp only [not_le,card_univ] at h
    unfold H; omega
  let arc (i j : V) : ℕ := if i ≠ j ∧ 2^b ≤ w i j then 1 else 0
  have deg (i : V) (hi : i ∈ H) : b ≤ ∑ j, (arc i j + arc j i) := by
    have h : b < (heavy w b i).card := (mem_filter.mp hi).2
    have c : b ≤ ((heavy w b i).erase i).card := by
      by_cases loop : i ∈ heavy w b i
      · rw [card_erase_of_mem loop]; omega
      · rw [erase_eq_of_notMem loop]; exact h.le
    calc
      _ ≤ ((heavy w b i).erase i).card := c
      _ = ∑ _j ∈ (heavy w b i).erase i, (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ (heavy w b i).erase i, (arc i j + arc j i) := by
        apply sum_le_sum
        intro j hj
        obtain ⟨ne,hj⟩ := mem_erase.mp hj
        rcases (mem_filter.mp hj).2 with h1 | h2
        · simp [arc,ne.symm,h1]
        · simp [arc,ne,h2]
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have twice : 28*b*b ≤ largeArcs w b + largeArcs w b := by
    calc
      _ ≤ H.card*b := Nat.mul_le_mul_right _ many
      _ = ∑ _i ∈ H, b := by simp
      _ ≤ ∑ i ∈ H, ∑ j, (arc i j + arc j i) := sum_le_sum deg
      _ ≤ ∑ i, ∑ j, (arc i j + arc j i) := sum_le_sum_of_subset (subset_univ _)
      _ = _ := by
        simp only [sum_add_distrib]
        rw [sum_comm (f := fun i j => arc j i)]
        rfl
  nlinarith only [twice]

private theorem count_bits (w : V → V → ℕ) (b : ℕ) :
    largeArcs w b * (b+1) ≤ bits w := by
  unfold largeArcs bits
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  by_cases h : i ≠ j ∧ 2^b ≤ w i j
  · simpa [h.1,h.2] using (show b+1 ≤ (w i j).size from Nat.lt_size.mpr h.2)
  · simp [h]

/-- Source arcs charge the sink side; sink and internal arcs charge the
    source side. Only internal capacities have to be integral. -/
def cut (w : V → V → ℕ) (c a d : V → ℝ) (S : Finset V) (p : Point) :=
  (∑ i ∈ univ \ S, (a i*p.1 + d i*p.2)) + fixed w c S

/-- A quadratic tail of the internal capacity distribution, and its bit cost. -/
theorem capacity_tail (w : V → V → ℕ) (c a d : V → ℝ) (ha : ∀ i, 0 < a i)
    (hn : 1024 ≤ Fintype.card V)
    (hw : ∀ S, ∃ p, ∀ T, T ≠ S → cut w c a d S p < cut w c a d T p) :
    let b := Fintype.card V / 64
    14*b^2 ≤ largeArcs w b ∧ 14*b^2*(b+1) ≤ bits w := by
  let r (i : V) := d i / a i
  have eq (S : Finset V) (p : Point) : cut w c a d S p =
      (∑ i, price a r p i) + (fixed w c S - ∑ i ∈ S, price a r p i) := by
    have h (i : V) : a i*p.1 + d i*p.2 = price a r p i := by
      unfold price r
      have pos := ha i
      rw [mul_add,← mul_assoc,mul_div_cancel₀ _ pos.ne']
    simp only [cut,h,sum_sdiff_eq_sub (subset_univ S)]
    ring
  have allW : ∀ S, ∃ p, Wins (fixed w c) a r S p := by
    intro S
    obtain ⟨p,hp⟩ := hw S
    refine ⟨p,fun T ne => ?_⟩
    have h := hp T ne
    rw [eq,eq] at h
    exact (add_lt_add_iff_left _).mp h
  let b := Fintype.card V / 64
  have hb : 16 ≤ b := by unfold b; omega
  have h := few_light w c a r ha allW b hb (overhead hb (by unfold b; omega))
  have arcs := count_arcs w b (by unfold b; omega) h
  exact ⟨arcs,(Nat.mul_le_mul_right (b+1) arcs).trans (count_bits w b)⟩

#print axioms marginal_bound
#print axioms capacity_tail
end CutTail
