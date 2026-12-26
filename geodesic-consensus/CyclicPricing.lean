module

public import Alignment
public import OriginPayment
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace GeodesicConsensus.CyclicPricing
open Finset Origins
noncomputable section

variable {I : Type} [DecidableEq I] {r H m b d : ℕ}

/-- The first `m` sorted sites, read repeatedly, starting each new slice
exactly where the preceding one stopped. -/
def cyclicSlice (e : ℕ → I) (m H : ℕ) (k : Fin 4) : Finset I :=
  (range H).image fun a => e ((k.val * H + a) % m)

omit [DecidableEq I] in
private lemma slice_inj {e : ℕ → I} (inj : Set.InjOn e ↑(range m))
    (hm : H ≤ m) (k : Fin 4) :
    Set.InjOn (fun a => e ((k.val * H + a) % m)) ↑(range H) := by
  intro a ha b hb eq
  have la := (mem_range.mp ha).trans_le hm
  have lb := (mem_range.mp hb).trans_le hm
  have pos := Nat.zero_lt_of_lt la
  have h : k.val * H + a ≡ k.val * H + b [MOD m] :=
    inj (mem_range.mpr (Nat.mod_lt _ pos)) (mem_range.mpr (Nat.mod_lt _ pos)) eq
  have h' : a % m = b % m := Nat.ModEq.add_left_cancel' _ h
  rwa [Nat.mod_eq_of_lt la, Nat.mod_eq_of_lt lb] at h'

theorem cyclicSlice_card {e : ℕ → I} (inj : Set.InjOn e ↑(range m))
    (hm : H ≤ m) (k : Fin 4) : (cyclicSlice e m H k).card = H := by
  rw [cyclicSlice, card_image_of_injOn (slice_inj inj hm k), card_range]

private lemma blocks (f : ℕ → ℕ) (t H : ℕ) :
    ∑ k ∈ range t, ∑ a ∈ range H, f (k * H + a) = ∑ i ∈ range (t * H), f i := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

/-- Two complete turns and a final (possibly complete) prefix. This
identity counts visits for indicator costs and prices them for lengths. -/
theorem cyclic_sum {e : ℕ → I} (inj : Set.InjOn e ↑(range m))
    (hm : H ≤ m) {u : ℕ} (hu : u ≤ m) (total : 4 * H = m + (m + u)) (f : I → ℕ) :
    ∑ k, ∑ i ∈ cyclicSlice e m H k, f i =
      (∑ a ∈ range m, f (e a)) + ((∑ a ∈ range m, f (e a)) + ∑ a ∈ range u, f (e a)) := by
  let g := fun a => f (e (a % m))
  have period (a : ℕ) : g (m + a) = g a := by simp [g, Nat.add_mod_left]
  have first (n : ℕ) (hn : n ≤ m) : (∑ a ∈ range n, g a) = ∑ a ∈ range n, f (e a) := by
    refine sum_congr rfl fun a ha => ?_
    simp [g, Nat.mod_eq_of_lt ((mem_range.mp ha).trans_le hn)]
  calc
    _ = ∑ k : Fin 4, ∑ a ∈ range H, g (k.val * H + a) := by
      exact sum_congr rfl fun k _ => sum_image (slice_inj inj hm k)
    _ = ∑ a ∈ range (4 * H), g a := by
      rw [Fin.sum_univ_eq_sum_range (fun k => ∑ a ∈ range H, g (k * H + a)), blocks]
    _ = _ := by
      rw [total, sum_range_add]
      simp only [period]
      rw [sum_range_add g m u]
      simp only [period, first m le_rfl, first u hu]

/-- A site occurs twice on the wheel and once more on the last prefix,
or never if it lies outside the wheel. -/
theorem cyclic_visits {e : ℕ → I} (inj : Set.InjOn e ↑(range m))
    (hm : H ≤ m) {u : ℕ} (hu : u ≤ m) (total : 4 * H = m + (m + u)) (i : I) :
    (univ.filter fun k => i ∈ cyclicSlice e m H k).card =
      2 * (if i ∈ (range m).image e then 1 else 0) +
        (if i ∈ (range u).image e then 1 else 0) := by
  have pref (n : ℕ) (hn : n ≤ m) : (∑ a ∈ range n, if i = e a then 1 else 0 : ℕ) =
      if i ∈ (range n).image e then 1 else 0 := by
    have inj' : Set.InjOn e ↑(range n) := inj.mono (range_mono hn)
    rw [← sum_image (f := fun j => if i = j then (1:ℕ) else 0) inj', sum_ite_eq]
  have h := cyclic_sum inj hm hu total (fun j => if i = j then 1 else 0)
  simp only [sum_ite_eq, pref m le_rfl, pref u hu] at h
  rw [← Nat.cast_id (univ.filter _).card, ← sum_boole, h]
  omega

/-- Compare a light prefix with the full average by pairing each of
its entries with each entry of the unused suffix. -/
private lemma prefix_cost (f : ℕ → ℕ) (sorted : ∀ a b, a ≤ b → b < d → f a ≤ f b)
    (hm : m ≤ d) : d * (∑ a ∈ range m, f a) ≤ m * (∑ a ∈ range d, f a) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  have cross : n * (∑ a ∈ range m, f a) ≤ m * (∑ b ∈ range n, f (m + b)) := by
    calc
      _ = ∑ a ∈ range m, ∑ _b ∈ range n, f a := by simp [mul_sum]
      _ ≤ ∑ _a ∈ range m, ∑ b ∈ range n, f (m + b) := by
        refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
        exact sorted _ _ ((mem_range.mp ha).le.trans (Nat.le_add_right ..))
          (Nat.add_lt_add_left (mem_range.mp hb) m)
      _ = _ := by simp
  rw [sum_range_add, add_mul, mul_add]
  exact Nat.add_le_add_left cross _

variable [Fintype I]

/-- A high corner and four deletions, with total (not average) cost. -/
structure Light (l : I → ℕ) (b H : ℕ) (A : Finset I) (S : Fin 4 → Finset I) : Prop where
  high : A.card = b
  inside : ∀ k, S k ⊆ A
  width : ∀ k, (S k).card = H
  visits : ∀ i, (univ.filter fun k => i ∈ S k).card ≤ 3
  cost : Fintype.card I * (∑ k, ∑ i ∈ S k, l i) ≤ 4 * H * ∑ i, l i

/-- No disjointness assumption on the four slices. In particular this
applies at `r = H-1` and `r = H`, where `b < 2*H`. -/
theorem four_light_deletions (l : I → ℕ) (hr : 2 ≤ r) (hH : 3 ≤ H) (fit : H ≤ r + 1)
    (size : Fintype.card I = 2 * r + H - 2) :
    ∃ A S, Light l (r + H - 1) H A S := by
  let m := (4 * H + 2) / 3
  let u := 4 * H - 2 * m
  let b := r + H - 1
  let d := Fintype.card I
  have hm : H ≤ m := by omega
  have hu : u ≤ m := by omega
  have total : 4 * H = m + (m + u) := by omega
  have mb : m ≤ b := by omega
  have bd : b ≤ d := by omega
  let p := (Fintype.equivFin I).symm
  let q := (Tuple.sort (l ∘ p)).trans p
  let e := fun a : ℕ => q ⟨a % d, Nat.mod_lt a (by omega)⟩
  have elem (a : ℕ) (ha : a < d) : e a = q ⟨a, ha⟩ := by
    simp [e, Nat.mod_eq_of_lt ha]
  have inj (n : ℕ) (hn : n ≤ d) : Set.InjOn e ↑(range n) := by
    intro a ha c hc eq
    rw [elem a ((mem_range.mp ha).trans_le hn), elem c ((mem_range.mp hc).trans_le hn)] at eq
    exact congrArg Fin.val (q.injective eq)
  have cheap (n : ℕ) (hn : n ≤ d) : d * (∑ a ∈ range n, l (e a)) ≤ n * (∑ i, l i) := by
    have full : (∑ a ∈ range d, l (e a)) = ∑ i, l i := by
      rw [← Fin.sum_univ_eq_sum_range (fun a => l (e a))]
      exact Fintype.sum_equiv q _ _ fun a => by rw [elem _ a.isLt]
    rw [← full]
    refine prefix_cost (fun a => l (e a)) ?_ hn
    intro a c ac cd
    rw [elem _ (ac.trans_lt cd), elem _ cd]
    exact Tuple.monotone_sort (l ∘ p) (show (⟨a, ac.trans_lt cd⟩ : Fin d) ≤ ⟨c, cd⟩ from ac)
  have im := inj m (mb.trans bd)
  refine ⟨(range b).image e, cyclicSlice e m H, ?_, ?_, cyclicSlice_card im hm, ?_, ?_⟩
  · rw [card_image_of_injOn (inj b bd), card_range]
  · intro k i hi
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi
    exact mem_image_of_mem _ (mem_range.mpr ((Nat.mod_lt _ (by omega : 0 < m)).trans_le mb))
  · intro i
    rw [cyclic_visits im hm hu total]
    split_ifs <;> omega
  · rw [cyclic_sum im hm hu total, total, mul_add, mul_add, add_mul, add_mul]
    exact Nat.add_le_add (cheap m (mb.trans bd))
      (Nat.add_le_add (cheap m (mb.trans bd)) (cheap u (hu.trans (mb.trans bd))))

variable {J : Type} [Fintype J] {owner : J → Option I} {orig : Word I → Word J}
  {f : Word J → Bool}

/-- Actual size of a stretch, not the size of a surrounding container. -/
def length (owner : J → Option I) (i : I) : ℕ :=
  (univ.filter fun j => owner j = some i).card

omit [Fintype I] in
lemma support_cost (owner : J → Option I) (S : Finset I) :
    (bits owner S).card = ∑ i ∈ S, length owner i := by
  have eq (j : J) : (∑ i ∈ S, if owner j = some i then 1 else 0 : ℕ) =
      if ∃ i ∈ S, owner j = some i then 1 else 0 := by
    cases e : owner j with
    | none => simp
    | some i => simp [sum_ite_eq]
  calc
    _ = ∑ j, ∑ i ∈ S, if owner j = some i then (1:ℕ) else 0 := by
      simp_rw [eq]; rw [sum_boole]; rfl
    _ = _ := by rw [sum_comm]; simp [sum_boole, length]

lemma physical_change (chart : Chart owner univ orig) {S A : Finset I} (sub : S ⊆ A) (j : J) :
    orig (word A) j ≠ orig (word (A \ S)) j ↔ j ∈ bits owner S := by
  cases e : owner j with
  | none =>
    have outside : j ∉ bits owner univ := by simp [bits, e]
    simp [chart.exterior j outside (word A) (word (A \ S)), bits, e]
  | some i =>
    rw [Ne, chart.active i (mem_univ i) j e]
    by_cases hi : i ∈ S
    · simp [word, bits, e, hi, sub hi]
    · simp [word, bits, e, hi]

/-- A high corner and four low corners, with costs measured by physical
disagreement. No relation between the low witnesses is required. -/
structure Corners (orig : Word I → Word J) (r H : ℕ) (x : Word I) (y : Fin 4 → Word I)
    (P : ℕ) : Prop where
  high : ones x = r + H - 1
  low : ∀ k, ones (y k) = r - 1
  localCap : ∀ j, (∑ k, bit (orig x j ≠ orig (y k) j)) ≤ 3
  mean : (∑ j, (∑ k, bit (orig x j ≠ orig (y k) j)) / 4) ≤
    (H : ℝ) * P / Fintype.card I

theorem physical_deletions (chart : Chart owner univ orig) (hr : 2 ≤ r) (hH : 3 ≤ H)
    (fit : H ≤ r + 1) (size : Fintype.card I = 2 * r + H - 2) :
    ∃ x y, Corners orig r H x y (bits owner univ).card := by
  obtain ⟨A, S, h⟩ := four_light_deletions (length owner) hr hH fit size
  refine ⟨word A, fun k => word (A \ S k), ?_, ?_, ?_, ?_⟩
  · rw [weight_word, h.high]
  · intro k
    rw [weight_word, card_sdiff_of_subset (h.inside k), h.high, h.width]
    omega
  · intro j
    simp_rw [physical_change chart (h.inside _) j]
    cases e : owner j with
    | none => simp [bits, e, bit]
    | some i =>
      have eq (k : Fin 4) : j ∈ bits owner (S k) ↔ i ∈ S k := by simp [bits, e]
      simp_rw [eq]
      have count : ∑ k, bit (i ∈ S k) = ((univ.filter fun k => i ∈ S k).card : ℝ) := by
        rw [bits_sum]
        congr 2
        ext k
        simp only [mem_filter]
      rw [count]
      exact_mod_cast h.visits i
  · have pos : 0 < (Fintype.card I : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card I)
    have bill (k : Fin 4) :
        ∑ j, bit (orig (word A) j ≠ orig (word (A \ S k)) j) =
          ((∑ i ∈ S k, length owner i : ℕ) : ℝ) := by
      rw [bits_sum, ← support_cost]
      congr 1
      apply congrArg Finset.card
      ext j
      simp only [mem_filter, mem_univ, true_and, physical_change chart (h.inside k)]
    rw [← sum_div, sum_comm, support_cost]
    simp_rw [bill]
    rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 4) pos, mul_comm _ (Fintype.card I : ℝ)]
    have cost : (Fintype.card I : ℝ) * (∑ k, ((∑ i ∈ S k, length owner i : ℕ) : ℝ)) ≤
        4 * (H : ℝ) * (∑ i, length owner i : ℕ) := by exact_mod_cast h.cost
    exact cost.trans_eq (by ring)

variable {R : Type} (rows : R → J → Option Bool)

/-- A row is a signed partial assignment. `none` never conflicts. -/
def error (a : R) (x : Word J) (j : J) := bit (rows a j = some (!x j))

def Mandatory (x : Word J) := ∃ a, ∀ j, rows a j ≠ some (!x j)

def vote {t : ℕ} (v : Fin t → R) (x : Word J) (j : J) :=
  (∑ k, error rows (v k) x j) / t

/-- The actual four-row vote at an accepting corner, with a separate
dictionary witness for each mandatory deletion. -/
theorem mandatory_cap (chart : Chart owner univ orig) (hr : 2 ≤ r) (hH : 3 ≤ H)
    (fit : H ≤ r + 1) (size : Fintype.card I = 2 * r + H - 2)
    (high : ∀ z, r + (H - 2) < ones z → f (orig z) = true)
    (forced : ∀ z, ones z < r → Mandatory rows (orig z)) :
    ∃ x v, ones x = r + H - 1 ∧ f (orig x) = true ∧
      (∀ j, vote rows (t := 4) v (orig x) j ≤ 3/4) ∧
      (∑ j, vote rows v (orig x) j) ≤ (H : ℝ) * (bits owner univ).card / Fintype.card I := by
  obtain ⟨x, y, h⟩ := physical_deletions chart hr hH fit size
  choose v hv using fun k => forced (y k) (by rw [h.low]; omega)
  have le (j : J) : vote rows v (orig x) j ≤ (∑ k, bit (orig x j ≠ orig (y k) j)) / 4 := by
    unfold vote
    norm_num only [Nat.cast_ofNat]
    refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => bit_mono ?_) (by norm_num)
    intro bad eq
    exact hv k j (by rw [← eq]; exact bad)
  refine ⟨x, v, h.high, high x (by rw [h.high]; omega), ?_, ?_⟩
  · exact fun j => (le j).trans (div_le_div_of_nonneg_right (h.localCap j) (by norm_num))
  · exact (sum_le_sum fun j _ => le j).trans h.mean

variable [Fintype R]

structure Law (μ : R → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ μ a
  mass : ∑ a, μ a = 1

def conflict (μ : R → ℝ) (x : Word J) (j : J) := ∑ a, μ a * error rows a x j

def Anchor (w : ℝ) (x : Word J) : Prop :=
  ∃ μ, Law μ ∧ (∀ j, conflict rows μ x j ≤ 1/4) ∧ (∑ j, conflict rows μ x j) ≤ w/32

omit [Fintype J] in
private lemma conflict_le_one {μ : R → ℝ} (law : Law μ) (x : Word J) (j : J) :
    conflict rows μ x j ≤ 1 := by
  refine le_trans (b := ∑ a, μ a) (sum_le_sum fun a _ => ?_) law.mass.le
  unfold error bit
  split <;> simp [law.nonneg a]

/-- Mixing the four arbitrary low laws: on a changed physical site the
old cap `1/4` becomes `1`, an increase of only `3/4`, not `1`. -/
theorem anchored_cap {w : ℝ} (chart : Chart owner univ orig) (hr : 2 ≤ r) (hH : 3 ≤ H)
    (fit : H ≤ r + 1) (size : Fintype.card I = 2 * r + H - 2)
    (high : ∀ z, r + (H - 2) < ones z → f (orig z) = true)
    (forced : ∀ z, ones z < r → Anchor rows w (orig z)) :
    ∃ x μ, ones x = r + H - 1 ∧ f (orig x) = true ∧ Law μ ∧
      (∀ j, conflict rows μ (orig x) j ≤ 13/16) ∧
      (∑ j, conflict rows μ (orig x) j) ≤
        w/32 + (H : ℝ) * (bits owner univ).card / Fintype.card I := by
  obtain ⟨x, y, h⟩ := physical_deletions chart hr hH fit size
  choose μ law site total using fun k => forced (y k) (by rw [h.low]; omega)
  let ν := fun a => (∑ k, μ k a) / 4
  have prob : Law ν := by
    constructor
    · exact fun a => div_nonneg (sum_nonneg fun k _ => (law k).nonneg a) (by norm_num)
    · unfold ν
      rw [← sum_div, sum_comm]
      simp [fun k => (law k).mass]
  have mix (j : J) : conflict rows ν (orig x) j = (∑ k, conflict rows (μ k) (orig x) j) / 4 := by
    unfold conflict ν
    simp_rw [div_mul_eq_mul_div, sum_mul]
    rw [← sum_div, sum_comm]
  have same (k : Fin 4) (j : J) (eq : orig x j = orig (y k) j) :
      conflict rows (μ k) (orig x) j = conflict rows (μ k) (orig (y k)) j := by
    simp only [conflict, error, eq]
  refine ⟨x, ν, h.high, high x (by rw [h.high]; omega), prob, ?_, ?_⟩
  · intro j
    have le (k : Fin 4) : conflict rows (μ k) (orig x) j ≤
        1/4 + 3/4 * bit (orig x j ≠ orig (y k) j) := by
      by_cases eq : orig x j = orig (y k) j
      · simpa [same k j eq, eq, bit] using site k j
      · rw [bit_true eq]; linarith [conflict_le_one rows (law k) (orig x) j]
    have cap := sum_le_sum (s := univ) fun k _ => le k
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at cap
    rw [mix]
    push_cast at cap
    linarith only [cap, h.localCap j]
  · have le (j : J) (k : Fin 4) : conflict rows (μ k) (orig x) j ≤
        conflict rows (μ k) (orig (y k)) j + bit (orig x j ≠ orig (y k) j) := by
      by_cases eq : orig x j = orig (y k) j
      · simp [same k j eq, eq, bit]
      · rw [bit_true eq]
        apply (conflict_le_one rows (law k) (orig x) j).trans
        exact le_add_of_nonneg_left (sum_nonneg fun a _ =>
          mul_nonneg ((law k).nonneg a) (by unfold error bit; split <;> norm_num))
    have low : (∑ j, (∑ k, conflict rows (μ k) (orig (y k)) j) / 4) ≤ w/32 := by
      rw [← sum_div, sum_comm]
      apply (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
      simpa [mul_comm] using sum_le_sum (s := univ) fun k _ => total k
    apply le_trans _ (add_le_add low h.mean)
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [mix, ← add_div, ← sum_add_distrib]
    exact div_le_div_of_nonneg_right (sum_le_sum fun k _ => le j k) (by norm_num)

/-! Passing from the fractional cap to the finite tuple used by the vote
predicate. A conditional-expectation proof avoids any product-law assumptions
about the witnesses at the four deleted corners. -/

private lemma pick {μ : R → ℝ} (law : Law μ) (g : R → ℝ) :
    ∃ a, g a ≤ ∑ b, μ b * g b := by
  obtain ⟨a, ha, ne⟩ := exists_ne_zero_of_sum_ne_zero (law.mass.trans_ne one_ne_zero)
  by_contra! bad
  let c := ∑ b, μ b * g b
  have strict : (∑ b, μ b * c) < ∑ b, μ b * g b :=
    sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (bad b).le (law.nonneg b))
      ⟨a, ha, mul_lt_mul_of_pos_left (bad a) (lt_of_le_of_ne (law.nonneg a) ne.symm)⟩
  rw [← sum_mul, law.mass, one_mul] at strict
  exact lt_irrefl c strict

private lemma next_row {μ : R → ℝ} {x : Word J} {E : ℝ} (law : Law μ)
    (cap : ∀ j, conflict rows μ x j ≤ 13/16) (total : (∑ j, conflict rows μ x j) ≤ E)
    (C : J → ℝ) (hc : ∀ j, 0 ≤ C j) :
    ∃ a, (∑ j, (C j * (1 + error rows a x j) + error rows a x j)) ≤
      (∑ j, C j * (29/16)) + E := by
  obtain ⟨a, ha⟩ := pick law (fun a => ∑ j, (C j * (1 + error rows a x j) + error rows a x j))
  refine ⟨a, ha.trans ?_⟩
  simp_rw [mul_sum]
  rw [sum_comm]
  apply le_trans _ (add_le_add le_rfl total)
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have step (b : R) :
      μ b * (C j * (1 + error rows b x j) + error rows b x j) =
        C j * (μ b + μ b * error rows b x j) + μ b * error rows b x j := by ring
  simp_rw [step]
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, law.mass]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (by linarith [cap j] :
    1 + conflict rows μ x j ≤ 29/16) (hc j)) _

private def hits {t : ℕ} (v : Fin t → R) (x : Word J) (j : J) : ℕ :=
  ∑ k, if rows (v k) j = some (!x j) then 1 else 0

private lemma potential {μ : R → ℝ} {x : Word J} {E : ℝ} (law : Law μ)
    (cap : ∀ j, conflict rows μ x j ≤ 13/16) (total : (∑ j, conflict rows μ x j) ≤ E)
    (t : ℕ) (B : ℝ) (hb : 0 ≤ B) :
    ∃ v : Fin t → R, (∑ j, (B * 2 ^ hits rows v x j + (hits rows v x j : ℝ))) ≤
      Fintype.card J * (B * (29/16)^t) + t * E := by
  induction t generalizing B with
  | zero => exact ⟨Fin.elim0, by simp [hits]⟩
  | succ t ih =>
    obtain ⟨v, hv⟩ := ih (B * (29/16)) (by positivity)
    obtain ⟨a, ha⟩ := next_row rows law cap total
      (fun j => B * 2 ^ hits rows v x j) (fun j => by positivity)
    refine ⟨Fin.cons a v, ?_⟩
    have step (j : J) :
        B * 2 ^ hits rows (Fin.cons a v) x j + (hits rows (Fin.cons a v) x j : ℝ) =
          B * 2 ^ hits rows v x j * (1 + error rows a x j) + error rows a x j +
            (hits rows v x j : ℝ) := by
      have eq : hits rows (Fin.cons a v) x j =
          (if rows a j = some (!x j) then 1 else 0) + hits rows v x j := by
        unfold hits
        rw [Fin.sum_univ_succ]
        simp
      rw [eq, pow_add]
      by_cases e : rows a j = some (!x j) <;> simp [e, error, bit]
      ring
    simp_rw [step]
    rw [sum_add_distrib]
    have same (j : J) : B * 2 ^ hits rows v x j * (29/16) =
        B * (29/16) * 2 ^ hits rows v x j := by ring
    simp_rw [same] at ha
    rw [sum_add_distrib] at hv
    rw [pow_succ, Nat.cast_succ]
    linarith only [ha, hv]

/-- A tuple of the required length `8*n` can meet both caps at once.
The exponential room condition is the finite version of the union bound. -/
theorem round_cap {μ : R → ℝ} {x : Word J} {E : ℝ} (law : Law μ)
    (cap : ∀ j, conflict rows μ x j ≤ 13/16) (total : (∑ j, conflict rows μ x j) ≤ E)
    (pos : 0 < E) {n : ℕ} (hn : 0 < n)
    (room : (Fintype.card J : ℝ) * Real.exp (-(8 * (n:ℝ))/128) < 1/2) :
    ∃ v : Fin (8*n) → R, (∀ j, vote rows v x j ≤ 7/8) ∧ (∑ j, vote rows v x j) ≤ 2*E := by
  let T := 8*n
  let D : ℝ := 2 * T * E
  let B := D / 2^(7*n)
  have tp : 0 < (T:ℝ) := by unfold T; positivity
  have dp : 0 < D := by unfold D; positivity
  have bp : 0 < B := by unfold B; positivity
  have ratio : (29/16 : ℝ)^T / 2^(7*n) ≤ Real.exp (-(8 * (n:ℝ))/128) := by
    rw [show -(8 * (n:ℝ))/128 = n * (-1/16:ℝ) by ring, Real.exp_nat_mul]
    unfold T
    rw [pow_mul, pow_mul, ← div_pow]
    exact pow_le_pow_left₀ (by positivity)
      (le_trans (by norm_num) (Real.add_one_le_exp (-1/16))) n
  obtain ⟨v, hv⟩ := potential rows law cap total T B bp.le
  have small : (Fintype.card J : ℝ) * ((29/16 : ℝ)^T / 2^(7*n)) < 1/2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left ratio (Nat.cast_nonneg _)) room
  have budget : (∑ j, (B * 2 ^ hits rows v x j + (hits rows v x j : ℝ))) < D := by
    apply hv.trans_lt
    have eq : (Fintype.card J : ℝ) * (B * (29/16)^T) =
        (Fintype.card J * ((29/16 : ℝ)^T / 2^(7*n))) * D := by unfold B; ring
    rw [eq]
    have half : (T:ℝ) * E = D/2 := by unfold D; ring
    linarith only [half, mul_lt_mul_of_pos_right small dp]
  have avg (j : J) : vote rows v x j = (hits rows v x j : ℝ) / T := by
    unfold vote hits
    rw [Nat.cast_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    by_cases eq : rows (v k) j = some (!x j) <;> simp [error, bit, eq]
  refine ⟨v, ?_, ?_⟩
  · intro j
    have single : B * 2 ^ hits rows v x j + (hits rows v x j : ℝ) < D :=
      lt_of_le_of_lt (single_le_sum (f := fun i => B * 2 ^ hits rows v x i + (hits rows v x i : ℝ))
        (fun _ _ => by positivity) (mem_univ j)) budget
    have few : hits rows v x j < 7*n := by
      by_contra! bad
      have high : D ≤ B * 2 ^ hits rows v x j := by
        calc
          D = B * 2^(7*n) := (div_mul_cancel₀ _ (by positivity : (2:ℝ)^(7*n) ≠ 0)).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) bad) bp.le
      exact not_lt_of_ge (high.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) single
    rw [avg, div_le_iff₀ tp]
    have bound : (hits rows v x j : ℝ) ≤ 7 * (n : ℝ) := by exact_mod_cast few.le
    unfold T
    push_cast
    linarith
  · simp_rw [avg]
    rw [← sum_div, div_le_iff₀ tp, mul_right_comm]
    rw [sum_add_distrib] at budget
    exact le_trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => by positivity)) budget.le

/-- One parameter pair of the global predicate: average *actual* row
weight minus the price of the average number of errors. -/
def CoversVote (f : Word J → Bool) (t : ℕ) (p price threshold : ℝ) : Prop :=
  ∀ (x : Word J) (v : Fin t → R), (∀ j, vote rows v x j ≤ p) →
    threshold ≤ (∑ k, ((univ.filter fun j => rows (v k) j ≠ none).card : ℝ)) / t -
      price * (∑ j, vote rows v x j) → f x = false

omit [Fintype R] in
private lemma price_of_accept {t : ℕ} {p price threshold g C : ℝ} (ht : 0 < t)
    (cover : CoversVote rows f t p price threshold) (lp : 0 ≤ price)
    (heavy : ∀ a, g ≤ ((univ.filter fun j => rows a j ≠ none).card : ℝ))
    {x : Word J} (accept : f x = true) {v : Fin t → R}
    (cap : ∀ j, vote rows v x j ≤ p) (bill : (∑ j, vote rows v x j) ≤ C) :
    g - threshold < price * C := by
  have mean : g ≤ (∑ k, ((univ.filter fun j => rows (v k) j ≠ none).card : ℝ)) / t := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr ht)).mpr
    simpa [mul_comm] using sum_le_sum (s := univ) fun k _ => heavy (v k)
  by_contra! bad
  have reject := cover x v cap (by linarith only [mean, bad, mul_le_mul_of_nonneg_left bill lp])
  simp [accept] at reject

omit [Fintype R] in
/-- Four-deletion form of the mandatory chart price (2). -/
theorem mandatory_price {h w ε price : ℝ}
    (chart : Chart owner univ orig) (hr : 2 ≤ r) (hH : 3 ≤ H)
    (fit : H ≤ r + 1) (size : Fintype.card I = 2 * r + H - 2)
    (high : ∀ z, r + (H - 2) < ones z → f (orig z) = true)
    (forced : ∀ z, ones z < r → Mandatory rows (orig z))
    (heavy : ∀ a, h + w ≤ ((univ.filter fun j => rows a j ≠ none).card : ℝ))
    (lp : 0 ≤ price) (cover : CoversVote rows f 4 (3/4) price (h + ε*w)) :
    (1-ε)*w < price * ((H : ℝ) * (bits owner univ).card / Fintype.card I) := by
  obtain ⟨_, _, _, accept, cap, bill⟩ := mandatory_cap rows chart hr hH fit size high forced
  rw [show (1-ε)*w = h + w - (h + ε*w) by ring]
  exact price_of_accept rows (by norm_num) cover lp heavy accept cap bill

/-- The anchored version uses the same four deletions, then rounds the
mixture to `8*n` dictionary rows at cap `7/8`. -/
theorem anchored_price {h w ε price : ℝ} {n : ℕ}
    (chart : Chart owner univ orig) (hr : 2 ≤ r) (hH : 3 ≤ H)
    (fit : H ≤ r + 1) (size : Fintype.card I = 2 * r + H - 2)
    (high : ∀ z, r + (H - 2) < ones z → f (orig z) = true)
    (forced : ∀ z, ones z < r → Anchor rows w (orig z))
    (heavy : ∀ a, h + w ≤ ((univ.filter fun j => rows a j ≠ none).card : ℝ))
    (wp : 0 < w) (slack : ε ≤ 7/32) (lp : 0 ≤ price) (up : price ≤ 5)
    (hn : 0 < n) (room : (Fintype.card J : ℝ) * Real.exp (-(8 * (n:ℝ))/128) < 1/2)
    (cover : CoversVote rows f (8*n) (7/8) price (h + ε*w)) :
    3*w/64 < (H : ℝ) * (bits owner univ).card / Fintype.card I := by
  obtain ⟨x, μ, _, accept, law, cap, bill⟩ := anchored_cap rows chart hr hH fit size high forced
  by_contra! small
  have low : (∑ j, conflict rows μ (orig x) j) ≤ 5*w/64 := by linarith only [bill, small]
  obtain ⟨v, site, cost⟩ := round_cap rows law cap low (by positivity) hn room
  have strict := price_of_accept rows (by positivity) cover lp heavy accept site cost
  linarith only [strict, mul_le_mul_of_nonneg_right slack wp.le, mul_le_mul_of_nonneg_right up wp.le]

end

#print axioms four_light_deletions
#print axioms physical_deletions
#print axioms mandatory_cap
#print axioms anchored_cap
#print axioms round_cap
#check mandatory_price
#print axioms mandatory_price
#check anchored_price
#print axioms anchored_price

end GeodesicConsensus.CyclicPricing
