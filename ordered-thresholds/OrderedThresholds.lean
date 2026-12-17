module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace OrderedThresholds
open Finset
open scoped Classical
noncomputable section

variable {X : Type} [LinearOrder X] [Fintype X]

def mass (w : X → ℚ) : ℚ := ∑ x, w x

def above (w : X → ℚ) (p : X) : ℚ := ∑ x, if p < x then w x else 0

def fromPivot (w : X → ℚ) (p : X) : ℚ := ∑ x, if p ≤ x then w x else 0

def Pivot (c : ℚ) (w : X → ℚ) (p : X) : Prop :=
  0 < w p ∧ above w p < c * mass w ∧ c * mass w ≤ fromPivot w p

/-- Take the last index whose inclusive upper tail reaches the threshold.
The strict inequality for the open tail precludes a zero-weight pivot. -/
theorem pivot_exists {c : ℚ} {w : X → ℚ} (hc : 0 < c) (hc' : c ≤ 1)
    (hw : 0 < mass w) : ∃ p, Pivot c w p := by
  let s := univ.filter fun p => c * mass w ≤ fromPivot w p
  obtain ⟨x, hx, _⟩ := exists_ne_zero_of_sum_ne_zero (f := w) hw.ne'
  have hu : (univ : Finset X).Nonempty := ⟨x, hx⟩
  have hs : s.Nonempty := by
    refine ⟨univ.min' hu, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have h : fromPivot w (univ.min' hu) = mass w := by
      apply sum_congr rfl
      intro z hz
      exact ite_eq_left (min'_le _ z hz)
    rw [h]
    exact mul_le_of_le_one_left hw.le hc'
  let p := s.max' hs
  have hp : c * mass w ≤ fromPivot w p := (mem_filter.mp (max'_mem _ hs)).2
  have lt : above w p < c * mass w := by
    by_contra! h
    let t := univ.filter fun z => p < z
    have ht : t.Nonempty := by
      have pos := lt_of_lt_of_le (mul_pos hc hw) h
      unfold above at pos
      obtain ⟨z, hz, hn⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
      refine ⟨z, mem_filter.mpr ⟨hz, ?_⟩⟩
      exact of_not_not fun he => hn (ite_eq_right he)
    let r := t.min' ht
    have pr : p < r := (mem_filter.mp (min'_mem _ ht)).2
    have he : fromPivot w r = above w p := by
      apply sum_congr rfl
      intro z hz
      have iff : r ≤ z ↔ p < z :=
        ⟨fun hle => pr.trans_le hle, fun hlt => min'_le _ z (mem_filter.mpr ⟨hz, hlt⟩)⟩
      simp only [iff]
    have hr : r ∈ s := mem_filter.mpr ⟨mem_univ _, he.symm ▸ h⟩
    exact pr.not_ge (le_max' _ r hr)
  have split : fromPivot w p = above w p + w p := by
    have one : (∑ x, if x = p then w x else 0) = w p := by simp
    unfold fromPivot above
    rw [← one, ← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    rcases lt_trichotomy p z with h | h | h
    · simp [h, h.le, h.ne']
    · simp [h]
    · simp [h.not_ge, h.not_gt, h.ne]
  exact ⟨p, by linarith, lt, hp⟩

/-- Both children delete the recorded pivot. Only a NO above the pivot
incurs a multiplicative discount. -/
def update (a : ℚ) (w : X → ℚ) (p : X) (b : Bool) (x : X) : ℚ :=
  if b then (if p < x then w x else 0)
  else if p < x then a * w x else if x = p then 0 else w x

variable {a c : ℚ} {w : X → ℚ} {p : X}

omit [Fintype X] in
theorem update_bounds (ha : 0 ≤ a) (ha' : a ≤ 1) (hw : ∀ x, 0 ≤ w x)
    (p : X) (b : Bool) (x : X) : 0 ≤ update a w p b x ∧ update a w p b x ≤ w x := by
  have hu := mul_le_of_le_one_left (hw x) ha'
  unfold update
  split_ifs
  exacts [⟨hw x, le_rfl⟩, ⟨le_rfl, hw x⟩, ⟨mul_nonneg ha (hw x), hu⟩,
    ⟨le_rfl, hw x⟩, ⟨hw x, le_rfl⟩]

theorem contract (ha : 0 ≤ a) (ha' : a ≤ 1) (balance : (2 - a) * c = 1)
    (hw : ∀ x, 0 ≤ w x) (hp : Pivot c w p) (b : Bool) :
    mass (update a w p b) ≤ c * mass w := by
  cases b with
  | true => exact hp.2.1.le
  | false =>
    have charge : mass (update a w p false) + (1 - a) * fromPivot w p ≤ mass w := by
      unfold mass fromPivot
      rw [mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro x _
      rcases lt_trichotomy p x with h | h | h
      · simp only [update, Bool.false_eq_true, ite_false, h, h.le, ite_true]
        exact le_of_eq (by ring)
      · subst x
        simp only [update, Bool.false_eq_true, ite_false, lt_self_iff_false, le_refl, ite_true, zero_add]
        exact mul_le_of_le_one_left (hw p) (by linarith)
      · simp [update, h.not_gt, h.not_ge, h.ne]
    have debit := mul_le_mul_of_nonneg_left hp.2.2 (sub_nonneg.mpr ha')
    linarith only [charge, debit, congrArg (fun z => z * mass w) balance]

/-- A reply tape describes one path. The next pivot is chosen before reading
its bit, without access to the target. Stop if no positive mass remains. -/
def play (a c : ℚ) (w : X → ℚ) : List Bool → List (X × Bool)
  | [] => []
  | b :: bs =>
    if h : ∃ p, Pivot c w p then
      (h.choose, b) :: play a c (update a w h.choose b) bs
    else []

def pivots (ys : List (X × Bool)) : List X := ys.map Prod.fst

def Sound (x : X) (ys : List (X × Bool)) : Prop := ∀ p, (p, true) ∈ ys → p < x

def misses (x : X) : List (X × Bool) → ℕ
  | [] => 0
  | (p, b) :: ys => (if p < x ∧ b = false then 1 else 0) + misses x ys

/-- Every recorded pivot had positive initial weight; deletion makes the
thresholds pairwise distinct, even for an unsound reply tape. -/
theorem distinct (ha : 0 ≤ a) (ha' : a ≤ 1) (c : ℚ) (hw : ∀ x, 0 ≤ w x)
    (bs : List Bool) :
    let ps := pivots (play a c w bs)
    ps.Nodup ∧ ps.length ≤ bs.length ∧ ∀ x ∈ ps, 0 < w x := by
  induction bs generalizing w with
  | nil => simp [play, pivots]
  | cons b bs ih =>
    rw [play]
    split
    · rename_i h
      let p := h.choose
      have hu := update_bounds ha ha' hw p b
      obtain ⟨nd, len, pos⟩ := ih (fun x => (hu x).1)
      have gone : update a w p b p = 0 := by cases b <;> simp [update]
      have fresh : p ∉ pivots (play a c (update a w p b) bs) :=
        fun hm => (pos p hm).ne gone.symm
      refine ⟨List.nodup_cons.mpr ⟨fresh, nd⟩, Nat.succ_le_succ len, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact h.choose_spec.1
      · exact (pos x hm).trans_le (hu x).2
    · simp [pivots]

/-- An omitted target retains its discounted starting weight. This bound
uses the full allotted length even if play terminates early. -/
theorem survival (ha : 0 ≤ a) (ha' : a ≤ 1) (hc : 0 < c) (hc' : c ≤ 1)
    (balance : (2 - a) * c = 1) (hw : ∀ y, 0 ≤ w y) (x : X) (bs : List Bool)
    (ok : Sound x (play a c w bs)) (out : x ∉ pivots (play a c w bs)) :
    w x * a ^ misses x (play a c w bs) ≤ mass w * c ^ bs.length := by
  induction bs generalizing w with
  | nil =>
    simp only [play, misses, List.length_nil, pow_zero, mul_one]
    exact single_le_sum (fun y _ => hw y) (mem_univ x)
  | cons b bs ih =>
    rw [play] at ok out ⊢
    split
    · rename_i h
      simp only [h, dite_true] at ok out
      let p := h.choose
      let u := update a w p b
      have next : Sound x (play a c u bs) := fun y hy => ok y (List.mem_cons_of_mem _ hy)
      have ne : x ≠ p := fun he => out (List.mem_cons.mpr (.inl he))
      have away : x ∉ pivots (play a c u bs) := fun hy => out (List.mem_cons_of_mem _ hy)
      have hn : ∀ y, 0 ≤ u y := fun y => (update_bounds ha ha' hw p b y).1
      have step : w x * a ^ (if p < x ∧ b = false then 1 else 0 : ℕ) = u x := by
        cases b with
        | true =>
          have lt : p < x := ok p (List.mem_cons_self ..)
          simp [u, update, lt]
        | false => by_cases lt : p < x <;> simp [u, update, lt, ne, mul_comm]
      rw [misses, pow_add, ← mul_assoc, step, List.length_cons, pow_succ', ← mul_assoc]
      rw [mul_comm (mass w) c]
      exact (ih hn next away).trans (mul_le_mul_of_nonneg_right
        (contract ha ha' balance hw h.choose_spec b) (pow_nonneg hc.le _))
    · rename_i h
      have hm : mass w = 0 := le_antisymm (not_lt.mp (mt (pivot_exists hc hc') h))
        (sum_nonneg fun y _ => hw y)
      have hx : w x ≤ mass w := single_le_sum (fun y _ => hw y) (mem_univ x)
      simpa [misses, hm] using hx

/-- Finite list search on any finite linear order, including discount zero
for a noiseless transcript. The strategy is shared by all admissible targets. -/
theorem ordered_search (ha : 0 ≤ a) (ha' : a ≤ 1) (hc : 0 < c) (hc' : c ≤ 1)
    (balance : (2 - a) * c = 1) (t : ℕ) (bs : List Bool)
    (small : (Fintype.card X : ℚ) * c ^ bs.length < a ^ t) :
    let ys := play a c (fun _ : X => 1) bs
    (pivots ys).Nodup ∧ (pivots ys).length ≤ bs.length ∧
      ∀ x, Sound x ys → misses x ys ≤ t → x ∈ pivots ys := by
  have hw : ∀ _ : X, (0 : ℚ) ≤ 1 := fun _ => zero_le_one
  obtain ⟨nd, len, _⟩ := distinct ha ha' c hw bs
  refine ⟨nd, len, ?_⟩
  intro x ok few
  by_contra out
  have bound := survival ha ha' hc hc' balance hw x bs ok out
  have low := pow_le_pow_of_le_one ha ha' few
  simp only [mass, sum_const, card_univ, nsmul_eq_mul, mul_one, one_mul] at bound
  exact small.not_ge (low.trans bound)

/-- The rational parameters used for a q-bit ordered alphabet. The numerical
hypothesis is the power inequality, without taking logarithms. -/
theorem fraction_search {ρ : ℚ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (q t : ℕ) (bs : List Bool)
    (small : (2 : ℚ) ^ q * ((1 + ρ) / 2) ^ bs.length < (2 * ρ / (1 + ρ)) ^ t) :
    let ys := play (2 * ρ / (1 + ρ)) ((1 + ρ) / 2) (fun _ : Fin (2 ^ q) => 1) bs
    (pivots ys).Nodup ∧ (pivots ys).length ≤ bs.length ∧
      ∀ x, Sound x ys → misses x ys ≤ t → x ∈ pivots ys := by
  have pos : 0 < 1 + ρ := by linarith
  have ha : 0 ≤ 2 * ρ / (1 + ρ) := div_nonneg (by linarith) pos.le
  have ha' : 2 * ρ / (1 + ρ) ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  have hc : 0 < (1 + ρ) / 2 := by linarith
  have hc' : (1 + ρ) / 2 ≤ 1 := by linarith
  have balance : (2 - 2 * ρ / (1 + ρ)) * ((1 + ρ) / 2) = 1 := by
    linarith only [div_mul_cancel₀ (2 * ρ) pos.ne']
  apply ordered_search ha ha' hc hc' balance t bs
  simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using small

open Real

def nats (ρ : ℝ) := (1+ρ) * log (2/(1+ρ)) + ρ * log ρ
def rate (ρ : ℝ) := nats ρ / log 2
def discount (Q t : ℕ) : ℚ := 2 * t / ((Q:ℚ) + t)
def cutoff (Q t : ℕ) : ℚ := ((Q:ℚ) + t) / (2 * Q)

theorem parameters {Q t : ℕ} (ht : t < Q) :
    0 ≤ discount Q t ∧ discount Q t ≤ 1 ∧ 0 < cutoff Q t ∧ cutoff Q t ≤ 1 ∧
    (2 - discount Q t) * cutoff Q t = 1 := by
  have q : (0:ℚ) < Q := by exact_mod_cast Nat.zero_lt_of_lt ht
  have t' : (t:ℚ) < Q := by exact_mod_cast ht
  unfold discount cutoff
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith),
    by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith), ?_⟩
  field_simp
  ring

/-- The logarithmic condition, including `t = 0` and `0^0 = 1`. -/
theorem power_bound {M Q t : ℕ} (hM : 0 < M) (ht : t < Q)
    (small : log M / log 2 < Q * rate ((t:ℝ)/Q)) :
    (M:ℚ) * cutoff Q t ^ Q < discount Q t ^ t := by
  have q : (0:ℝ) < Q := by exact_mod_cast Nat.zero_lt_of_lt ht
  have two : 0 < log 2 := log_pos (by norm_num)
  unfold rate at small
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right two] at small
  suffices (M:ℝ) * (↑(cutoff Q t) : ℝ)^Q < (↑(discount Q t) : ℝ)^t by exact_mod_cast this
  by_cases z : t = 0
  · subst t
    have eq : cutoff Q 0 = 1/2 := by
      have h : (0:ℚ) < Q := by exact_mod_cast q
      unfold cutoff; push_cast; field_simp; ring
    simp [nats] at small
    rw [eq, pow_zero]
    push_cast
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rwa [log_pow]
  have p : (0:ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero z
  let r := (t:ℝ)/Q
  let u := 2/(1+r)
  have rp : 0 < r := by unfold r; positivity
  have up : 0 < u := by unfold u; positivity
  have a : (discount Q t : ℝ) = u * r := by
    unfold discount u r; push_cast; field_simp
  have c : (cutoff Q t : ℝ) = u⁻¹ := by
    unfold cutoff u r; push_cast; field_simp
  rw [a,c]
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_inv,log_pow,
    log_mul up.ne' rp.ne']
  change log M < Q * ((1+r)*log u + r*log r) at small
  have qr : (Q:ℝ) * r = t := mul_div_cancel₀ _ q.ne'
  rw [mul_add,← mul_assoc,← mul_assoc (Q:ℝ) r, mul_add,mul_one,qr] at small
  linarith

theorem rate_search [Nonempty X] {Q t : ℕ} (ht : t < Q)
    (small : log (Fintype.card X) / log 2 < Q * rate ((t:ℝ)/Q))
    (bs : List Bool) (len : bs.length = Q) :
    let ys := play (discount Q t) (cutoff Q t) (fun _ : X => 1) bs
    (pivots ys).Nodup ∧ (pivots ys).length ≤ Q ∧
      ∀ x, Sound x ys → misses x ys ≤ t → x ∈ pivots ys := by
  subst Q
  obtain ⟨ha,ha',hc,hc',bal⟩ := parameters ht
  exact ordered_search ha ha' hc hc' bal t bs (power_bound Fintype.card_pos ht small)

/-- The tangent bound for `log` gives the quadratic estimate in nats. -/
theorem quadratic {ρ : ℝ} (lo : 0 ≤ ρ) (hi : ρ ≤ 1) : (1-ρ)^2/4 ≤ nats ρ := by
  rcases lo.eq_or_lt with h|h
  · subst ρ
    simp [nats]
    have := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at this; linarith
  let f (x : ℝ) := (1+x)*(log 2 - log (1+x)) + x*log x - (1-x)^2/4
  let g (x : ℝ) := log (2*x/(1+x)) + (1-x)/2
  have der (x : ℝ) (hx : 0 < x) : HasDerivAt f (g x) x := by
    have a := hasDerivAt_id' x
    have b := a.const_add 1
    have d := ((b.mul ((b.log (by dsimp; positivity)).const_sub (log 2))).add
      (a.mul (a.log hx.ne'))).sub (((a.const_sub 1).pow 2).div_const 4)
    unfold f g
    convert d using 1
    rw [log_div (by positivity) (by positivity), log_mul (by norm_num) hx.ne']
    dsimp; field_simp; ring
  have anti : AntitoneOn f (Set.Icc ρ 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x hx => (der x (h.trans_le hx.1)).continuousAt.continuousWithinAt)
      (f' := g) (fun x hx => (der x (h.trans_le (interior_subset hx).1)).hasDerivWithinAt)
    intro x hx
    have pos := h.trans_le (interior_subset hx).1
    have le := (interior_subset hx).2
    unfold g
    apply (add_le_add_left (log_le_sub_one_of_pos (by positivity)) _).trans
    have lt : 2*x/(1+x) ≤ (1+x)/2 :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (1-x)])
    linarith
  have comp := anti (Set.left_mem_Icc.mpr hi) (Set.right_mem_Icc.mpr hi) hi
  have z : f 1 = 0 := by norm_num [f]
  rw [z] at comp
  unfold nats
  rw [log_div (by norm_num) (by positivity)]
  exact sub_nonneg.mp comp

theorem near_total (q : ℕ) (hq : 1 ≤ q) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    let Q := ⌈4*(q:ℝ)/ε^2⌉₊
    let t := ⌊(1-ε)*Q⌋₊
    t < Q ∧ log ((2:ℝ)^q) / log 2 < Q * rate ((t:ℝ)/Q) := by
  let Q := ⌈4*(q:ℝ)/ε^2⌉₊
  let t := ⌊(1-ε)*Q⌋₊
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  have high : 4*(q:ℝ) ≤ (Q:ℝ)*ε^2 := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have big : 0 < (Q:ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
  have floor : (t:ℝ) ≤ (1-ε)*Q := Nat.floor_le (mul_nonneg (by linarith) big.le)
  have ht : (t:ℝ) < Q := by nlinarith
  refine ⟨show t < Q by exact_mod_cast ht,?_⟩
  have dist : ε ≤ 1-(t:ℝ)/Q := by linarith [(div_le_iff₀ big).mpr floor]
  have quad := quadratic (by positivity : 0 ≤ (t:ℝ)/Q) (by linarith)
  have lower : ε^2/4 ≤ nats ((t:ℝ)/Q) := by nlinarith
  have l := log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num)
  unfold rate
  rw [log_pow,← mul_div_assoc, div_lt_div_iff_of_pos_right (log_pos (by norm_num))]
  change (q:ℝ)*log 2 < (Q:ℝ)*nats ((t:ℝ)/Q)
  nlinarith [mul_le_mul_of_nonneg_left lower big.le]

/-- The all-NO lower bound, for an arbitrary distinct sequence of pivots. -/
theorem all_no {M t : ℕ} (ps : List (Fin M)) (nd : ps.Nodup) (L : Finset (Fin M))
    (valid : ∀ x, Sound x (ps.map (fun p => (p,false))) →
      misses x (ps.map (fun p => (p,false))) ≤ t → x ∈ L) : min M (t+1) ≤ L.card := by
  have count (x : Fin M) : misses x (ps.map (fun p => (p,false))) =
      (ps.toFinset.filter fun p => p < x).card := by
    clear valid
    induction ps with
    | nil => simp [misses]
    | cons p ps ih =>
      obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
      have fresh : p ∉ ps.toFinset.filter (fun p => p < x) := fun h =>
        ne (List.mem_toFinset.mp (mem_filter.mp h).1)
      simp only [List.map_cons,misses,ih nd,List.toFinset_cons,filter_insert]
      by_cases h : p < x <;> simp [h,card_insert_of_notMem fresh,add_comm]
  let f (i : Fin (min M (t+1))) := Fin.castLE (min_le_left _ _) i
  have sub : univ.image f ⊆ L := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    apply valid
    · simp [Sound]
    rw [count]
    apply (card_le_card (t := Iio (f i)) (fun _ h => mem_Iio.mpr (mem_filter.mp h).2)).trans
    rw [Fin.card_Iio]
    exact Nat.le_of_lt_succ (i.isLt.trans_le (min_le_right _ _))
  have sz := card_le_card sub
  have inj : Function.Injective f := fun _ _ e => Fin.ext (congrArg (fun i : Fin M => i.val) e)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at sz
  exact sz

#print axioms rate_search
#print axioms near_total
#print axioms all_no

#print axioms pivot_exists
#print axioms contract
#print axioms distinct
#print axioms survival
#print axioms ordered_search
#print axioms fraction_search

end
end OrderedThresholds
