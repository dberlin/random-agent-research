module

public import OrderedThresholds

/-! Exact integer implementation. A knot stores the two tail masses next to
one previously queried pivot. Reading any inclusive tail takes one pass over
the knots; binary search needs one such pass per address bit. -/

@[expose] public section
namespace OrderedThresholds.Compressed
open Finset

structure Knot where
  pivot : ℕ
  yes : Bool
  closed : ℕ
  openTail : ℕ

/-- Work counts visits to the three recursions (a fixed number of integer
operations per visit). Peak counts scan values and search comparison products. -/
structure Reading (α : Type) where
  value : α
  work : ℕ
  peak : ℕ

variable {q Q t : ℕ}

def scan (q Q t i : ℕ) : List Knot → Reading ℕ
  | [] => ⟨2^q - i, 1, 2^q⟩
  | k :: s =>
    let old := scan q Q t i s
    let v := if k.pivot < i then (if k.yes then Q+t else 2*t) * old.value
      else if k.yes then (Q+t) * k.openTail
      else (Q+t) * (old.value - k.closed) + 2*t * k.openTail
    ⟨v,old.work+1,max old.peak v⟩

def seek (q Q t target : ℕ) (s : List Knot) : ℕ → ℕ → ℕ → Reading ℕ
  | 0, lo, _ => ⟨lo,1,lo⟩
  | r+1, lo, span =>
    let mid := lo + span/2
    let a := scan q Q t mid s
    let v := 2*Q*a.value
    let z := seek q Q t target s r (if target ≤ v then mid else lo) (span/2)
    ⟨z.value,z.work + a.work + 1,max z.peak (max a.peak v)⟩

def run (q Q t : ℕ) : List Knot → List Bool → Reading (List (Fin (2^q) × Bool))
  | _, [] => ⟨[],1,0⟩
  | s, b :: bs =>
    let total := scan q Q t 0 s
    if total.value = 0 then ⟨[],total.work+1,total.peak⟩ else
    let target := (Q+t)*total.value
    let z := seek q Q t target s q 0 (2^q)
    if h : z.value < 2^q then
      let u := scan q Q t z.value s
      let v := scan q Q t (z.value+1) s
      let rest := run q Q t (⟨z.value,b,u.value,v.value⟩ :: s) bs
      ⟨(⟨z.value,h⟩,b)::rest.value,rest.work+total.work+z.work+u.work+v.work+1,
        max rest.peak (max total.peak (max target (max z.peak (max u.peak v.peak))))⟩
    else ⟨[],total.work+z.work+1,max total.peak (max target z.peak)⟩

noncomputable section
variable {s : List Knot} {w : Fin (2^q) → ℚ}

def tail (w : Fin (2^q) → ℚ) (i : ℕ) := ∑ x, if i ≤ x.val then w x else 0

private theorem tail_zero (w : Fin (2^q) → ℚ) : tail w 0 = mass w := by simp [tail,mass]

private theorem tail_le (hw : ∀ x, 0 ≤ w x) {i j : ℕ} (h : i ≤ j) : tail w j ≤ tail w i := by
  apply sum_le_sum
  intro x _
  by_cases e : j ≤ x.val
  · simp [e,h.trans e]
  · simp only [ite_eq_right e]; split <;> first | exact hw x | exact le_rfl

private theorem tail_unit (i : ℕ) : tail (fun _ : Fin (2^q) => 1) i = ↑(2^q - i : ℕ) := by
  rw [tail,sum_boole]
  by_cases h : i < 2^q
  · have e : (univ.filter fun x : Fin (2^q) => i ≤ x.val) = Ici (⟨i,h⟩ : Fin (2^q)) := by
      ext x; simp [Fin.le_def]
    rw [e,Fin.card_Ici]
  · have e : (univ.filter fun x : Fin (2^q) => i ≤ x.val) = ∅ := by
      ext x; simp [show ¬ i ≤ x.val by omega]
    simp [e,Nat.sub_eq_zero_of_le (not_lt.mp h)]

private theorem tail_update (a : ℚ) (p : Fin (2^q)) (b : Bool) (i : ℕ) :
    tail (update a w p b) i =
    if p.val < i then (if b then 1 else a) * tail w i
    else if b then tail w (p.val+1) else tail w i - tail w p.val + a * tail w (p.val+1) := by
  unfold tail
  cases b <;> split <;> simp only [Bool.false_eq_true,ite_false,ite_true,mul_sum,
    ← sum_sub_distrib,← sum_add_distrib] <;> apply sum_congr rfl <;> intro x _ <;>
    simp only [update,Bool.false_eq_true,ite_false,ite_true,Fin.lt_def,Fin.ext_iff] <;>
    split_ifs <;> first | omega | ring

/-- All arithmetic is scaled by the same denominator `(Q+t)^length`. -/
structure Represents (Q t : ℕ) (s : List Knot) (w : Fin (2^q) → ℚ) : Prop where
  weights : ∀ x, 0 ≤ w x ∧ w x ≤ 1
  exactTail : ∀ i, ((scan q Q t i s).value : ℚ) = ((Q:ℚ)+t)^s.length * tail w i
  peak : ∀ i, (scan q Q t i s).peak ≤ 2^q * (Q+t)^s.length

private theorem initial (q Q t : ℕ) : Represents Q t [] (fun _ : Fin (2^q) => 1) where
  weights := fun _ => ⟨zero_le_one,le_rfl⟩
  exactTail := by intro i; simp [scan,tail_unit]
  peak := by intro i; simp [scan]

private theorem scan_work (q Q t i : ℕ) (s : List Knot) :
    (scan q Q t i s).work = s.length + 1 := by
  induction s with
  | nil => rfl
  | cons _ _ ih => simp [scan,ih]

private theorem scan_le (q Q t i : ℕ) (s : List Knot) :
    (scan q Q t i s).value ≤ (scan q Q t i s).peak := by
  cases s with
  | nil => exact Nat.sub_le _ _
  | cons => exact le_max_right _ _

private theorem step (ht : t < Q) (h : Represents Q t s w) (p : Fin (2^q)) (b : Bool) :
    Represents Q t (⟨p.val,b,(scan q Q t p.val s).value,(scan q Q t (p.val+1) s).value⟩ :: s)
      (update (discount Q t) w p b) := by
  let k := Knot.mk p.val b (scan q Q t p.val s).value (scan q Q t (p.val+1) s).value
  let u := update (discount Q t) w p b
  have pos : (0:ℚ) < Q := by exact_mod_cast Nat.zero_lt_of_lt ht
  have den : (0:ℚ) < Q+t := by positivity
  have hw (x) : 0 ≤ u x ∧ u x ≤ 1 := by
    have a := update_bounds (parameters ht).1 (parameters ht).2.1 (fun i => (h.weights i).1) p b x
    exact ⟨a.1,a.2.trans (h.weights x).2⟩
  have eq (i) : ((scan q Q t i (k::s)).value : ℚ) = ((Q:ℚ)+t)^(s.length+1) * tail u i := by
    rw [show tail u i = _ from tail_update (w := w) (discount Q t) p b i]
    simp only [k,scan]
    have sub (l : ¬ p.val < i) : (scan q Q t p.val s).value ≤ (scan q Q t i s).value := by
      apply (Nat.cast_le (α := ℚ)).mp
      rw [h.exactTail,h.exactTail]
      exact mul_le_mul_of_nonneg_left (tail_le (fun x => (h.weights x).1) (not_lt.mp l)) (by positivity)
    split_ifs with hi hb hb
    all_goals simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    all_goals try rw [Nat.cast_sub (sub hi)]
    all_goals simp only [h.exactTail,pow_succ,discount]; field_simp
  refine ⟨hw,eq,fun i => ?_⟩
  change max (scan q Q t i s).peak (scan q Q t i (k::s)).value ≤ 2^q*(Q+t)^(s.length+1)
  apply max_le
  · exact (h.peak i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  apply (Nat.cast_le (α := ℚ)).mp
  rw [eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,mul_comm ((2:ℚ)^q)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (tail_le (fun x => (hw x).1) (Nat.zero_le i)).trans
  rw [tail_zero]
  have size : (∑ _x : Fin (2^q), (1:ℚ)) = 2^q := by simp
  exact (sum_le_sum (fun x _ => (hw x).2)).trans_eq size

def limit (q Q : ℕ) := 2^q * (2*Q+1)^(Q+1)

private theorem ceiling (ht : t < Q) (n : ℕ) (hn : n ≤ Q) :
    (2*Q+1) * (2^q * (Q+t)^n) ≤ limit q Q := by
  unfold limit
  rw [mul_left_comm, pow_succ' (2*Q+1)]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left (by omega : Q+t ≤ 2*Q+1) n).trans
    (Nat.pow_le_pow_right (by omega) hn)

private theorem peaks (ht : t < Q) (h : Represents Q t s w) (len : s.length ≤ Q) (i : ℕ) :
    (scan q Q t i s).peak ≤ limit q Q ∧
    ∀ c ≤ 2*Q+1, c*(scan q Q t i s).value ≤ limit q Q := by
  have top := ceiling (q := q) ht _ len
  exact ⟨(h.peak i).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans top),
    fun _ hc => (Nat.mul_le_mul hc ((scan_le _ _ _ _ _).trans (h.peak i))).trans top⟩

private theorem crossing (ht : t < Q) (h : Represents Q t s w) {p : Fin (2^q)}
    (hp : Pivot (cutoff Q t) w p) (i : ℕ) :
    (Q+t)*(scan q Q t 0 s).value ≤ 2*Q*(scan q Q t i s).value ↔ i ≤ p.val := by
  have pos : (0:ℚ) < Q := by exact_mod_cast Nat.zero_lt_of_lt ht
  have mul : 0 < ((Q:ℚ)+t)^s.length := by positivity
  rw [← Nat.cast_le (α := ℚ), Nat.cast_mul, Nat.cast_mul, h.exactTail,h.exactTail,tail_zero]
  push_cast
  rw [mul_left_comm, mul_left_comm (2*(Q:ℚ)), mul_le_mul_iff_right₀ mul]
  have cmp : cutoff Q t * mass w ≤ tail w i ↔
      ((Q:ℚ)+t)*mass w ≤ 2*Q*tail w i := by
    rw [cutoff, div_mul_eq_mul_div, div_le_iff₀ (by positivity),mul_comm (tail w i)]
  rw [← cmp]
  have above_eq : tail w (p.val+1) = above w p := by
    apply sum_congr rfl
    intro x _
    simp only [Fin.lt_def,Nat.lt_iff_add_one_le]
  have from_eq : tail w p.val = fromPivot w p := rfl
  constructor
  · intro yes
    by_contra! bad
    have no := tail_le (fun i => (h.weights i).1) (show p.val+1 ≤ i from bad)
    rw [above_eq] at no
    exact hp.2.1.not_ge (yes.trans no)
  · intro hi
    apply hp.2.2.trans
    rw [← from_eq]
    exact tail_le (fun x => (h.weights x).1) hi

private theorem locate (ht : t < Q) (h : Represents Q t s w) (len : s.length ≤ Q)
    {p : Fin (2^q)} (hp : Pivot (cutoff Q t) w p)
    (r lo : ℕ) (left : lo ≤ p.val) (right : p.val < lo+2^r) :
    let z := seek q Q t ((Q+t)*(scan q Q t 0 s).value) s r lo (2^r)
    z.value = p.val ∧ z.work = 1+r*(s.length+2) ∧ z.peak ≤ limit q Q := by
  induction r generalizing lo with
  | zero =>
    have bound : 2^q ≤ limit q Q := Nat.le_mul_of_pos_right _ (by positivity)
    simp only [seek, zero_mul,add_zero]
    exact ⟨by omega,trivial,left.trans (p.isLt.le.trans bound)⟩
  | succ r ih =>
    let mid := lo + 2^r
    let next := if mid ≤ p.val then mid else lo
    have a : next ≤ p.val := by unfold next; split <;> assumption
    have b : p.val < next + 2^r := by
      rw [pow_succ] at right
      unfold next mid; split <;> omega
    obtain ⟨e,cost,peak⟩ := ih next a b
    have cap := peaks ht h len mid
    simp only [seek,show 2^(r+1)/2 = 2^r by rw [pow_succ,Nat.mul_div_cancel _ (by decide)],
      crossing ht h hp, scan_work]
    refine ⟨e,?_,max_le peak (max_le cap.1 (cap.2 _ (by omega)))⟩
    unfold next mid at cost
    rw [Nat.succ_mul,cost]
    omega

private theorem execute (ht : t < Q) (h : Represents Q t s w) (bs : List Bool)
    (len : s.length + bs.length ≤ Q) :
    let r := run q Q t s bs
    r.value = play (discount Q t) (cutoff Q t) w bs ∧
      r.work ≤ 1 + bs.length * ((q+4)*(Q+2)) ∧ r.peak ≤ limit q Q := by
  induction bs generalizing s w with
  | nil => simp [run,play]
  | cons b bs ih =>
    rw [List.length_cons] at len
    have count : s.length ≤ Q := by omega
    have total := peaks ht h count 0
    have test : (scan q Q t 0 s).value = 0 ↔ ¬ ∃ p, Pivot (cutoff Q t) w p := by
      have qpos : (0:ℚ) < Q := by exact_mod_cast Nat.zero_lt_of_lt ht
      have scale : 0 < ((Q:ℚ)+t)^s.length := by positivity
      rw [← Nat.cast_inj (R := ℚ),h.exactTail,tail_zero,Nat.cast_zero,
        mul_eq_zero,or_iff_right scale.ne']
      constructor
      · rintro zero ⟨p,hp⟩
        have le : w p ≤ mass w := single_le_sum (fun x _ => (h.weights x).1) (mem_univ _)
        exact (hp.1.trans_le le).ne zero.symm
      · intro none
        have c := (parameters ht).2.2
        exact le_antisymm (not_lt.mp (mt (pivot_exists c.1 c.2.1) none))
          (sum_nonneg fun x _ => (h.weights x).1)
    rw [run,play]
    by_cases live : ∃ p, Pivot (cutoff Q t) w p
    · let p := live.choose
      obtain ⟨eq,cost,peak⟩ := locate ht h count live.choose_spec q 0 (Nat.zero_le _) (by simp)
      obtain ⟨e,c,l⟩ := ih (step ht h p b) (by simp; omega)
      simp only [test,live,not_true_eq_false,ite_false,dite_true,eq,Fin.isLt,Fin.eta]
      refine ⟨congrArg (List.cons (p,b)) e,?_,max_le l (max_le total.1
        (max_le (total.2 _ (by omega)) (max_le peak
        (max_le (peaks ht h count _).1 (peaks ht h count _).1))))⟩
      rw [cost,scan_work,scan_work,scan_work,List.length_cons,Nat.succ_mul]
      have z := Nat.mul_le_mul_left q (Nat.add_le_add_right count 2)
      unfold p at c
      nlinarith
    · simp only [test,live,not_false_eq_true,ite_true,dite_false,scan_work,List.length_cons]
      refine ⟨trivial,?_,total.1⟩
      rw [Nat.succ_mul]
      have bound := Nat.le_mul_of_pos_left (Q+2) (by omega : 0 < q+4)
      omega

/-- On every path, the integer implementation has the same transcript as the
weighted strategy, polynomially many visits, and polynomial word length. -/
theorem implementation (q : ℕ) (ht : t < Q) (bs : List Bool) (len : bs.length = Q) :
    let r := run q Q t [] bs
    r.value = play (discount Q t) (cutoff Q t) (fun _ => 1) bs ∧
      r.work ≤ 1 + Q * ((q+4)*(Q+2)) ∧ r.peak < 2^(q + (2*Q+1)*(Q+1) + 1) := by
  obtain ⟨e,c,l⟩ := execute ht (initial q Q t) bs (by simp [len])
  rw [len] at c
  refine ⟨e,c,l.trans_lt ?_⟩
  unfold limit
  rw [pow_succ (2:ℕ) (q+(2*Q+1)*(Q+1)),pow_add 2 q,pow_mul]
  have u := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := 2*Q+1)).le (Q+1)
  exact (Nat.mul_le_mul_left _ u).trans_lt (by rw [mul_two]; exact Nat.lt_add_of_pos_right (by positivity))

/-- The rate condition for lexicographically numbered `q`-bit words, without
enumerating the alphabet. -/
theorem search (q : ℕ) (ht : t < Q)
    (small : (q:ℝ) < Q * rate ((t:ℝ)/Q)) (bs : List Bool) (len : bs.length = Q) :
    let r := run q Q t [] bs
    (pivots r.value).Nodup ∧ (pivots r.value).length ≤ Q ∧
      (∀ x, Sound x r.value → misses x r.value ≤ t → x ∈ pivots r.value) ∧
      r.work ≤ 1 + Q*((q+4)*(Q+2)) ∧ r.peak < 2^(q + (2*Q+1)*(Q+1) + 1) := by
  obtain ⟨e,c,l⟩ := implementation q ht bs len
  have num : Real.log (Fintype.card (Fin (2^q))) / Real.log 2 < Q * rate ((t:ℝ)/Q) := by
    rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,
      mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
    exact small
  obtain ⟨nd,bound,ok⟩ := rate_search ht num bs len
  dsimp only
  rw [e]
  exact ⟨nd,bound,ok,c,l⟩

theorem word_bound (q : ℕ) (ht : t < Q) (bs : List Bool) (len : bs.length = Q) :
    (run q Q t [] bs).peak < 2^(q + (Nat.log 2 (2*Q+1)+1)*(Q+1)) := by
  obtain ⟨_,_,l⟩ := execute ht (initial q Q t) bs (by simp [len])
  apply l.trans_lt
  unfold limit
  rw [pow_add 2 q,pow_mul]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
  exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _) (by omega)

/-- Concrete near-total false-negative budget and the resulting search. -/
theorem noisy_search (q : ℕ) (hq : 1 ≤ q) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (bs : List Bool) (len : bs.length = ⌈4*(q:ℝ)/ε^2⌉₊) :
    let Q := ⌈4*(q:ℝ)/ε^2⌉₊
    let t := ⌊(1-ε)*Q⌋₊
    let ys := (run q Q t [] bs).value
    (pivots ys).Nodup ∧ (pivots ys).length ≤ Q ∧
      ∀ x, Sound x ys → misses x ys ≤ t → x ∈ pivots ys := by
  obtain ⟨ht,small⟩ := near_total q hq he he'
  rw [Real.log_pow,mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'] at small
  obtain ⟨nd,bound,ok,_⟩ := search q ht small bs len
  exact ⟨nd,bound,ok⟩

#print axioms word_bound
#print axioms noisy_search
#print axioms implementation
#print axioms search

end
end OrderedThresholds.Compressed
