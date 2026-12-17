module

public import StackCode

/-! A single order for each positive parameter N. A component always uses
its own scale, never the final length or the target hit probability. -/
@[expose] public section
namespace RankPrefixes.Scales
open LinearAvoid LinearAvoid.Short Code Finset
variable {m h N k : ℕ}

def arg (m : ℕ) := 2^m-1
def len (m : ℕ) := 2*2^m+4*(m+1)
abbrev Field (m : ℕ) := Bits (len m)

theorem arg_succ (m : ℕ) : arg m + 1 = 2^m := Nat.sub_add_cancel (Nat.pow_pos (by decide))

theorem room (m : ℕ) : size (arg m) ≤ len m := by
  have l : levels (arg m) ≤ m := Nat.clog_le_of_le_pow (arg_succ m).le
  have c : counter (arg m) ≤ m+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have := Work.widths (arg m)
    have := arg_succ m
    omega
  unfold len size width
  have := arg_succ m
  omega

def base (m : ℕ) (x : Field m) : Raw (arg m) :=
  fun i => x ⟨i.val,i.isLt.trans_le (room m)⟩

theorem base_onto (m : ℕ) (x : Raw (arg m)) : base m (pad (len m) (List.ofFn x)) = x := by
  funext i; simp [base,pad]

/-- The cast just splits off one designated bit, without losing any output. -/
def wrap (m : ℕ) (p : Bits (arg m) × Bool) : Table m :=
  ((arg_succ m) ▸ (Fin.cons p.2 p.1 : Bits (arg m+1)) : Bits (2^m))

def unwrap (m : ℕ) (u : Table m) : Bits (arg m) × Bool :=
  let w : Bits (arg m + 1) := (arg_succ m).symm ▸ u
  (Fin.tail w,w 0)

private theorem unsplit (a b : ℕ) (e : a+1 = b) (p : Bits a × Bool) :
    let x : Bits b := e ▸ (Fin.cons p.2 p.1 : Bits (a+1))
    let y : Bits (a+1) := e.symm ▸ x
    (Fin.tail y,y 0) = p := by
  subst b; simp

theorem unwrap_wrap (p : Bits (arg m) × Bool) : unwrap m (wrap m p) = p :=
  unsplit _ _ (arg_succ m) p

def oracle (m : ℕ) : Path.Oracle (Bits (arg m)) := fun x => unwrap m (generator m x)

abbrev Index := Lex (Lex (List ℕ × ℕ) × ℕ)

def index (m : ℕ) (x : Field m) : Index :=
  let s := if p : 0 < arg m then scoreKey p (oracle m) (base m x) else toLex ([],0)
  toLex (s,num x)

theorem index_inj (m : ℕ) : Function.Injective (index m) := fun _ _ e =>
  num_inj (congrArg (fun i : Index => (ofLex i).2) e)

def ahead (m : ℕ) (x y : Field m) : Bool :=
  if p : 0 < arg m then
    if base m x = base m y then decide (num x < num y)
    else before p (oracle m) (base m x) (base m y)
  else decide (num x < num y)

theorem ahead_iff (m : ℕ) (x y : Field m) : ahead m x y = true ↔ index m x < index m y := by
  unfold ahead index
  by_cases h : 0 < arg m
  · simp only [dite_eq_left h,Prod.Lex.lt_iff,ofLex_toLex]
    split
    · rename_i e; simp [e]
    · rename_i ne
      have diff : scoreKey h (oracle m) (base m x) ≠ scoreKey h (oracle m) (base m y) :=
        fun eq => ne (num_inj (congrArg (fun i => (ofLex i).2) eq))
      simp [diff,before_iff]
      exact Prod.Lex.lt_iff
  · simp [h,Prod.Lex.lt_iff]

noncomputable def best (m : ℕ) : Field m := (Finite.exists_min (index m)).choose

theorem best_le (m : ℕ) : ∀ y, index m (best m) ≤ index m y := (Finite.exists_min (index m)).choose_spec

def read (m : ℕ) (x : Field m) : Table m :=
  if 0 < arg m then wrap m (answer (base m x)) else fun _ => true

noncomputable def hard (m : ℕ) := read m (best m)

theorem hardness (hm : 256 ≤ m) : ¬ HasCircuit m (2^m/m) (hard m) := by
  have hp : 0 < arg m := by have := Nat.lt_two_pow_self (n := m); unfold arg; omega
  have least (v : Raw (arg m)) : before hp (oracle m) v (base m (best m)) ≠ true := by
    intro e
    have H := best_le m (pad (len m) (List.ofFn v))
    apply H.not_gt
    unfold index
    simp only [dite_eq_left hp,base_onto]
    exact Prod.Lex.left _ _ ((before_iff _ _ _ _).mp e)
  intro small
  obtain ⟨x,e⟩ := coverage hm _ small
  apply least_avoids hp (oracle m) _ least
  exact ⟨x,by unfold oracle; rw [e,hard,read,ite_eq_left hp,unwrap_wrap]⟩

def J : ℕ → ℕ
  | 0 => len 0
  | h+1 => J h + len (h+1)

theorem J_sum (h : ℕ) : J h = ∑ i ∈ range (h+1), len i := by
  induction h with
  | zero => simp [J]
  | succ h ih => rw [J,ih,sum_range_succ _ (h+1)]

theorem exact_cost (h : ℕ) : J h + 2 = 4*2^h+2*(h+1)*(h+2) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [J,len,pow_succ]; linarith

theorem len_bound (i : ℕ) : len i ≤ 6*2^i := by
  unfold len; have := Nat.lt_two_pow_self (n := i); omega

theorem J_bounds (h : ℕ) : 2*2^h ≤ J h ∧ J h ≤ 12*2^h := by
  have x := exact_cost h
  have y := cumulative_cost len 6 h len_bound
  rw [← J_sum] at y
  constructor
  · nlinarith [Nat.pow_pos (by decide : 0 < 2) (n := h)]
  · omega

theorem J_mono : Monotone J := monotone_nat_of_le_succ fun i => by rw [J]; omega

def M (N : ℕ) := J (Nat.log 2 N)

theorem linear_size (pos : 0 < N) : N ≤ M N ∧ M N ≤ 12*N := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  rw [pow_succ] at h
  have l := Nat.pow_log_le_self 2 pos.ne'
  have := J_bounds (Nat.log 2 N)
  unfold M; omega

abbrev KeyAt (h : ℕ) := Bits (J h)

def left (h : ℕ) (v : KeyAt (h+1)) : KeyAt h := front (s := J h) (t := len (h+1)) v
def last (h : ℕ) (v : KeyAt (h+1)) : Field (h+1) := back (s := J h) (t := len (h+1)) v

def join (h : ℕ) (x : KeyAt h) (y : Field (h+1)) : KeyAt (h+1) := Fin.append x y

@[simp] theorem join_left (h : ℕ) (x : KeyAt h) (y : Field (h+1)) : left h (join h x y) = x :=
  left_part x y
@[simp] theorem join_last (h : ℕ) (x : KeyAt h) (y : Field (h+1)) : last h (join h x y) = y :=
  right_part x y

theorem join_eq (h : ℕ) (v : KeyAt (h+1)) : join h (left h v) (last h v) = v := by
  change Fin.append (front (s := J h) (t := len (h+1)) v) (back (s := J h) (t := len (h+1)) v) = v
  funext i
  change Fin (J h+len (h+1)) at i
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left]; rfl
  | right i => rw [Fin.append_right]; rfl

def field (m : ℕ) : (h : ℕ) → KeyAt h → Field m
  | 0,v => if e : 0 = m then e ▸ (v : Field 0) else fun _ => false
  | h+1,v => if e : h+1 = m then e ▸ last h v else field m h (left h v)

def scores : (h : ℕ) → KeyAt h → List Index
  | 0,v => [index 0 v]
  | h+1,v => scores h (left h v) ++ [index (h+1) (last h v)]

theorem scores_length (h : ℕ) (v : KeyAt h) : (scores h v).length = h+1 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [scores,ih]

theorem scores_injective (h : ℕ) : Function.Injective (scores h) := by
  induction h with
  | zero => exact fun _ _ e => index_inj 0 (List.cons.inj e).1
  | succ h ih =>
    intro v w e
    rw [scores,scores] at e
    obtain ⟨a,b⟩ := List.append_inj e (by rw [scores_length,scores_length])
    exact (join_eq h v).symm.trans ((congrArg₂ (join h) (ih a)
      (index_inj _ (List.cons.inj b).1)).trans (join_eq h w))

private theorem append_order (x y : List Index) (a b : Index) (len : x.length = y.length) :
    x ++ [a] < y ++ [b] ↔ x < y ∨ x = y ∧ a < b := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [List.cons_lt_cons_iff]
  | cons z x ih =>
    cases y with
    | nil => simp at len
    | cons w y =>
      by_cases eq : z = w
      · subst w; simp [ih y (by simpa using len)]
      · simp [List.cons_lt_cons_iff,eq]

theorem order_succ (h : ℕ) (v w : KeyAt (h+1)) :
    scores (h+1) v < scores (h+1) w ↔ scores h (left h v) < scores h (left h w) ∨
      left h v = left h w ∧ index (h+1) (last h v) < index (h+1) (last h w) := by
  rw [scores,scores,append_order _ _ _ _ (by rw [scores_length,scores_length]),
    (scores_injective h).eq_iff]

/-- Compare only the first differing component; no scores are materialized. -/
def less : (h : ℕ) → KeyAt h → KeyAt h → Bool
  | 0,v,w => ahead 0 v w
  | h+1,v,w => if left h v = left h w then ahead (h+1) (last h v) (last h w)
      else less h (left h v) (left h w)

theorem less_iff (h : ℕ) (v w : KeyAt h) : less h v w = true ↔ scores h v < scores h w := by
  induction h with
  | zero =>
    refine (ahead_iff 0 v w).trans ?_
    rw [scores,scores,List.cons_lt_cons_iff]
    simp
  | succ h ih =>
    rw [less,order_succ]
    split <;> rename_i e <;> simp [e,ahead_iff,ih]

theorem total (h : ℕ) : IsStrictTotalOrder (KeyAt h) (fun v w => less h v w = true) := by
  exact {
    irrefl := fun _ => by simp [less_iff]
    trans := fun _ _ _ l r => (less_iff _ _ _).mpr (lt_trans ((less_iff _ _ _).mp l) ((less_iff _ _ _).mp r))
    trichotomous := fun _ _ l r => scores_injective h (le_antisymm
      (le_of_not_gt (fun e => r ((less_iff _ _ _).mpr e)))
      (le_of_not_gt (fun e => l ((less_iff _ _ _).mpr e)))) }

private theorem many (hm : m ≤ h) (w : KeyAt h) (ne : field m h w ≠ best m) :
    ∃ s : Finset (KeyAt h), s.card = 2^(J h-J m) ∧ ∀ v ∈ s, scores h v < scores h w := by
  induction h with
  | zero =>
    have e : m = 0 := by omega
    subst m
    change (w : Field 0) ≠ best 0 at ne
    let z : KeyAt 0 := best 0
    refine ⟨{z},by simp,?_⟩
    intro v hv
    rw [mem_singleton] at hv
    subst v
    have lt := (best_le 0 w).lt_of_ne ((index_inj 0).ne ne.symm)
    exact List.Lex.rel lt
  | succ h ih =>
    by_cases e : h+1 = m
    · subst m
      simp only [field,dite_true] at ne
      refine ⟨{join h (left h w) (best (h+1))},by simp,?_⟩
      intro v hv
      rw [mem_singleton] at hv
      subst v
      rw [order_succ,join_left,join_last]
      exact Or.inr ⟨rfl,(best_le _ _).lt_of_ne ((index_inj _).ne ne.symm)⟩
    · rw [field,dite_eq_right e] at ne
      obtain ⟨s,size,early⟩ := ih (by omega) _ ne
      let f := Function.uncurry (join h)
      have inj : Function.Injective f := by
        rintro ⟨x,y⟩ ⟨u,v⟩ eq
        exact Prod.ext (by simpa [f] using congrArg (left h) eq) (by simpa [f] using congrArg (last h) eq)
      refine ⟨(s ×ˢ univ).image f,?_,?_⟩
      · rw [card_image_of_injective _ inj,card_product,size,card_univ]
        have l := J_mono (show m ≤ h by omega)
        simp only [Field,Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← pow_add]
        rw [show J (h+1) = J h + len (h+1) from rfl,
          show J h + len (h+1)-J m = J h-J m+len (h+1) by omega]
      · intro v hv
        obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp hv
        rw [order_succ]; apply Or.inl
        simpa only [f,Function.uncurry_apply_pair,join_left] using early x (mem_product.mp hx).1

def rank (h : ℕ) (w : KeyAt h) := #{v | scores h v < scores h w}+1

theorem forced (hm : m ≤ h) (cost : J m ≤ k) (w : KeyAt h)
    (hit : rank h w ≤ 2^(J h-k)) : field m h w = best m := by
  by_contra ne
  obtain ⟨s,size,early⟩ := many hm w ne
  have l := card_le_card (show s ⊆ univ.filter (fun v => scores h v < scores h w) from
    fun v hv => mem_filter.mpr ⟨mem_univ _,early _ hv⟩)
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_left cost (J h))
  unfold rank at hit
  omega

abbrev Full (N : ℕ) := KeyAt (Nat.log 2 N)

def extract (N m : ℕ) (w : Full N) := read m (field m (Nat.log 2 N) w)

theorem prefix_order (N m k : ℕ) (w : Full N) (fits : 2^m ≤ N) (cost : J m ≤ k)
    (hit : rank (Nat.log 2 N) w ≤ 2^(M N-k)) : extract N m w = hard m := by
  have pos : N ≠ 0 := (lt_of_lt_of_le (by positivity) fits).ne'
  exact congrArg (read m) (forced ((Nat.le_log_iff_pow_le (by decide) pos).mpr fits) cost w hit)

theorem least_all (N m : ℕ) (w : Full N) (fits : 2^m ≤ N)
    (least : ∀ v, less (Nat.log 2 N) v w ≠ true) : extract N m w = hard m := by
  apply prefix_order N m (J m) w fits le_rfl
  have empty : univ.filter (fun v => scores (Nat.log 2 N) v < scores (Nat.log 2 N) w) = ∅ := by
    exact eq_empty_of_forall_notMem fun v h => least v ((less_iff ..).mpr (mem_filter.mp h).2)
  unfold rank
  rw [empty,card_empty,zero_add]
  exact Nat.pow_pos (by decide)

theorem scale (hk : 12 ≤ k) (le : k ≤ N) :
    let m := Nat.log 2 (k/12)
    J m ≤ k ∧ 2^m ≤ N ∧ k < 24*2^m := by
  have nz : k/12 ≠ 0 := by omega
  have a := Nat.pow_log_le_self 2 nz
  have b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k/12)
  rw [pow_succ] at b
  have := J_bounds (Nat.log 2 (k/12))
  dsimp; omega

#print axioms hardness
#print axioms exact_cost
#print axioms linear_size
#print axioms total
#print axioms prefix_order
#print axioms least_all
#print axioms scale
end RankPrefixes.Scales
