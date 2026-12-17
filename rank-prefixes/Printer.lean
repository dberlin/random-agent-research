module

public import Scales
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Sampling is an oracle with a finite tape at each length. Repeating it on
independent tapes and keeping the earliest key in the order does not use a
rank test. Both the output and the number of calls are explicit. -/
@[expose] public section
namespace RankPrefixes.Printer
open LinearAvoid Code Scales Finset
open scoped Classical
variable {m N a p q h : ℕ}

/-- The exact rank test at the real rather than the rounded exponent. -/
def Hit (N p q : ℕ) (w : Full N) :=
  (rank (Nat.log 2 N) w : ℝ) ≤ (2:ℝ)^((M N:ℝ)-(N:ℝ)^((p:ℝ)/q))

private theorem integer_hit {w : Full N} (hq : 0 < q) (hm : 2^m ≤ N)
    (room : (12*2^m)^q ≤ N^p) (hit : Hit N p q w) :
    rank (Nat.log 2 N) w ≤ 2^(M N-J m) := by
  have pos : 0 < N := lt_of_lt_of_le (by positivity) hm
  have ratio : ((12*2^m:ℕ):ℝ) ≤ (N:ℝ)^((p:ℝ)/q) := by
    by_contra! bad
    have lt := pow_lt_pow_left₀ bad (by positivity) hq.ne'
    rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity),Real.rpow_natCast] at lt
    exact lt.not_ge (by exact_mod_cast room)
  have cap : (J m:ℝ) ≤ (N:ℝ)^((p:ℝ)/q) := (Nat.cast_le.mpr (J_bounds m).2).trans ratio
  have le : J m ≤ M N := J_mono ((Nat.le_log_iff_pow_le (by decide) pos.ne').mpr hm)
  have hi := hit.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show (M N:ℝ)-(N:ℝ)^((p:ℝ)/q) ≤ ((M N-J m : ℕ):ℝ) by rw [Nat.cast_sub le]; linarith))
  rw [Real.rpow_natCast] at hi
  exact_mod_cast hi

def chooseKey (h : ℕ) (v w : KeyAt h) := if less h v w then v else w

def retain (h : ℕ) : (r : ℕ) → (Fin r → KeyAt h) → KeyAt h
  | 0,_ => fun _ => false
  | r+1,f => chooseKey h (f 0) (retain h r (fun i => f i.succ))

theorem retained (h r : ℕ) (f : Fin r → KeyAt h) (i : Fin r) :
    rank h (retain h r f) ≤ rank h (f i) := by
  have le : scores h (retain h r f) ≤ scores h (f i) := by
    induction r with
    | zero => exact Fin.elim0 i
    | succ r ih =>
      rw [retain,chooseKey]
      split
      · rename_i e
        have l := (less_iff ..).mp e
        cases i using Fin.cases with
        | zero => exact le_rfl
        | succ j => exact l.le.trans (ih _ j)
      · rename_i e
        cases i using Fin.cases with
        | zero => exact le_of_not_gt (fun z => e ((less_iff ..).mpr z))
        | succ j => exact ih _ j
  apply Nat.add_le_add_right
  exact card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp h).2).trans_le le⟩

section Probability
variable {Ω : Type} [Fintype Ω]

noncomputable def count (E : Ω → Prop) : ℕ := #{x | E x}

theorem split (E : Ω → Prop) : count E + count (fun x => ¬ E x) = Fintype.card Ω := by
  unfold count
  simpa only [card_univ] using card_filter_add_card_filter_not (s := univ) E

theorem mono {E P : Ω → Prop} (imp : ∀ x, E x → P x) : count E ≤ count P :=
  card_le_card fun x h => mem_filter.mpr ⟨mem_univ _,imp x (mem_filter.mp h).2⟩

theorem subtype_count (E : Ω → Prop) [Fintype {x // E x}] :
    Fintype.card {x // E x} = count E := by
  exact Fintype.card_subtype E

private theorem power (n b g r : ℕ) (eq : b+g=n) : b^r*(n+r*g) ≤ n^r*n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,pow_succ,add_mul r,one_mul]
    calc
      _ = b^r*(b*(n+(r*g+g))) := by ring
      _ ≤ b^r*((n+r*g)*n) := Nat.mul_le_mul_left _ (by subst n; nlinarith [Nat.zero_le (r*g*g)])
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ ih

/-- All bad tapes form a product space. This proves the amplification bound
by counting, so independence is not a hypothesis about the selected key. -/
theorem amplify [Nonempty Ω] (E : Ω → Prop) (d : ℕ) (good : Fintype.card Ω ≤ d*count E)
    (P : (Fin (2*d) → Ω) → Prop) (wins : ∀ f i, E (f i) → P f) :
    2*Fintype.card (Fin (2*d) → Ω) ≤ 3*count P := by
  let bad := fun x => ¬ E x
  let fail := fun f => ¬ P f
  let encode (f : {x // fail x}) : Fin (2*d) → {x // bad x} :=
    fun i => ⟨f.val i,fun e => f.property (wins _ i e)⟩
  have inj : Function.Injective encode := fun _ _ eq => Subtype.ext
    (funext fun i => congrArg Subtype.val (congrFun eq i))
  have l : count fail ≤ count bad ^ (2*d) := by
    have c := Fintype.card_le_of_injective encode inj
    rw [Fintype.card_fun,Fintype.card_fin,subtype_count,subtype_count] at c
    exact c
  let n := Fintype.card Ω
  have h : count bad + count E = n := (Nat.add_comm _ _).trans (split E)
  have u : 3*count fail ≤ n^(2*d) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n from Fintype.card_pos)
    calc
      _ = count fail*(3*n) := by ring
      _ ≤ count bad^(2*d)*(n+(2*d)*count E) := Nat.mul_le_mul l (by unfold n; nlinarith)
      _ ≤ _ := power _ _ _ _ h
  have t := split P
  rw [Fintype.card_fun,Fintype.card_fin] at t ⊢
  change 3*count (fun x => ¬ P x) ≤ Fintype.card Ω^(2*d) at u
  omega
end Probability

/-- Any failure or malformed output can be replaced by a fixed key before
selection: this cannot prevent a hit arising from another run. -/
def winner {r : ℕ} (A : Bits r → Option (Full N)) (a : ℕ) (coins : Fin (2*N^a) → Bits r) :=
  retain (Nat.log 2 N) (2*N^a) fun i => (A (coins i)).getD (fun _ => false)

def Often {r : ℕ} (A : Bits r → Option (Full N)) (p q a : ℕ) :=
  Fintype.card (Bits r) ≤ N^a * count (fun c => ∃ w, A c = some w ∧ Hit N p q w)

theorem print_at {r : ℕ} (A : Bits r → Option (Full N)) (hq : 0 < q) (fits : 2^m ≤ N)
    (room : (12*2^m)^q ≤ N^p) (often : Often A p q a) :
    2*Fintype.card (Fin (2*N^a) → Bits r) ≤
      3*count (fun coins => extract N m (winner A a coins) = hard m) := by
  apply amplify _ _ often
  intro f i hi
  obtain ⟨w,hw,hit⟩ := hi
  apply prefix_order N m (J m) _ fits le_rfl
  have h := retained (Nat.log 2 N) (2*N^a) (fun j => (A (f j)).getD (fun _ => false)) i
  rw [hw,Option.getD_some] at h
  exact h.trans (integer_hit hq fits room hit)

def selected (N p q : ℕ) := Nat.findGreatest (fun i => (12*2^i)^q ≤ N^p) (Nat.log 2 N)

theorem lengthwise {r : ℕ} (A : Bits r → Option (Full N)) (hq : 0 < q) (hn : 0 < N)
    (large : 12^q ≤ N^p) (often : Often A p q a) :
    2*Fintype.card (Fin (2*N^a) → Bits r) ≤
      3*count (fun coins => extract N (selected N p q) (winner A a coins) = hard (selected N p q)) := by
  have fit : 2^(selected N p q) ≤ N := (Nat.le_log_iff_pow_le (by decide) hn.ne').mp
    (Nat.findGreatest_le _)
  have room : (12*2^(selected N p q))^q ≤ N^p :=
    Nat.findGreatest_spec (P := fun i => (12*2^i)^q ≤ N^p)
      (Nat.zero_le (Nat.log 2 N)) (by simpa using large)
  exact print_at A hq fit room often

/-- Reindexing at a power of two. The exponent q(m+4) avoids a division
and still has linear size for each fixed positive rational p/q. -/
def param (q m : ℕ) := 2^(q*(m+4))

theorem reindex (hp : 0 < p) (hq : 0 < q) (m : ℕ) :
    2^m ≤ param q m ∧ (12*2^m)^q ≤ (param q m)^p := by
  have eq : param q m = (2^4*2^m)^q := by unfold param; rw [← pow_add,← pow_mul]; ring_nf
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ q*(m+4) by nlinarith)
  refine ⟨le,?_⟩
  calc
    _ ≤ (2^4*2^m)^q := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide)) _
    _ = param q m := eq.symm
    _ ≤ _ := Nat.le_self_pow hp.ne' _

def decideBit {r : ℕ} (A : Bits r → Option (Full (param q m))) (a : ℕ)
    (i : Fin (2^m)) (coins : Fin (2*(param q m)^a) → Bits r) : Bool :=
  extract _ m (winner A a coins) i

theorem hard_language {r : ℕ} (A : Bits r → Option (Full (param q m))) (hp : 0 < p) (hq : 0 < q)
    (hm : 256 ≤ m) (often : Often A p q a) :
    ¬ HasCircuit m (2^m/m) (hard m) ∧ ∀ i : Fin (2^m),
    2*Fintype.card (Fin (2*(param q m)^a) → Bits r) ≤
      3*count (fun coins => decideBit A a i coins = hard m i) := by
  refine ⟨hardness hm,fun i => ?_⟩
  obtain ⟨fit,room⟩ := reindex hp hq m
  apply (print_at A hq fit room often).trans
  apply Nat.mul_le_mul_left
  exact mono fun _ h => congrFun h i

/-- Success only at sufficiently large powers of two suffices; no distribution
over the input length and no compression hypothesis occur in the conclusion. -/
theorem eventually_hard {coins : ℕ → ℕ}
    (A : ∀ n, Bits (coins n) → Option (Full n)) (hp : 0 < p) (hq : 0 < q)
    (often : ∃ d, ∀ i ≥ d, Often (A (2^i)) p q a) :
    ∃ d, ∀ m ≥ d, ¬ HasCircuit m (2^m/m) (hard m) ∧
      ∀ i : Fin (2^m), 2*Fintype.card (Fin (2*(param q m)^a) → Bits (coins (param q m))) ≤
        3*count (fun tape => decideBit (A (param q m)) a i tape = hard m i) := by
  obtain ⟨d,success⟩ := often
  refine ⟨max d 256,fun m hm => ?_⟩
  have large : d ≤ q*(m+4) := by nlinarith [le_of_max_le_left hm]
  exact hard_language _ hp hq (le_of_max_le_right hm) (success _ large)

open LinearAvoid.Short

/-- Materializing one query answer requires one traversal per table cell. -/
def rowWork (m : ℕ) (x : Bits (2^m-1)) := ∑ i, (evaluate m x i).visits

theorem row_work (m : ℕ) (x : Bits (2^m-1)) :
    rowWork m x ≤ 2^m*(2*2^m+1) := by
  calc
    _ ≤ ∑ _i : Fin (2^m), (2*2^m+1) := sum_le_sum fun i _ => (evaluation_time m x i).1
    _ = _ := by simp

/-- Reserve the maximum complete row-evaluation cost on every RAM visit,
including visits on which the avoidance comparator makes no query. -/
def component (m : ℕ) (x y : Field m) : Work.Run Bool :=
  if pos : 0 < arg m then
    if base m x = base m y then ⟨decide (num x < num y),1⟩
    else
      let z := Work.comparator pos (oracle m) (base m x) (base m y)
      ⟨z.out,1+z.visits*(1+2^m*(2*2^m+1))⟩
  else ⟨decide (num x < num y),1⟩

theorem component_time (m : ℕ) (x y : Field m) :
    (component m x y).out = ahead m x y ∧
    (component m x y).visits ≤ 1+126*(2^m+2)^4 := by
  unfold component ahead
  split
  · rename_i pos
    split
    · exact ⟨rfl,Nat.le_add_right _ _⟩
    obtain ⟨e,c⟩ := Work.comparator_time pos (oracle m) (base m x) (base m y)
    refine ⟨e,Nat.add_le_add_left ?_ 1⟩
    calc
      _ ≤ (42*(2^m+2)^2)*(3*(2^m+2)^2) := Nat.mul_le_mul
        (c.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.add_le_add_right (Nat.sub_le (2^m) 1) 2) 2))) (by generalize (2:ℕ)^m = b; nlinarith)
      _ = _ := by ring
  · exact ⟨rfl,Nat.le_add_right _ _⟩

def timedLess : (h : ℕ) → KeyAt h → KeyAt h → Work.Run Bool
  | 0,x,y => component 0 x y
  | h+1,x,y =>
    let z := if left h x = left h y then component (h+1) (last h x) (last h y)
      else timedLess h (left h x) (left h y)
    ⟨z.out,z.visits+1⟩

theorem comparison_time (h : ℕ) (x y : KeyAt h) :
    (timedLess h x y).out = less h x y ∧
    (timedLess h x y).visits ≤ h+1+126*(2^h+2)^4 := by
  induction h with
  | zero => exact component_time 0 x y
  | succ h ih =>
    rw [timedLess,less]
    split
    · obtain ⟨e,c⟩ := component_time (h+1) (last h x) (last h y)
      exact ⟨e,by dsimp; omega⟩
    · obtain ⟨e,c⟩ := ih (left h x) (left h y)
      have : (2^h+2)^4 ≤ (2^(h+1)+2)^4 := Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ h)) 2) 4
      exact ⟨e,by dsimp; omega⟩

/-- Each nonempty round uses one sampler call followed by one comparison. -/
def timedRetain (h cost : ℕ) : (r : ℕ) → (Fin r → KeyAt h) → Work.Run (KeyAt h)
  | 0,_ => ⟨fun _ => false,1⟩
  | r+1,f =>
    let z := timedRetain h cost r (fun i => f i.succ)
    let c := timedLess h (f 0) z.out
    ⟨if c.out then f 0 else z.out,z.visits+cost+c.visits+1⟩

theorem retain_time (h cost r : ℕ) (f : Fin r → KeyAt h) :
    (timedRetain h cost r f).out = retain h r f ∧
    (timedRetain h cost r f).visits ≤ 1+r*(cost+h+2+126*(2^h+2)^4) := by
  induction r with
  | zero => simp [timedRetain,retain]
  | succ r ih =>
    obtain ⟨eq,t⟩ := ih (fun i => f i.succ)
    obtain ⟨l,c⟩ := comparison_time h (f 0) (retain h r (fun i => f i.succ))
    simp only [timedRetain,eq,l,retain,chooseKey,true_and]
    rw [Nat.succ_mul r]
    omega

/-- The exponential-time overhead after reindexing. The assumed sampler
budget is N^d per call; all 2 N^a calls, comparisons and extraction fit. -/
theorem exponential (m d a q : ℕ) (hq : 0 < q)
    (f : Fin (2*(param q m)^a) → Full (param q m)) :
    let N := param q m
    (timedRetain (Nat.log 2 N) (N^d) (2*N^a) f).visits + M N ≤
      2^((a+d+20)*q*(m+4)) := by
  let N := param q m
  have large : 16 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ q*(m+4) by nlinarith)
  have pos : 0 < N := by omega
  have cap := Nat.pow_log_le_self 2 pos.ne'
  have logle : Nat.log 2 N ≤ N := (Nat.lt_two_pow_self.le).trans cap
  have z := (retain_time (Nat.log 2 N) (N^d) (2*N^a) f).2
  have l := (linear_size pos).2
  have pow : 126*(2^Nat.log 2 N+2)^4 ≤ N^8 := by
    calc
      _ ≤ 126*(2*N)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 2016*N^4 := by ring
      _ ≤ N^4*N^4 := Nat.mul_le_mul_right _ ((by decide : 2016 ≤ 16^4).trans (Nat.pow_le_pow_left large _))
      _ = _ := by ring
  have bound : N^d+Nat.log 2 N+2+126*(2^Nat.log 2 N+2)^4 ≤ N^(d+10) := by
    have c : N^d ≤ N^(d+8) := Nat.pow_le_pow_right pos (by omega)
    have b : N^8 ≤ N^(d+8) := Nat.pow_le_pow_right pos (by omega)
    have u : N ≤ N^(d+8) := Nat.le_self_pow (by omega) _
    rw [show d+10=d+8+2 by omega,pow_add]
    have v := Nat.mul_le_mul_left (N^(d+8)) (Nat.pow_le_pow_left large 2)
    omega
  have combined : (2*N^a)*N^(d+10) = 2*N^(a+d+10) := by rw [mul_assoc,← pow_add,Nat.add_assoc]
  have r := Nat.mul_le_mul_left (2*N^a) bound
  rw [combined] at r
  have u : N ≤ N^(a+d+10) := Nat.le_self_pow (by omega) _
  have e : 2^((a+d+20)*q*(m+4)) = N^(a+d+10)*N^10 := by
    unfold N param; rw [← pow_add,← pow_mul]; ring_nf
  have big := Nat.mul_le_mul_left (N^(a+d+10)) (Nat.pow_le_pow_left large 10)
  dsimp only
  rw [e]
  change (timedRetain (Nat.log 2 N) (N^d) (2*N^a) f).visits + M N ≤ _
  omega

#print axioms eventually_hard
#print axioms comparison_time
#print axioms retain_time
#print axioms exponential
#print axioms lengthwise
#print axioms hard_language
end RankPrefixes.Printer
