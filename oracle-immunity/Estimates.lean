module
public import Circuits
public import FieldSource

@[expose] public section
namespace Oracle.PH
open Word

/-- A substitution is coordinatewise: literals, negations and constants only. -/
def Subst (σ : Tape → Tape) := ∀ q, Literal (fun A => σ A q)

theorem Shape.subst {d w : ℕ} {pol : Bool} {f : Predicate} (h : Shape w d pol f)
    {σ : Tape → Tape} (hs : Subst σ) : Shape w d pol (fun A => f (σ A)) := by
  induction d generalizing pol f with
  | zero =>
    change Literal f at h
    rcases h with ⟨b,rfl⟩ | ⟨q,b,rfl⟩
    · exact Or.inl ⟨_,rfl⟩
    · change Literal (fun A => (σ A q == b))
      have ht := literal_test (hs q) b true
      cases b <;> simpa using ht
  | succ d ih =>
    obtain ⟨n,hn,g,hg,he⟩ := h
    exact ⟨n,hn,fun i A => g i (σ A),fun i => ih (hg i),fun A => he (σ A)⟩

theorem Shape.const {w : ℕ} (hw : 0 < w) (d : ℕ) (pol b : Bool) :
    Shape w d pol (fun _ => b) := by
  induction d generalizing pol with
  | zero => exact Or.inl ⟨b,rfl⟩
  | succ d ih =>
    exact ⟨1,hw,fun _ _ => b,fun _ => ih _,fun _ =>
      ⟨fun h => ⟨0,by decide,h⟩,fun ⟨_,_,h⟩ => h⟩⟩

def cat (w : Word) : Word → Word
  | empty => w
  | push x b => push (cat w x) b

theorem cat_len (w x : Word) : len (cat w x) = len w + len x := by
  induction x <;> simp_all [len,cat,Nat.add_assoc]

/-- Fresh variables start at zero; discarded coordinates are constants. -/
def fill (w : Word) (n : ℕ) (A : Tape) : Tape := fun q =>
  if q < len w then readBit w q else if q < len w+n then A (q-len w) else false

theorem fill_subst (w : Word) (n : ℕ) : Subst (fill w n) := by
  intro q
  unfold fill
  by_cases h : q < len w
  · exact Or.inl ⟨readBit w q,by simp [h]⟩
  · by_cases h' : q < len w+n
    · exact Or.inr ⟨q-len w,true,by simp [h,h']⟩
    · exact Or.inl ⟨false,by simp [h,h']⟩

theorem read_out (w : Word) {q : ℕ} (h : len w ≤ q) : readBit w q = false := by
  induction w with
  | empty => rfl
  | push w b ih => simp only [len] at h; rw [readBit,ite_eq_right (by omega),ih (by omega)]

theorem read_cat (w x : Word) : readBit (cat w x) = fill w (len x) (readBit x) := by
  funext q
  induction x with
  | empty =>
    unfold fill
    by_cases h : q < len w
    · simp [cat,h]
    · simp [len,cat,h,read_out w (Nat.le_of_not_gt h)]
  | push x b ih =>
    rw [cat,readBit,cat_len,ih,len]
    simp only [fill,readBit]
    split_ifs <;> first | rfl | omega

theorem read_extend (w : Word) (n : ℕ) (A : Tape) :
    readBit (extend A w n) = fill w n (fun i => A (i + len w)) := by
  funext q
  induction n with
  | zero =>
    simp only [extend,fill,Nat.add_zero]
    split; rfl; exact read_out w (q := q) (by omega)
  | succ n ih =>
    rw [extend,readBit,extend_len,ih]
    simp only [fill]
    split_ifs <;> first | rfl | omega | congr 1; omega

def prob (n : ℕ) (f : Predicate) := mean (fun w => bit (f (readBit w))) n empty

theorem shift_mean (w : Word) (n : ℕ) (f : Predicate) :
    mean (fun x => bit (f (readBit x))) n w = prob n (fun A => f (fill w n A)) := by
  have aux (m : ℕ) (x : Word) (hx : len x + m = n) :
      mean (fun v => bit (f (readBit v))) m (cat w x) =
      mean (fun v => bit (f (fill w n (readBit v)))) m x := by
    induction m generalizing x with
    | zero => simp only [mean,read_cat, show len x = n by omega]
    | succ m ih =>
      rw [mean,mean,← cat,← cat,ih _ (by rw [len]; omega),ih _ (by rw [len]; omega)]
  exact aux n empty (Nat.zero_add n)

/-- The bits in one orientation of the uniform read-once construction,
with the truth table indexed solely by its leaf variables. -/
def tree (k t : ℕ) (side : Bool) : Predicate := fun A =>
  let m := t/(8*(k+1))
  let pol := decide (k%2 = 0)
  let b := blocks (t+2) (fun bs => if 2 ≤ m then gate pol (fun r =>
      let y := A (leafRank m bs r % 2^t)
      if pol then !y else y) m else false) k true []
  if side then b else !b

theorem target_fill (a : Account) (j : ℕ) (w : Word) (hw : len w = calendar.atTime j)
    (n : ℕ) (hn : 2^tally j ≤ n) (A : Tape) :
    target a j (fill w n A) = tree a.k (tally j) a.side A := by
  let t := tally j
  have hu : acceptsSupport (unary j) = true := (support_spec _).mpr ⟨j,rfl⟩
  have hl : (unary j).length = t := by simp [unary,t]
  have hr (i : ℕ) : restrict (t+2) (fill w n A) (2^t-1 + i%2^t) = A (i%2^t) := by
    have hp : 0 < 2^t := by positivity
    have hm := Nat.mod_lt i hp
    change len w = 2^t-1 at hw
    change 2^t ≤ n at hn
    unfold restrict fill
    rw [hw, pow_add]
    simp only [show (2:ℕ)^2 = 4 by decide]
    split_ifs <;> first | omega | congr 1; omega
  simp only [target,answer,verify,positive,clock,hl,driver,bottom,hu,Bool.true_and,
    decide_eq_true_eq,Nat.zero_add,pow_one]
  unfold tree
  simp only [hr,t,show (2:ℕ)/2 = 1 by decide,ite_true,Bool.false_eq_true,ite_false,decide_eq_true_eq]

/-- Only analytic input for the hardness half. Quantifies over arbitrary
opposite-root depth k+1 formulas, including unrelated fresh coordinates.
No machines, betting accounts, oracle prefixes or success predicates occur. -/
def OppositeRootBound : Prop := ∀ k, 1 ≤ k → ∀ (side : Bool) (c : ℕ),
  ∃ d : ℕ, 0 < d ∧ Later fun t => ∀ n, 2^t ≤ n → ∀ f : Predicate,
    Shape (fanCap ((t+2)^c)) (k+1) (!side) f →
    prob n (fun A => f A == tree k t side A) ≤ 1/2 + reserve (t/d)

theorem stage_room (j : ℕ) : 2^tally j ≤ calendar.atTime (j+1)-calendar.atTime j := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show tally j + 1 ≤ tally (j+1) from
    tally_strict (Nat.lt_succ_self _))
  rw [pow_succ] at h
  have hp : 0 < 2^tally j := by positivity
  simp only [calendar]; omega

theorem tests_active {i j : ℕ} (h : active (decode i) j) :
    tests i j = ⟨fun w => selector (decode i) j (readBit w),
      fun w => target (decode i) j (readBit w)⟩ := ite_eq_left h

theorem trial_eq (G : Source) (i j : ℕ) : ((seeds G tests) i j).test = tests i j := rfl

theorem agree_eq (T : Test) : T.agree = fun x => bit (T.select x == T.target x) := rfl
theorem yes_eq (T : Test) : T.yes = fun x => bit (T.target x) := rfl

theorem hard_reduction (H : OppositeRootBound) (G : Source) (i : ℕ) :
    ∃ c : ℕ, 0 < c ∧ Later fun j => ∀ w, len w = calendar.atTime j →
      mean ((seeds G tests) i j).test.agree (calendar.atTime (j+1)-calendar.atTime j) w ≤
        1/2 + reserve (tally j/c) ∧
      mean ((seeds G tests) i j).test.yes (calendar.atTime (j+1)-calendar.atTime j) w ≤
        1/2 + reserve (tally j/c) := by
  let a := decode i
  obtain ⟨d,hd,m,hm⟩ := H a.k (Nat.succ_pos _) a.side (a.machine.exponent+1)
  obtain ⟨l,hl⟩ := active_later a
  refine ⟨d,hd,l+m, fun j hj w hw => ?_⟩
  let n := calendar.atTime (j+1)-calendar.atTime j
  have ha := hl j (by omega)
  have hn : 2^tally j ≤ n := stage_room j
  have bound := hm (tally j) (le_trans (show m ≤ j by omega) (tally_strict.id_le j)) n hn
  have core (f : Predicate) (h : Shape (fanCap (clock a.machine (tally j))) (a.k+1) (!a.side) f) :
      mean (fun x => bit (f (readBit x) == target a j (readBit x))) n w ≤
        1/2 + reserve (tally j/d) := by
    rw [shift_mean w n (fun A => f A == target a j A)]
    simp only [target_fill a j w hw n hn]
    exact bound _ (h.subst (fill_subst w n))
  have h := core (fun _ => true) (Shape.const (by unfold fanCap; positivity) _ _ _)
  have h' := core _ (opposite_shape a j)
  simp only [Bool.true_beq] at h
  simp only [trial_eq,tests_active (i := i) ha,agree_eq,yes_eq]
  simpa only [a,n] using And.intro h' h

/-- Restriction to the n new coordinates, measured in seed permutations. -/
def Wise (n B bits : ℕ) (G : ℕ → Tape) :=
  ∀ s : Finset ℕ, s.card ≤ B → (∀ q ∈ s, q < n) → ∀ mask : Tape,
    ∃ π : Equiv.Perm (Fin (2^bits)), ∀ i q, q ∈ s →
      G (π i) q = if mask q then !(G i q) else G i q

theorem shift_wise {u B bits : ℕ} {G : ℕ → Tape} (h : Independent u B bits G)
    {n r b : ℕ} (hn : n+r ≤ 2^u) (hb : b ≤ B) :
    Wise n b bits (fun i q => G i (q+r)) := by
  intro s hs hr mask
  let S := s.image (fun q => q+r)
  have hc : S.card ≤ B := Finset.card_image_le.trans (hs.trans hb)
  have hl : ∀ q ∈ S, q < 2^u := by
    intro q hq
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
    have := hr y hy
    omega
  obtain ⟨π,hπ⟩ := h S hc hl (fun q => mask (q-r))
  refine ⟨π,fun i q hq => ?_⟩
  simpa using hπ i (q+r) (Finset.mem_image.mpr ⟨q,hq,rfl⟩)

def localTo (n : ℕ) (f : Predicate) :=
  ∀ A B : Tape, (∀ i < n, A i = B i) → f A = f B

theorem fill_local (w : Word) (n : ℕ) (f : Predicate) :
    localTo n (fun A => f (fill w n A)) := by
  intro A B he
  apply congrArg f
  funext q
  unfold fill
  split_ifs <;> first | rfl | exact he _ (by omega)

def event (f g : Predicate) (sign : Bool) : Predicate :=
  fun A => f A && (if sign then g A else !(g A))

def empirical (bits : ℕ) (G : ℕ → Tape) (f : Predicate) : ℚ :=
  (count (fun i => f (G i)) (2^bits) : ℚ) / 2^bits

/-- Braverman's parameter regime, specialized to an AND of two formulas
(with output negation allowed). Both have depth d, at most 2^(2u) inputs
per gate, hence their AND has depth d+1 and log size O_d(u). -/
def BoundedIndependenceBound : Prop := ∀ d : ℕ, ∃ c : ℕ, Later fun u =>
  ∀ n ≤ 2^u, ∀ bits (G : ℕ → Tape), Wise n (u^c) bits G →
  ∀ p ≤ u, ∀ q ≤ u, ∀ (pol : Bool) (f g : Predicate),
    Shape (fanCap p) d pol f → Shape (fanCap q) d true g →
    localTo n f → localTo n g → ∀ sign,
    |empirical bits G (event f g sign) - prob n (event f g sign)| ≤ reserve (3*u)

theorem positive_shape (a : Account) (j : ℕ) :
    Shape (fanCap (tally j+2)) (a.k+1) true
      (fun A => answer positive a.k true A (unary j)) := by
  have eq : tally j+2 = clock positive (unary j).length := by simp [clock,positive,unary]
  rw [eq]
  exact blocks_shape _ _ (verify_probe positive a.k (unary j)) a.pred true []

def AccurateEvent (G : Source) (j : ℕ) (w : Word) (F : Word → Bool) :=
  |((count (fun seed => F (sample G j w seed)) (2^seedBits j)) : ℚ) / 2^seedBits j -
    mean (fun x => bit (F x)) (calendar.atTime (j+1)-len w) w| ≤ reserve (3*tally (j+1))

theorem trial_events (G : Source) (i j : ℕ) (w : Word)
    (hp : AccurateEvent G j w (fun x => (tests i j).select x && (tests i j).target x))
    (hm : AccurateEvent G j w (fun x => (tests i j).select x && !(tests i j).target x)) :
    let U := (seeds G tests) i j
    |U.rate U.plusCount w - mean U.test.plus (calendar.atTime (j+1)-len w) w| ≤
      reserve (3*tally (j+1)) ∧
    |U.rate U.minusCount w - mean U.test.minus (calendar.atTime (j+1)-len w) w| ≤
      reserve (3*tally (j+1)) := by
  have he (T : Test) : T.plus = fun x => bit (T.select x && T.target x) := rfl
  have hf (T : Test) : T.minus = fun x => bit (T.select x && !T.target x) := rfl
  simp only [he,hf,Trial.rate,seeds]
  exact ⟨hp,hm⟩

theorem event_fill (w : Word) (n : ℕ) (f g : Predicate) (sign : Bool) :
    event (fun A => f (fill w n A)) (fun A => g (fill w n A)) sign =
      fun A => event f g sign (fill w n A) := rfl

theorem fool_reduction (H : BoundedIndependenceBound) (i : ℕ) :
    ∃ c : ℕ, Later fun j => tally (j+1)^c ≤ 2^tally j →
    ∀ w, calendar.atTime j < len w → len w ≤ calendar.atTime (j+1) →
      let U := (seeds Seed.source tests) i j
      |U.rate U.plusCount w - mean U.test.plus (calendar.atTime (j+1)-len w) w| ≤
        reserve (3*tally (j+1)) ∧
      |U.rate U.minusCount w - mean U.test.minus (calendar.atTime (j+1)-len w) w| ≤
        reserve (3*tally (j+1)) := by
  let a := decode i
  obtain ⟨c,m,hm⟩ := H (a.k+1)
  obtain ⟨l,hl⟩ := active_later a
  refine ⟨c,l+m,fun j hj hb w _ hw => ?_⟩
  let u := tally (j+1)
  let n := calendar.atTime (j+1)-len w
  let p := clock a.machine (tally j)
  have ha := hl j (by omega)
  have hp : p ≤ u := le_of_lt ha
  have hq : tally j+2 ≤ u := (clock_le ..).trans hp
  have hn : n+len w ≤ 2^u := by
    rw [show n = calendar.atTime (j+1)-len w by rfl,Nat.sub_add_cancel hw]
    exact Nat.sub_le _ _
  let f := selector a j
  let g := fun A => answer positive a.k true A (unary j)
  let G := fun i q => Seed.source j i (q+len w)
  have hwise : Wise n (u^c) (seedBits j) G := shift_wise (Seed.source_independent j) hn hb
  have hu : m ≤ u := (show m ≤ j+1 by omega).trans (tally_strict.id_le _)
  have bound := hm u hu n (by omega) (seedBits j) G hwise p hp (tally j+2) hq (!a.side)
    (fun A => f (fill w n A)) (fun A => g (fill w n A))
    ((opposite_shape a j).subst (fill_subst w n)) ((positive_shape a j).subst (fill_subst w n))
    (fill_local w n f) (fill_local w n g)
  have core (sign : Bool) :
      |((count (fun seed => event f g sign (readBit (sample Seed.source j w seed)))
        (2^seedBits j)) : ℚ) / 2^seedBits j -
        mean (fun x => bit (event f g sign (readBit x))) n w| ≤ reserve (3*u) := by
    rw [shift_mean w n (event f g sign)]
    simp only [sample,read_extend]
    simpa only [empirical,event_fill,G,n] using bound sign
  have plus := core a.side
  have minus := core (!a.side)
  apply trial_events
  · simp only [tests_active (i := i) ha,AccurateEvent,target]
    simpa only [event,f,g,a,u,n] using plus
  · simp only [tests_active (i := i) ha,AccurateEvent,target]
    cases e : (decode i).side <;>
      simpa only [event,f,g,a,u,n,e,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,
        ite_false,Bool.not_not] using minus

theorem sound_reduction (H : OppositeRootBound) (B : BoundedIndependenceBound) (i : ℕ) :
    Later (SoundStage calendar (seeds Seed.source tests) i) :=
  stages ⟨hard_reduction H _ i, fool_reduction B i⟩

#print axioms hard_reduction
#print axioms fool_reduction
#print axioms sound_reduction
end Oracle.PH
