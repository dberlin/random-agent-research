module
public import Relativization

@[expose] public section
namespace Oracle.PH

abbrev Predicate := Tape → Bool

def Literal (f : Predicate) := (∃ b, f = fun _ => b) ∨
    ∃ q, ∃ b : Bool, f = fun A => (A q == b)

theorem literal_test {f : Predicate} (h : Literal f) (b c : Bool) :
    Literal (fun A => if f A = b then c else !c) := by
  rcases h with ⟨d,rfl⟩ | ⟨q,d,rfl⟩
  · exact Or.inl ⟨_,rfl⟩
  · refine Or.inr ⟨q,if b = c then d else !d,?_⟩
    funext A
    dsimp only
    cases b <;> cases c <;> cases d <;> simp

theorem literal_query (p q : ℕ) : Literal (fun A => restrict p A q) := by
  unfold restrict
  by_cases h : q < 2^p-1
  · exact Or.inr ⟨q,true,by simp [h]⟩
  · exact Or.inl ⟨false,by simp [h]⟩

/-- A (possibly adaptive) bounded decision tree. The first test can be
constant, so non-query instructions consume one unit of depth as well. -/
inductive Probe : ℕ → Predicate → Prop where
  | const (p : ℕ) (b : Bool) : Probe p (fun _ => b)
  | step {p : ℕ} {q : Predicate} {f : Bool → Predicate} (hq : Literal q)
      (hf : ∀ b, Probe p (f b)) : Probe (p+1) (fun A => f (q A) A)

theorem Probe.map {p : ℕ} {f : Predicate} (h : Probe p f) (g : Bool → Bool) :
    Probe p (fun A => g (f A)) := by
  induction h with
  | const => exact .const ..
  | @step p q f hq _ ih => exact .step (f := fun b A => g (f b A)) hq ih

theorem Probe.pad {p : ℕ} {f : Predicate} (h : Probe p f) {r : ℕ} (le : p ≤ r) : Probe r f := by
  induction r, le using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact .step (f := fun _ => f) (Or.inl ⟨false,rfl⟩) (fun _ => ih)

theorem execute_probe (code p : ℕ) (x : Input) (bs : List ℕ) (fuel pc a b : ℕ) :
    Probe fuel (fun A => execute code p x bs (restrict p A) fuel pc a b) := by
  induction fuel generalizing pc a b with
  | zero => exact .const 0 false
  | succ fuel ih =>
    simp only [execute]
    split
    all_goals first | exact .const .. | exact (ih _ _ _).pad (Nat.le_succ _) |
      exact .step (f := fun bit A => execute code p x bs (restrict p A) fuel
        ((if bit then (fetch pc code).unpair.2 else pc+1) % (p+1)) (a % 2^p) (b % 2^p))
        (literal_query p a) (fun _ => ih _ _ _)

theorem gate_probe (pol : Bool) (q : ℕ → Predicate) (h : ∀ i, Literal (q i)) (n : ℕ) :
    Probe n (fun A => gate pol (fun i => q i A) n) := by
  induction n with
  | zero => exact .const _ (!pol)
  | succ n ih =>
    simp only [gate]
    exact .step (f := fun b A => if pol then gate pol (fun i => q i A) n || b
      else gate pol (fun i => q i A) n && b) (h n)
      (fun b => ih.map (fun c => if pol then c || b else c && b))

theorem bottom_probe (p k : ℕ) (x : Input) (bs : List ℕ) (h : x.length ≤ p) :
    Probe p (fun A => bottom k x bs (restrict p A)) := by
  unfold bottom
  dsimp only
  split
  · refine Probe.pad (gate_probe _ (fun i A => if decide (k%2 = 0) then
        !(restrict p A (2^x.length - 1 + leafRank (x.length/(8*(k+1))) bs i % 2^x.length))
      else restrict p A (2^x.length - 1 + leafRank (x.length/(8*(k+1))) bs i % 2^x.length))
      ?_ _) ((Nat.div_le_self ..).trans h)
    intro i
    split
    · simpa using literal_test (literal_query p
        (2^x.length - 1 + leafRank (x.length/(8*(k+1))) bs i % 2^x.length)) false true
    · exact literal_query ..
  · exact .const ..

theorem driver_probe (code p k : ℕ) (x : Input) (bs : List ℕ) (h : x.length ≤ p) :
    Probe p (fun A => driver code p k x bs (restrict p A)) := by
  unfold driver
  split
  · exact .const ..
  · exact bottom_probe _ _ _ _ h
  · exact (bottom_probe _ _ _ _ h).map (fun b => acceptsSupport x && !b)
  · exact execute_probe ..

theorem verify_probe (V : Machine) (k : ℕ) (x : Input) (bs : List ℕ) :
    Probe (clock V x.length) (fun A => verify V k x bs A) := by
  have h : x.length ≤ clock V x.length := le_trans (by omega) (clock_le ..)
  unfold verify
  dsimp only
  split <;> split <;> first | exact driver_probe _ _ _ _ _ h | exact (driver_probe _ _ _ _ _ h).map (!·)

/-- An n-input gate whose children satisfy C. OR outputs true iff a child
does; AND outputs false iff a child does. The polarity selects that bit. -/
def Many (pol : Bool) (n : ℕ) (C : Predicate → Prop) (f : Predicate) :=
  ∃ g : ℕ → Predicate, (∀ i, C (g i)) ∧ ∀ A, f A = pol ↔ ∃ i < n, g i A = pol

theorem Many.flatten {pol : Bool} {n m : ℕ} {C : Predicate → Prop} {f : Predicate}
    (hm : 0 < m) (h : Many pol n (Many pol m C) f) : Many pol (n*m) C f := by
  obtain ⟨g,hg,he⟩ := h
  choose child hc hv using hg
  refine ⟨fun i => child (i/m) (i%m),fun i => hc _ _,fun A => ?_⟩
  rw [he]
  constructor
  · rintro ⟨i,hi,h⟩
    obtain ⟨j,hj,hj'⟩ := (hv i A).mp h
    have hlt := Nat.mul_le_mul_right m hi
    rw [Nat.succ_mul] at hlt
    refine ⟨j+m*i,by rw [mul_comm m i]; omega,?_⟩
    simpa [Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj] using hj'
  · rintro ⟨i,hi,h⟩
    exact ⟨i/m,(Nat.div_lt_iff_lt_mul hm).mpr hi,(hv _ _).mpr ⟨i%m,Nat.mod_lt _ hm,h⟩⟩

theorem clause_extend {pol : Bool} {n : ℕ} {q f : Predicate} (hq : Literal q) (b : Bool)
    (h : Many (!pol) n Literal f) :
    Many (!pol) (n+1) Literal (fun A => if q A = b then f A else !pol) := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨fun i => if i = n then (fun A => if q A = b then pol else !pol) else g i,
    fun i => ?_,fun A => ?_⟩
  · dsimp only; split; exact literal_test hq b pol; exact hg i
  · dsimp only
    by_cases e : q A = b
    · rw [ite_eq_left e,he]
      constructor
      · rintro ⟨i,hi,h⟩; exact ⟨i,by omega,by simpa [ne_of_lt hi] using h⟩
      · rintro ⟨i,hi,h⟩
        by_cases h' : i = n
        · simp [h',e] at h
        · exact ⟨i,by omega,by simpa [h'] using h⟩
    · exact ⟨fun _ => ⟨n,by omega,by simp [e]⟩,fun _ => by simp [e]⟩

theorem Probe.paths {p : ℕ} {f : Predicate} (h : Probe p f) (pol : Bool) :
    Many pol (2^p) (Many (!pol) (p+1) Literal) f := by
  induction h with
  | const p b =>
    refine ⟨fun _ _ => b,fun _ => ⟨fun _ _ => b,fun _ => Or.inl ⟨b,rfl⟩,fun _ => ?_⟩,fun _ => ?_⟩
    all_goals exact ⟨fun he => ⟨0,by positivity,he⟩,fun ⟨_,_,he⟩ => he⟩
  | @step p q f hq _ ih =>
    rw [pow_succ']
    apply Many.flatten (by positivity)
    let g := fun (b : Bool) A => if q A = b then f b A else !pol
    refine ⟨fun i => g (decide (i = 1)),fun i => ?_,fun A => ?_⟩
    · let b := decide (i = 1)
      obtain ⟨c,hc,he⟩ := ih b
      refine ⟨fun j A => if q A = b then c j A else !pol,
        fun j => clause_extend hq b (hc j),fun A => ?_⟩
      by_cases h : q A = b
      · simpa [g,b] using (show g b A = pol ↔ ∃ j < 2^p, (if q A = b then c j A else !pol) = pol by
          simp [g,h,he])
      · change g b A = pol ↔ _
        simp [g,h]
    · constructor
      · intro h
        refine ⟨(q A).toNat, by cases q A <;> decide, ?_⟩
        cases e : q A <;> simp [g,e] at h ⊢ <;> exact h
      · rintro ⟨i,_,h⟩
        dsimp only [g] at h
        dsimp only
        split at h
        · next he => rw [he]; exact h
        · simp at h

/-- Alternating formulas, with exactly d gate layers and fan-in at most w
at every gate. Thus at most (w+1)^d nodes, including leaves. -/
def Shape (w : ℕ) : ℕ → Bool → Predicate → Prop
  | 0, _, f => Literal f
  | d+1, pol, f => ∃ n ≤ w, Many pol n (Shape w d (!pol)) f

theorem gate_many (pol : Bool) (n : ℕ) (g : ℕ → Predicate) {C : Predicate → Prop}
    (h : ∀ i, C (g i)) : Many pol n C (fun A => gate pol (fun i => g i A) n) := by
  refine ⟨g,h,fun A => ?_⟩
  cases pol
  · have e := gate_or (fun i => !(g i A)) n
    rw [show gate true (fun i => !(g i A)) n = !(gate false (fun i => g i A) n) from
      gate_dual false _ _] at e
    simpa using e
  · exact gate_or ..

def fanCap (p : ℕ) := 2^p * 2^p

theorem blocks_shape (p : ℕ) (f : List ℕ → Predicate) (h : ∀ bs, Probe p (f bs))
    (k : ℕ) (pol : Bool) (bs : List ℕ) :
    Shape (fanCap p) (k+2) pol (fun A => blocks p (fun b => f b A) (k+1) pol bs) := by
  induction k generalizing pol bs with
  | zero =>
    refine ⟨_,le_refl _,Many.flatten (by positivity) (gate_many pol (2^p)
      (fun a => f (bs ++ [a])) ?_)⟩
    intro i
    obtain ⟨g,hg,he⟩ := (h (bs ++ [i])).paths pol
    refine ⟨g,fun j => ⟨p+1,?_,hg j⟩,he⟩
    exact le_trans (Nat.lt_two_pow_self (n := p)) (Nat.le_mul_of_pos_right _ (by positivity))
  | succ k ih =>
    refine ⟨2^p,Nat.le_mul_of_pos_right _ (by positivity),gate_many pol (2^p)
      (fun a A => blocks p (fun b => f b A) (k+1) (!pol) (bs ++ [a])) (fun a => ih _ _)⟩

theorem opposite_shape (a : Account) (j : ℕ) :
    Shape (fanCap (clock a.machine (tally j))) (a.k+1) (!a.side) (selector a j) := by
  have h := blocks_shape (clock a.machine (unary j).length)
    (fun bs A => verify a.machine a.k (unary j) bs A) (verify_probe _ _ _) a.pred (!a.side) []
  rw [← show (unary j).length = tally j by simp [unary]]
  exact h

#print axioms opposite_shape
end Oracle.PH
