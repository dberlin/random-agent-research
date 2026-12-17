module
public import Exact
public import Schedule

@[expose] public section
namespace Oracle.PH
open Word

/-- A subtree occupies consecutively numbered leaves. -/
theorem levels_local (m w k z rank : ℕ) (pol : Bool) (A B : Tape) (j : ℕ)
    (h : ∀ i < (rank+1)*z*w^k*m, A i = B i) :
    levels w (bottomRow j m A) (k+1) z rank pol =
      levels w (bottomRow j m B) (k+1) z rank pol := by
  induction k generalizing z rank pol with
  | zero =>
    rw [levels,levels]
    apply gate_ext
    intro i hi
    simp only [levels,bottomRow]
    apply gate_ext
    intro r hr
    have hh : (rank*z+i)*m+r < (rank+1)*z*w^0*m := by
      rw [pow_zero,mul_one]
      have h₁ : rank*z+i+1 ≤ (rank+1)*z := by rw [Nat.succ_mul]; omega
      have h₂ := Nat.mul_le_mul_right m h₁
      rw [Nat.succ_mul] at h₂; omega
    rw [h _ hh]
  | succ k ih =>
    rw [levels,levels]
    apply gate_ext
    intro i hi
    apply ih
    intro q hq
    apply h
    have h₁ : rank*z+i+1 ≤ (rank+1)*z := by rw [Nat.succ_mul]; omega
    rw [pow_succ',← mul_assoc ((rank+1)*z)]
    exact hq.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₁)))

noncomputable def leafCount (k m : ℕ) := m*topWidth m*(midWidth m)^(k-1)

theorem readOnce_local (k m : ℕ) (side : Bool) (hk : 1 ≤ k) :
    localTo (leafCount k m) (readOnce k m side) := by
  intro A B h
  cases k with
  | zero => omega
  | succ k =>
    have h₁ := levels_local m (midWidth m) k (topWidth m) 0 true A B (k+1) (by
      rw [show (0+1)*topWidth m*midWidth m^k*m = leafCount (k+1) m by
        unfold leafCount; rw [Nat.add_sub_cancel]; ring]
      exact h)
    simp only [readOnce,h₁]

theorem mean_linear (f g : Price) (n : ℕ) (w : Word) :
    mean (fun x => (f x+g x)/2) n w = (mean f n w + mean g n w)/2 := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [mean,ih]; ring

theorem mean_cat (f : Price) (r : ℕ) (x y : Word) :
    mean f r (cat x y) = mean (fun z => f (cat x z)) r y := by
  induction r generalizing y with
  | zero => rfl
  | succ r ih => rw [mean,mean,← cat,← cat,ih,ih]

/-- Finite Fubini: reveal the unused suffix before the target block. -/
theorem mean_swap (f : Price) (n r : ℕ) (x : Word) :
    mean f (n+r) x = mean (fun z => mean (fun y => f (cat y z)) n x) r empty := by
  induction n generalizing x with
  | zero => rw [Nat.zero_add]; exact mean_cat f r x empty
  | succ n ih =>
    rw [Nat.succ_add,mean,ih,ih]
    simp only [mean_linear,mean]

theorem mean_cap (f : Price) (n : ℕ) (w : Word) (b : ℚ)
    (h : ∀ y, len y = len w + n → f y ≤ b) : mean f n w ≤ b := by
  induction n generalizing w with
  | zero => exact h w rfl
  | succ n ih =>
    have hh (a) := ih (push w a) (fun y hy => h y (by rw [len] at hy; omega))
    rw [mean]; linarith [hh true,hh false]

theorem mean_eq_of_len (f g : Price) (n : ℕ) (w : Word)
    (h : ∀ y, len y = len w + n → f y = g y) : mean f n w = mean g n w := by
  induction n generalizing w with
  | zero => exact h w rfl
  | succ n ih =>
    have hh (a) := ih (push w a) (fun y hy => h y (by rw [len] at hy; omega))
    rw [mean,mean,hh,hh]

def fixTail (n : ℕ) (y : Word) (A : Tape) : Tape := fun q =>
  if q < n then A q else readBit y (q-n)

theorem fixTail_subst (n : ℕ) (y : Word) : Subst (fixTail n y) := by
  intro q
  by_cases h : q < n
  · exact Or.inr ⟨q,true,by simp [fixTail,h]⟩
  · exact Or.inl ⟨readBit y (q-n),by simp [fixTail,h]⟩

theorem fixTail_eq (x y : Word) : readBit (cat x y) = fixTail (len x) y (readBit x) := by
  rw [read_cat]
  funext q
  simp only [fill,fixTail]
  split_ifs <;> first | rfl | exact (read_out y (q := q-len x) (by omega)).symm

/-- Opposite-root average-case hardness on exactly the N inputs of the
read-once tree. `DepthProof` proves this estimate in both orientations. -/
def DepthHierarchyEstimate := ∀ k, 1 ≤ k → ∀ side : Bool, ∃ c : ℕ, 0 < c ∧
  Later fun m => ∀ f : Predicate, localTo (leafCount k m) f →
    Shape (2^(2^(m/c))) (k+1) (!side) f →
      prob (leafCount k m) (fun A => f A == readOnce k m side A) ≤ 1/2 + reserve (m/c)

theorem fix_unused (H : DepthHierarchyEstimate) : ReadOnceHardness := by
  intro k hk side
  obtain ⟨c,hc,M,hM⟩ := H k hk side
  refine ⟨c,hc,M,fun m hm n hn f hf => ?_⟩
  let N := leafCount k m
  change N ≤ n at hn
  unfold prob
  rw [← Nat.add_sub_of_le hn,mean_swap]
  apply mean_cap
  intro y _
  let g := fun A => f (fixTail N y A)
  have hloc : localTo N g := by
    intro A B he
    apply congrArg f
    funext q
    unfold fixTail
    split; exact he _ ‹_›; rfl
  have hb := hM m hm g hloc (hf.subst (fixTail_subst N y))
  refine le_of_eq_of_le (mean_eq_of_len _ _ N empty ?_) hb
  intro x hx
  have hl : len x = N := by simpa [len] using hx
  rw [fixTail_eq,hl]
  have he : readOnce k m side (fixTail N y (readBit x)) = readOnce k m side (readBit x) :=
    readOnce_local k m side hk _ _ (fun i hi => ite_eq_left hi)
  simp only [he,g]

/-- Unbounded AND/OR formulas with signed literal and constant leaves;
the internal gates need not alternate. -/
def AC (w : ℕ) : ℕ → Predicate → Prop
  | 0, f => Literal f
  | d+1, f => ∃ pol n, n ≤ w ∧ Many pol n (AC w d) f

theorem Shape.ac {w d : ℕ} {pol : Bool} {f : Predicate} (h : Shape w d pol f) : AC w d f := by
  induction d generalizing pol f with
  | zero => exact h
  | succ d ih =>
    obtain ⟨n,hn,g,hg,he⟩ := h
    exact ⟨pol,n,hn,g,fun i => ih (hg i),he⟩

theorem AC.neg {w d : ℕ} {f : Predicate} (h : AC w d f) : AC w d (fun A => !(f A)) := by
  induction d generalizing f with
  | zero =>
    change Literal f at h
    change Literal _
    simpa using literal_test h false true
  | succ d ih =>
    obtain ⟨pol,n,hn,g,hg,he⟩ := h
    refine ⟨!pol,n,hn,fun i A => !(g i A),fun i => ih (hg i),fun A => ?_⟩
    simpa using he A

theorem AC.conj {w d : ℕ} {f g : Predicate} (hf : AC w d f) (hg : AC w d g) (hw : 2 ≤ w) :
    AC w (d+1) (fun A => f A && g A) := by
  refine ⟨false,2,hw,fun i => if i = 0 then f else g,fun i => ?_,fun A => ?_⟩
  · dsimp only; split; exact hf; exact hg
  · simp only [Bool.and_eq_false_imp]
    constructor
    · intro h
      by_cases he : f A = false
      · exact ⟨0,by decide,he⟩
      · exact ⟨1,by decide,h (by simpa using he)⟩
    · rintro ⟨i,_,h⟩ h'
      split at h
      · simp [h'] at h
      · exact h

/-- Polylogarithmic independence for fixed AC depth, proved in `FoolProof`.
The fan-in bound gives log(size) ≤ O_d(u) and ε = 2^(-3u). -/
def FoolingEstimate := ∀ d : ℕ, ∃ c : ℕ, Later fun u =>
  ∀ n ≤ 2^u, ∀ bits (G : ℕ → Tape), Wise n (u^c) bits G →
  ∀ f : Predicate, localTo n f → AC (2^(2*u)) d f →
    |empirical bits G f - prob n f| ≤ reserve (3*u)

theorem fool_events (B : FoolingEstimate) : BoundedIndependenceBound := by
  intro d
  obtain ⟨c,N,hN⟩ := B (d+1)
  refine ⟨c,N+1,fun u hu n hn bits G hG p hp q hq pol f g hf hg lf lg sign => ?_⟩
  have hcap (r : ℕ) (hr : r ≤ u) : fanCap r ≤ 2^(2*u) := by
    rw [fanCap,← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hw : 2 ≤ 2^(2*u) := Nat.le_pow (by omega)
  apply hN u (by omega) n hn bits G hG
  · intro A C he; simp only [event,lf A C he,lg A C he]
  · have hf' := (widen hf (hcap p hp)).ac
    have hg' := (widen hg (hcap q hq)).ac
    cases sign
    · exact hf'.conj hg'.neg hw
    · exact hf'.conj hg' hw

/-- Time accounting for the common support recognizer. At step j make
j+3 successive multiplications in a register of (n+1)(n+3)+2 bits;
the quadratic charge per product includes saturation and comparison. -/
def capTime (n : ℕ) : ℕ → ℕ
  | 0 => n+6
  | j+1 => capTime n j + (j+3)*(4*((n+1)*(n+3)+2)^2)

def supportTime (n : ℕ) := n+1 + ∑ j ∈ Finset.range (n+1), (capTime n j + (n+2))

theorem support_time (n : ℕ) : supportTime n ≤ 16*(n+3)^7 := by
  let b := 4*((n+1)*(n+3)+2)^2
  have h (r : ℕ) (hr : r ≤ n) : capTime n r ≤ n+6 + r*((n+3)*b) := by
    induction r with
    | zero => simp [capTime]
    | succ r ih =>
      rw [capTime,Nat.succ_mul r,← add_assoc]
      exact Nat.add_le_add (ih (by omega)) (Nat.mul_le_mul_right _ (by omega))
  have hh := Finset.sum_le_card_nsmul (Finset.range (n+1)) (fun j => capTime n j + (n+2))
    (n+6+n*((n+3)*b)+(n+2)) (by
      intro j hj
      have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact Nat.add_le_add_right ((h j hj').trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj') _)) _)
  rw [Finset.card_range,nsmul_eq_mul] at hh
  unfold supportTime
  apply (Nat.add_le_add_left hh _).trans
  unfold b
  nlinarith [show 0 ≤ n^3 by positivity,show 0 ≤ n^4 by positivity,
    show 0 ≤ n^5 by positivity,show 0 ≤ n^6 by positivity,show 0 ≤ n^7 by positivity]

def CommonSupport : Prop := (∀ x, acceptsSupport x = true ↔ x ∈ support) ∧
  (∀ x ∈ support, ∀ b ∈ x, b = true) ∧
  (∀ n j, j ≤ n → capped n j ^ (j+3) ≤ 2^((n+1)*(n+3))) ∧
  ∀ n, supportTime n ≤ 16*(n+3)^7

theorem common_support : CommonSupport := by
  refine ⟨support_spec,?_,fun _ _ h => calendar_bits h,support_time⟩
  rintro _ ⟨j,rfl⟩ b hb
  simp [unary] at hb
  exact hb.2

def ManyErrors (A : Tape) (k : ℕ) :=
  (∀ E ∈ level A k false, E.Infinite → (E \ left A k).Infinite) ∧
  (∀ E ∈ level A k true, E.Infinite → (E \ right A k).Infinite)

theorem many_errors (H : DepthHierarchyEstimate) (B : FoolingEstimate) (A : Tape)
    (hl : ¬ Wins single A) (k : ℕ) (hk : 1 ≤ k) : ManyErrors A k := by
  rw [single,evaluate_eq] at hl
  cases k with
  | zero => omega
  | succ k =>
    have ok := sound_reduction (exact_reduction (fix_unused H)) (fool_events B)
    have aux (side : Bool) (L : Language) (hs : L ⊆ support)
        (he : ∀ j, unary j ∈ L ↔ if side then unary j ∈ left A (k+1) else unary j ∉ left A (k+1))
        (E : Language) (hm : E ∈ level A (k+1) (!side)) (hi : E.Infinite) : (E \ L).Infinite := by
      intro hf
      have hsub : E \ (E \ L) ⊆ support := by
        intro x hx
        exact hs (by by_contra h; exact hx.2 ⟨hx.1,h⟩)
      have ho := infinite_often (hi.sdiff hf) hsub
      have freq : Often (fun j => unary j ∈ E) := by
        intro n; obtain ⟨j,hj,h⟩ := ho n; exact ⟨j,hj,h.1⟩
      have er := errors _ _ A ok hl (enumeration Seed.source A k side)
        (show traceClass A (k+1) (!side) (fun j => unary j ∈ E) from ⟨E,hm,fun _ => Iff.rfl⟩) freq
      apply (show (E \ L).Infinite from often_infinite ?_) hf
      intro n
      obtain ⟨j,hj,h,hn⟩ := er n
      exact ⟨j,hj,h,fun e => hn ((he j).mp e)⟩
    refine ⟨aux true _ (left_subset ..) (fun _ => Iff.rfl),aux false _ (fun _ h => h.1) ?_⟩
    intro j
    exact ⟨fun h => h.2,fun h => ⟨⟨j,rfl⟩,h⟩⟩

/-- Precise conditional endpoint. Neither analytical input is an axiom or
an assumption about verifiers, betting, tally lengths or immunity. -/
theorem endpoint (H : DepthHierarchyEstimate) (B : FoolingEstimate) :
    CommonSupport ∧ Schedule.PolynomialEvaluation single ∧ single empty = 1 ∧ Fair single ∧
    (∀ w, 0 < single w ∧ single w ≤ 2^len w ∧
      ∃ z : ℕ, z ≤ 2^(len w + places (len w)) ∧ single w = z / (2:ℚ)^places (len w)) ∧
    (∀ A, ¬ Wins single A → (∀ k, 1 ≤ k → Dual A k ∧ ManyErrors A k) ∧
      (∀ k, 1 ≤ k → level A k true ≠ level A k false) ∧ ¬ collapse A) ∧
    (∀ A, collapse A ∨ level A 1 true = level A 1 false → Wins single A) := by
  obtain ⟨h₀,hf,ho,hi,hc⟩ := immunity_from_circuits (fix_unused H) (fool_events B)
  refine ⟨common_support,Schedule.evaluation,h₀,hf,ho,fun A h => ?_,hc⟩
  exact ⟨fun k hk => ⟨(hi A h).1 k hk,many_errors H B A h k hk⟩,(hi A h).2⟩

#print axioms common_support
#print axioms many_errors

#print axioms fix_unused
#print axioms fool_events
#print axioms endpoint
end Oracle.PH
