module
public import MixedCertifiedPin

@[expose] public section
namespace ThresholdCounting.Mixed.CertifiedFamilies
open Counted Finset ParityScope ProductPanel MixedInput
variable {I F : Type} [Fintype I] [DecidableEq I]
  {K : F → Type} [∀ f, Fintype (K f)] [∀ f, DecidableEq (K f)]
  {J : ∀ f, K f → Type} [∀ f k, Fintype (J f k)] {d R : ℕ}
  (P : ∀ f, MixedInput I (K f) (J f) d) (O : MeanOracle R) (io : Order I)
  (ko : ∀ f, Order (K f)) (js : ∀ f k, Order (J f k)) (D U : ∀ f, K f → ℕ)
  (po : ∀ f, Order (K f → Bool)) {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (q : ℕ)

/-- Every family has its own simultaneous-read promise and certificate.
    In particular the masks of two different families may coincide. -/
structure ValidAt (q R : ℕ) : Prop where
  clears : ∀ f, (P f).ClearsAt (D f)
  range : ∀ f, (P f).RangeAt (ko f) (D f) (U f)
  read : ∀ f, (P f).ReadAt (ko f) (D f) (U f) q R

noncomputable def estimate {τ : ℚ} (ht : 0 < τ) :
    Families.Estimator I (fun _ => Bool) (fun f => K f → Bool) := fun s x f o =>
  eventFrequency ((P f).batchAt io (ko f) (js f) (D f) (U f) O (pinP_bounds hp s x) q ht).val.2
    fun y => decide ((P f).answer y = o)

theorem valid (v : ValidAt P ko D U q R) {τ : ℚ} (ht : 0 < τ) (one : τ ≤ 1) :
    Families.Valid (bitLaw p) (fun f => (P f).answer) (estimate P O io ko js D U hp q ht) τ := by
  intro s x _
  refine ⟨fun f o => ?_, fun f S => ?_⟩
  · unfold estimate eventFrequency
    exact sum_nonneg fun j _ => by split_ifs <;> positivity
  · let out := (P f).batchAt io (ko f) (js f) (D f) (U f) O (pinP_bounds hp s x) q ht
    have sum : ∑ o ∈ S, estimate P O io ko js D U hp q ht s x f o =
        eventFrequency out.val.2 fun y => decide ((P f).answer y ∈ S) :=
      Families.frequency_sum _ ((P f).answer) S
    rw [sum,pin_bitLaw]
    have run := (P f).batchAt_spec io (ko f) (js f) (D f) (U f) O (pinP_bounds hp s x)
      q ht (v.clears f) (v.range f) (v.read f) one
    exact (run.2.2 fun o => decide (o ∈ S)).trans (by linarith)

/-- A fresh projection from the stored widths for the `testedPrecision`
    list costs k successive-update lookups of length k on every call.
    The separate sampler accesses are already paid by `widthReads`. -/
def invoke {τ : ℚ} (ht : 0 < τ) (s : Finset I) (x : Bits I) (f : F)
    (z : Prepared I (K f) ((P f).Mk (ko f))) :=
  afterRead ((ko f).items.length^2) (ctableFrom P O io ko js po hp q ht s x f z)

def call {τ : ℚ} (ht : 0 < τ) (s : Finset I) (x : Bits I) (f : F) :=
  invoke P O io ko js po hp q ht s x f ((P f).expectedAt (ko f) (D f) (U f) q)

theorem call_val (v : ValidAt P ko D U q R) {τ : ℚ} (ht : 0 < τ) (s : Finset I) (x : Bits I) (f : F) :
    (call P O io ko js D U po hp q ht s x f).val = estimate P O io ko js D U hp q ht s x f := by
  unfold call invoke afterRead
  dsimp only
  unfold ctableFrom
  rw [bind_val, runAt_val]
  simp only [bind_val, cmapM_val, Families.cfillD_val, csumN_val, pure_val, cdiv_val, List.map_map,
    Function.comp_def, readAnswersAt _ _ _ _ _ (v.clears f)]
  funext o
  exact Families.pattern_read _ ((P f).answer) _ o (fun _ => rfl)

abbrev price (O : MeanOracle R) (d q : ℕ) := 10*(mixedExpo O + 1002)*2^max d q

private lemma transportLength {n x y a : ℕ} (len : n ≤ x^a) (same : x = y) : n ≤ y^a :=
  len.trans (Nat.pow_le_pow_left same.le _)

private lemma aggregate {x a b i j : ℕ} (cost : a ≤ x^i+x^j) (fee : b ≤ x^2)
    (big : 2 ≤ x) (hi : 1 ≤ i) (hj : 1 ≤ j) : b+a ≤ x^(i+(2+j)) := by
  refine (Nat.add_le_add fee cost).trans ?_
  rw [Nat.add_left_comm]
  exact (Nat.add_le_add_left (pow_add_pow_le big (by decide : 1 ≤ 2) hj) _).trans
    (pow_add_pow_le big hi (by omega))

private lemma measured_histogram {A B : Type} [Fintype B] [DecidableEq B]
    (order : Order (B → Bool)) {n X : ℕ} (ys : Fin n → A) (eval : A → Counted (B → Bool))
    (two : 2 ≤ X) (keys : Fintype.card B ≤ X) (patterns : order.items.length ≤ X)
    (len : n ≤ X^266) (fee : ∀ y, (eval y).cost ≤ cansB X) :
    let rows := cmapM (fun j => eval (ys j)) (List.finRange n)
    n*n + (rows.cost + (Families.cfillD (Q:=fun _ : B → Bool => ℚ)
      (fun o => do
        let c ← csumN (fun a => do
          tick (Families.patternReads 0 (Fintype.card B))
          pure (if a = o then 1 else 0)) rows.val
        cdiv (c : ℚ) (n : ℚ)) (fun _ => 0) order.items).cost) ≤ X^1000 := by
  intro rows
  have read : rows.cost ≤ n*(cansB X+1) := by
    have h := cmapM_cost (fun j => eval (ys j)) (List.finRange n) (fun j _ => fee (ys j))
    rw [List.length_finRange] at h
    exact h
  have size : rows.val.length = n := by simp [rows]
  have price := (Families.cfillD_cost (Q:=fun _ : B → Bool => ℚ)
    (fun o => do
      let c ← csumN (fun a => do
        tick (Families.patternReads 0 (Fintype.card B))
        pure (if a = o then 1 else 0)) rows.val
      cdiv (c : ℚ) (n : ℚ)) (fun _ => 0) order.items
    (tally keys rows.val size)).trans (Nat.mul_le_mul_right _ patterns)
  exact (Nat.add_le_add le_rfl (Nat.add_le_add read price)).trans
    (table_arith two len le_rfl le_rfl)
theorem call_cost (v : ValidAt P ko D U q R) {ε : ℚ} (he : 0 < ε) (hr : ε ≤ 1)
    (s : Finset I) (x : Bits I) (f : F) :
    let Z := (P f).baseAt (D f) (U f) p ε q
    (call P O io ko js D U po hp q (Families.tolerance_pos (I:=I) he) s x f).cost ≤ Z^price O d q ∧
    termsAt io (ko f) (U f) (Families.tolerance_pos (I:=I) he) ≤ Z^2660 := by
  intro Z
  let τ := Families.tolerance I ε
  have ht : 0 < τ := Families.tolerance_pos he
  let X := (P f).baseAt (D f) (U f) (pinP p s x) τ q
  have pin : X ≤ Z^10 := (P f).pinAt_size (D f) (U f) q he s x
  have paid : (P f).PaidAt (D f) (U f) q X := (P f).paidAt _ _ (by
    unfold X baseAt sizeAt mixedSize sourceSize; omega)
  have two := (P f).nL_two paid.raw
  let ys := (P f).batchAt io (ko f) (js f) (D f) (U f) O (pinP_bounds hp s x) q ht
  let z := (P f).expectedAt (ko f) (D f) (U f) q
  let eval := (P f).cansFrom (ko f) (js f) z
  obtain ⟨work, len⟩ := (P f).batchAt_cost io (ko f) (js f) (D f) (U f) O (pinP_bounds hp s x)
    q ht (v.read f) ((Families.tolerance_le he).trans hr)
  have run := (Nat.le_add_left _ _).trans (((P f).runAt_cost io (ko f) (js f) (D f) (U f) O
    (pinP_bounds hp s x) q ht).le.trans work)
  have patterns : (po f).items.length ≤ X := by
    rw [Order.length]
    exact (panel_parameters (bitsAt (U f))).1.trans (Nat.le_add_left _ _)
  have table := measured_histogram (po f) ys.val.2 eval two ((P f).nL_card_K paid.raw) patterns
    (transportLength (y:=X) len rfl) (paid.answersCost io (ko f) (js f) (v.range f))
  have bound : (ctableFrom P O io ko js po hp q ht s x f z).cost ≤ X^(mixedExpo O*2^max d q)+X^1000 := by
    unfold z ctableFrom
    rw [bind_cost,runAt_val]
    simp only [bind_cost,tick_cost]
    exact Nat.add_le_add run table
  have pos : 1 ≤ 2^max d q := Nat.one_le_two_pow
  have exp : 1 ≤ mixedExpo O*2^max d q := Nat.mul_pos (by unfold mixedExpo; omega) pos
  refine ⟨?_, liftPower len pin (by decide)⟩
  have kk := Nat.pow_le_pow_left ((ko f).unique.length_le_card.trans ((P f).nL_card_K paid.raw)) 2
  have total := aggregate bound kk two exp (by decide)
  refine total.trans ?_
  rw [price,Nat.mul_assoc 10, pow_mul]
  exact (Nat.pow_le_pow_right (by omega : 0 < X)
    ((Nat.add_le_add_left (Nat.le_mul_of_pos_right 1002 pos) _).trans_eq (add_mul _ _ _).symm)).trans
    (Nat.pow_le_pow_left pin _)

end ThresholdCounting.Mixed.CertifiedFamilies
