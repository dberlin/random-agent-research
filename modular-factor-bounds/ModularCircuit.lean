import CubeDegree
import Mathlib.Data.Nat.Log

/-! Nonuniform circuits. A layer adjoins gate values to the set of available
values. Identical gate values may be shared; fan-in, repeated or complemented
wires, and output taps are unrestricted. The budget is cumulative, not per layer.
AND is written by complementing both the inputs and output of OR. -/
namespace ModularFactorBounds
open Finset
noncomputable section
open scoped Classical

variable {p n m d S : ℕ} {X I A : Type} {v : I → X → Bool}

def anyBit [Fintype A] (a : A → Bool) : Bool := decide (∃ i, a i = true)

theorem BDeg.neZero [Fact p.Prime] {f : X → ZMod p} (hf : Deg p v d f) :
    BDeg p v ((p-1)*d) (fun x => decide (f x ≠ 0)) := by
  have h (x) : bit (decide (f x ≠ 0)) = f x ^ (p-1) := by
    by_cases he : f x = 0
    · have hp := (Fact.out : p.Prime).one_lt
      simp [bit, he, zero_pow (show p-1 ≠ 0 by omega)]
    · simp [bit, he, ZMod.pow_card_sub_one_eq_one he]
  simpa only [BDeg, h] using hf.pow (p-1)

private theorem half_form [Fact p.Prime] [Fintype A] {a : A → X → Bool}
    (ha : ∀ i, BDeg p v d (a i)) (T : Finset X)
    (ht : ∀ x ∈ T, ∃ i, a i x = true) :
    ∃ b : X → Bool, BDeg p v ((p-1)*d) b ∧ (∀ x, b x = true → ∃ i, a i x = true) ∧
      2 * (T.filter (fun x => b x = false)).card ≤ T.card := by
  let F (c : A → ZMod p) (x : X) := ∑ i, c i * (bit (a i x) : ZMod p)
  have hdeg (c) : Deg p v d (F c) := by
    refine Deg.sum (s := univ) (a := fun i x => c i * bit (a i x)) ?_
    intro i _; simpa using (Deg.const (c i)).mul (ha i)
  let z (x : X) (c) : ℕ := if F c x = 0 then 1 else 0
  have hsum (x) (hx : x ∈ T) : 2 * ∑ c, z x c ≤ ∑ _ : A → ZMod p, (1 : ℕ) := by
    obtain ⟨i,hi⟩ := ht _ hx
    let u : A → ZMod p := fun j => if i = j then 1 else 0
    have shift (c) : F (c+u) x = F c x + 1 := by
      simp only [F, Pi.add_apply, add_mul, sum_add_distrib, u, ite_mul, one_mul, zero_mul]
      simp [hi, bit]
    rw [two_mul]
    conv_lhs => rhs; rw [← Equiv.sum_comp (Equiv.addRight u) (z x)]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro c _
    change z x c + z x (c+u) ≤ 1
    by_cases h : F c x = 0
    · simp [z, shift, h]
    · simp [z, h]; split <;> decide
  have H : ∑ c, 2 * (∑ x ∈ T, z x c) ≤ ∑ _ : A → ZMod p, T.card := by
    rw [← mul_sum, sum_comm, mul_sum]
    simpa [mul_comm] using sum_le_sum hsum
  obtain ⟨c,_,hc⟩ := exists_le_of_sum_le univ_nonempty H
  refine ⟨_, BDeg.neZero (hdeg c), ?_, ?_⟩
  · intro x hx; by_contra he; push Not at he
    have : F c x = 0 := sum_eq_zero fun i _ => by simp [bit, he i]
    simp [this] at hx
  · simpa [z, sum_boole] using hc

/-- One-sided Razborov approximation, derandomized for any prescribed sample. -/
theorem approximate_or [Fact p.Prime] [Fintype A] {a : A → X → Bool}
    (ha : ∀ i, BDeg p v d (a i)) (T : Finset X) (h : ℕ) :
    ∃ b : X → Bool, BDeg p v (h*((p-1)*d)) b ∧ (∀ x, b x = true → ∃ i, a i x = true) ∧
      2^h * (T.filter (fun x => b x ≠ anyBit (fun i => a i x))).card ≤ T.card := by
  induction h with
  | zero => exact ⟨fun _ => false, Deg.c _, by simp, by rw [pow_zero, one_mul]; apply card_filter_le⟩
  | succ h ih =>
    obtain ⟨b,hb,hb',herr⟩ := ih
    let E := T.filter (fun x => b x ≠ anyBit (fun i => a i x))
    have missed (x) (hx : x ∈ E) : ∃ i, a i x = true := by
      by_contra hn
      have hbf : b x = false := Bool.eq_false_iff.mpr fun hx => hn (hb' x hx)
      exact (mem_filter.mp hx).2 (by simp [hbf, anyBit, hn])
    obtain ⟨c,hc,hc',he⟩ := half_form ha E missed
    refine ⟨fun x => b x || c x, ?_, ?_, ?_⟩
    · have eq (x) : (bit (b x || c x) : ZMod p) = 1 - bit (!(b x))*bit (!(c x)) := by
        cases b x <;> cases c x <;> simp [bit]
      simp only [BDeg, eq, Nat.succ_mul h]
      exact (Deg.c _).sub ((BDeg.not hb).mul (BDeg.not hc))
    · intro x hx; exact (Bool.or_eq_true_iff.mp hx).elim (hb' x) (hc' x)
    · rw [pow_succ, mul_assoc]
      refine le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left 2 (card_le_card ?_)) he)) herr
      intro x hx
      obtain ⟨ht, hne⟩ := mem_filter.mp hx
      have hcf : c x = false := Bool.eq_false_iff.mpr fun h => hne (by simp [h, anyBit, hc' x h])
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht,by simpa [hcf] using hne⟩,hcf⟩

abbrev Signal := ℕ → Bool

/-- Free literals and gate taps, including complemented taps. -/
inductive Wire (n : ℕ) (G : Finset Signal) : Signal → Prop
  | const (b : Bool) : Wire n G (fun _ => b)
  | input (i : Fin n) : Wire n G (digits i)
  | tap {f : Signal} : f ∈ G → Wire n G f
  | inv {f : Signal} : Wire n G f → Wire n G (fun x => !(f x))

/-- A MOD gate tests whether the sum vanishes, also when wires are repeated. -/
def gate (p : ℕ) (modular : Bool) {l : ℕ} (a : Fin l → Bool) : Bool :=
  if modular then decide ((∑ i, bit (a i) : ZMod p) = 0) else anyBit a

inductive Network (p n S : ℕ) : ℕ → Finset Signal → Prop
  | base : Network p n S 0 ∅
  | layer {d : ℕ} {F G : Finset Signal} (prev : Network p n S d F) (size : (F ∪ G).card ≤ S)
      (nodes : ∀ f ∈ G, ∃ (l : ℕ) (kind : Bool) (a : Fin l → Signal),
        (∀ i, Wire n F (a i)) ∧ f = fun x => gate p kind fun i => a i x) :
      Network p n S (d+1) (F ∪ G)

/-- A common network with arbitrary output taps. -/
def Circuit (p n S d : ℕ) (out : A → Signal) : Prop :=
  ∃ G, Network p n S d G ∧ ∀ i, Wire n G (out i)

private theorem Network.card {G} (h : Network p n S d G) : G.card ≤ S := by
  cases h with
  | base => simp
  | layer _ hs _ => exact hs

private theorem gate_approx [Fact p.Prime] {l : ℕ} (kind : Bool) {a : Fin l → X → Bool}
    (ha : ∀ i, BDeg p v d (a i)) (T : Finset X) (H : ℕ) :
    ∃ b : X → Bool, BDeg p v (p*(H+1)*d) b ∧
      2^(H+1)*(T.filter (fun x => b x ≠ gate p kind (fun i => a i x))).card ≤ T.card := by
  cases kind with
  | false =>
    obtain ⟨b,hb,_,he⟩ := approximate_or ha T (H+1)
    exact ⟨b,hb.mono (by rw [← mul_assoc, mul_comm (H+1)]; gcongr; omega),he⟩
  | true =>
    have hs := Deg.sum (a := fun i x => (bit (a i x) : ZMod p)) (s := univ) (fun i _ => ha i)
    have hb := BDeg.not (BDeg.neZero hs)
    refine ⟨_,hb.mono (Nat.mul_le_mul_right _ ((Nat.sub_le p _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos H)))),?_⟩
    simp [gate]

def prec (S : ℕ) := Nat.log 2 (S+2) + 2

def degreeBound (p S : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d+1, H => p*(H+1) * (p*(H+1+d*prec S))^d

private theorem degree_pos [Fact p.Prime] (S d H : ℕ) : 0 < degreeBound p S d H := by
  have := (Fact.out : p.Prime).pos
  cases d <;> simp only [degreeBound] <;> positivity

private theorem degree_step [Fact p.Prime] (S d H : ℕ) :
    p*(H+1)*degreeBound p S d (H+prec S) ≤ degreeBound p S (d+1) H := by
  rw [degreeBound]
  apply Nat.mul_le_mul_left
  cases d with
  | zero => simp [degreeBound]
  | succ r =>
    rw [degreeBound, Nat.succ_mul r, pow_succ']
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _)

private def Approx (p n D H : ℕ) (T : Finset ℕ) (f : Signal) :=
  ∃ b : Signal, BDeg p (@digits n) D b ∧ 2^H*(T.filter (fun x => b x ≠ f x)).card ≤ T.card

private theorem Wire.approx {G f} {D H : ℕ} {T : Finset ℕ} (hf : Wire n G f) (hd : 0 < D)
    (ha : ∀ g ∈ G, Approx p n D H T g) : Approx p n D H T f := by
  induction hf with
  | const b => exact ⟨_,Deg.c (bit b),by simp⟩
  | input i => exact ⟨_,(Deg.var i).mono hd,by simp⟩
  | tap h => exact ha _ h
  | inv _ ih =>
    obtain ⟨b,hb,he⟩ := ih
    exact ⟨_,BDeg.not hb,by simpa using he⟩

private theorem approx_nodes [Fact p.Prime] {G} (net : Network p n S d G) (T : Finset ℕ) (H : ℕ) :
    ∀ f ∈ G, Approx p n (degreeBound p S d H) H T f := by
  induction net generalizing H with
  | base => simp
  | @layer d F G prev size nodes ih =>
    let D := degreeBound p S d (H+prec S)
    have hd := degree_step (p := p) S d H
    have hp := (Fact.out : p.Prime).pos
    have hd' : D ≤ degreeBound p S (d+1) H :=
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < p*(H+1))).trans hd
    specialize ih (H+prec S)
    intro f hf
    rcases mem_union.mp hf with hf | hf
    · obtain ⟨b,hb,he⟩ := ih f hf
      exact ⟨b,hb.mono hd',le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))) he⟩
    obtain ⟨l,kind,a,hw,rfl⟩ := nodes f hf
    choose b hb he using fun i : ↥F => ih _ i.property
    let E := univ.biUnion fun i : ↥F => T.filter (fun x => b i x ≠ i.val x)
    have hE : 2^(H+1)*E.card ≤ T.card := by
      have hS : F.card ≤ 2^(Nat.log 2 (S+2)+1) := prev.card.trans
        ((Nat.le_add_right S 2).trans (Nat.lt_pow_succ_log_self (by decide) _).le)
      have h1 : 2^(H+prec S)*E.card ≤ F.card*T.card := by
        refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
        rw [mul_sum]; simpa using sum_le_sum (s := univ) (fun i _ => he i)
      have h2 := h1.trans (Nat.mul_le_mul_right _ hS)
      rw [show H+prec S = (Nat.log 2 (S+2)+1)+(H+1) by unfold prec; omega, pow_add, mul_assoc] at h2
      exact Nat.le_of_mul_le_mul_left h2 (by positivity)
    have repl (g) (hg : Wire n F g) : ∃ z : Signal, BDeg p (@digits n) D z ∧
        ∀ x ∈ T, x ∉ E → z x = g x := by
      induction hg with
      | const c => exact ⟨_,Deg.c (bit c),by simp⟩
      | input i => exact ⟨_,(Deg.var i).mono (degree_pos ..),by simp⟩
      | tap h =>
        refine ⟨_,hb ⟨_,h⟩,fun x hx hn => ?_⟩
        by_contra hne
        exact hn (mem_biUnion.mpr ⟨⟨_,h⟩,mem_univ _,mem_filter.mpr ⟨hx,hne⟩⟩)
      | inv _ ihg =>
        obtain ⟨z,hz,heq⟩ := ihg
        exact ⟨_,BDeg.not hz,fun x hx hn => congrArg Bool.not (heq x hx hn)⟩
    choose z hz heq using fun i => repl _ (hw i)
    obtain ⟨u,hu,hu'⟩ := gate_approx kind hz T H
    refine ⟨u,hu.mono hd,?_⟩
    let B := T.filter fun x => u x ≠ gate p kind (fun i => z i x)
    have sub : (T.filter fun x => u x ≠ gate p kind (fun i => a i x)) ⊆ E ∪ B := by
      intro x hx
      obtain ⟨ht,hne⟩ := mem_filter.mp hx
      by_cases h : x ∈ E
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_filter.mpr ⟨ht,by simpa only [funext (fun i => heq i x ht h)] using hne⟩)
    apply le_trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le ..)))
    change 2^(H+1)*B.card ≤ T.card at hu'
    rw [pow_succ] at hu' hE
    linarith

/-- Precision is fixed at the selected output and logarithmic at strict
ancestors. The sample can consist entirely of the rare successful inputs. -/
theorem Circuit.approx [Fact p.Prime] {out : A → Signal} (hc : Circuit p n S d out)
    (T : Finset ℕ) (H : ℕ) (i : A) :
    ∃ b : Signal, BDeg p (@digits n) (degreeBound p S d H) b ∧
      2^H * (T.filter (fun x => b x ≠ out i x)).card ≤ T.card := by
  obtain ⟨G,net,w⟩ := hc
  exact (w i).approx (degree_pos ..) (approx_nodes net T H)

#print axioms Circuit.approx
end
end ModularFactorBounds
