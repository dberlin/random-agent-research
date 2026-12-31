module
public import BinarySketch
public import MonoTheorem1
public import MixedLabelRead

@[expose] public section
namespace ThresholdCounting.BinaryPowers.Basis
open Counted ProductPanel Sketch MonoSketch Mixed.LabelTape

variable {n d : ℕ} (c : Cube) (P : List (Monomial (Fin n))) (θ : ℚ)

/-- The parser traverses only digits already charged in the input length. -/
theorem digits_le : digits P ≤ mA0 P := by
  let cells (m : Monomial (Fin n)) := 1 + m.powerSize + scalarBits m.coeff
  have eq : mA0 P = (P.map cells).sum := by
    unfold mA0
    rw [← List.sum_ofFn]
    change (List.ofFn (cells ∘ P.get)).sum = _
    rw [← List.map_ofFn,List.ofFn_get]
  rw [eq,digits]
  refine List.sum_map_mono _ _ _ fun m _ => ?_
  have h : size m.powers ≤ m.powerSize := by
    unfold size Monomial.powerSize
    exact List.sum_map_mono _ _ _ fun p _ => by omega
  unfold cells
  omega

private lemma single_size :
    monoInputSize (ordFin n) Mixed.ordUnit (fun _ => ordFin P.length)
      (fun _ => P.get) (fun _ => θ) 0 ≤ mL P θ ^ 3 := by
  have eq := Order.sum_eq (ordFin P.length)
    (fun j => 1 + (P.get j).powerSize + scalarBits (P.get j).coeff)
  have len : (ordFin n).items.length = n := by rw [Order.length,Fintype.card_fin]
  have zero : scalarBits 0 = 2 := by norm_num [scalarBits]
  have L : 2 ≤ mL P θ := by unfold mL; omega
  have first : monoInputSize (ordFin n) Mixed.ordUnit (fun _ => ordFin P.length)
      (fun _ => P.get) (fun _ => θ) 0 ≤ mL P θ + 4 := by
    simp only [monoInputSize,Mixed.ordUnit,List.length_cons,List.length_nil,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,eq,len,zero]
    unfold mL mA0
    omega
  exact first.trans (by
    have : Fact (2 ≤ mL P θ) := ⟨L⟩
    have : Fact (1 ≤ 1) := ⟨le_rfl⟩
    have : Pw (mL P θ) 1 (mL P θ) 1 0 := ⟨by simp⟩
    exact Pw.bound1 (mL P θ) _ L (by decide))

private lemma compare_price {S V : ℕ} (big : 2 ≤ S) (hv : V ≤ S) :
    CFrac.mcmpB V (monoCq S) S ≤ S^32 := by
  have : Fact (2 ≤ S) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw S 1 S 1 0 := ⟨by simp⟩
  have : Pw S 1 V 1 0 := ⟨by simpa using hv⟩
  have : Pw S 1 (monoCq S) 12 0 := ⟨by simpa using monoCq_le S big⟩
  exact Pw.bound1 S _ big (by decide)

variable (hd : ∀ m ∈ P, (m.support c).card ≤ d)

/-- One rational comparison on the restored word, reading the original
binary powers. No sampling accuracy or new probability law is needed. -/
def evaluate (x : Fin n → Bool) : Counted Bool :=
  (monoG c (ordFin n) Mixed.ordUnit (fun _ => ordFin P.length) (fun _ => P.get)
    (fun _ j => hd _ (P.get_mem j)) (fun _ => θ) 0).ccompare (fun _ => ordFin P.length) x ()

theorem evaluate_val (x : Fin n → Bool) :
    (evaluate c P θ hd x).val = decide (θ ≤ Sketch.score c P x) := by
  simp only [evaluate,CFrac.ccompare_val,monoG_frac,comparisons,encodeMonomials,
    Monomial.fraction_value,Sketch.score]
  exact decide_eq_decide.mpr Iff.rfl

theorem evaluate_cost (x : Fin n → Bool) : (evaluate c P θ hd x).cost ≤ mL P θ ^ 96 := by
  let io := ordFin n
  let js := fun _ : Unit => ordFin P.length
  let f := fun _ : Unit => P.get
  let a := fun _ : Unit => θ
  have cost := (monoG c io Mixed.ordUnit js f (d:=d) (fun _ j => hd _ (P.get_mem j)) a 0).ccompare_cost js
    (mis_js io Mixed.ordUnit js f a 0) x ()
  have price := compare_price (mis_two io Mixed.ordUnit js f a 0) (mis_bits io Mixed.ordUnit js f a 0)
  exact (cost.trans price).trans ((Nat.pow_le_pow_left (single_size P θ) 32).trans_eq (by rw [← pow_mul]))

/-- Decode from the printed query labels and their answer bits, never the
original argument. The comparison uses weak inequality, including ties. -/
def answer (rows : List Record) (bits : List Bool) : Counted Bool := do
  let x ← readWord n rows bits
  evaluate c P θ hd x

theorem answer_val (rows : List (Row n)) (red : Reduced rows)
    (ker : ∀ z, Ker rows z → ∀ x, signOf c P θ (sh x z) = signOf c P θ x)
    (x : Fin n → Bool) :
    (answer c P θ hd (rows.map encode) (replies (rows.map encode) x)).val =
      decide (θ ≤ Sketch.score c P x) := by
  rw [answer,bind_val,readWord_val,restore_replies,evaluate_val]
  have ok := Sketch.decode (signOf c P θ) red ker x
  apply decide_eq_decide.mpr
  unfold signOf at ok
  split_ifs at ok
  · exact iff_of_true (by assumption) (by assumption)
  · norm_num at ok
  · norm_num at ok
  · exact iff_of_false (by assumption) (by assumption)

private lemma read_price {X : ℕ} (big : 2 ≤ X) (hn : n ≤ X) :
    n*((n+1)*(2*n+4)+1) ≤ X^16 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 n 1 0 := ⟨by simpa using hn⟩
  exact Pw.bound1 X _ big (by decide)

theorem answer_cost (rows : List Record) (bits : List Bool) (h : rows.length ≤ n) :
    (answer c P θ hd rows bits).cost ≤ mL P θ ^ 112 := by
  have big : 2 ≤ mL P θ := by unfold mL; omega
  have hn : n ≤ mL P θ := by unfold mL; omega
  rw [answer,bind_cost]
  exact (Nat.add_le_add ((readWord_cost rows bits h).trans (read_price big hn))
    (evaluate_cost c P θ hd _)).trans (Mixed.pow_add_pow_le big (by decide) (by decide))

end ThresholdCounting.BinaryPowers.Basis
