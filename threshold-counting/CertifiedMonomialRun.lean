module
public import CertifiedMonomialScore

@[expose] public section
namespace ThresholdCounting.Certified.Succinct
open Counted Finset ProductPanel
variable {I K : Type} [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K]
  {J : K → Type} [∀ i, Fintype (J i)] {d : ℕ} {ε : ℚ}
  (c : Cube) (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
  (f : ∀ i, J i → Monomial I) (hd : ∀ i j, ((f i j).support c).card ≤ d)
  (a : K → ℚ) (D U : K → ℕ) (w : I → Bool → ℚ) (he : 0 < ε)

/-- Only the *certified* score ranges enter this product. -/
abbrev budget (ε : ℚ) := input io ko js f a D U ε + ⌈1 / ε⌉₊ + PanelCost.size (widths U)

def run := (measured c io ko js f hd a D U ε).cexecute w (fun _ => boolRoster)
  io ko (termOrder ko js) (options js) (widths U) he

omit [DecidableEq I] [Fintype I] [∀ i, Fintype (J i)] in
lemma sumWidths (ε : ℚ) : ∑ i, widths U i ≤ (input io ko js f a D U ε)^2 := by
  let L := input io ko js f a D U ε
  have upper (i : K) : widths U i ≤ L := by
    rw [widths_eq]
    exact (Nat.le_succ _).trans ((Nat.le_add_left _ _).trans (cert_le io ko js f a D U ε i))
  have hk : Fintype.card K ≤ L := ko.length.ge.trans ((mis_ko io ko js f a ε).trans
    ((Nat.le_succ _).trans (raw_le io ko js f a D U ε)))
  refine (sum_le_sum (s := univ) fun i _ => upper i).trans ?_
  rw [sum_const,card_univ,smul_eq_mul,sq]
  exact Nat.mul_le_mul_right _ hk

lemma rebase {n x y e : ℕ} (h : n ≤ x^e) (eq : x = y) : n ≤ y^e :=
  h.trans (Nat.pow_le_pow_left eq.le e)

lemma run_cost (hwt : ∀ i b, scalarBits (w i b) ≤ 3) :
    (run c io ko js f hd a D U w he).cost ≤ budget io ko js f a D U ε ^ (18620 * 2^d) ∧
    CScore.ecount io ko (widths U) he ≤ budget io ko js f a D U ε ^ 266 := by
  let L := input io ko js f a D U ε
  have raw : monoInputSize io ko js f a ε ≤ L := (Nat.le_succ _).trans (raw_le io ko js f a D U ε)
  have h := (mis_three io ko js f a ε).trans raw
  have h₂ : 2 ≤ L := (show 2 ≤ 3 by decide).trans h
  have hI := (mis_io io ko js f a ε).trans raw
  have hK := (mis_ko io ko js f a ε).trans raw
  have hjs (i : K) : ((options js) i).items.length ≤ L := by
    simp only [options,List.length_cons,List.length_map]
    exact (Nat.succ_le_succ (mis_js io ko js f a ε i)).trans (raw_le io ko js f a D U ε)
  have len := (mis_len io ko js f a ε).trans raw
  have eps := (mis_eps io ko js f a ε).trans raw
  have sum := sumWidths io ko js f a D U ε
  have value : L + L ≤ L^2 := by
    rw [← mul_two, sq]
    exact Nat.mul_le_mul_left _ h₂
  have cost := operand_le h
  refine ⟨(measured c io ko js f hd a D U ε).cexecute_cost_le w (fun _ => boolRoster) io ko
    (termOrder ko js) (options js) (widths U) he L h₂ hI hK (fun _ => h₂)
    (fun i b => (hwt i b).trans h) hjs len eps sum value cost, ?_⟩
  have count := CScore.ecount_le io ko (termOrder ko js) (widths U) he L h₂ hI hK len eps sum value cost
  exact rebase (y:=budget io ko js f a D U ε) count rfl

private lemma measured_spec {v q : ℕ} (G : CScore (fun _ : I => Bool) d (fun i => Option (J i)) v q)
    (answer : (I → Bool) → K → Bool)
    (hr : ∀ x i, |scores G.score x i| < half (widths U i))
    (eq : ∀ x, answers (scores G.score x) = answer x)
    (hw : ∀ i x, 0 ≤ w i x) (total : ∀ i, ∑ x, w i x = 1) :
    let out := G.cexecute w (fun _ => boolRoster) io ko (termOrder ko js) (options js) (widths U) he
    (∀ j, 0 < wordMass w (out.val.1 j)) ∧
    (∀ j i, out.val.2 j i = answer (out.val.1 j) i) ∧
    (∀ event : (K → Bool) → Bool,
      eventFrequency out.val.1 (event ∘ answer) ∈ Set.Icc (0 : ℚ) 1 ∧
      |eventFrequency out.val.1 (event ∘ answer) - eventMass w (event ∘ answer)| ≤ 3 * ε / 4) := by
  intro out
  obtain ⟨hv,hans⟩ := G.cexecute_val w (fun _ => boolRoster) io ko (termOrder ko js)
    (options js) (widths U) he
  obtain ⟨hpos,hacc⟩ := execute_spec w (fun _ => boolRoster) io ko (termOrder ko js)
    (widths U) he G.score hw total hr
  unfold out
  rw [hv]
  refine ⟨hpos,fun j i => (hans j i).trans (congrFun (eq _) i),?_⟩
  simpa only [eq] using hacc

lemma run_spec (h : Multiples f a D) (hu : Bounded c f a D U)
    (hw : ∀ i x, 0 ≤ w i x) (total : ∀ i, ∑ x, w i x = 1) :
    let out := run c io ko js f hd a D U w he
    0 < CScore.ecount io ko (widths U) he ∧
    (∀ j, 0 < wordMass w (out.val.1 j)) ∧
    (∀ j i, out.val.2 j i = comparisons (Monomial.value c) f a (out.val.1 j) i) ∧
    (∀ event : (K → Bool) → Bool,
      let g := event ∘ comparisons (Monomial.value c) f a
      eventFrequency out.val.1 g ∈ Set.Icc (0 : ℚ) 1 ∧
      |eventFrequency out.val.1 g - eventMass w g| ≤ 3 * ε / 4) := by
  exact ⟨count_pos (roster_pos (panelRoster ko (widths U) he)) (precision_pos _ he),
    measured_spec io ko js U w he (measured c io ko js f hd a D U ε)
      (comparisons (Monomial.value c) f a) (range c f hd a D U h hu) (correct c f hd a D h) hw total⟩

/-- Theorem 1 on a succinct monomial input (signs or bits) with supplied
    common multiples and certified ranges for the complete cleared scores. -/
theorem monomials (h : Multiples f a D) (hu : Bounded c f a D U) :
    let out := run c io ko js f hd a D U fairLaw he
    0 < CScore.ecount io ko (widths U) he ∧
    (∀ j, 0 < wordMass fairLaw (out.val.1 j)) ∧
    (∀ j i, out.val.2 j i = comparisons (Monomial.value c) f a (out.val.1 j) i) ∧
    (∀ event : (K → Bool) → Bool,
      let g := event ∘ comparisons (Monomial.value c) f a
      eventFrequency out.val.1 g ∈ Set.Icc (0 : ℚ) 1 ∧
      |eventFrequency out.val.1 g - eventMass fairLaw g| ≤ 3 * ε / 4) ∧
    out.cost ≤ budget io ko js f a D U ε ^ (18620 * 2^d) := by
  obtain ⟨pos,supp,ans,acc⟩ := run_spec c io ko js f hd a D U fairLaw he h hu
    (fun _ _ => by norm_num [fairLaw]) (fun _ => by norm_num [fairLaw])
  exact ⟨pos,supp,ans,acc,(run_cost c io ko js f hd a D U fairLaw he
    (fun i b => (scalarBits_fair i b).le)).1⟩

end ThresholdCounting.Certified.Succinct
