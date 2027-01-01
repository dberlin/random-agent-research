module

public import PromiseQuotientTensor
public import PromisePriceAccounting

@[expose] public section
noncomputable section
namespace PartialComposition.PriceQuotient
open Finset ProductLaw BinExtraction PriceDensity Spectral Round
open scoped Classical
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {f : Promise (Cube I)} {D L j t : ℕ} {w : I → ℕ} {S : Finset ℕ}

structure Accurate (g : ∀ i, Promise (Cube (J i))) (L t : ℕ) (A : Kernel J) : Prop where
  floor : ∀ p, Deg (blocks J).coord L p → (∀ x, |p x| ≤ 2) → ∀ z a b,
    (∀ x, complete g x z → a ≤ sgn b * p x) → a - 2*toll t ≤ sgn b * act A p z

lemma Accurate.cap {A : Kernel J} (h : Accurate g L t A) {p : Blocks J → ℝ} {a : ℝ}
    (d : Deg (blocks J).coord L p) (b : ∀ x, |p x| ≤ a) (le : a ≤ 2) (z : Cube I) :
    |act A p z| ≤ a+2*toll t := by
  have l := h.floor p d (fun x => (b x).trans le) z (-a) true
    (fun x _ => by simpa [sgn] using (abs_le.mp (b x)).1)
  have u := h.floor p d (fun x => (b x).trans le) z (-a) false
    (fun x _ => by simpa [sgn] using neg_le_neg (abs_le.mp (b x)).2)
  norm_num [sgn] at l u
  rw [abs_le]; constructor <;> linarith

omit [∀ i, Fintype (J i)] in
lemma amplified {p : Blocks J → ℝ} (h : Approx (blocks J) (composition f g) D p (1/3)) :
    Approx (blocks J) (composition f g) (3^6*D) (fun x => iter 6 (p x)) (3/4) := by
  refine ⟨iter_deg h.1 6,fun x => preserves (h.2.1 x) _,?_⟩
  intro x b eq
  let u := sgn b*p x
  have low : 1/3 ≤ u := h.2.2 x b eq
  have hi : u ≤ 1 := (le_abs_self _).trans (by unfold u; rw [abs_mul,abs_sgn,one_mul]; exact h.2.1 x)
  have nn : 0 ≤ u := by linarith
  have h1 := bounded nn hi 6
  have lim := convergence nn hi 6
  have boost : 3/4 ≤ iter 6 u := by
    nlinarith [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr h1.2),
      mul_nonneg (sub_nonneg.mpr low) (nn.trans h1.1)]
  unfold u at boost
  cases b <;> simpa only [sgn,Bool.false_eq_true,ite_false,ite_true,neg_one_mul,one_mul,Round.odd] using boost

/-- The witness may be supported on any subpromise. -/
structure Witness (f : Promise (Cube I)) (φ : Cube I → ℝ) : Prop where
  mass : ∑ z, |φ z| = 1
  legal : ∀ z, φ z ≠ 0 → ∃ b, f z = some b
  corr : 1/2 < ∑ z, φ z*label f z

lemma Witness.pairing {φ a : Cube I → ℝ} (h : Witness f φ)
    (cap : ∀ z, |a z| ≤ 1+4/31) (hit : ∀ z b, f z = some b → 3/4-4/31 ≤ sgn b*a z) :
    (∑ z, φ z * a z) ≠ 0 := by
  have diff (z) : φ z * label f z - φ z * a z ≤ (1/2)*|φ z| := by
    by_cases e : φ z = 0
    · simp [e]
    obtain ⟨b,hb⟩ := h.legal z e
    have bounds := abs_le.mp (cap z)
    have low := hit z b hb
    have test : |label f z-a z| ≤ 1/2 := by
      rw [label,hb,Option.elim_some,abs_le]
      cases b <;> norm_num [sgn] at low ⊢ <;> constructor <;> linarith
    rw [← mul_sub,mul_comm (1/2:ℝ)]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left test (abs_nonneg _))
  have e := sum_le_sum (s:=univ) (fun z _ => diff z)
  rw [sum_sub_distrib,← mul_sum,h.mass,mul_one] at e
  exact ne_of_gt (by linarith only [h.corr,e])

abbrev binInner (g : ∀ i, Promise (Cube (J i))) (D : ℕ) (w : I → ℕ) (j : ℕ) (i : Band D w j) := g i.val

def remaining (g : ∀ i, Promise (Cube (J i))) (D : ℕ) (w : I → ℕ) (S : Finset ℕ) (z : Cube I) (x : Blocks J) :=
  ∀ i, bucket D (w i) ∉ S → g i (x i) = some (z i)

omit [Fintype I] [∀ i, Fintype (J i)] in
lemma plug_remaining {z : Cube I} {x : Blocks J} (out : remaining g D w (insert j S) z x)
    {y : Blocks (Group J D w j)}
    (inside : complete (binInner g D w j) y (restrictSigns z)) : remaining g D w S z (plug x y) := by
  intro i hi
  by_cases fit : bucket D (w i) = j
  · simpa only [plug,dite_eq_left fit] using! inside ⟨i,fit⟩
  have miss : bucket D (w i) ∉ insert j S := by simp [fit,hi]
  simpa only [plug,dite_eq_right fit] using out i miss

structure State (law : Rule D w) (L : ℕ) (g : ∀ i, Promise (Cube (J i))) (f : Promise (Cube I))
    (S : Finset ℕ) (p : Cube I → Blocks J → ℝ) : Prop where
  exp : Expansion law J L S p
  cap : ∀ z x, |p z x| ≤ 1 + 2*noise D S
  valid : ∀ z b, f z = some b → ∀ x, remaining g D w S z x → 3/4-2*noise D S ≤ sgn b*p z x

/- The physical cap L can exceed the degree D used to define the bins
because the input was amplified before the transfer. -/
omit [Fintype I] [∀ i, Fintype (J i)] in
lemma plug_raw {p : Blocks J → ℝ} (h : Deg (blocks J).coord L p) (x : Blocks J) :
    Deg (blocks (Group J D w j)).coord L (fun y => p (plug x y)) := by
  have spec {d} {v : Blocks J → Blocks (Group J D w j) → ℝ}
      (a : Split (blocks J).coord (blocks (Group J D w j)).coord d v) :
      Deg (blocks (Group J D w j)).coord d (v x) := by
    induction a with
    | term _ b joint => exact (b.mono (by omega)).smul _
    | add _ _ left right => exact left.add right
  exact spec (split_plug h)

variable {law : Rule D w}

lemma State.next {p} (h : State law L g f S p) (inside : S ⊆ range (topBin D+1)) (fresh : j ∉ S)
    {A : Kernel (Group J D w j)} (safe : Accurate (binInner g D w j) L (topBin D-j) A)
    (cost : Supports law L j A) : State law L g f (insert j S) (process A p) := by
  have near : 1 + 2*noise D S ≤ 2 := by linarith only [noise_bound S inside]
  have update : 2*noise D (insert j S) = 2*noise D S + 2*toll (topBin D-j) := by
    rw [noise,noise,sum_insert fresh,add_comm,mul_add]
  refine ⟨h.exp.advance cost fresh,?_,?_⟩
  · intro z x
    rw [update,← add_assoc]
    exact safe.cap (plug_raw (D:=D) (w:=w) (j:=j) (h.exp.raw z) x) (fun _ => h.cap z _) near (restrictSigns z)
  intro z b hb x hx
  rw [update,← sub_sub]
  exact safe.floor _ (plug_raw (D:=D) (w:=w) (j:=j) (h.exp.raw z) x) (fun _ => (h.cap z _).trans near) _ _ b
    (fun _ hy => h.valid z b hb _ (plug_remaining hx hy))

/-- A single tensor path pays the joint physical budget and contributes
nontrivially against the signed law. -/
theorem select_path {φ : Cube I → ℝ} (test : Witness f φ)
    {p : Blocks J → ℝ} (h : Approx (blocks J) (composition f g) L p (3/4))
    (cover : ∀ i, bucket D (w i) ∈ S) (sub : S ⊆ range (topBin D+1))
    (kernel : ∀ j ∈ S, ∃ A : Kernel (Group J D w j),
      Accurate (binInner g D w j) L (topBin D-j) A ∧ Supports law L j A) :
    ∃ T : Patterns D w, ∃ u : ℕ → ℕ, (∀ i ∈ S, law i (u i) (T i)) ∧
      (∑ i ∈ S, u i) ≤ L ∧ (∑ z, φ z * wave S T z) ≠ 0 := by
  have all (U : Finset ℕ) (hu : U ⊆ S) : ∃ a, State law L g f U a := by
    induction U using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => p,?_,?_,?_⟩
      · simpa only [wave,prod_empty,one_mul] using (Expansion.term (law:=law)
          (fun _ => ∅) (fun _ => 0) (fun _ h => (notMem_empty _ h).elim)
          (show (∑ _i ∈ (∅ : Finset ℕ), 0) + L ≤ L by simp) h.1)
      · intro _ x; simpa [noise] using h.2.1 x
      intro z b hz x hx
      have e : complete g x z := fun i => hx i (notMem_empty _)
      simpa [noise] using h.2.2 x b ((complete_value f e).trans hz)
    | @insert j V fresh ih =>
      obtain ⟨hj,hv⟩ := insert_subset_iff.mp hu
      obtain ⟨a,r⟩ := ih hv
      obtain ⟨A,safe,ok⟩ := kernel j hj
      exact ⟨_,r.next (hv.trans sub) fresh safe ok⟩
  obtain ⟨a,state⟩ := all S (Subset.refl _)
  let x : Blocks J := fun _ _ => true
  have b := noise_bound S sub
  have valid (z : Cube I) : remaining g D w S z x := fun i no => (no (cover i)).elim
  exact state.exp.contributes (x:=x) (test.pairing (a:=fun z => a z x)
    (fun z => (state.cap z x).trans (by linarith only [b]))
    (fun z a hz => le_trans (by linarith only [b]) (state.valid z a hz x (valid z))))

end PartialComposition.PriceQuotient
