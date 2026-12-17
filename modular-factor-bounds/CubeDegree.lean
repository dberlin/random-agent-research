import ModularFactorBounds
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Polynomial functions on Boolean inputs. The lower bound uses counting over
finite fields in place of a dimension argument. -/
namespace ModularFactorBounds
open Finset
noncomputable section

abbrev Cube (m : ℕ) := Finset (Fin m)
def coords {m : ℕ} (i : Fin m) (x : Cube m) : Bool := decide (i ∈ x)
def digits {n : ℕ} (i : Fin n) (x : ℕ) := x.testBit i
def bit {p : ℕ} (b : Bool) : ZMod p := if b then 1 else 0

variable {X I Y J : Type} {p m d e : ℕ} {v : I → X → Bool} {f g : X → ZMod p}

/-- Degree at most `d` in the given Boolean coordinates. -/
inductive Deg (p : ℕ) (v : I → X → Bool) : ℕ → (X → ZMod p) → Prop
  | const (c : ZMod p) : Deg p v 0 (fun _ => c)
  | var (i : I) : Deg p v 1 (fun x => bit (v i x))
  | add {d : ℕ} {f g : X → ZMod p} : Deg p v d f → Deg p v d g → Deg p v d (fun x => f x + g x)
  | mul {d e : ℕ} {f g : X → ZMod p} : Deg p v d f → Deg p v e g → Deg p v (d+e) (fun x => f x * g x)
  | mono {d e : ℕ} {f : X → ZMod p} : Deg p v d f → d ≤ e → Deg p v e f

abbrev BDeg (p : ℕ) (v : I → X → Bool) (d : ℕ) (a : X → Bool) :=
  Deg p v d (fun x => bit (a x))

theorem Deg.c (a : ZMod p) : Deg p v d (fun _ => a) := (Deg.const a).mono d.zero_le

theorem Deg.sub (hf : Deg p v d f) (hg : Deg p v d g) : Deg p v d (fun x => f x - g x) := by
  simpa only [Nat.add_zero, mul_neg_one, sub_eq_add_neg] using hf.add (hg.mul (Deg.const (-1)))

theorem BDeg.not {a : X → Bool} (ha : BDeg p v d a) : BDeg p v d (fun x => !(a x)) := by
  have H (b : Bool) : bit (!b) = 1 - (bit b : ZMod p) := by cases b <;> simp [bit]
  simp only [BDeg, H]
  exact (Deg.c _).sub ha

theorem Deg.sum {A : Type} {s : Finset A} {a : A → X → ZMod p}
    (h : ∀ i ∈ s, Deg p v d (a i)) : Deg p v d (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Deg.c (v := v) (d := d) (0 : ZMod p))
  | @insert i s hi ih =>
    simp only [sum_insert hi]; exact (h _ (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem Deg.prod {A : Type} {s : Finset A} {a : A → X → ZMod p}
    (h : ∀ i ∈ s, Deg p v d (a i)) : Deg p v (s.card * d) (fun x => ∏ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact Deg.c _
  | @insert i s hi ih =>
    simp only [prod_insert hi, card_insert_of_notMem hi, Nat.succ_mul, add_comm _ d]
    exact (h _ (mem_insert_self ..)).mul (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem Deg.pow (hf : Deg p v d f) (r : ℕ) : Deg p v (r*d) (fun x => f x ^ r) := by
  induction r with
  | zero => simp only [pow_zero]; exact Deg.c _
  | succ i ih => simp only [Nat.succ_mul, pow_succ]; exact ih.mul hf

theorem Deg.comp {w : J → Y → Bool} (hf : Deg p v d f) (u : Y → X)
    (hu : ∀ i, BDeg p w 1 (fun y => v i (u y))) : Deg p w d (fun y => f (u y)) := by
  induction hf with
  | const => exact Deg.c _
  | var => exact hu _
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k
  | mono _ h k => exact k.mono h

theorem BDeg.test {A : Type} [Fintype A] {a : A → X → Bool}
    (ha : ∀ i, BDeg p v d (a i)) (accept : (A → Bool) → Bool) :
    BDeg p v (Fintype.card A * d) (fun x => accept fun i => a i x) := by
  classical
  let point (b : A → Bool) (i : A) (x : X) : ZMod p := if b i then bit (a i x) else 1 - bit (a i x)
  have h (b : A → Bool) (i : A) : Deg p v d (point b i) := by
    unfold point; split <;> [exact ha _; exact (Deg.c _).sub (ha _)]
  let s := univ.filter fun b => accept b = true
  have ans : Deg p v (Fintype.card A * d) (fun x => ∑ b ∈ s, ∏ i, point b i x) :=
    Deg.sum (a := fun b x => ∏ i, point b i x) fun b _ =>
      Deg.prod (a := point b) (s := univ) fun i _ => h b i
  convert ans using 1
  funext x
  let b := fun i => a i x
  have eq (c : A → Bool) : (∏ i, point c i x) = if c = b then (1 : ZMod p) else 0 := by
    split
    · rename_i he; subst c; apply prod_eq_one
      intro i _; by_cases hix : a i x = true <;> simp [point, b, bit, hix]
    · rename_i he; obtain ⟨i, hi⟩ := Function.ne_iff.mp he
      apply prod_eq_zero (mem_univ i)
      change c i ≠ a i x at hi
      unfold point; cases hc : c i <;> cases hx : a i x <;> simp_all only [bit, Bool.false_eq_true,
        ↓reduceIte, sub_self, ne_eq, not_true_eq_false]
  simp only [eq, sum_ite_eq', s, mem_filter, mem_univ, true_and, bit, b]

private def Local (s : Cube m) (u : Cube m → ZMod p) :=
  ∀ x y : Cube m, (∀ i ∈ s, i ∈ x ↔ i ∈ y) → u x = u y

/-- Polynomial functions are sums of juntas. -/
private theorem junta {u : Cube m → ZMod p} (hu : Deg p coords d u)
    (P : (Cube m → ZMod p) → Prop)
    (hadd : ∀ a b, P a → P b → P (fun x => a x + b x))
    (hloc : ∀ (s : Cube m) a, s.card ≤ d → Local s a → P a) : P u := by
  induction hu generalizing P with
  | const c => exact hloc ∅ _ (by simp) (fun _ _ _ => rfl)
  | var i =>
    refine hloc {i} _ (by simp) ?_
    intro x y h; simp [coords, h i (by simp)]
  | add _ _ h k => exact hadd _ _ (h P hadd hloc) (k P hadd hloc)
  | mono _ h k => exact k P hadd fun s a hs => hloc _ _ (hs.trans h)
  | @mul d e f g _ _ ih jh =>
    refine ih (fun a => P (fun x => a x * g x)) ?_ ?_
    · intro a b ha hb; simp only [add_mul]; exact hadd _ _ ha hb
    intro s a hs ha
    refine jh (fun b => P (fun x => a x * b x)) ?_ ?_
    · intro b c hb hc; simp only [mul_add]; exact hadd _ _ hb hc
    intro t b ht hb
    apply hloc (s ∪ t) _ ((card_union_le ..).trans (Nat.add_le_add hs ht))
    intro x y h
    change a x * b x = a y * b y
    rw [ha x y (fun i hi => h i (mem_union_left _ hi)), hb x y (fun i hi => h i (mem_union_right _ hi))]

private theorem alternating {u : Cube m → ZMod p} (hu : Deg p coords d u)
    (x : Cube m) (hx : d < x.card) : ∑ y ∈ x.powerset, (-1 : ZMod p)^y.card * u y = 0 := by
  refine junta hu (fun a => ∑ y ∈ x.powerset, (-1 : ZMod p)^y.card * a y = 0) ?_ ?_
  · intro a b ha hb; simp only [mul_add, sum_add_distrib, ha, hb, add_zero]
  intro s a hs ha
  obtain ⟨i,hix,his⟩ := not_subset.mp (show ¬x ⊆ s from fun h => by have := card_le_card h; omega)
  conv_lhs => arg 1; rw [← insert_erase hix]
  rw [sum_powerset_insert (notMem_erase i x), ← sum_add_distrib]
  apply sum_eq_zero
  intro y hy
  have hi : i ∉ y := fun h => notMem_erase i x ((mem_powerset.mp hy) h)
  have he : a (insert i y) = a y := ha _ _ fun j hj => by
    have : j ≠ i := by rintro rfl; contradiction
    simp [this]
  rw [he, card_insert_of_notMem hi, pow_succ]; ring

private theorem low_zero {u : Cube m → ZMod p} (hu : Deg p coords d u)
    (h : ∀ x, x.card ≤ d → u x = 0) (x : Cube m) : u x = 0 := by
  induction x using Finset.strongInductionOn with
  | _ x ih =>
    by_cases hx : x.card ≤ d
    · exact h _ hx
    have H := alternating hu x (by omega)
    rw [sum_eq_single_of_mem x (mem_powerset.mpr (Subset.refl _)) (fun y hy hne => by
      rw [ih y (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hy, hne⟩), mul_zero])] at H
    have hn : IsUnit ((-1 : ZMod p)^x.card) := (isUnit_one.neg).pow _
    exact hn.mul_right_eq_zero.mp H

private theorem high_zero {u : Cube m → ZMod p} (hu : Deg p coords d u)
    (h : ∀ x, m ≤ x.card + d → u x = 0) (x : Cube m) : u x = 0 := by
  have hc := hu.comp (w := coords) (fun y : Cube m => yᶜ) (fun i => by
    simpa [coords] using BDeg.not (a := coords i) (Deg.var (p := p) (v := coords) i))
  simpa using low_zero hc (fun y hy => h _ (by simp only [card_compl, Fintype.card_fin]; omega)) xᶜ

def ball (m d : ℕ) := univ.filter (fun x : Cube m => x.card ≤ d)
def majority {m : ℕ} (x : Cube m) : Bool := decide (m < 2*x.card)

private def evalSmall {r : ℕ} (c : ↥(ball m r) → ZMod p) (x : Cube m) : ZMod p :=
  ∑ s, if s.val ⊆ x then c s else 0

private theorem deg_eval {r : ℕ} (c : ↥(ball m r) → ZMod p) : Deg p coords r (evalSmall c) := by
  refine Deg.sum (s := univ) (a := fun s x => if s.val ⊆ x then c s else 0) ?_
  intro s _
  have eq (x : Cube m) : (if s.val ⊆ x then c s else 0) =
      (∏ i ∈ s.val, (bit (coords i x) : ZMod p)) * c s := by
    split
    · rename_i h; rw [prod_eq_one (fun i hi => by simp [coords, bit, h hi]), one_mul]
    · rename_i h; obtain ⟨i,hi,hx⟩ := not_subset.mp h
      rw [prod_eq_zero hi (by simp [coords, bit, hx]), zero_mul]
  simp only [eq]
  exact ((Deg.prod (a := fun i x => bit (coords i x)) (s := s.val) (fun i _ => Deg.var i)).mul
    (Deg.const _)).mono (by simpa using (mem_filter.mp s.property).2)

private theorem eval_inj {r : ℕ} {c b : ↥(ball m r) → ZMod p}
    (h : ∀ x, evalSmall c x = evalSmall b x) : c = b := by
  suffices ∀ x : Cube m, ∀ hx : x ∈ ball m r, c ⟨x,hx⟩ = b ⟨x,hx⟩ from funext fun s => this _ s.property
  intro x
  induction x using Finset.strongInductionOn with
  | _ x ih =>
    intro hx
    have H := sub_eq_zero.mpr (h x)
    unfold evalSmall at H
    rw [← sum_sub_distrib, sum_eq_single_of_mem (⟨x,hx⟩ : ↥(ball m r)) (mem_univ _) (fun s _ hne => by
      by_cases hs : s.val ⊆ x
      · have ht := ih _ (Finset.ssubset_iff_subset_ne.mpr ⟨hs, fun he => hne (Subtype.ext he)⟩) s.property
        simp [ht]
      · simp [hs])] at H
    simpa [sub_eq_zero] using H

private theorem ball_le_errors [Fact p.Prime] {a : Cube m → Bool} (ha : BDeg p coords d a)
    {h : ℕ} (hm : m = 2*h+1) (hd : d ≤ h) :
    (ball m (h-d)).card ≤ (univ.filter fun x => a x ≠ majority x).card := by
  let E := univ.filter fun x => a x ≠ majority x
  let F : (↥(ball m (h-d)) → ZMod p) → (↥E → ZMod p) := fun c x => evalSmall c x.val
  have inj : Function.Injective F := by
    intro c b he
    let q := fun x => evalSmall c x - evalSmall b x
    have hq : Deg p coords (h-d) q := (deg_eval c).sub (deg_eval b)
    have herr (x) (hx : a x ≠ majority x) : q x = 0 :=
      sub_eq_zero.mpr (congrFun he (⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩ : ↥E))
    apply eval_inj
    intro x
    have low := low_zero ((Deg.mul ha hq).mono (show d+(h-d) ≤ h by omega)) (by
      intro y hy
      by_cases hy' : a y = majority y
      · simp [hy', majority, bit, show ¬ m < 2*y.card by omega]
      · rw [herr _ hy', mul_zero]) x
    have high := high_zero ((Deg.mul (BDeg.not ha) hq).mono (show d+(h-d) ≤ h by omega)) (by
      intro y hy
      by_cases hy' : a y = majority y
      · simp [hy', majority, bit, show m < 2*y.card by omega]
      · rw [herr _ hy', mul_zero]) x
    apply sub_eq_zero.mp
    change q x = 0
    cases hb : a x <;> simp [hb,bit] at low high <;> assumption
  have H := Fintype.card_le_of_injective F inj
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe] at H
  exact (pow_le_pow_iff_right₀ (Fact.out : p.Prime).one_lt).mp H

private theorem central_sq (h : ℕ) :
    (h+1)*h.centralBinom^2 ≤ (4^h)^2 := by
  induction h with
  | zero => simp
  | succ h ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (h+1)^2 by positivity)
    calc
      _ = (h+2)*((h+1)*(h+1).centralBinom)^2 := by ring
      _ = (h+2)*(2*(2*h+1))^2*h.centralBinom^2 := by
        rw [Nat.succ_mul_centralBinom_succ]; ring
      _ ≤ (16*(h+1)^2*(h+1))*h.centralBinom^2 :=
        Nat.mul_le_mul_right _ (by nlinarith)
      _ ≤ _ := by rw [pow_succ 4 h]; nlinarith only [Nat.mul_le_mul_left (16*(h+1)^2) ih]

private theorem half_card (h : ℕ) : (ball (2*h+1) h).card = 4^h := by
  let b := ball (2*h+1) h
  have hb : b.card = bᶜ.card := by
    refine card_bij (fun x _ => xᶜ) ?_ ?_ ?_
    · intro x hx
      simp only [b, ball, mem_compl, mem_filter, mem_univ, true_and, card_compl, Fintype.card_fin] at *
      omega
    · intro x _ y _ he; simpa using congrArg (fun z : Cube (2*h+1) => zᶜ) he
    · intro x hx; refine ⟨xᶜ,?_,compl_compl x⟩
      simp only [b, ball, mem_compl, mem_filter, mem_univ, true_and, card_compl, Fintype.card_fin] at *
      omega
  rw [card_compl, Fintype.card_finset, Fintype.card_fin, pow_succ, pow_mul] at hb
  change b.card = (2^2)^h
  omega

private theorem gap (h d : ℕ) :
    (ball (2*h+1) h).card ≤ (ball (2*h+1) (h-d)).card + d * (2*h.centralBinom) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have sub : ball (2*h+1) (h-d) ⊆ ball (2*h+1) (h-(d+1)) ∪
        powersetCard (h-d) (univ : Cube (2*h+1)) := by
      intro x hx; simp only [ball, mem_filter, mem_univ, true_and, mem_union, mem_powersetCard,
        subset_univ] at *; omega
    have H := (card_le_card sub).trans (card_union_le ..)
    rw [card_powersetCard, card_univ, Fintype.card_fin] at H
    have hm : (2*h+1).choose (h-d) ≤ 2*h.centralBinom := by
      cases h-d with
      | zero => simp only [Nat.choose_zero_right]; have := h.centralBinom_pos; omega
      | succ r => rw [Nat.choose_succ_succ]; have := Nat.choose_le_centralBinom r h
                  have := Nat.choose_le_centralBinom r.succ h; omega
    rw [Nat.succ_mul d]; omega

/-- A quantitative form of the Smolensky majority obstruction. -/
theorem majority_degree [Fact p.Prime] {a : Cube m → Bool} (ha : BDeg p coords d a)
    (hm : Odd m) (herr : 4 * (univ.filter fun x => a x ≠ majority x).card ≤ 2^m) :
    m ≤ 128*d^2 := by
  obtain ⟨h,rfl⟩ := hm
  rw [pow_succ 2 (2*h), pow_mul] at herr
  by_cases hd : d ≤ h
  · have H := ball_le_errors ha rfl hd
    have G := gap h d
    rw [half_card] at G
    have hl : 4^h ≤ 4*d*h.centralBinom := by
      change 4 * _ ≤ 4^h * 2 at herr
      linarith
    have ht := (central_sq h).trans (Nat.pow_le_pow_left hl 2)
    rw [mul_pow] at ht
    have := Nat.le_of_mul_le_mul_right ht (pow_pos h.centralBinom_pos 2)
    nlinarith
  · nlinarith

#print axioms majority_degree

end
end ModularFactorBounds
