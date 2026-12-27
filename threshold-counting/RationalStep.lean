module

public import RationalProduct
public import RationalGreedy

@[expose] public section

namespace ThresholdCounting
open Finset
open scoped ComplexConjugate

namespace Roster
variable {P Q : Type}

def items (a : Roster P) := a.head :: a.tail

def fromList (l : List P) (ne : l ≠ []) (nd : l.Nodup) (full : ∀ p, p ∈ l) : Roster P :=
  match l with
  | [] => False.elim (ne rfl)
  | h :: t => ⟨h,t,nd,full⟩

def indices {m : ℕ} (hm : 0 < m) : Roster (Fin m) :=
  fromList (List.finRange m) (by intro h; have := congrArg List.length h; simp at this; omega)
    (List.nodup_finRange _) (by simp)

def pairs (a : Roster P) (b : Roster Q) : Roster (P × Q) :=
  let l := a.items.product b.items
  have full (p : P × Q) : p ∈ l := List.mem_product.mpr ⟨a.all p.1,b.all p.2⟩
  fromList l (by intro h; have e := full (a.head,b.head); rw [h] at e; contradiction)
    (a.unique.product b.unique) full

lemma length [Fintype P] (a : Roster P) : a.items.length = Fintype.card P := by
  classical
  have h : a.items.toFinset = univ := by ext p; simp only [List.mem_toFinset,items,a.all p,mem_univ]
  rw [← List.toFinset_card_of_nodup (show a.items.Nodup from a.unique),h,card_univ]

/-- A measured lookup table. Evaluate the callback once per listed item and
store its result, accumulating the actual number of child invocations. -/
def fill [DecidableEq P] (v : P → Q × ℕ) (p : P) : List P → (P → Q) × ℕ
  | [] =>
    let r := v p
    (Function.const P r.1,r.2)
  | q :: qs =>
    let r := v p
    let rest := fill v q qs
    (Function.update rest.1 p r.1,r.2 + rest.2)

def cache [DecidableEq P] (a : Roster P) (v : P → Q × ℕ) := fill v a.head a.tail

lemma cache_eq [DecidableEq P] (a : Roster P) (v : P → Q × ℕ) :
    (a.cache v).1 = fun p => (v p).1 := by
  funext p
  suffices ∀ (qs : List P) (q : P), p ∈ q :: qs → (fill v q qs).1 p = (v p).1 from
    this a.tail a.head (a.all p)
  intro qs
  induction qs with
  | nil => intro q h; simp at h; simp [fill,h]
  | cons r rs ih =>
    intro q h
    rw [fill]
    by_cases e : p = q
    · simp [e]
    · simpa only [Function.update_of_ne e] using ih r ((List.mem_cons.mp h).resolve_left e)

lemma cache_cost [DecidableEq P] (a : Roster P) (v : P → Q × ℕ)
    {k : ℕ} (hk : ∀ p, (v p).2 = k) : (a.cache v).2 = a.items.length * k := by
  suffices ∀ (qs : List P) (q : P), (fill v q qs).2 = (q :: qs).length * k from this _ _
  intro qs
  induction qs with
  | nil => simp [fill,hk]
  | cons p ps ih =>
    intro q
    rw [fill]
    simp only [hk,ih,List.length_cons,Nat.succ_mul]
    omega

end Roster

namespace ProductPanel
variable {I U : Type} {A : I → Type} [DecidableEq I] {m d : ℕ}

def kernel (us : Roster U) (tests : U → Test A) (S : Finset I) (estimate : Test A → ℚ)
    (x y : Word A) : ℚ :=
  us.total (fun u => estimate (child (tests u) S x y)) / us.items.length

def measure (us : Roster U) (tests : U → Test A) (S : Finset I) (estimate : Test A → ℚ × ℕ)
    (x y : Word A) : ℚ × ℕ :=
  let entries := us.items.map (fun u => estimate (child (tests u) S x y))
  ((entries.map Prod.fst).sum / us.items.length, (entries.map Prod.snd).sum)

lemma measure_eq (us : Roster U) (tests : U → Test A) (S : Finset I)
    (estimate : Test A → ℚ × ℕ) (x y : Word A) :
    (measure us tests S estimate x y).1 =
      kernel us tests S (fun l => (estimate l).1) x y := by
  simp only [measure,kernel,Roster.total,List.map_map,Function.comp_def,Roster.items]

lemma measure_cost (us : Roster U) (tests : U → Test A) (S : Finset I)
    (estimate : Test A → ℚ × ℕ) {k : ℕ} (hk : ∀ l, (estimate l).2 = k) (x y : Word A) :
    (measure us tests S estimate x y).2 = us.items.length * k := by
  simp [measure,List.map_map,Function.comp_def,hk]

def extend (D : Fin m → Word A) (i : I) (p : Fin m × A i) := Function.update (D p.1) i p.2

def weight (w : ∀ i, A i → ℚ) (i : I) (p : Fin m × A i) : ℚ := w i p.2 / m

/-- The caches contain rational numbers, not functions performing new recursive
calls at each comparison. The only words carried forward are selected prefixes. -/
def step [∀ i, DecidableEq (A i)] (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i))
    (us : Roster U) (tests : U → Test A) (estimate : Test A → ℚ × ℕ) (S : Finset I)
    (i : I) (hm : 0 < m) (D : Fin m → Word A) : (Fin m → Word A) × ℕ :=
  let a := (Roster.indices hm).pairs (letters i)
  let x := extend D i
  let K := a.cache fun p => a.cache fun q => measure us tests (insert i S) estimate (x p) (x q)
  let J := (rationalDraws a K.1 (weight w i) m).2
  (fun j => x (J j), K.2)

lemma step_cost [∀ i, DecidableEq (A i)] [∀ i, Fintype (A i)]
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (us : Roster U) (tests : U → Test A)
    (estimate : Test A → ℚ × ℕ) {k : ℕ} (hk : ∀ l, (estimate l).2 = k)
    (S : Finset I) (i : I) (hm : 0 < m) (D : Fin m → Word A) :
    (step w letters us tests estimate S i hm D).2 =
      (m * Fintype.card (A i)) ^ 2 * us.items.length * k := by
  let a := (Roster.indices hm).pairs (letters i)
  have size : a.items.length = m * Fintype.card (A i) := by
    rw [a.length,Fintype.card_prod,Fintype.card_fin]
  unfold step
  dsimp only
  let f := fun p q => measure us tests (insert i S) estimate (extend D i p) (extend D i q)
  have e (p) : (a.cache (f p)).2 = a.items.length * (us.items.length * k) :=
    Roster.cache_cost a (f p) (fun q => measure_cost us tests _ estimate hk _ _)
  change (a.cache (fun p => a.cache (f p))).2 = _
  rw [Roster.cache_cost _ _ e,size]
  simp only [sq,mul_assoc]

variable [Fintype I] [∀ i, Fintype (A i)] [Fintype U] [Nonempty U]

/-- Real parts of accurate child means suffice; the imaginary parts need not
be retained in the matrix. -/
def Estimates (μ : Word A → ℝ) (d : ℕ) (γ : ℝ) (estimate : Test A → ℚ) :=
  ∀ l : Test A, Valid l d → ∃ z : ℂ, (estimate l : ℝ) = z.re ∧ ‖z - mix μ (value l)‖ ≤ γ

lemma kernel_error {P : Type} [Fintype P] {γ : ℝ} {μ : Word A → ℝ} (us : Roster U)
    (tests : U → Test A) (ht : ∀ u, Valid (tests u) (d+1)) (S : Finset I)
    {estimate : Test A → ℚ} (he : Estimates μ d γ estimate) (x : P → Word A) (p q : P) :
    |(kernel us tests S estimate (x p) (x q) : ℝ) -
      gram μ (fun a u => value (active S (x a) (tests u))) p q| ≤ γ := by
  choose z hz err using fun a b u => he _ (child_valid (ht u) S (x a) (x b))
  have e : (kernel us tests S estimate (x p) (x q) : ℝ) = entry z p q := by
    rw [kernel,us.total_eq,us.length,entry,Rat.cast_div,Rat.cast_natCast,Rat.cast_sum]
    exact congrArg (· / (Fintype.card U : ℝ)) (sum_congr rfl fun u _ => hz p q u)
  rw [e]
  refine entry_error μ (fun a u => value (active S (x a) (tests u))) z ?_ p q
  intro a b u
  simpa only [show value (child (tests u) S (x a) (x b)) = _ from
    funext (child_value (tests u) S (x a) (x b))] using err a b u

theorem step_error [∀ i, DecidableEq (A i)] (w : ∀ i, A i → ℚ)
    (letters : ∀ i, Roster (A i)) (us : Roster U) (tests : U → Test A)
    (ht : ∀ u, Valid (tests u) (d+1)) (hw : ∀ i a, 0 ≤ (w i a : ℝ))
    (total : ∀ i, ∑ a, (w i a : ℝ) = 1) {γ δ : ℝ} (hg : 0 ≤ γ) (hd : 0 ≤ δ)
    (size : 4 * (Fintype.card U : ℝ) ≤ m * δ ^ 2)
    (prec : 16 * (Fintype.card U : ℝ) * γ ≤ δ ^ 2)
    {estimate : Test A → ℚ × ℕ}
    (he : Estimates (law (fun i a => (w i a : ℝ))) d γ (fun l => (estimate l).1))
    (S : Finset I) (i : I) (hi : i ∉ S) (hm : 0 < m) (D : Fin m → Word A) (u : U) :
    let μ := fun i a => (w i a : ℝ)
    ‖hybrid μ (insert i S) (step w letters us tests estimate S i hm D).1 (value (tests u)) -
      hybrid μ S D (value (tests u))‖ ≤ δ := by
  intro μ
  let : ∀ i, Nonempty (A i) := fun i => ⟨(letters i).head⟩
  let a := (Roster.indices hm).pairs (letters i)
  let x := extend D i
  let U' := insert i S
  let K := fun p q => kernel us tests U' (fun l => (estimate l).1) (x p) (x q)
  let J := (rationalDraws a K (weight w i) m).2
  have we (p : Fin m × A i) : (weight w i p : ℝ) = uniform m p.1 * μ i p.2 := by
    simp [weight,uniform,μ,div_eq_mul_inv,mul_comm]
  have mass : ∑ p : Fin m × A i, (weight w i p : ℝ) = 1 := by
    simp only [we,Fintype.sum_prod_type,← mul_sum,μ,total,mul_one,uniform_mass hm]
  have e := rational_selection a K (weight w i)
    (fun p => by rw [we]; exact mul_nonneg (by unfold uniform; positivity) (hw _ _)) mass
    (fun y : Word A => prod_nonneg (fun j _ => hw j (y j))) (law_mass total)
    (fun p v y => (factors (active_valid (ht v) U' (x p))).bound y) hg
    (kernel_error us tests ht U' he x) hm hd size prec u (value (unread U' (tests u)))
    (fun y => (split (ht u) U' (x a.head) y).2)
  have join (p : Fin m × A i) (y : Word A) :
      value (active U' (x p) (tests u)) y * value (unread U' (tests u)) y =
      value (tests u) (pin U' (x p) y) := (split (ht u) U' _ _).1.symm
  simp only [join,we] at e
  have ec := candidate_hybrid (w := μ) total hi D (value (tests u))
  change ‖mix (uniform m) (fun j => mix (law μ) (fun y => value (tests u) (pin U' (x (J j)) y))) -
    mix (fun p : Fin m × A i => uniform m p.1 * μ i p.2)
      (fun p => mix (law μ) (fun y => value (tests u) (pin U' (x p) y)))‖ ≤ δ at e
  rw [show mix (fun p : Fin m × A i => uniform m p.1 * μ i p.2)
      (fun p => mix (law μ) (fun y => value (tests u) (pin U' (x p) y))) =
      hybrid μ S D (value (tests u)) from ec] at e
  simp only [step,Roster.cache_eq,measure_eq]
  exact e

end ProductPanel
end ThresholdCounting
