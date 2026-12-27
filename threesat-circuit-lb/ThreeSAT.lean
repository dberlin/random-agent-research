module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import ThreeSATWeight
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace ThreeSAT
variable {V W : Type} {A : Finset V} {F : Fn V}

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bit_idem (b : Bool) : bit b * bit b = bit b := by cases b <;> simp [bit]
theorem bit_not (b : Bool) : bit (!b) = 1 + bit b := by decide +revert

theorem bit_gate (o : Gate) (x y : Bool) :
    bit (o.run x y) = bit (o.run false false) +
      (bit (o.run true false) + bit (o.run false false)) * bit x +
      (bit (o.run false true) + bit (o.run false false)) * bit y +
      (o.nl : ZMod 2) * (bit x * bit y) := by
  cases o <;> decide +revert

/-- A projection of the input cube, permitting repetitions, constants and free negations. -/
def Projection (A : Finset V) (ρ : (W → Bool) → V → Bool) : Prop :=
  ∀ i ∈ A, (∃ b, ∀ t, ρ t i = b) ∨ ∃ j, ∃ p : Bool → Bool, ∀ t, ρ t i = p (t j)

variable [Fintype W] [DecidableEq W]

/-- The coefficient of the all-variable monomial in the algebraic normal form
is the sum of the truth table in characteristic two. -/
def FullDegree (f : Fn W) : Prop := (∑ t, bit (f t)) ≠ 0

theorem sum_ignore (f : (W → Bool) → ZMod 2) (i : W)
    (h : ∀ t, f (put i (!(t i)) t) = f t) : ∑ t, f t = 0 := by
  let flip (t : W → Bool) := put i (!(t i)) t
  apply Finset.sum_ninvolution flip
  · intro t; rw [show f (flip t) = f t from h t, CharTwo.add_self_eq_zero]
  · intro t _ he
    have d := congrFun he i
    simp [flip] at d
  · exact fun _ => Finset.mem_univ _
  · intro t; funext j
    by_cases e : j = i
    · subst j; simp [flip]
    · simp only [flip, put_other e]

namespace Circuit
variable (C : Circuit A F) (ρ : (W → Bool) → V → Bool)

noncomputable def monoTerm (T : Finset (Node V)) (t : W → Bool) :=
  ∏ i ∈ T, bit (C.val i (ρ t))

noncomputable def coeff (T : Finset (Node V)) := ∑ t, C.monoTerm ρ T t

variable {C ρ}

omit [Fintype W] [DecidableEq W] in
theorem mono_insert [DecidableEq V] (T : Finset (Node V)) (i : Node V) (t : W → Bool) :
    C.monoTerm ρ (insert i T) t = bit (C.val i (ρ t)) * C.monoTerm ρ T t := by
  unfold monoTerm
  by_cases h : i ∈ T
  · rw [Finset.insert_eq_of_mem h, ← Finset.mul_prod_erase T _ h, ← mul_assoc, bit_idem]
  · rw [Finset.prod_insert h]

theorem coeff_step [DecidableEq V] (T : Finset (Node V)) {i : Node V} (hi : i ∈ C.gates)
    (h : C.coeff ρ (insert i T) ≠ 0) :
    C.coeff ρ T ≠ 0 ∨ C.coeff ρ (insert (C.cell i).l T) ≠ 0 ∨
    C.coeff ρ (insert (C.cell i).r T) ≠ 0 ∨
    (C.cell i).op.nl = 1 ∧ C.coeff ρ (insert (C.cell i).l (insert (C.cell i).r T)) ≠ 0 := by
  by_contra! no
  obtain ⟨h₀, h₁, h₂, h₃⟩ := no
  let o := (C.cell i).op
  let a := bit (o.run false false)
  let b := bit (o.run true false) + a
  let c := bit (o.run false true) + a
  have eq : C.coeff ρ (insert i T) = a * C.coeff ρ T + b * C.coeff ρ (insert (C.cell i).l T) +
      c * C.coeff ρ (insert (C.cell i).r T) + (o.nl : ZMod 2) *
        C.coeff ρ (insert (C.cell i).l (insert (C.cell i).r T)) := by
    unfold coeff
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [mono_insert, C.eval hi, bit_gate]
    simp only [mono_insert, add_mul, mul_assoc, a, b, c, o]
  apply h
  rw [eq, h₀, h₁, h₂]
  have z : o.nl = 0 ∨ o.nl = 1 := by cases o <;> simp [Gate.nl]
  rcases z with z | z
  · simp [z]
  · simp [h₃ z]

/-- With no gates left, every monomial using fewer than all variables has a
missing bit. Pairing assignments across that bit cancels the coefficient. -/
theorem coeff_input (pr : Projection A ρ) (T : Finset (Node V))
    (known : ∀ i ∈ T, Known A ∅ i) (odd : C.coeff ρ T ≠ 0) : Fintype.card W ≤ T.card := by
  classical
  by_contra! small
  have live : Nonempty W := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt small)
  have support : ∀ i : Node V, ∃ w : W, i ∈ T → ∀ t u : W → Bool, t w = u w →
      C.val i (ρ t) = C.val i (ρ u) := by
    intro i
    by_cases hi : i ∈ T
    · rcases known i hi with ⟨x, hx, rfl⟩ | h
      · rcases pr x hx with ⟨b, hb⟩ | ⟨w, p, hp⟩
        · exact ⟨Classical.choice live, fun _ t u _ => by
            rw [C.input _ hx, C.input _ hx, hb, hb]⟩
        · exact ⟨w, fun _ t u h => by rw [C.input _ hx, C.input _ hx, hp, hp, h]⟩
      · simp at h
    · exact ⟨Classical.choice live, fun k => (hi k).elim⟩
  choose w hw using support
  have size : (T.image w).card < (Finset.univ : Finset W).card := by
    rw [Finset.card_univ]; exact Finset.card_image_le.trans_lt small
  obtain ⟨i, _, ni⟩ := Finset.exists_mem_notMem_of_card_lt_card size
  apply odd; apply sum_ignore _ i
  intro t
  apply Finset.prod_congr rfl
  intro j hj
  exact congrArg bit (hw _ hj _ _ (put_other (fun h => ni (Finset.mem_image.mpr ⟨j, hj, h⟩)) _ _))

/-- Expose gates in reverse topological order. In characteristic two an affine
gate contributes at most one new factor, and a nonlinear gate at most two.
Idempotence removes repetitions even in a DAG with unbounded fan-out. -/
theorem coeff_bound (pr : Projection A ρ) (S : Finset (Node V)) (sub : S ⊆ C.gates)
    (closed : ∀ i ∈ S, ∀ j, C.Edge j i → Known A S j)
    (T : Finset (Node V)) (known : ∀ i ∈ T, Known A S i) (odd : C.coeff ρ T ≠ 0) :
    Fintype.card W ≤ T.card + ∑ i ∈ S, (C.cell i).op.nl := by
  classical
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | live
    · simpa using coeff_input pr T known odd
    obtain ⟨g, hg, top⟩ := S.exists_max_image level live
    have go : ∀ i ∈ S, ∀ j, C.Edge j i → Known A (S.erase g) j := by
      intro i hi j e
      rcases closed i hi j e with l | r
      · exact .inl l
      · exact .inr (Finset.mem_erase.mpr ⟨ne_of_apply_ne level (e.lt.trans_le (top i hi)).ne, r⟩)
    have run := ih (S.erase g) (Finset.erase_ssubset hg) ((Finset.erase_subset _ _).trans sub)
      (fun i hi => go i (Finset.mem_of_mem_erase hi))
    let U := T.erase g
    have kn : ∀ i ∈ U, Known A (S.erase g) i := by
      intro i hi
      obtain ⟨ne, k⟩ := Finset.mem_erase.mp hi
      exact (known i k).imp_right fun z => Finset.mem_erase.mpr ⟨ne, z⟩
    rw [← Finset.add_sum_erase _ _ hg]
    by_cases mem : g ∈ T
    · have h : C.coeff ρ (insert g U) ≠ 0 := by simpa [U, Finset.insert_erase mem] using odd
      have sz : U.card + 1 = T.card := Finset.card_erase_add_one mem
      have l := go g hg _ (at_cell (sub hg)).left
      have r := go g hg _ (at_cell (sub hg)).right
      have add : ∀ {i : Node V} {T : Finset (Node V)}, Known A (S.erase g) i →
          (∀ j ∈ T, Known A (S.erase g) j) → ∀ j ∈ insert i T, Known A (S.erase g) j := by
        intro i T k kt j hj; rcases Finset.mem_insert.mp hj with rfl | f
        · exact k
        · exact kt j f
      rcases coeff_step U (sub hg) h with f | f | f | ⟨mul, f⟩
      · have := run _ kn f; omega
      · have := run _ (add l kn) f; have := Finset.card_insert_le (C.cell g).l U; omega
      · have := run _ (add r kn) f; have := Finset.card_insert_le (C.cell g).r U; omega
      · have := run _ (add l (add r kn)) f
        have := Finset.card_insert_le (C.cell g).r U
        have := Finset.card_insert_le (C.cell g).l (insert (C.cell g).r U); omega
    · have e : U = T := Finset.erase_eq_of_notMem mem
      rw [e] at kn
      have := run T kn odd; omega

/-- Schnorr's bound on the nonlinear gates of a circuit with a full-degree
projection. No external degree or circuit-complexity hypothesis is used. -/
theorem schnorr (C : Circuit A F) (pr : Projection A ρ) (full : FullDegree (F ∘ ρ)) :
    Fintype.card W ≤ C.nonlinear + 1 := by
  classical
  have run := coeff_bound (C := C) pr C.gates (fun _ h => h) (fun _ _ _ e => e.prior.1)
  by_contra! no
  unfold nonlinear at no
  have z : C.coeff ρ ∅ = 0 := by
    by_contra n; have := run ∅ (by simp) n; simp at this; omega
  apply full
  have one : ∑ _ : W → Bool, (1 : ZMod 2) = 0 := by simpa [coeff, monoTerm] using z
  rcases C.output.rep with ⟨b, hb⟩ | ⟨i, hi, p, hp⟩
  · cases b <;> simp only [Function.comp_apply, hb]
    · simp [bit]
    · exact one
  have zi : C.coeff ρ {i} = 0 := by
    by_contra n
    have := run {i} (by simpa using hi) n
    simp only [Finset.card_singleton] at this; omega
  have sing : ∑ t, bit (C.val i (ρ t)) = 0 := by simpa [coeff, monoTerm] using zi
  have aff : ∀ x, bit (p x) = bit (p false) + (bit (p true) + bit (p false)) * bit x := by
    intro x; cases x
    · simp [bit]
    · rw [show bit true = 1 from rfl, mul_one, add_comm (bit (p true)), ← add_assoc,
        CharTwo.add_self_eq_zero, zero_add]
  simp only [Function.comp_apply, hp, fun t => aff (C.val i (ρ t)), Finset.sum_add_distrib, ← Finset.mul_sum, sing,
    mul_zero, add_zero]
  cases k : p false
  · simp [bit]
  · exact one

end Circuit
end ThreeSAT

namespace ThreeSAT
variable {V W : Type} {A : Finset V} {F : Fn V} [Fintype W]
  {ρ : (W → Bool) → V → Bool}

/-- Restrict the circuit and reindex the remaining inputs. Gate names are unchanged;
input constants and signs are compiled by `compact`. -/
theorem Circuit.project (C : Circuit A F) (pr : Projection A ρ) :
    ∃ D : Circuit (Finset.univ : Finset W) (F ∘ ρ), D.phi ≤ C.phi := by
  classical
  let lift : Node V → Node W := Sum.elim (fun _ => .inr 0) Sum.inr
  let back : Node W → Node V := Sum.elim (fun _ => .inr 0) Sum.inr
  let S := C.gates.image lift
  let v : Node W → Fn W := Sum.elim (fun x t => t x) (fun i => C.val (.inr i) ∘ ρ)
  have prop : ∀ g ∈ C.gates, back (lift g) = g ∧ level (lift g) = level g ∧
      v (lift g) = C.val g ∘ ρ := by
    rintro (x | i) h
    · exact (C.input_not_gate _ h).elim
    · exact ⟨rfl, rfl, rfl⟩
  have use : ∀ g, Known A C.gates g →
      Free (fun i => Known Finset.univ S i ∧ level i = level g) v (C.val g ∘ ρ) := by
    intro g hg
    rcases hg with ⟨x, hx, rfl⟩ | h
    · rcases pr x hx with ⟨b, hb⟩ | ⟨y, p, hp⟩
      · have e : C.val (.inl x) ∘ ρ = fun _ => b := funext fun t => (C.input _ hx _).trans (hb t)
        rw [e]; exact .fixed b
      · have e : C.val (.inl x) ∘ ρ = fun t => p (t y) := funext fun t => (C.input _ hx _).trans (hp t)
        rw [e]; exact .wire (.inl y) ⟨.inl ⟨_, Finset.mem_univ _, rfl⟩, rfl⟩ p
    · rw [← (prop g h).2.2]
      exact .self ⟨.inr (Finset.mem_image_of_mem lift h), (prop g h).2.1⟩
  let cost := C.weight ∘ back
  have hs : ∀ i ∈ S, Budget (Prior Finset.univ S i) v (v i) (cost i) := by
    intro i hi
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨h₁, h₂, h₃⟩ := prop g hg
    have prior : ∀ j, C.Edge j g → Free (Prior Finset.univ S (lift g)) v (C.val j ∘ ρ) := by
      intro j e; apply (use j e.prior.1).mono
      exact fun i h => ⟨h.1, by rw [h.2, h₂]; exact e.lt⟩
    have a := Circuit.at_cell hg
    rw [h₃]
    exact .inr ⟨(C.cell g).op, _, _, by simp only [cost, Function.comp_apply, h₁]; exact le_rfl,
      prior _ a.left, prior _ a.right, funext fun t => a.eqn (ρ t)⟩
  have ho : Free (Known Finset.univ S) v (F ∘ ρ) := by
    rcases C.output.rep with ⟨b, e⟩ | ⟨g, hg, p, e⟩
    · convert Free.fixed (P := Known Finset.univ S) (v := v) b using 1
      exact funext fun t => congrFun e (ρ t)
    · have f : Free (Known Finset.univ S) v (C.val g ∘ ρ) := (use g hg).mono fun _ k => k.1
      convert f.unary p using 1
      exact funext fun t => congrFun e (ρ t)
  obtain ⟨D, hd⟩ := compact (fun _ _ _ => rfl) hs ho
  have inj : Set.InjOn lift C.gates := by
    intro i hi j hj e; exact (prop i hi).1.symm.trans ((congrArg back e).trans (prop j hj).1)
  refine ⟨D, hd.trans (le_of_eq ?_)⟩
  unfold S; rw [Finset.sum_image inj]
  exact Finset.sum_congr rfl fun i hi => congrArg C.weight (prop i hi).1

variable [DecidableEq W]

/-- Theorem 1, including both separate estimates, in exact integer arithmetic. -/
theorem full_degree_lower_bound {f : Fn W} {b k : ℕ}
    (C : Circuit Finset.univ f) (full : FullDegree f)
    (freeze : Freezable (k + 4) Finset.univ f b) :
    4 * Fintype.card W ≤ C.phi + 4 * (b * (k + 4)) ∧
    Fintype.card W ≤ C.nonlinear + 1 ∧
    5 * Fintype.card W ≤ 2 * C.size + 4 * (b * (k + 4)) + 1 := by
  have wt := weighted freeze C
  rw [Finset.card_univ] at wt
  have nl := C.schnorr (ρ := id) (fun x _ => .inr ⟨x, id, fun _ => rfl⟩) full
  exact ⟨wt, nl, by have := C.cost; omega⟩

theorem projected_bound {b k : ℕ} (C : Circuit A F) (pr : Projection A ρ)
    (full : FullDegree (F ∘ ρ)) (freeze : Freezable (k + 4) Finset.univ (F ∘ ρ) b) :
    5 * Fintype.card W ≤ 2 * C.size + 4 * (b * (k + 4)) + 1 := by
  obtain ⟨D, cheap⟩ := C.project pr
  have wt := weighted freeze D
  rw [Finset.card_univ] at wt
  have nl := C.schnorr pr full
  have := C.cost; omega

end ThreeSAT

/-! Finite Bernoulli sampling and two-point tests. All expectations below are
literal finite sums; neither a probability library nor a numerical oracle is needed. -/
namespace ThreeSAT.Sampling
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {p : ℝ}

def μ (p : ℝ) (b : Bool) := if b then p else 1 - p

def mass (p : ℝ) (f : X → Bool) := ∏ x, μ p (f x)

def avg (p : ℝ) (g : (X → Bool) → ℝ) : ℝ := ∑ f, mass p f * g f

theorem total (p : ℝ) : ∑ f : X → Bool, mass p f = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun (_ : X) (b : Bool) => μ p b)]
  simp [μ]

theorem const (p c : ℝ) : avg (X := X) p (fun _ => c) = c := by
  rw [avg, ← Finset.sum_mul, total, one_mul]

theorem scale (p c : ℝ) (g : (X → Bool) → ℝ) :
    avg p (fun f => c * g f) = c * avg p g := by
  rw [avg, avg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem add (p : ℝ) (g h : (X → Bool) → ℝ) :
    avg p (fun f => g f + h f) = avg p g + avg p h := by simp [avg, mul_add, Finset.sum_add_distrib]

theorem sum {I : Type} (s : Finset I) (p : ℝ) (g : (X → Bool) → I → ℝ) :
    avg p (fun f => ∑ i ∈ s, g f i) = ∑ i ∈ s, avg p (fun f => g f i) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem mono (hp : 0 ≤ p) (hq : p ≤ 1) {g h : (X → Bool) → ℝ} (k : ∀ f, g f ≤ h f) :
    avg p g ≤ avg p h := by
  apply Finset.sum_le_sum
  intro f _
  apply mul_le_mul_of_nonneg_left (k f)
  apply Finset.prod_nonneg
  intro i _; unfold μ; split <;> linarith

theorem below (hp : 0 ≤ p) (hq : p ≤ 1) {g : (X → Bool) → ℝ} (h : avg p g < 1) :
    ∃ f, g f < 1 := by
  by_contra! no
  have t := mono hp hq (g := fun _ => 1) no
  rw [const] at t
  exact h.not_ge t

/-- Resampling any one coordinate leaves the distribution unchanged. Pair each
assignment with its flip to establish the averaging identity without division. -/
theorem split_at (p : ℝ) (x : X) (g : (X → Bool) → ℝ) :
    avg p g = (1-p) * avg p (fun f => g (put x false f)) + p * avg p (fun f => g (put x true f)) := by
  let err (f : X → Bool) := mass p f * (g f - ((1-p) * g (put x false f) + p * g (put x true f)))
  have zero : ∑ f, err f = 0 := by
    let flip (f : X → Bool) := put x (!(f x)) f
    apply Finset.sum_ninvolution flip
    · intro f
      have e : ∀ b, put x b (flip f) = put x b f := by
        intro b; funext i
        by_cases k : i = x
        · subst i; simp
        · simp only [put_other k, flip]
      have same : (∏ i ∈ Finset.univ.erase x, μ p (flip f i)) =
          ∏ i ∈ Finset.univ.erase x, μ p (f i) := by
        apply Finset.prod_congr rfl; intro i hi
        rw [show flip f i = f i from put_other (Finset.mem_erase.mp hi).1 _ _]
      have self : put x (f x) f = f := by
        funext i; by_cases k : i = x
        · subst i; simp
        · exact put_other k _ _
      unfold err mass
      rw [e, e, ← Finset.mul_prod_erase _ (fun i => μ p (f i)) (Finset.mem_univ x),
        ← Finset.mul_prod_erase _ (fun i => μ p (flip f i)) (Finset.mem_univ x), same]
      cases h : f x <;> rw [h] at self <;> simp only [flip, put_self, h, self, μ] <;> norm_num <;> ring
    · intro f _ eq
      have e := congrFun eq x; simp [flip] at e
    · exact fun _ => Finset.mem_univ _
    · intro f; funext i; by_cases e : i = x
      · subst i; simp [flip]
      · simp only [flip, put_other e]
  change avg p (fun f => g f - ((1-p)*g (put x false f) + p*g (put x true f))) = 0 at zero
  rw [← scale, ← scale, ← add]
  apply sub_eq_zero.mp
  simpa only [avg, mul_sub, Finset.sum_sub_distrib] using zero

def indicator (b : Bool) : ℝ := if b then 1 else 0

theorem coord (p : ℝ) (x : X) : avg p (fun f => indicator (f x)) = p := by
  rw [split_at p x]; simp only [put_self, const]; simp [indicator]

/-- `false` tests for a disagreement; `true` tests for a simultaneous zero. -/
def fail (m a b : Bool) : ℝ := indicator (if m then (a || b) else (a == b))

theorem fail_nonneg (m a b : Bool) : 0 ≤ fail m a b := by
  cases m <;> cases a <;> cases b <;> norm_num [fail, indicator]

def chance (p : ℝ) (m : Bool) : ℝ :=
  (1-p)*((1-p)*fail m false false + p*fail m false true) +
    p*((1-p)*fail m true false + p*fail m true true)

theorem pair (p : ℝ) (m : Bool) (x y : X) (ne : x ≠ y) (g : (X → Bool) → ℝ)
    (sx : ∀ b f, g (put x b f) = g f) (sy : ∀ b f, g (put y b f) = g f) :
    avg p (fun f => fail m (f x) (f y) * g f) = chance p m * avg p g := by
  have single : ∀ a, avg p (fun f => fail m a (f y) * g f) =
      ((1-p)*fail m a false + p*fail m a true) * avg p g := by
    intro a; rw [split_at p y]
    simp only [put_self, sy, scale]
    ring
  rw [split_at p x]
  simp only [put_self, put_other ne.symm, sx, single, chance]
  ring

theorem disjoint_tests {I : Type} (p : ℝ) (m : Bool) (L R : I → X)
    (li : Function.Injective L) (ri : Function.Injective R) (sep : ∀ i j, L i ≠ R j)
    (S : Finset I) : avg p (fun f => ∏ i ∈ S, fail m (f (L i)) (f (R i))) =
      chance p m ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, const, Finset.card_empty, pow_zero]
  | @insert i S hn ih =>
    have keep : ∀ x, (∀ j ∈ S, L j ≠ x) → (∀ j ∈ S, R j ≠ x) → ∀ b f,
        (∏ j ∈ S, fail m (put x b f (L j)) (put x b f (R j))) =
          ∏ j ∈ S, fail m (f (L j)) (f (R j)) := by
      intro x left right b f
      apply Finset.prod_congr rfl
      intro j hj; rw [put_other (left j hj), put_other (right j hj)]
    simp only [Finset.prod_insert hn, Finset.card_insert_of_notMem hn]
    rw [pair p m _ _ (sep i i) (fun f => ∏ j ∈ S, fail m (f (L j)) (f (R j))), ih, pow_succ']
    · exact keep _ (fun j hj h => hn (li h ▸ hj)) (fun j _ => (sep i j).symm)
    · exact keep _ (fun j _ => sep j i) (fun j hj h => hn (ri h ▸ hj))

/-- Estimated uniformly over both tests. `u²-1` accounts for the omitted
parity-adjustment point. -/
theorem tail {u n : ℕ} (hu : 29 ≤ u) (hn : u^2 ≤ n + 1) (m : Bool) :
    chance (1 / u) m ^ n ≤ (2/13 : ℝ)^u := by
  have h : (29 : ℝ) ≤ u := by exact_mod_cast hu
  have pos : (0 : ℝ) < u := by linarith
  have p : 0 ≤ (1 : ℝ)/u := by positivity
  have q : (1 : ℝ)/u ≤ 1/29 := by gcongr
  have nonneg : 0 ≤ chance (1/u) m := by
    unfold chance
    have r : 0 ≤ 1 - (1 : ℝ)/u := by linarith
    have hn := fail_nonneg m
    exact add_nonneg (mul_nonneg r (add_nonneg (mul_nonneg r (hn _ _)) (mul_nonneg p (hn _ _))))
      (mul_nonneg p (add_nonneg (mul_nonneg r (hn _ _)) (mul_nonneg p (hn _ _))))
  have bound : chance (1/u) m ≤ 1 - 2*(1/u)*(1-1/u) := by
    have inv : (u : ℝ)⁻¹ ≤ 1/29 := by simpa using q
    cases m <;> norm_num [chance, fail, indicator] <;> nlinarith [sq_nonneg ((u : ℝ)⁻¹)]
  have exp : 13/2 ≤ Real.exp (19/10) := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 19/10) 6)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have calc1 : ((n : ℝ) * (-(2*(1/u)*(1-1/u)))) ≤ u * (-(19/10)) := by
    have h₁ : (u : ℝ)^2 ≤ n + 1 := by exact_mod_cast hn
    have h₂ : (29 : ℝ) * u ≤ (u : ℝ)^2 := by nlinarith
    have aux : (19:ℝ)*u^3 ≤ 20*(u-1)*n := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (show (1:ℝ) ≤ u by linarith))
        (sub_nonneg.mpr h₁), mul_le_mul_of_nonneg_right h₂ pos.le]
    field_simp
    nlinarith
  calc
    _ ≤ Real.exp (-(2*(1/u)*(1-1/u))) ^ n := by
      apply pow_le_pow_left₀ nonneg
      exact bound.trans (by linarith [Real.add_one_le_exp (-(2*(1/(u:ℝ))*(1-1/u)))])
    _ ≤ Real.exp (-(19/10)) ^ u := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr calc1
    _ ≤ _ := by
      apply pow_le_pow_left₀ (Real.exp_pos _).le
      rw [Real.exp_neg, inv_eq_one_div]
      exact (one_div_le_one_div_of_le (by norm_num) exp).trans (by norm_num)

end
end ThreeSAT.Sampling

namespace ThreeSAT
noncomputable section

abbrev Word (u : ℕ) := Fin u → Bool
abbrev Pattern (u : ℕ) := Fin u → Option (Bool × Bool)
variable {u : ℕ}

/-- None denotes a common free coordinate. The other three kinds of information
(fixed shared bits and the two orientations of a discrepancy) are stored jointly. -/
abbrev Fill (P : Pattern u) := {i // P i = none} → Bool

def complete (P : Pattern u) (side : Bool × Bool → Bool) (t : Fill P) (i : Fin u) : Bool :=
  if h : P i = none then t ⟨i, h⟩ else side ((P i).getD (false,false))

theorem complete_inj (P : Pattern u) (s : Bool × Bool → Bool) : Function.Injective (complete P s) := by
  intro t v eq
  funext i
  simpa only [complete, dite_eq_left i.property] using congrFun eq i.val

def Eligible (P : Pattern u) := u^2 ≤ Fintype.card (Fill P) ∧
  ∃ i a b, P i = some (a,b) ∧ a ≠ b

theorem Eligible.sep {P : Pattern u} (h : Eligible P) (t v : Fill P) :
    complete P Prod.fst t ≠ complete P Prod.snd v := by
  obtain ⟨i, a, b, hi, ne⟩ := h.2
  intro eq
  have e := congrFun eq i
  simp only [complete, hi, Option.getD_some] at e
  exact ne e

def Rich (h : Word u → Bool) := ∀ P : Pattern u, Eligible P →
  (∃ t, h (complete P Prod.fst t) ≠ h (complete P Prod.snd t)) ∧
  ∃ t, h (complete P Prod.fst t) = false ∧ h (complete P Prod.snd t) = false

def support (h : Word u → Bool) := Finset.univ.filter fun x => h x = true

def clauses (w : ℕ) := 2^w - 1

namespace Sampling

def anchor (u : ℕ) : Word u := fun _ => true

def repair (f : Word u → Bool) (x : Word u) :=
  if x = anchor u ∧ (∑ i, bit (f i)) = 0 then !(f x) else f x

theorem repair_full (f : Word u → Bool) : FullDegree (repair f) := by
  unfold FullDegree
  by_cases h : (∑ i, bit (f i)) = 0
  · have eq : (∑ i ∈ Finset.univ.erase (anchor u), bit (repair f i)) =
        ∑ i ∈ Finset.univ.erase (anchor u), bit (f i) := by
      apply Finset.sum_congr rfl; intro i hi; simp [repair, (Finset.mem_erase.mp hi).1]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (anchor u))] at h ⊢
    have hr : repair f (anchor u) = !(f (anchor u)) := by
      simp only [repair, ← Finset.add_sum_erase _ (fun i => bit (f i)) (Finset.mem_univ (anchor u)), h]
      simp
    rw [eq, hr, bit_not, add_assoc, h, add_zero]; exact one_ne_zero
  · simp [repair, h]

theorem repair_size (f : Word u → Bool) :
    ((support (repair f)).card : ℝ) ≤ (∑ i, indicator (f i)) + 1 := by
  have sub : support (repair f) ⊆ insert (anchor u) (support f) := by
    intro i hi
    by_cases e : i = anchor u
    · exact Finset.mem_insert.mpr (.inl e)
    · exact Finset.mem_insert.mpr (.inr (by simpa [support, repair, e] using hi))
  have count : (∑ i, indicator (f i)) = ((support f).card : ℝ) := by
    simp only [support, indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [count]
  exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

def samples (P : Pattern u) := Finset.univ.filter fun t =>
  complete P Prod.fst t ≠ anchor u ∧ complete P Prod.snd t ≠ anchor u

theorem samples_large {P : Pattern u} (h : Eligible P) : u^2 ≤ (samples P).card + 1 := by
  by_cases all : ∀ t, t ∈ samples P
  · have eq : samples P = Finset.univ := Finset.eq_univ_iff_forall.mpr all
    rw [eq, Finset.card_univ]
    exact h.1.trans (Nat.le_succ _)
  push Not at all
  obtain ⟨t, ht⟩ := all
  have miss : ∀ v, v ∉ samples P → v = t := by
    intro v hv
    have bad : ∀ r, r ∉ samples P → complete P Prod.fst r = anchor u ∨
        complete P Prod.snd r = anchor u := by
      intro r hr
      by_contra! k; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k⟩)
    rcases bad v hv with a | a <;> rcases bad t ht with b | b
    · exact complete_inj _ _ (a.trans b.symm)
    · exact (h.sep v t (a.trans b.symm)).elim
    · exact (h.sep t v (b.trans a.symm)).elim
    · exact complete_inj _ _ (a.trans b.symm)
  have sub : Finset.univ ⊆ insert t (samples P) := by
    intro v _; by_cases k : v ∈ samples P
    · exact Finset.mem_insert_of_mem k
    · exact Finset.mem_insert.mpr (.inl (miss v k))
  have k := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  rw [Finset.card_univ] at k
  exact h.1.trans k

open scoped Classical in
def bad (f : Word u → Bool) (P : Pattern u) (m : Bool) : ℝ :=
  if Eligible P then ∏ t ∈ samples P, fail m (f (complete P Prod.fst t))
    (f (complete P Prod.snd t)) else 0

theorem bad_nonneg (f : Word u → Bool) (P : Pattern u) (m : Bool) : 0 ≤ bad f P m := by
  unfold bad; split
  · exact Finset.prod_nonneg fun _ _ => fail_nonneg ..
  · exact le_rfl

theorem bad_bound (hu : 29 ≤ u) (P : Pattern u) (m : Bool) :
    avg (1/u) (fun f => bad f P m) ≤ (2/13 : ℝ)^u := by
  by_cases h : Eligible P
  · simp only [bad, ite_eq_left h]
    rw [disjoint_tests _ _ _ _ (complete_inj P _) (complete_inj P _) h.sep]
    exact tail hu (samples_large h) m
  · simp only [bad, ite_eq_right h, const]; positivity

def risk (f : Word u → Bool) := ∑ P : Pattern u, ∑ m : Bool, bad f P m

theorem risk_bound (hu : 29 ≤ u) : avg (1/u) (@risk u) ≤ 1/1000 := by
  unfold risk
  rw [sum]
  calc
    _ ≤ ∑ _ : Pattern u, ∑ _ : Bool, (2/13 : ℝ)^u := by
      apply Finset.sum_le_sum; intro P _; rw [sum]
      exact Finset.sum_le_sum fun m _ => bad_bound hu P m
    _ = 2 * (10/13 : ℝ)^u := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fun,
        Fintype.card_option, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      rw [show (10/13 : ℝ) = 5 * (2/13) by norm_num, mul_pow]; ring
    _ ≤ 1/1000 := by
      apply le_trans (b := 2 * (10/13 : ℝ)^29)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hu) (by norm_num)
      · norm_num

theorem risk_rich {f : Word u → Bool} (h : risk f < 1) : Rich (repair f) := by
  intro P hp
  have ok : ∀ m, bad f P m < 1 := by
    intro m
    have pos := bad_nonneg f
    apply lt_of_le_of_lt _ h
    exact (Finset.single_le_sum (f := bad f P) (fun m _ => pos P m) (Finset.mem_univ m)).trans
      (Finset.single_le_sum (f := fun P => ∑ m, bad f P m)
        (fun P _ => Finset.sum_nonneg fun m _ => pos P m) (Finset.mem_univ P))
  have win : ∀ m, ∃ t ∈ samples P, fail m (repair f (complete P Prod.fst t))
      (repair f (complete P Prod.snd t)) ≠ 1 := by
    intro m
    by_contra! no
    have lost := ok m
    rw [bad, ite_eq_left hp, Finset.prod_eq_one] at lost
    · exact lt_irrefl _ lost
    · intro t ht
      obtain ⟨l,r⟩ := (Finset.mem_filter.mp ht).2
      simpa [repair, l, r] using no t ht
  constructor
  · obtain ⟨t, _, w⟩ := win false
    exact ⟨t, by intro k; simp [k, fail, indicator] at w⟩
  · obtain ⟨t, _, w⟩ := win true
    refine ⟨t, ?_⟩
    cases k : repair f (complete P Prod.fst t) <;> cases l : repair f (complete P Prod.snd t) <;>
      simp [k, l, fail, indicator] at w ⊢

theorem pow_big {u : ℕ} (hu : 29 ≤ u) : 1000 * (u+1) ≤ 2^u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ n _ ih => rw [pow_succ]; omega

end Sampling

open Sampling in
/-- Sparse odd full-degree gadget. The joint pattern bound simultaneously handles
all partial assignments, without choosing or counting distinguished subsets. -/
theorem sparse_gadget (hu : 29 ≤ u) : ∃ h : Word u → Bool,
    FullDegree h ∧ Rich h ∧ 3*u*(support h).card ≤ 2 * clauses (u+1) := by
  have big := pow_big hu
  have hu' : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have big' : (1000 : ℝ)*(u+1) ≤ 2^u := by exact_mod_cast big
  have eq : (clauses (u+1) : ℝ) = 2^u * 2 - 1 := by
    rw [clauses, pow_succ, Nat.cast_sub (by omega)]; push_cast; rfl
  have hm : 0 < (clauses (u+1) : ℝ) := by linarith
  let c : ℝ := 3*u/(2 * (clauses (u+1) : ℝ))
  have hc : 0 < c := by unfold c; positivity
  let score (f : Word u → Bool) := risk f + c * ((∑ i, indicator (f i)) + 1)
  have good : avg (1/u) score < 1 := by
    unfold score
    rw [add, scale, add, sum]
    simp only [coord, const, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have price : c * (2^u * (1/u) + 1) ≤ 759/1000 := by
      unfold c; field_simp; nlinarith [mul_le_mul_of_nonneg_right big' hu'.le,
        congrArg (fun x => x * (u : ℝ)) eq]
    linarith [risk_bound hu]
  obtain ⟨f, hf⟩ := below (by positivity) (by
    rw [div_le_iff₀ hu']; have : (29 : ℝ) ≤ u := by exact_mod_cast hu
    linarith) good
  have pos : 0 ≤ risk f := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => bad_nonneg ..
  have s : 0 ≤ ∑ i, indicator (f i) := Finset.sum_nonneg fun _ _ => by
    unfold indicator; split <;> norm_num
  unfold score at hf
  refine ⟨repair f, repair_full f, risk_rich (by nlinarith), ?_⟩
  have hh : c * ((support (repair f)).card : ℝ) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (repair_size f) hc.le).trans (by linarith)
  unfold c at hh
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul] at hh
  exact_mod_cast hh

end
end ThreeSAT

namespace ThreeSAT
noncomputable section
variable {V : Type} [DecidableEq V]

def blend (S : Finset V) (base x : V → Bool) (i : V) := if i ∈ S then x i else base i

def depth (u : ℕ) := 2 * Nat.clog 2 u

def k (u : ℕ) := depth u + 4

theorem depth_pow (u : ℕ) : u^2 ≤ 2^depth u := by
  unfold depth; rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _

theorem wide {u : ℕ} (hu : 29 ≤ u) : k u + 5 ≤ u := by
  unfold k depth
  by_cases h : Nat.clog 2 u ≤ 5
  · omega
  have aux : ∀ n : ℕ, 5 ≤ n → 2*(n+1)+9 ≤ 2^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n _ ih => rw [pow_succ]; omega
  have := aux (Nat.clog 2 u - 1) (by omega)
  have low := Nat.pow_pred_clog_lt_self 2 (show 1 < u by omega)
  rw [Nat.pred_eq_sub_one] at low
  omega

variable {u : ℕ} {h : Word u → Bool}

/-- Use a joint pattern to compare two parallel subcubes. -/
theorem Rich.compare (rich : Rich h) (D : Finset (Fin u)) (size : depth u ≤ D.card)
    (x y : Word u) (diff : ∃ i ∉ D, x i ≠ y i) :
    (∃ z, h (blend D x z) ≠ h (blend D y z)) ∧
    (∃ z, h (blend D x z) = false ∧ h (blend D y z) = false) := by
  let P : Pattern u := fun i => if i ∈ D then none else some (x i, y i)
  have er : Eligible P := by
    constructor
    · have sub : Function.Injective (fun i : D => (⟨i.val, by simp [P, i.property]⟩ : {i // P i = none})) := by
        intro i j e
        exact Subtype.ext (congrArg (fun a : {i // P i = none} => a.val) e)
      have lo := Fintype.card_le_of_injective _ sub
      rw [Fintype.card_coe] at lo
      rw [Fintype.card_fun, Fintype.card_bool]
      exact (depth_pow u).trans (Nat.pow_le_pow_right (by decide) (size.trans lo))
    · obtain ⟨i, hi, hn⟩ := diff
      exact ⟨i, _, _, by simp [P, hi], hn⟩
  let fill : Fill P → Word u := fun t => complete P Prod.fst t
  have left : ∀ t, blend D x (fill t) = complete P Prod.fst t := by
    intro t; funext i; by_cases hi : i ∈ D
    · simp [blend, hi, fill]
    · have hp : P i ≠ none := by simp [P, hi]
      simp only [blend, ite_eq_right hi, complete, dite_eq_right hp]; simp [P, hi]
  have right : ∀ t, blend D y (fill t) = complete P Prod.snd t := by
    intro t; funext i; by_cases hi : i ∈ D
    · have hp : P i = none := by simp [P, hi]
      simp only [blend, ite_eq_left hi, fill, complete, dite_eq_left hp]
    · have hp : P i ≠ none := by simp [P, hi]
      simp only [blend, ite_eq_right hi, complete, dite_eq_right hp]; simp [P, hi]
  obtain ⟨⟨t, ht⟩, ⟨v, hv⟩⟩ := rich P er
  exact ⟨⟨fill t, by rw [left, right]; exact ht⟩, ⟨fill v, by rw [left, right]; exact hv⟩⟩

theorem Rich.point (rich : Rich h) (D : Finset (Fin u)) (size : depth u < D.card)
    (x : Word u) (v : Bool) : ∃ z, h (blend D x z) = v := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt size)
  have small : depth u ≤ (D.erase i).card := by have := Finset.card_erase_add_one hi; omega
  obtain ⟨z, diff⟩ := (rich.compare (D.erase i) small (put i false x) (put i true x)
    ⟨i, by simp, by simp⟩).1
  have eq : ∀ b, blend D x (put i b z) = blend (D.erase i) (put i b x) z := by
    intro b; funext j; by_cases k : j = i
    · subst j; simp [blend, hi]
    · simp [blend, k, put_other k]
  by_cases e : h (blend (D.erase i) (put i false x) z) = v
  · exact ⟨put i false z, by rw [eq, e]⟩
  · refine ⟨put i true z, ?_⟩; rw [eq]
    exact (show ∀ a b c : Bool, a ≠ b → a ≠ c → b = c by decide) _ _ _ diff e

theorem Rich.zeros (rich : Rich h) (D : Finset (Fin u)) (size : depth u < D.card)
    (x y : Word u) : ∃ z, h (blend D x z) = false ∧ h (blend D y z) = false := by
  by_cases ne : ∃ i ∉ D, x i ≠ y i
  · exact (rich.compare D size.le x y ne).2
  push Not at ne
  obtain ⟨z, hz⟩ := rich.point D size x false
  have eq : blend D x z = blend D y z := by
    funext i; by_cases k : i ∈ D
    · simp [blend, k]
    · simp [blend, k, ne i k]
  exact ⟨z, hz, by rw [← eq, hz]⟩

end
end ThreeSAT

namespace ThreeSAT
noncomputable section

abbrev Block (c : ℕ) := Fin c × Fin 3
abbrev Bits (c u : ℕ) := Block c × Fin u
variable {c u : ℕ} {h : Word u → Bool}

namespace Blocks

def row (x : Bits c u → Bool) (i : Block c) : Word u := fun j => x (i,j)

def fiber (A : Finset (Bits c u)) (i : Block c) := Finset.univ.filter fun j => (i,j) ∈ A

@[simp] theorem mem_fiber (A : Finset (Bits c u)) (i : Block c) (j : Fin u) :
    j ∈ fiber A i ↔ (i,j) ∈ A := by simp [fiber]

def Live (A : Finset (Bits c u)) (i : Block c) := 0 < (fiber A i).card

instance (A : Finset (Bits c u)) (i : Block c) : Decidable (Live A i) :=
  inferInstanceAs (Decidable (0 < (fiber A i).card))

def Wide (A : Finset (Bits c u)) := ∀ i, Live A i → k u + 5 ≤ (fiber A i).card

def reserve (A : Finset (Bits c u)) := ∑ i, if Live A i then 1 else 0

def Accept (h : Word u → Bool) (A : Finset (Bits c u)) (base x : Bits c u → Bool) :=
  ∀ j : Fin c, (∃ r, Live A (j,r)) →
    ∃ r, Live A (j,r) ∧ h (row (blend A base x) (j,r)) = false

def residual (h : Word u → Bool) (A : Finset (Bits c u)) (base : Bits c u → Bool) : Fn (Bits c u) :=
  by classical exact fun x => decide (Accept h A base x)

@[simp] theorem residual_true (h : Word u → Bool) (A : Finset (Bits c u)) (base x : Bits c u → Bool) :
    residual h A base x = true ↔ Accept h A base x := by classical exact decide_eq_true_iff

theorem fiber_le (A : Finset (Bits c u)) (i : Block c) : (fiber A i).card ≤ A.card :=
  Finset.card_le_card_of_injOn (fun j => (i,j))
    (fun _ hj => (mem_fiber _ _ _).mp hj) (fun _ _ _ _ e => congrArg Prod.snd e)

theorem fiber_mono {A B : Finset (Bits c u)} (sub : B ⊆ A) (i : Block c) : fiber B i ⊆ fiber A i :=
  fun _ hj => (mem_fiber _ _ _).mpr (sub ((mem_fiber _ _ _).mp hj))

theorem fiber_loss {A B : Finset (Bits c u)} (sub : B ⊆ A) (i : Block c) :
    (fiber A i).card + B.card ≤ (fiber B i).card + A.card := by
  have e : fiber (A \ B) i = fiber A i \ fiber B i := by ext; simp
  have d := fiber_le (A \ B) i
  rw [e, Finset.card_sdiff_of_subset (fiber_mono sub i), Finset.card_sdiff_of_subset sub] at d
  have := Finset.card_le_card sub; omega

theorem fiber_size (A : Finset (Bits c u)) : (∑ i, (fiber A i).card) = A.card := by
  have key : ∀ i, (fiber A i).card = (A.filter (fun x => x.1 = i)).card := by
    intro i
    have eq : A.filter (fun x => x.1 = i) = (fiber A i).image (fun j => (i,j)) := by
      ext ⟨b,j⟩; simp; grind
    rw [eq, Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e)]
  simp only [key]
  exact Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) |>.symm

variable {A B : Finset (Bits c u)}

theorem live_exists (live : A.Nonempty) : ∃ i, Live A i := by
  obtain ⟨⟨i,j⟩, e⟩ := live
  exact ⟨i, Finset.card_pos.mpr ⟨j, (mem_fiber _ _ _).mpr e⟩⟩

/-- Override exactly the distinguished coordinates of a block. -/
theorem double_blend {S : Finset (Bits c u)} (sub : S ⊆ A) (base x z : Bits c u → Bool)
    (i : Block c) : row (blend A base (blend S z x)) i =
      blend (fiber (A \ S) i) (row (blend A base x) i) (row z i) := by
  funext j
  by_cases b : (i,j) ∈ S
  · simp [row, blend, b, sub b]
  · by_cases a : (i,j) ∈ A <;> simp [row, blend, a, b]

/-- Ordered witnesses: one target block distinguishes the two assignments.
Only its losing side needs witnesses in the other blocks of that clause. -/
theorem mixed (rich : Rich h) (wide : Wide A) (live : A.Nonempty)
    (base : Bits c u → Bool) : Mixed A (residual h A base) := by
  constructor
  · obtain ⟨i, active⟩ := live_exists live
    have := wide i active; have := fiber_le A i; omega
  intro S sub card x y diff
  obtain ⟨⟨⟨j,r⟩,a⟩, hs, neq⟩ := diff
  let i : Block c := (j,r)
  let D := fun b => fiber (A \ S) b
  let X := row (blend A base x)
  let Y := row (blend A base y)
  have ha : (i,a) ∈ A := sub hs
  have hi : Live A i := Finset.card_pos.mpr ⟨a, (mem_fiber _ _ _).mpr ha⟩
  have many : ∀ b, Live A b → depth u < (D b).card := by
    intro b hb
    have high := wide b hb
    unfold k at high
    have eq : D b = fiber A b \ fiber S b := by ext; simp [D]
    rw [eq, Finset.card_sdiff_of_subset (fiber_mono sub b)]
    have := fiber_le S b; omega
  have ne : ∃ a ∉ D i, X i a ≠ Y i a := by
    refine ⟨a, by simp [D, i, hs], ?_⟩
    simpa [X, Y, row, blend, ha] using neq
  obtain ⟨z, hz⟩ := (rich.compare (D i) (many i hi).le (X i) (Y i) ne).1
  suffices ordered : ∀ x y : Bits c u → Bool,
      h (blend (D i) (row (blend A base x) i) z) = true →
      h (blend (D i) (row (blend A base y) i) z) = false →
      ∃ t v, (∀ p ∈ S, t p = x p ∧ v p = y p) ∧ (∀ p ∉ S, t p = v p) ∧
        residual h A base t ≠ residual h A base v by
    cases hx : h (blend (D i) (X i) z) <;> cases hy : h (blend (D i) (Y i) z)
    · exact (hz (hx.trans hy.symm)).elim
    · obtain ⟨v,t,hv,ho,hn⟩ := ordered y x hy hx
      exact ⟨t,v,fun p k => (hv p k).symm,fun p k => (ho p k).symm,hn.symm⟩
    · exact ordered x y hx hy
    · exact (hz (hx.trans hy.symm)).elim
  intro x' y' hx hy
  let eval := fun (b : Block c) (x : Bits c u → Bool) (v : Word u) =>
    h (blend (D b) (row (blend A base x) b) v)
  have plan : ∀ b : Block c, ∃ v, Live A b →
      (b.1 = j → eval b x' v = true) ∧ eval b y' v = false ∨
      (b.1 = j ∧ b ≠ i ∧ eval b x' v = true) := by
    intro b
    by_cases active : Live A b
    · by_cases same : b = i
      · subst b; exact ⟨z, fun _ => .inl ⟨fun _ => hx, hy⟩⟩
      by_cases clause : b.1 = j
      · obtain ⟨v, hv⟩ := rich.point (D b) (many b active) (row (blend A base x') b) true
        exact ⟨v, fun _ => .inr ⟨clause, same, hv⟩⟩
      · obtain ⟨v, _, hv⟩ := rich.zeros (D b) (many b active)
          (row (blend A base x') b) (row (blend A base y') b)
        exact ⟨v, fun _ => .inl ⟨fun k => (clause k).elim, hv⟩⟩
    · exact ⟨fun _ => false, fun k => (active k).elim⟩
  choose v hv using plan
  let z' : Bits c u → Bool := fun a => v a.1 a.2
  refine ⟨blend S z' x', blend S z' y', fun p k => by simp [blend, k],
    fun p k => by simp [blend, k], ?_⟩
  have yes : Accept h A base (blend S z' y') := by
    rintro l ⟨s, active⟩
    by_cases eq : l = j
    · subst l; refine ⟨r, hi, ?_⟩
      rw [double_blend sub]
      exact ((hv i hi).resolve_right (fun k => k.2.1 rfl)).2
    · refine ⟨s, active, ?_⟩; rw [double_blend sub]
      exact ((hv (l,s) active).resolve_right (fun k => eq k.1)).2
  intro eq
  obtain ⟨l, active, val⟩ := (residual_true _ _ _ _).mp (eq.trans ((residual_true _ _ _ _).mpr yes))
    j ⟨r, hi⟩
  rw [double_blend sub] at val
  have lose : eval (j,l) x' (v (j,l)) = true := by
    rcases hv (j,l) active with k | k
    · exact k.1 rfl
    · exact k.2.2
  exact Bool.noConfusion (lose.symm.trans val)

def keep (B : Finset (Bits c u)) := B.filter fun p => k u + 5 ≤ (fiber B p.1).card

theorem keep_sub (B : Finset (Bits c u)) : keep B ⊆ B := Finset.filter_subset _ _

theorem keep_fiber (B : Finset (Bits c u)) (i : Block c) :
    fiber (keep B) i = if k u + 5 ≤ (fiber B i).card then fiber B i else ∅ := by
  ext j; split <;> simp_all [keep]

theorem keep_live (B : Finset (Bits c u)) (i : Block c) :
    Live (keep B) i ↔ k u + 5 ≤ (fiber B i).card := by
  unfold Live; rw [keep_fiber]; split
  · omega
  · rw [Finset.card_empty]; omega

theorem keep_wide (B : Finset (Bits c u)) : Wide (keep B) := by
  intro i hi
  have t := (keep_live B i).mp hi
  rwa [keep_fiber, ite_eq_left t]

theorem keep_cost (sub : B ⊆ A) :
    B.card + reserve (keep B) * (k u + 4) ≤ (keep B).card + reserve A * (k u + 4) := by
  rw [← fiber_size B, ← fiber_size (keep B), reserve, reserve, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro i _
  have le := Finset.card_le_card (fiber_mono sub i)
  rw [keep_fiber]
  by_cases h : k u + 5 ≤ (fiber B i).card
  · rw [ite_eq_left h, ite_eq_left ((keep_live B i).mpr h),
      ite_eq_left (show Live A i by unfold Live; omega)]
  · rw [ite_eq_right h, ite_eq_right (mt (keep_live B i).mp h), Finset.card_empty]
    by_cases a : Live A i
    · rw [ite_eq_left a, one_mul, zero_mul]; omega
    · rw [ite_eq_right a, zero_mul]; unfold Live at a; omega

/-- Every block crossed by a two-bit step still contains enough freedom to
choose either value. Freeze to one in a surviving clause, to zero otherwise. -/
theorem freeze (rich : Rich h) (wide : Wide A) (base : Bits c u → Bool)
    (ρ : (Bits c u → Bool) → Bits c u → Bool) (r : Fix A B ρ)
    (count : B.card + 1 = A.card ∨ B.card + 2 = A.card) :
    ∃ σ base', Fix B (keep B) σ ∧
      (residual h A base ∘ ρ) ∘ σ = residual h (keep B) base' := by
  classical
  let D := keep B
  let base' := blend A base (ρ (fun _ => false))
  let survives (j : Fin c) := ∃ r, Live D (j,r)
  have sub := (keep_sub B).trans r.sub
  have old : ∀ i, Live D i → Live A i := fun i hi =>
    lt_of_lt_of_le hi (Finset.card_le_card (fiber_mono sub i))
  have choice : ∀ i, ∃ v : Word u, Live A i →
      h (blend (fiber B i) (row base' i) v) = decide (survives i.1) := by
    intro i
    by_cases act : Live A i
    · have hi := wide i act
      have loss := fiber_loss r.sub i
      have n : depth u < (fiber B i).card := by unfold k at hi; omega
      obtain ⟨v, hv⟩ := rich.point _ n (row base' i) (decide (survives i.1))
      exact ⟨v, fun _ => hv⟩
    · exact ⟨fun _ => false, fun h => (act h).elim⟩
  choose v hv using choice
  let σ := blend D (fun p => v p.1 p.2)
  have fr : Fix B D σ := by
    refine ⟨keep_sub _, fun i hi t => by simp [σ, blend, hi], ?_⟩
    intro i _ n; exact ⟨v i.1 i.2, fun t => by simp [σ, blend, n]⟩
  refine ⟨σ, base', fr, ?_⟩
  funext t
  have patch : blend A base (ρ (σ t)) = blend B base' (σ t) := by
    funext i
    by_cases hb : i ∈ B
    · simp [blend, hb, r.sub hb, r.keep i hb]
    by_cases ha : i ∈ A
    · obtain ⟨b, h⟩ := r.fixed i ha hb
      simp [blend, hb, base', ha, h]
    · simp [blend, hb, base', ha]
  have retained : ∀ i, Live D i → row (blend B base' (σ t)) i = row (blend D base' t) i := by
    intro i hi; funext j
    have eq : fiber D i = fiber B i := by
      rw [keep_fiber, ite_eq_left ((keep_live B i).mp hi)]
    have mem : (i,j) ∈ D ↔ (i,j) ∈ B := by rw [← mem_fiber, eq, mem_fiber]
    by_cases hb : (i,j) ∈ B <;> simp [row, blend, σ, mem, hb]
  have frozen : ∀ i, Live A i → ¬Live D i →
      h (row (blend B base' (σ t)) i) = decide (survives i.1) := by
    intro i act n
    have eq : row (blend B base' (σ t)) i = blend (fiber B i) (row base' i) (v i) := by
      funext j
      have no : (i,j) ∉ D := fun e => n (Finset.card_pos.mpr ⟨j, (mem_fiber _ _ _).mpr e⟩)
      simp [row, blend, σ, no]
    rw [eq]; exact hv i act
  apply Bool.eq_iff_iff.mpr
  rw [Function.comp_apply, Function.comp_apply, residual_true, residual_true]
  unfold Accept
  rw [patch]
  constructor
  · rintro yes j hj
    obtain ⟨r, hr, valid⟩ := yes j (by obtain ⟨s, hs⟩ := hj; exact ⟨s, old _ hs⟩)
    by_cases live : Live D (j,r)
    · exact ⟨r, live, by rw [← retained _ live]; exact valid⟩
    rw [frozen _ hr live] at valid
    have keep : survives j := hj
    simp [keep] at valid
  · rintro yes j ⟨r, hr⟩
    by_cases hj : survives j
    · obtain ⟨s, hs, valid⟩ := yes j hj
      exact ⟨s, old _ hs, by rw [retained _ hs]; exact valid⟩
    have n : ¬Live D (j,r) := fun t => hj ⟨r, t⟩
    exact ⟨r, hr, by rw [frozen _ hr n]; simp [hj]⟩

def formula (c : ℕ) (h : Word u → Bool) : Fn (Bits c u) :=
  residual h Finset.univ (fun _ => false)

theorem strategy (c : ℕ) (hu : 29 ≤ u) (rich : Rich h) :
    Freezable (k u + 4) Finset.univ (formula c h) (3*c) := by
  let inv := fun (S : Finset (Bits c u)) (F : Fn (Bits c u)) (b : ℕ) =>
    Wide S ∧ b = reserve S ∧ ∃ y, F = residual h S y
  have all : ∀ i : Block c, (fiber (Finset.univ : Finset (Bits c u)) i).card = u :=
    fun i => by simp [fiber]
  refine ⟨inv, ⟨fun i _ => by rw [all]; exact wide hu, ?_, ⟨_, rfl⟩⟩, ?_⟩
  · have pos : 0 < u := by omega
    simp [reserve, Live, all, pos, Block, mul_comm]
  · rintro S F b ⟨ws, rfl, y, rfl⟩ live
    refine ⟨mixed rich ws live y, ?_⟩
    intro B ρ fix count
    obtain ⟨σ, y', fr, eq⟩ := freeze rich ws y ρ fix count
    exact ⟨keep B, σ, reserve (keep B), fr, keep_cost fix.sub, keep_wide _, rfl, y', eq⟩

theorem formula_true (c : ℕ) (h : Word u → Bool) (hu : 0 < u) (t : Bits c u → Bool) :
    formula c h t = true ↔ ∀ j : Fin c, ∃ r : Fin 3, h (row t (j,r)) = false := by
  have live : ∀ i : Block c, Live (Finset.univ : Finset (Bits c u)) i := by
    intro i; simp [Live, fiber, hu]
  have eq : blend Finset.univ (fun _ => false) t = t := by funext; simp [blend]
  rw [formula, residual_true]
  simp [Accept, live, eq]

end Blocks
end
end ThreeSAT

namespace ThreeSAT.Blocks
noncomputable section
variable {c u : ℕ} {h : Word u → Bool}

/-- A whole clause contributes one plus a product of the three block values. -/
def factor (h : Word u → Bool) (x : Fin 3 → Word u) :=
  1 + ∏ r, bit (h (x r))

theorem factor_true (h : Word u → Bool) (x : Fin 3 → Word u) (p : ∃ r, h (x r) = false) :
    factor h x = 1 := by
  obtain ⟨r, hr⟩ := p
  unfold factor
  rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr, bit]), add_zero]

theorem factor_false (h : Word u → Bool) (x : Fin 3 → Word u) (p : ¬∃ r, h (x r) = false) :
    factor h x = 0 := by
  have all : ∀ r, h (x r) = true := by simpa using p
  simp [factor, all, bit, CharTwo.add_self_eq_zero]

def regroup (c u : ℕ) : (Bits c u → Bool) ≃ (Fin c → Fin 3 → Word u) where
  toFun t j r := row t (j,r)
  invFun t i := t i.1.1 i.1.2 i.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem expansion (hu : 0 < u) (t : Bits c u → Bool) :
    bit (formula c h t) = ∏ j, factor h (regroup c u t j) := by
  by_cases val : formula c h t = true
  · have all := (formula_true c h hu t).mp val
    rw [val, Finset.prod_eq_one (fun j _ => factor_true h (regroup c u t j) (all j))]; rfl
  · have no := mt (formula_true c h hu t).mpr val
    obtain ⟨j, n⟩ := not_forall.mp no
    have z : formula c h t = false := by simpa using val
    rw [z, Finset.prod_eq_zero (Finset.mem_univ j) (factor_false h _ n)]; rfl

theorem factor_sum (hu : 0 < u) (odd : FullDegree h) : (∑ x, factor h x) ≠ 0 := by
  let p : Fin 3 × Fin u := (0, ⟨0,hu⟩)
  have zero : (∑ _ : Fin 3 → Word u, (1 : ZMod 2)) = 0 := by
    rw [← Equiv.sum_comp (Equiv.curry (Fin 3) (Fin u) Bool) (fun _ => (1 : ZMod 2))]
    exact sum_ignore (fun _ => 1) p (by intros; rfl)
  unfold factor
  rw [Finset.sum_add_distrib, zero, zero_add,
    ← Fintype.prod_sum (fun (_ : Fin 3) (x : Word u) => bit (h x))]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => odd

/-- The highest ANF coefficient survives for arbitrarily many disjoint clauses. -/
theorem full (c : ℕ) (hu : 0 < u) (odd : FullDegree h) : FullDegree (formula c h) := by
  unfold FullDegree
  have eq : (∑ t, bit (formula c h t)) = ∑ x : Fin c → Fin 3 → Word u, ∏ j, factor h (x j) :=
    Fintype.sum_equiv (regroup c u) _ _ (fun t => expansion hu t)
  rw [eq, ← Fintype.prod_sum (fun (_ : Fin c) (x : Fin 3 → Word u) => factor h x)]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => factor_sum hu odd

end
end ThreeSAT.Blocks

namespace ThreeSAT
noncomputable section

/-- The three literals of each clause, with the low-to-high identifier bits
indexed by `some i` and the final sign bit indexed by `none`. -/
abbrev Input (w : ℕ) := Fin (clauses w) × Fin 3 × Option (Fin w)

def length (w : ℕ) := 3 * clauses w * (w+1)

theorem input_size (w : ℕ) : Fintype.card (Input w) = length w := by
  simp [Input, length]; ring

variable {w u c : ℕ}

def decode (x : Word w) : ℕ := ∑ i : Fin w, if x i then 2^i.val else 0

theorem decode_last (x : Word (u+1)) :
    decode x = decode (fun i : Fin u => x i.castSucc) + if x (Fin.last u) then 2^u else 0 := by
  rw [decode, Fin.sum_univ_castSucc]; rfl

theorem decode_lt (x : Word w) : decode x < 2^w := by
  induction w with
  | zero => simp [decode]
  | succ n ih =>
    have := ih (fun i => x i.castSucc)
    rw [decode_last, pow_succ]; split <;> omega

theorem decode_inj : Function.Injective (@decode w) := by
  induction w with
  | zero => intro x y _; funext i; exact Fin.elim0 i
  | succ n ih =>
    intro x y eq
    let a : Word n := fun i => x i.castSucc
    let b : Word n := fun i => y i.castSucc
    have ha := decode_lt a; have hb := decode_lt b
    rw [decode_last, decode_last] at eq
    change decode a + _ = decode b + _ at eq
    have h : decode a = decode b ∧ x (Fin.last n) = y (Fin.last n) := by
      cases hx : x (Fin.last n) <;> cases hy : y (Fin.last n) <;> simp [hx, hy] at eq ⊢ <;> omega
    funext i
    refine Fin.lastCases h.2 ?_ i
    intro j; exact congrFun (ih h.1) j

theorem invalid (x : Word w) : decode x = 0 ↔ ∀ i, x i = false := by
  have zero : decode (fun _ : Fin w => false) = 0 := by simp [decode]
  exact ⟨fun h => congrFun (decode_inj (h.trans zero.symm)), fun h => by rw [funext h, zero]⟩

def number (x : Input w → Bool) (j : Fin (clauses w)) (r : Fin 3) :=
  decode (fun i => x (j,r,some i))

/-- All identifiers must be nonzero, even for unused literals. An assignment to
natural numbers is only queried on identifiers 1 through `2^w - 1`. -/
def Satisfiable (x : Input w → Bool) : Prop :=
  (∀ j r, number x j r ≠ 0) ∧
    ∃ a : ℕ → Bool, ∀ j, ∃ r, a (number x j r) ≠ x (j,r,none)

open scoped Classical in
def SAT3 (w : ℕ) : Fn (Input w) := fun x => decide (Satisfiable x)

@[simp] theorem sat_true (x : Input w → Bool) : SAT3 w x = true ↔ Satisfiable x := by
  classical exact decide_eq_true_iff

def high (x : Word u) : Word (u+1) := Fin.snoc x true

def key (x : Word u) := 2^u + decode x

theorem high_key (x : Word u) : decode (high x) = key x := by
  rw [decode_last]; simp [high, key, add_comm]

theorem key_ne (x : Word u) : key x ≠ 0 := by unfold key; positivity

theorem key_inj : Function.Injective (@key u) := fun _ _ h => decode_inj (Nat.add_left_cancel h)

abbrev Label (h : Word u → Bool) (c : ℕ) := (↥(support h)) ⊕ Fin c

/-- Number the forced unit clauses first, then the free clauses. -/
def label (h : Word u → Bool) (hc : (support h).card + c = clauses (u+1))
    (j : Fin (clauses (u+1))) : Label h c :=
  if z : j.val < (support h).card then
    Sum.inl ((Fintype.equivFin (↥(support h))).symm ⟨j.val, by simpa using z⟩)
  else Sum.inr ⟨j.val - (support h).card, by omega⟩

theorem label_surj (h : Word u → Bool) (hc : (support h).card + c = clauses (u+1)) :
    Function.Surjective (label h hc) := by
  rintro (x | j)
  · let i := Fintype.equivFin (↥(support h)) x
    have hi : i.val < (support h).card := by simpa using i.isLt
    refine ⟨⟨i.val, by omega⟩, ?_⟩
    rw [label, dite_eq_left hi]
    exact congrArg Sum.inl ((Fintype.equivFin (↥(support h))).symm_apply_apply x)
  · refine ⟨⟨(support h).card + j.val, by omega⟩, ?_⟩
    rw [label, dite_eq_right (show ¬(support h).card + j.val < (support h).card by omega)]
    congr 1; ext; dsimp; omega

variable {h : Word u → Bool} {hc : (support h).card + c = clauses (u+1)}

def ident (t : Bits c u → Bool) (r : Fin 3) : Label h c → Word u
  | .inl z => z.val
  | .inr i => Blocks.row t (i,r)

def sign : Label h c → Bool
  | .inl _ => true
  | .inr _ => false

def embed (h : Word u → Bool) (hc : (support h).card + c = clauses (u+1))
    (t : Bits c u → Bool) : Input (u+1) → Bool
  | (j, _, none) => sign (label h hc j)
  | (j, r, some i) => high (ident t r (label h hc j)) i

theorem embed_number (t : Bits c u → Bool) (j : Fin (clauses (u+1))) (r : Fin 3) :
    number (embed h hc t) j r = key (ident t r (label h hc j)) := high_key _

theorem embed_projection (h : Word u → Bool) (hc : (support h).card + c = clauses (u+1)) :
    Projection Finset.univ (embed h hc) := by
  rintro ⟨j,r,_ | i⟩ _
  · exact .inl ⟨_, fun _ => rfl⟩
  · simp only [embed]
    cases label h hc j with
    | inl x => exact .inl ⟨high x.val i, fun _ => rfl⟩
    | inr l =>
      induction i using Fin.lastCases with
      | last => exact .inl ⟨true, by intro t; simp [high]⟩
      | cast k => exact .inr ⟨((l,r),k), id, by intro t; simp [high, ident, Blocks.row]⟩

/-- The single-high-bit injection and the negative unit clauses realize precisely
the product of negated gadget triples, for every assignment of the free input. -/
theorem embed_correct (hu : 0 < u) (h : Word u → Bool)
    (hc : (support h).card + c = clauses (u+1)) :
    SAT3 (u+1) ∘ embed h hc = Blocks.formula c h := by
  classical
  funext t
  apply Bool.eq_iff_iff.mpr
  rw [Function.comp_apply, sat_true, Blocks.formula_true c h hu]
  constructor
  · rintro ⟨_, a, ha⟩
    have hit : ∀ l : Label h c, ∃ r, a (key (ident t r l)) ≠ sign l := by
      intro l; obtain ⟨j, rfl⟩ := label_surj h hc l
      obtain ⟨r, hr⟩ := ha j
      rw [embed_number] at hr; exact ⟨r, hr⟩
    intro j
    obtain ⟨r, hr⟩ := hit (.inr j)
    change a (key (Blocks.row t (j,r))) ≠ false at hr
    refine ⟨r, ?_⟩
    by_contra! n
    have mem : Blocks.row t (j,r) ∈ support h := by simp [support, n]
    obtain ⟨_, bad⟩ := hit (.inl ⟨_, mem⟩)
    change a (key (Blocks.row t (j,r))) ≠ true at bad
    grind
  · intro ok
    let a : ℕ → Bool := fun n => decide (¬∃ z : Word u, h z = true ∧ key z = n)
    refine ⟨fun j r => by rw [embed_number]; exact key_ne _, a, ?_⟩
    intro j; simp only [embed_number, embed]
    cases label h hc j with
    | inl z =>
      have hz := (Finset.mem_filter.mp z.property).2
      refine ⟨0, ?_⟩
      change a (key z.val) ≠ true
      simp only [a, ne_eq, decide_eq_true_iff, not_not]; exact ⟨z.val, hz, rfl⟩
    | inr l =>
      obtain ⟨r, hr⟩ := ok l
      refine ⟨r, ?_⟩
      change a (key (Blocks.row t (l,r))) ≠ false
      have no : ¬∃ z : Word u, h z = true ∧ key z = key (Blocks.row t (l,r)) := by
        rintro ⟨z, hz, he⟩; rw [key_inj he, hr] at hz; contradiction
      simp [a, no]

end
end ThreeSAT

namespace ThreeSAT

/-- The helper budget plus the weighted and nonlinear bounds, with the half-unit
of rounding retained until the final absorption. -/
theorem parameter_bound {u s c size : ℕ} (hu : 29 ≤ u)
    (split : s + c = clauses (u + 1)) (sparse : 3*u*s ≤ 2 * clauses (u+1))
    (lower : 5 * (c * 3 * u) ≤ 2 * size + 4 * (3*c * (k u + 4)) + 1) :
    5 * length (u+1) ≤ 2 * size + 24 * clauses (u+1) * Nat.clog 2 (u+1) + 138 * clauses (u+1) := by
  have pos : 0 < clauses (u+1) := by
    have := Sampling.pow_big hu; rw [clauses, pow_succ]; omega
  have eq : length (u+1) = c*3*u + 6 * clauses (u+1) + 3*u*s := by
    rw [length, ← split]; ring
  have loss : 4 * (3*c * (k u + 4)) ≤
      24 * clauses (u+1) * Nat.clog 2 (u+1) + 96 * clauses (u+1) := by
    rw [show 4 * (3*c * (k u + 4)) = 24*c*Nat.clog 2 u + 96*c by unfold k depth; ring]
    have le : c ≤ clauses (u+1) := by omega
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ le)
      (Nat.clog_mono_right 2 (Nat.le_succ u))) (Nat.mul_le_mul_left _ le)
  omega

/-- Theorem 2 in exact integer form, with no truncation or rounding. -/
theorem binary_three_sat_integer (w : ℕ) (hw : 30 ≤ w)
    (C : Circuit Finset.univ (SAT3 w)) :
    5 * length w ≤ 2 * C.size + 24 * clauses w * Nat.clog 2 w + 138 * clauses w := by
  cases w with
  | zero => omega
  | succ u =>
    have hu : 29 ≤ u := by omega
    obtain ⟨h, odd, rich, small⟩ := sparse_gadget hu
    have le : (support h).card ≤ clauses (u+1) := by
      have := Nat.mul_le_mul_right (support h).card (show 2 ≤ 3*u by omega)
      omega
    let c := clauses (u+1) - (support h).card
    have hc : (support h).card + c = clauses (u+1) := Nat.add_sub_of_le le
    have eq := embed_correct (by omega : 0 < u) h hc
    have full : FullDegree (SAT3 (u+1) ∘ embed h hc) := by
      rw [eq]; exact Blocks.full c (by omega) odd
    have freeze : Freezable (k u + 4) Finset.univ (SAT3 (u+1) ∘ embed h hc) (3*c) := by
      rw [eq]; exact Blocks.strategy c hu rich
    have lower := projected_bound C (embed_projection h hc) full freeze
    simp only [Bits, Block, Fintype.card_prod, Fintype.card_fin] at lower
    exact parameter_bound hu hc small lower

end ThreeSAT
