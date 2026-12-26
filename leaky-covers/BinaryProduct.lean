module

public import BinaryRemainder
public import CylinderSyndrome

@[expose] public section
namespace LeakyCovers.BinaryProduct
open Polynomial BinaryRemainder

/-! Fixed-width field operations, most significant bit first. As in
`BinaryRemainder`, the counter charges one per XOR or data-bit test, not
list bookkeeping, integer arithmetic or the mathematical encoding maps. -/

def add (xs ys : List Bool) : List Bool × ℕ := xorFront ys xs

/-- Accumulate the low rows first. With `n` lower multiplier bits already
processed the partial product has width `xs.length + n`, so XOR into its
front adds exactly the row shifted by `n`. Keep a leading zero for the next row. -/
def rows (xs : List Bool) : List Bool → List Bool × ℕ
  | [] => (List.replicate xs.length false, 0)
  | false :: ys =>
    let r := rows xs ys
    (false :: r.1, r.2 + 1)
  | true :: ys =>
    let r := rows xs ys
    let t := xorFront xs r.1
    (false :: t.1, r.2 + t.2 + 1)

/-- `bs` omits the leading one of the modulus. -/
def mul (bs xs ys : List Bool) : List Bool × ℕ :=
  let r := rows xs ys
  let t := remainder r.1 bs
  (t.1, r.2 + t.2)

/-- Emit the constant coefficient, then multiply the state by `ys`.
No multiplication is needed after the last output. -/
def stream (bs ys : List Bool) : ℕ → List Bool → List Bool × ℕ
  | 0, _ => ([], 0)
  | 1, xs => ([xs.getLast?.getD false], 1)
  | t+2, xs =>
    let r := mul bs xs ys
    let u := stream bs ys (t+1) r.1
    (xs.getLast?.getD false :: u.1, r.2 + u.2 + 1)

example : add [true, false] [true, true] = ([false, true], 2) := by decide
example : mul [true, true] [true, false] [true, false] = ([true, true], 8) := by decide
example : stream [true, true] [true, false] 4 [false, true] =
    ([true, false, true, true], 26) := by decide

noncomputable section

/-- Polynomial represented by a bit string, allowing leading zeros. -/
def value : List Bool → (ZMod 2)[X]
  | [] => 0
  | false :: xs => value xs
  | true :: xs => value xs + X ^ xs.length

theorem degree_value (xs : List Bool) : (value xs).degree < ↑xs.length := by
  induction xs with
  | nil => simp [value]
  | cons b xs ih =>
    have lt := WithBot.coe_lt_coe.mpr (Nat.lt_succ_self xs.length)
    cases b
    · exact ih.trans lt
    · apply (degree_add_le _ _).trans_lt
      rw [degree_X_pow]
      exact max_lt (ih.trans lt) lt

private theorem digits_add_X_pow (p : (ZMod 2)[X]) {m n : ℕ} (h : m ≤ n) :
    digits (p + X ^ n) m = digits p m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [digits, digits, coeff_add, coeff_X_pow, ite_eq_right (by omega), add_zero, ih (by omega)]

theorem digits_value (xs : List Bool) : digits (value xs) xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hz := (degree_lt_iff_coeff_zero _ _).mp (degree_value xs) _ le_rfl
    cases b
    · rw [value, List.length_cons, digits, hz, ih]; rfl
    · rw [value, List.length_cons, digits, coeff_add, hz, zero_add, coeff_X_pow_self,
        digits_add_X_pow _ le_rfl, ih]; rfl

private theorem coeff_of_digits {p q : (ZMod 2)[X]} {n : ℕ} (h : digits p n = digits q n)
    {i : ℕ} (hi : i < n) : p.coeff i = q.coeff i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [digits, digits, List.cons.injEq] at h
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | lt
    · exact (show ∀ a b : ZMod 2, bit a = bit b → a = b by decide) _ _ h.1
    · exact ih h.2 lt

theorem value_digits {p : (ZMod 2)[X]} {n : ℕ} (hp : p.degree < ↑n) :
    value (digits p n) = p := by
  have hd := digits_value (digits p n)
  have hv := degree_value (digits p n)
  rw [length_digits] at hd hv
  ext i
  rcases lt_or_ge i n with hi | hi
  · exact coeff_of_digits hd hi
  · rw [(degree_lt_iff_coeff_zero _ _).mp hv i hi, (degree_lt_iff_coeff_zero _ _).mp hp i hi]

private theorem product_lt {p q : (ZMod 2)[X]} {m n : ℕ}
    (hp : p.degree < ↑m) (hq : q.degree ≤ ↑n) : (p*q).degree < ↑(m+n) := by
  apply (degree_mul_le _ _).trans_lt
  rw [Nat.cast_add]
  exact (add_le_add le_rfl hq).trans_lt
    (WithBot.add_lt_add_of_lt_of_le WithBot.coe_ne_bot hp le_rfl)

private theorem pad {p : (ZMod 2)[X]} {n : ℕ} (hp : p.degree < ↑n) :
    digits p (n+1) = false :: digits p n := by
  rw [digits, (degree_lt_iff_coeff_zero _ _).mp hp n le_rfl]; rfl

theorem add_digits (p q : (ZMod 2)[X]) (n : ℕ) :
    add (digits p n) (digits q n) = (digits (p + q) n, n) := by
  simpa only [add, Nat.add_zero, pow_zero, mul_one, CharTwo.sub_eq_add] using
    xorFront_digits p q n 0

/-- One test for each multiplier bit, and one full row of XORs for each one. -/
theorem rows_spec {p : (ZMod 2)[X]} {m : ℕ} (hp : p.degree < ↑m) (ys : List Bool) :
    (rows (digits p m) ys).1 = digits (p * value ys) (m + ys.length) ∧
    (rows (digits p m) ys).2 ≤ ys.length * (m+1) := by
  induction ys with
  | nil =>
    have hz (k : ℕ) : digits 0 k = List.replicate k false := by
      induction k with
      | zero => rfl
      | succ k ih => rw [digits, coeff_zero, ih, List.replicate_succ]; rfl
    simp [rows, length_digits, value, hz]
  | cons b ys ih =>
    obtain ⟨he, hc⟩ := ih
    have hl := product_lt hp (degree_value ys).le
    rw [List.length_cons, Nat.succ_mul, ← Nat.add_assoc]
    cases b
    · simp only [rows, value, he, pad hl]
      exact ⟨trivial, by omega⟩
    · have hs := product_lt hp (degree_X_pow (R := ZMod 2) ys.length).le
      have ht := (degree_add_le _ _).trans_lt (max_lt hl hs)
      simp only [rows, value, he, xorFront_digits, CharTwo.sub_eq_add, mul_add p, pad ht]
      exact ⟨trivial, by omega⟩

variable {f p q : (ZMod 2)[X]}

theorem add_spec (hf : f.Monic) (hp : p.degree < ↑f.natDegree) (hq : q.degree < ↑f.natDegree) :
    add (digits p f.natDegree) (digits q f.natDegree) =
      (digits ((p + q) %ₘ f) f.natDegree, f.natDegree) := by
  have h : (p + q).degree < f.degree := by
    rw [degree_eq_natDegree hf.ne_zero]
    exact (degree_add_le _ _).trans_lt (max_lt hp hq)
  rw [(modByMonic_eq_self_iff hf).mpr h, add_digits]

/-- Schoolbook multiplication followed by long division. Each phase uses at
most `d` tests and `d^2` XORs for width `d`. -/
theorem mul_spec (hf : f.Monic) (hp : p.degree < ↑f.natDegree) (hq : q.degree < ↑f.natDegree) :
    let d := f.natDegree
    let r := mul (tailBits f) (digits p d) (digits q d)
    r.1 = digits ((p*q) %ₘ f) d ∧ r.2 ≤ 2 * (d * (d+1)) ∧ ((p*q) %ₘ f).degree < ↑d := by
  obtain ⟨he, hc⟩ := rows_spec hp (digits q f.natDegree)
  rw [value_digits hq, length_digits] at he
  rw [length_digits] at hc
  obtain ⟨hr, ht, hd⟩ := remainder_spec (product_lt hp hq.le) hf
  rw [min_eq_right (Nat.le_add_left _ _)] at hr hd
  rw [Nat.add_sub_cancel] at ht
  simp only [mul, he, hr]
  exact ⟨trivial, by omega, hd⟩

private theorem rep_degree (hf : f.Monic) (a : AdjoinRoot f) :
    (AdjoinRoot.modByMonicHom hf a).degree < ↑f.natDegree := by
  obtain ⟨x, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [AdjoinRoot.modByMonicHom_mk, ← degree_eq_natDegree hf.ne_zero]
  exact degree_modByMonic_lt _ hf

/-- Every fixed-width string occurs once, so running through all ordered
pairs of strings also runs through all ordered pairs of field elements. -/
def code (hf : f.Monic) : AdjoinRoot f ≃ {xs : List Bool // xs.length = f.natDegree} where
  toFun a := ⟨digits (AdjoinRoot.modByMonicHom hf a) f.natDegree, length_digits _ _⟩
  invFun xs := AdjoinRoot.mk f (value xs.val)
  left_inv a := by
    dsimp only
    rw [value_digits (rep_degree hf a), AdjoinRoot.mk_leftInverse hf a]
  right_inv xs := by
    obtain ⟨xs, hx⟩ := xs
    apply Subtype.ext
    have h : (value xs).degree < f.degree := by
      rw [degree_eq_natDegree hf.ne_zero, ← hx]
      exact degree_value _
    dsimp only
    rw [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hf).mpr h, ← hx, digits_value]

theorem add_code (hf : f.Monic) (a b : AdjoinRoot f) :
    add (code hf a).val (code hf b).val = ((code hf (a+b)).val, f.natDegree) := by
  simp only [code, Equiv.coe_fn_mk, map_add, add_digits]

theorem mul_code (hf : f.Monic) (a b : AdjoinRoot f) :
    let r := mul (tailBits f) (code hf a).val (code hf b).val
    r.1 = (code hf (a*b)).val ∧ r.2 ≤ 2 * (f.natDegree * (f.natDegree+1)) := by
  obtain ⟨he, hc, _⟩ := mul_spec hf (rep_degree hf a) (rep_degree hf b)
  refine ⟨he.trans ?_, hc⟩
  rw [← AdjoinRoot.modByMonicHom_mk hf, map_mul, AdjoinRoot.mk_leftInverse hf a,
    AdjoinRoot.mk_leftInverse hf b]
  rfl

/-- Projection to the final bit of a polynomial-basis word. -/
def projection (hf : f.Monic) : AdjoinRoot f →ₗ[ZMod 2] ZMod 2 :=
  (lcoeff (ZMod 2) 0).comp (AdjoinRoot.modByMonicHom hf)

theorem projection_one (hf : f.Monic) (hd : 0 < f.natDegree) :
    projection hf 1 = 1 := by
  have h : (1 : (ZMod 2)[X]).degree < f.degree := by
    rw [degree_one, degree_eq_natDegree hf.ne_zero]
    exact WithBot.coe_lt_coe.mpr hd
  change (AdjoinRoot.modByMonicHom hf 1).coeff 0 = 1
  rw [← map_one (AdjoinRoot.mk f), AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff hf).mpr h, AddMonoidAlgebra.coeff_one_zero]

private theorem last_digits (p : (ZMod 2)[X]) {n : ℕ} (hn : 0 < n) :
    (digits p n).getLast?.getD false = bit (p.coeff 0) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [digits, List.getLast?_cons_of_ne_nil (by
        intro h
        have := congrArg List.length h
        rw [length_digits, List.length_nil] at this
        omega)]
      exact ih (by omega)

/-- Emit `t` projected powers in order with at most `t-1` products. -/
theorem stream_spec (hf : f.Monic) (hd : 0 < f.natDegree) (a b : AdjoinRoot f) (t : ℕ) :
    let r := stream (tailBits f) (code hf b).val t (code hf a).val
    r.1 = List.ofFn (fun i : Fin t => bit (projection hf (a * b^i.val))) ∧
    r.2 ≤ (t-1) * (2 * (f.natDegree * (f.natDegree+1))) + t := by
  have last (x : AdjoinRoot f) : (code hf x).val.getLast?.getD false = bit (projection hf x) :=
    last_digits _ hd
  induction t generalizing a with
  | zero => simp [stream]
  | succ t ih =>
    cases t with
    | zero => simp [stream, List.ofFn_succ, last]
    | succ t =>
      obtain ⟨he, hc⟩ := mul_code hf a b
      obtain ⟨hu, ht⟩ := ih (a*b)
      simp only [stream, last, he, hu, List.ofFn_succ, Fin.val_zero, pow_zero, mul_one,
        Fin.val_succ, pow_succ', mul_assoc]
      refine ⟨trivial, ?_⟩
      rw [Nat.succ_sub_one, Nat.succ_mul]
      rw [Nat.succ_sub_one] at ht
      omega

/-- The first modulus returned by the bit search works for every binary
field of the specified size. The code is a bijection, and the stream
computes the syndrome for a nonzero linear projection. The search is
one-time setup; the arithmetic and stream counters do not repeat it. -/
theorem field_spec {d : ℕ} (hd : 0 < d) (F : Type*) [Field F] [Algebra (ZMod 2) F]
    [Fintype F] (size : Fintype.card F = 2^d) :
    ∃ f : (ZMod 2)[X], (findBits d).1 = some (true :: tailBits f) ∧
      f.Monic ∧ f.natDegree = d ∧ Irreducible f ∧
      ∃ (enc : F ≃ {xs : List Bool // xs.length = d}) (π : F →ₗ[ZMod 2] ZMod 2), π ≠ 0 ∧
        ∀ a b : F,
          add (enc a).val (enc b).val = ((enc (a+b)).val, d) ∧
          (mul (tailBits f) (enc a).val (enc b).val).1 = (enc (a*b)).val ∧
          (mul (tailBits f) (enc a).val (enc b).val).2 ≤ 2 * (d * (d+1)) ∧
          ∀ t : ℕ,
            let r := stream (tailBits f) (enc b).val t (enc a).val
            r.1 = List.ofFn (fun i : Fin t => bit (π (a * b^i.val))) ∧
            r.2 ≤ (t-1) * (2 * (d * (d+1))) + t := by
  obtain ⟨⟨f, _, found, hf, deg, irr⟩, _⟩ := find_spec hd
  subst d
  rw [digits, hf.coeff_natDegree] at found
  refine ⟨f, found, hf, rfl, irr, ?_⟩
  have : Fact (Irreducible f) := ⟨irr⟩
  have := (AdjoinRoot.powerBasis hf.ne_zero).finite
  have := Module.finite_of_finite (ZMod 2) (M := AdjoinRoot f)
  let _ := Fintype.ofFinite (AdjoinRoot f)
  have card : Fintype.card F = Fintype.card (AdjoinRoot f) := by
    rw [size, Module.card_eq_pow_finrank (K := ZMod 2) (V := AdjoinRoot f), ZMod.card,
      (AdjoinRoot.powerBasis hf.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  let e := FiniteField.algEquivOfCardEq 2 card
  refine ⟨e.toEquiv.trans (code hf), (projection hf).comp e.toLinearMap, ?_, ?_⟩
  · intro h
    have h1 := DFunLike.congr_fun h 1
    simp [projection_one hf hd] at h1
  · intro a b
    obtain ⟨he, hc⟩ := mul_code hf (e a) (e b)
    refine ⟨?_, ?_, hc, ?_⟩
    · have ha := add_code hf (e a) (e b)
      rw [← map_add] at ha
      exact ha
    · rw [← map_mul] at he
      exact he
    · intro t
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul, map_pow]
      exact stream_spec hf hd (e a) (e b) t

open CylinderSyndrome in
private theorem scale_projection (t s : ℕ)
    (π : Extension t s →ₗ[ZMod 2] ZMod 2) (hp : π ≠ 0) :
    ∃ c : Extension t s, c ≠ 0 ∧ ∀ x, π (c*x) = CylinderSyndrome.projection t s x := by
  let e := (basis t s).equivFun
  let L (a : Extension t s) := π.comp (LinearMap.mul (ZMod 2) (Extension t s) a)
  let v (a : Extension t s) := e.symm (fun i => L a (basis t s i))
  have inj : Function.Injective v := by
    intro a b he
    have eq : L a = L b := by
      apply (basis t s).ext
      exact congrFun (e.symm.injective he)
    by_contra h
    apply hp
    ext z
    let x := (a-b)⁻¹*z
    have hx : (a-b)*x = z := mul_inv_cancel_left₀ (sub_ne_zero.mpr h) _
    have hπ : π (a*x) = π (b*x) := DFunLike.congr_fun eq x
    rw [← hx, sub_mul, map_sub, hπ, sub_self]
    rfl
  obtain ⟨c,hc⟩ := Finite.surjective_of_injective inj
    (e.symm (fun i => CylinderSyndrome.projection t s (basis t s i)))
  have eq : L c = CylinderSyndrome.projection t s := by
    apply (basis t s).ext
    exact congrFun (e.symm.injective hc)
  have acts (x : Extension t s) : π (c*x) = CylinderSyndrome.projection t s x :=
    DFunLike.congr_fun eq x
  refine ⟨c, ?_, acts⟩
  intro hz
  apply projection_ne t s
  ext x
  rw [← acts, hz, zero_mul, map_zero]
  rfl

open CylinderSyndrome in
/-- Every ordered pair of width-d strings occurs exactly once. The first
coordinate is reindexed to realize the prescribed projection, so the statement
identifies the original sample with multiplicities, not just its bias. -/
theorem sample_spec (t s : ℕ) :
    let d := dimension t s
    let Bits := {xs : List Bool // xs.length = d}
    ∃ (bs : List Bool) (seeds : Seed t s ≃ Bits × Bits),
      (findBits d).1 = some (true :: bs) ∧
      ∀ p : Seed t s,
        let r := stream bs (seeds p).2.val t (seeds p).1.val
        r.1 = List.ofFn (fun i => bit (words t s p i)) ∧
        r.2 ≤ (t-1) * (2 * (d * (d+1))) + t := by
  let _ : Fintype (Extension t s) := Fintype.ofFinite _
  obtain ⟨f,found,_,_,_,enc,π,hπ,arith⟩ :=
    field_spec (dim_pos t s) (Extension t s) (field_card t s)
  obtain ⟨c,hc,acts⟩ := scale_projection t s π hπ
  let scale : Extension t s ≃ Extension t s := Equiv.ofBijective (fun x => c*x)
    ⟨fun _ _ h => mul_left_cancel₀ hc h, fun y => ⟨c⁻¹*y, mul_inv_cancel_left₀ hc _⟩⟩
  let e := (names t s).trans enc
  refine ⟨tailBits f, Equiv.prodCongr ((names t s).trans (scale.trans enc)) e, found, ?_⟩
  intro p
  have hr := (arith (c * names t s p.1) (names t s p.2)).2.2.2 t
  simp only [mul_assoc, acts] at hr
  exact hr

end
end LeakyCovers.BinaryProduct
