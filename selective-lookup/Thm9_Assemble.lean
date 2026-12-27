module

public import Thm9_Proto
public import Thm8_Assemble

/-!
# Theorem 9: choosing the cylinder after seeing the table, with responses

Paper, "Consistency", second half. The message indicator of Theorem 8 is replaced by
`A_{u v}`, the indicator that the encoder receiving `v` emits `u`; this does not use the
table. The response `v` is attached to each refined cylinder, so on that cylinder the
indicator agrees with "`u` is the consistent forced string". The first weighted sum is
still `E W₀` by unique consistency, and the maximum is now taken over the
`N' = 2^q |𝓕 m|` mask and response pairs.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {b B : ℕ}

/-! ### Finite strings as streams -/

/-- A bit vector as a stream, padded with zeros. -/
def padf {n : ℕ} (y : Fin n → Bool) : ℕ → Bool := fun i => if h : i < n then y ⟨i, h⟩ else false

/-- The first `n` bits of a stream. -/
def restrF (n : ℕ) (u : ℕ → Bool) : Fin n → Bool := fun i => u i.1

theorem padf_restrF {n : ℕ} {u : ℕ → Bool} (h : ∀ i, n ≤ i → u i = false) :
    padf (restrF n u) = u := by
  funext i
  by_cases hi : i < n
  · simp [padf, restrF, hi]
  · simp [padf, hi, h i (by omega)]

theorem padf_restrF_streamOf {n : ℕ} {l : List Bool} (h : l.length ≤ n) :
    padf (restrF n (streamOf l)) = streamOf l :=
  padf_restrF fun _ hi => streamOf_eq_false (le_trans h hi)

theorem padf_injective {n : ℕ} {y y' : Fin n → Bool} (h : padf y = padf y') : y = y' := by
  funext i
  have hi := congrFun h i.1
  simpa [padf, i.2] using hi

/-! ### Changing the indicator -/

theorem fiberZ_congr_indicator {I A : Type*} [Fintype A] {U U' : Type*}
    (C : Finset (I → A)) (R : Finset I) (W : (I → A) → ℝ)
    (U₀ : (I → A) → U) (u : U) (U₀' : (I → A) → U') (u' : U')
    (h : ∀ x ∈ C, (U₀ x = u ↔ U₀' x = u')) (g : A → Bool) :
    fiberZ C R W U₀ u g = fiberZ C R W U₀' u' g := by
  have key : ∀ f : (I → A) → ℝ,
      (𝔼 x ∈ C, if U₀ x = u then f x else (0 : ℝ)) = 𝔼 x ∈ C, if U₀' x = u' then f x else 0 := by
    intro f
    refine expect_congr rfl fun x hx => ?_
    by_cases hh : U₀ x = u
    · have hh' := (h x hx).mp hh
      simp [hh, hh']
    · have hh' : ¬ (U₀' x = u') := fun c => hh ((h x hx).mpr c)
      simp [hh, hh']
  rw [fiberZ, fiberZ, fiberQ, fiberQ, fiberWeight, fiberWeight,
    key (fun x => fiberCharacter (fiberOdd R x) g), key (fun x => W x)]

/-! ### The indicator that the encoder emits `u` on receiving `v` -/

/-- `A_{u v}(x)`: the encoder, receiving the response string `v`, emits `u`. -/
def respIndic (enc : Tuple b B → EncProc) {r q : ℕ}
    (y : Fin r → Bool) (vv : Fin q → Bool) (x : Tuple b B) : Bool :=
  decide (padf y = streamOf (encStream (enc x) (padf vv)))

theorem respIndic_iff (enc : Tuple b B → EncProc) {r q : ℕ}
    (y : Fin r → Bool) (vv : Fin q → Bool) (x : Tuple b B) :
    respIndic enc y vv x = true ↔ padf y = streamOf (encStream (enc x) (padf vv)) := by
  simp [respIndic]

/-- Coefficients of the cylinder polynomial for a mask and response pair. -/
def cylCoeff9 (W : Tuple b B → ℝ) (enc : Tuple b B → EncProc) {r q : ℕ}
    (y : Fin r → Bool) (x : Tuple b B) (z : Mask b B × (Fin q → Bool)) :
    Finset (Word b) → ℝ :=
  zCoeff (cyl z.1 x) z.1.1 W (respIndic enc y z.2) true

/-! ### The assembled bound -/

set_option maxHeartbeats 2000000 in
theorem corr9_sq_le_family (hb : 2 ≤ b) (hB : 1 ≤ B) {t r q : ℕ} (S : Finset ℕ)
    (𝓕 : ℕ → Finset (Mask b B))
    (hex : ∀ m, ∀ ω ∈ 𝓕 m, ω.Exact (ellOf b) ∧ ω.1.card = m)
    (hcov : ∀ P : Finset (Pos b B), P.card ≤ t →
      ∃ m ∈ S, ∃ ω ∈ 𝓕 m, ∀ p ∈ P, ¬ ω.free p)
    (k : ℕ → ℕ) (hk : ∀ m, 1 ≤ k m) (B' : ℝ)
    (hsize : ∀ m, (2 : ℝ) ^ q * ((𝓕 m).card : ℝ) ≤ exp (B' * k m))
    {T : PubTree} {enc : Tuple b B → EncProc} {dec : Table b → DecProc (Pos b B)}
    (hleg : Legal9 b B t r q T enc dec) :
    corr9 enc dec ^ 2 ≤ (𝔼 x, weight0 b B (ellOf b) (nOf b B) x) *
      ((2 : ℝ) ^ r * ∑ m ∈ S, exp B' * (2 * k m - 1) ^ m * (exp m / (b : ℝ) ^ m)) := by
  obtain ⟨hfc, hbc, henc, hdec, hdep⟩ := hleg
  set W := weight0 b B (ellOf b) (nOf b B) with hWdef
  have hWpos : ∀ x, 0 < W x := weight0_pos b B _ _ (by omega)
  -- the forced runs
  set tr : Table b → (Fin r → Bool) → PTree (Pos b B) (Bool × List Bool) :=
    fun g y => decForced (dec g) (padf y) with htrdef
  have htrdepth : ∀ g y, (tr g y).depth ≤ t := fun g y =>
    le_trans (decForced_depth _ _) (hdep g)
  have htrresp : ∀ g y x, (((tr g y).eval (bits x)).2).length ≤ q := fun g y x =>
    le_trans (decForced_response_length (bits x) (dec g) T (hdec g) _) hbc
  -- the consistent forced string
  have hex2 : ∀ (g : Table b) (x : Tuple b B), ∃ y : Fin r → Bool,
      runProto (bits x) (dec g) (enc x) = ((tr g y).eval (bits x)).1 ∧
      ∀ y' : Fin r → Bool,
        (y = y' ↔ ConsistentStr (bits x) (dec g) (enc x) (padf y')) := by
    intro g x
    obtain ⟨u₀, h1, h2, h3⟩ := proto_consistent (bits x) (dec g) T (enc x) (hdec g) (henc x)
    have hu0 : padf (restrF r u₀) = u₀ := by
      refine padf_restrF fun i hi => ?_
      rw [h2]
      refine streamOf_eq_false (le_trans ?_ hi)
      exact le_trans (encStream_length_le (enc x) T (henc x) _) hfc
    refine ⟨restrF r u₀, ?_, ?_⟩
    · rw [htrdef]; simp only []; rw [hu0]; exact h1
    · intro y'
      constructor
      · rintro rfl; rw [hu0]; exact h2
      · intro hc
        have hthis := h3 _ hc
        exact padf_injective (by rw [hu0, hthis])
  choose Y hYrun hYchar using hex2
  -- the mask choice
  have hchoose : ∀ P : Finset (Pos b B), ∃ ω : Mask b B, P.card ≤ t →
      ∃ m ∈ S, ω ∈ 𝓕 m ∧ ∀ p ∈ P, ¬ ω.free p := by
    intro P
    by_cases hP : P.card ≤ t
    · obtain ⟨m, hm, ω, hω, hav⟩ := hcov P hP
      exact ⟨ω, fun _ => ⟨m, hm, hω, hav⟩⟩
    · exact ⟨(∅, fun _ => ∅), fun h => absurd h hP⟩
  choose cm hcm using hchoose
  set μ : Table b → (Fin r → Bool) → Tuple b B → Mask b B :=
    fun g y x => cm ((tr g y).probes (bits x)) with hμdef
  have hμ : ∀ g y x, ∃ m ∈ S, μ g y x ∈ 𝓕 m ∧
      ∀ p ∈ (tr g y).probes (bits x), ¬ (μ g y x).free p := fun g y x =>
    hcm _ ((PTree.probes_card_le _ _).trans (htrdepth g y))
  have hinv : ∀ g y x x', x' ∈ cyl (μ g y x) x →
      (tr g y).probes (bits x') = (tr g y).probes (bits x) ∧
      (tr g y).eval (bits x') = (tr g y).eval (bits x) := by
    intro g y x x' hx'
    have hag : ∀ p ∈ (tr g y).probes (bits x), bits x' p = bits x p := by
      intro p hp
      obtain ⟨_, _, _, hav⟩ := hμ g y x
      exact (mem_cyl.mp hx') p.1 p.2 (hav p hp)
    exact ⟨PTree.probes_congr _ _ _ hag, PTree.eval_congr _ _ _ hag⟩
  -- the partition into cylinders
  set owner : Table b → (Fin r → Bool) → Tuple b B → Mask b B × Tuple b B :=
    fun g y x => (μ g y x, canon (μ g y x) x) with hownerdef
  set C : Mask b B × Tuple b B → Finset (Tuple b B) := fun j => cyl j.1 j.2 with hCdef
  have hownC : ∀ g y x, C (owner g y x) = cyl (μ g y x) x := fun g y x =>
    cyl_eq_of_mem (canon_mem_cyl _ _)
  have hpart : ∀ g y j, j ∈ univ.image (owner g y) → ∀ x, x ∈ C j ↔ owner g y x = j := by
    intro g y j hj x
    obtain ⟨x', -, rfl⟩ := mem_image.mp hj
    constructor
    · intro hx
      rw [hownC] at hx
      have hμeq : μ g y x = μ g y x' := by
        simp only [hμdef]; rw [(hinv g y x' x hx).1]
      simp only [hownerdef, hμeq]
      rw [canon_eq_of_mem hx]
    · intro hx
      rw [← hx, hownC]
      exact mem_cyl_self _ _
  have hpin : ∀ j : Mask b B × Tuple b B, ∀ x ∈ C j, ∀ i ∉ j.1.1, x i = j.2 i := by
    intro j x hx i hi
    funext jj
    exact (mem_cyl.mp hx) i jj (fun h => hi h.1)
  set predict : Table b → (Fin r → Bool) → Mask b B × Tuple b B → Bool :=
    fun g y j => ((tr g y).eval (bits j.2)).1 with hpredictdef
  have hpred : ∀ g x, predict g (Y g x) (owner g (Y g x) x) =
      runProto (bits x) (dec g) (enc x) := by
    intro g x
    rw [hpredictdef, hYrun g x]
    simp only [hownerdef]
    exact congrArg Prod.fst ((hinv g (Y g x) x _ (canon_mem_cyl _ _)).2)
  -- pointwise Cauchy–Schwarz at each table
  have hpoint : ∀ g : Table b,
      (𝔼 x, tableSign (runProto (bits x) (dec g) (enc x)) * ∏ i, tableSign (g (x i))) ^ 2 ≤
        (𝔼 x, W x) * ∑ y : Fin r → Bool, ∑ j ∈ univ.image (owner g y),
          fiberMass (C j) * fiberZ (C j) j.1.1 W (Y g) y g ^ 2 := by
    intro g
    have h := selectedFiber_pointwise_sq_le C (fun j => j.1.1) (fun j => j.2) hpin W hWpos (Y g)
      (fun y => univ.image (owner g y)) (owner g)
      (fun y x => mem_image_of_mem _ (mem_univ x)) (hpart g) (predict g) g
    simp only [hpred] at h
    convert h
  -- the family of mask and response pairs
  have hdom : ∀ (g : Table b) (y : Fin r → Bool) (x : Tuple b B),
      fiberZ (cyl (μ g y x) x) (μ g y x).1 W (Y g) y g ^ 2 ≤
        ∑ m ∈ S, famMax ((𝓕 m) ×ˢ (univ : Finset (Fin q → Bool)))
          (cylCoeff9 W enc y x) (k m) g := by
    intro g y x
    obtain ⟨m, hm, hω, -⟩ := hμ g y x
    set vv : Fin q → Bool := restrF q (streamOf ((tr g y).eval (bits x)).2) with hvvdef
    have hswap : fiberZ (cyl (μ g y x) x) (μ g y x).1 W (Y g) y g
        = fiberZ (cyl (μ g y x) x) (μ g y x).1 W (respIndic enc y vv) true g := by
      refine fiberZ_congr_indicator _ _ _ _ _ _ _ ?_ g
      intro x' hx'
      have h2 : ((tr g y).eval (bits x')).2 = ((tr g y).eval (bits x)).2 :=
        congrArg Prod.snd (hinv g y x x' hx').2
      rw [hYchar g x' y, ConsistentStr, respIndic_iff]
      have hgoal : streamOf ((decForced (dec g) (padf y)).eval (bits x')).2 = padf vv := by
        show streamOf ((tr g y).eval (bits x')).2 = padf vv
        rw [h2, hvvdef, padf_restrF_streamOf (htrresp g y x)]
      rw [hgoal]
    rw [hswap]
    have hZeq : ∀ gg : Word b → Bool,
        fiberZ (cyl (μ g y x) x) (μ g y x).1 W (respIndic enc y vv) true gg
          = poly (cylCoeff9 W enc y x (μ g y x, vv)) gg := by
      intro gg
      rw [poly, cylCoeff9]
      exact fiberZ_eq_sum _ _ _ _ _ gg
    have hmem : (μ g y x, vv) ∈ (𝓕 m) ×ˢ (univ : Finset (Fin q → Bool)) :=
      mem_product.mpr ⟨hω, mem_univ vv⟩
    have hkm : k m ≠ 0 := by have := hk m; omega
    have hbase : fiberZ (cyl (μ g y x) x) (μ g y x).1 W (respIndic enc y vv) true g ^ 2
        ≤ famMax ((𝓕 m) ×ˢ (univ : Finset (Fin q → Bool))) (cylCoeff9 W enc y x) (k m) g :=
      fiberZ_sq_le_famMax ((𝓕 m) ×ˢ (univ : Finset (Fin q → Bool))) (cylCoeff9 W enc y x)
        hkm hmem _ hZeq g
    exact le_trans hbase (single_le_sum
      (f := fun m => famMax ((𝓕 m) ×ˢ (univ : Finset (Fin q → Bool)))
        (cylCoeff9 W enc y x) (k m) g)
      (fun m _ => famMax_nonneg _ _ _ g) hm)
  have hfam : ∀ (y : Fin r → Bool) (x : Tuple b B) (m : ℕ), m ∈ S →
      𝔼 g, famMax ((𝓕 m) ×ˢ (univ : Finset (Fin q → Bool))) (cylCoeff9 W enc y x) (k m) g ≤
        exp B' * (2 * k m - 1) ^ m * (exp m / (b : ℝ) ^ m) := by
    intro y x m _
    have hK0 : (0 : ℝ) ≤ exp m / (b : ℝ) ^ m := div_nonneg (exp_pos _).le (by positivity)
    have h1 : ∀ z ∈ (𝓕 m) ×ˢ (univ : Finset (Fin q → Bool)), ∀ Tn : Finset (Word b),
        m < Tn.card → cylCoeff9 W enc y x z Tn = 0 := by
      intro z hz Tn hTn
      have hz1 := (mem_product.mp hz).1
      have := (cyl_zCoeff hb hB (hex m z.1 hz1).1 x (respIndic enc y z.2) true).1 Tn
      rw [(hex m z.1 hz1).2] at this
      exact this hTn
    have h2 : ∀ z ∈ (𝓕 m) ×ˢ (univ : Finset (Fin q → Bool)),
        ∑ Tn, cylCoeff9 W enc y x z Tn ^ 2 ≤ exp m / (b : ℝ) ^ m := by
      intro z hz
      have hz1 := (mem_product.mp hz).1
      have := (cyl_zCoeff hb hB (hex m z.1 hz1).1 x (respIndic enc y z.2) true).2
      rw [(hex m z.1 hz1).2] at this
      exact this
    have hcard : ((((𝓕 m) ×ˢ (univ : Finset (Fin q → Bool))).card : ℝ)) ≤ exp (B' * k m) := by
      rw [card_product, card_univ, Nat.cast_mul]
      refine le_trans (le_of_eq ?_) (hsize m)
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast
      ring
    have key := expect_famMax_le ((𝓕 m) ×ˢ (univ : Finset (Fin q → Bool)))
      (cylCoeff9 W enc y x) m (k m) (hk m) (exp m / (b : ℝ) ^ m) B' hK0 h1 h2 hcard
    convert key using 2
    congr 1
    exact Subsingleton.elim _ _
  -- putting it together
  have hpiece : ∀ g y, ∑ j ∈ univ.image (owner g y),
      fiberMass (C j) * fiberZ (C j) j.1.1 W (Y g) y g ^ 2 =
      𝔼 x, fiberZ (cyl (μ g y x) x) (μ g y x).1 W (Y g) y g ^ 2 := by
    intro g y
    have h := fiberPartition_expect C (univ.image (owner g y)) (owner g y)
      (fun x => mem_image_of_mem _ (mem_univ x)) (hpart g y)
      (fun j _ => fiberZ (C j) j.1.1 W (Y g) y g ^ 2)
    have hne : ∀ j ∈ univ.image (owner g y), (C j).Nonempty := by
      intro j hj
      obtain ⟨x, -, rfl⟩ := mem_image.mp hj
      exact ⟨x, (hpart g y _ hj x).mpr rfl⟩
    rw [sum_congr rfl fun j hj => by rw [expect_const (hne j hj)]] at h
    rw [h]
    refine expect_congr rfl fun x _ => ?_
    rw [hownC]
  have hWexp : 0 ≤ 𝔼 x, W x := expect_nonneg fun x _ => (hWpos x).le
  have hcs : corr9 enc dec ^ 2 ≤
      𝔼 g, (𝔼 x, tableSign (runProto (bits x) (dec g) (enc x)) * ∏ i, tableSign (g (x i))) ^ 2 := by
    set rr : Table b → ℝ := fun g =>
      𝔼 x, tableSign (runProto (bits x) (dec g) (enc x)) * ∏ i, tableSign (g (x i)) with hrr
    have hc : corr9 enc dec ≤ 𝔼 g, |rr g| := by
      rw [corr9]
      refine le_trans (abs_expect_le _ _) (le_of_eq (expect_congr rfl fun g _ => ?_))
      rw [hrr]
      simp only [lookupSign]
    have h2 : (𝔼 g, |rr g|) ^ 2 ≤ 𝔼 g, rr g ^ 2 := by
      simpa only [mul_one, one_pow, sq_abs, expect_const univ_nonempty] using
        expect_mul_sq_le_sq_mul_sq univ (fun g => |rr g|) (fun _ => (1 : ℝ))
    exact le_trans (pow_le_pow_left₀ (corr9_nonneg _ _) hc 2) h2
  refine le_trans hcs ?_
  calc 𝔼 g, (𝔼 x, tableSign (runProto (bits x) (dec g) (enc x)) * ∏ i, tableSign (g (x i))) ^ 2
      ≤ 𝔼 g, (𝔼 x, W x) * ∑ y : Fin r → Bool, ∑ j ∈ univ.image (owner g y),
          fiberMass (C j) * fiberZ (C j) j.1.1 W (Y g) y g ^ 2 :=
        expect_le_expect fun g _ => hpoint g
    _ = (𝔼 x, W x) * 𝔼 g, ∑ y : Fin r → Bool, 𝔼 x,
          fiberZ (cyl (μ g y x) x) (μ g y x).1 W (Y g) y g ^ 2 := by
        rw [← mul_expect]
        refine congrArg _ (expect_congr rfl fun g _ => ?_)
        exact sum_congr rfl fun y _ => hpiece g y
    _ ≤ (𝔼 x, W x) * ((2 : ℝ) ^ r * ∑ m ∈ S, exp B' * (2 * k m - 1) ^ m * (exp m / (b : ℝ) ^ m)) := by
        refine mul_le_mul_of_nonneg_left ?_ hWexp
        calc (𝔼 g, ∑ y : Fin r → Bool, 𝔼 x,
              fiberZ (cyl (μ g y x) x) (μ g y x).1 W (Y g) y g ^ 2)
            ≤ 𝔼 g, ∑ y : Fin r → Bool, 𝔼 x, ∑ m ∈ S,
                famMax ((𝓕 m) ×ˢ (univ : Finset (Fin q → Bool)))
                  (cylCoeff9 W enc y x) (k m) g :=
              expect_le_expect fun g _ => sum_le_sum fun y _ =>
                expect_le_expect fun x _ => hdom g y x
          _ = ∑ y : Fin r → Bool, 𝔼 x : Tuple b B, ∑ m ∈ S, 𝔼 g,
                famMax ((𝓕 m) ×ˢ (univ : Finset (Fin q → Bool)))
                  (cylCoeff9 W enc y x) (k m) g := by
              rw [expect_sum_comm]
              refine sum_congr rfl fun y _ => ?_
              rw [expect_comm]
              refine expect_congr rfl fun x _ => ?_
              rw [expect_sum_comm]
          _ ≤ ∑ _y : Fin r → Bool, 𝔼 _x : Tuple b B, ∑ m ∈ S,
                exp B' * (2 * k m - 1) ^ m * (exp m / (b : ℝ) ^ m) :=
              sum_le_sum fun y _ => expect_le_expect fun x _ =>
                sum_le_sum fun m hm => hfam y x m hm
          _ = _ := by
              rw [sum_const, card_univ, nsmul_eq_mul, expect_const univ_nonempty,
                Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
              push_cast
              ring

end

end ReadPrice

end SelectiveLookup
