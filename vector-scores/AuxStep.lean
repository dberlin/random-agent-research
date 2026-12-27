module

public import Model
public import Family
public import Restrict
public import ParityFiber

@[expose] public section

/-!
Fixing the auxiliary bits (Lemma 3).

A half-free restriction of the auxiliary bits, chosen by counting, kills every bottom gate
reading more than `w` auxiliaries and leaves a third of them free. On the free auxiliaries the
ternary scores have low character degree, so `ParityFiber.no_constant_column` applies: at
every reached ternary vector the output column is not constant in the binary score.
-/

namespace VectorScores

open Finset

/-- A gate only reads the variables of its literals. -/
theorem BGate.eval_congr {V : Type} (g : BGate V) {z z' : V → Bool}
    (h : ∀ p ∈ g.lits, z p.1 = z' p.1) : g.eval z = g.eval z' := by
  unfold BGate.eval
  split
  · rw [decide_eq_decide]
    exact ⟨fun ⟨p, hp, e⟩ => ⟨p, hp, by rw [← h p hp]; exact e⟩,
      fun ⟨p, hp, e⟩ => ⟨p, hp, by rw [h p hp]; exact e⟩⟩
  · rw [decide_eq_decide]
    exact ⟨fun H p hp => by rw [← h p hp]; exact H p hp,
      fun H p hp => by rw [h p hp]; exact H p hp⟩

/-- Counting: some restriction leaves a third of the variables free and kills every gate
with more than `w` designated variables. -/
theorem exists_restriction {V Γ : Type} [DecidableEq V] [Fintype Γ] {L w : ℕ}
    (b : Γ → BGate V) (e : Fin L → V) (hG : 6 * Fintype.card Γ * 3 ^ w ≤ 4 ^ w) (hL : 0 < L) :
    ∃ ρ : Fin L → Bool × Bool, L ≤ 3 * (univ.filter fun a => (ρ a).1 = true).card ∧
      ∀ g, ((b g).dvars e).card ≤ w ∨ (b g).Killed e ρ := by
  classical
  have hfree : 2 * ∑ ρ : Fin L → Bool × Bool, (univ.filter fun a => (ρ a).1 = true).card =
      L * 4 ^ L := by
    simpa using sum_free_card (A := Fin L)
  have hterm (g : Γ) : 4 ^ w * (univ.filter fun ρ : Fin L → Bool × Bool =>
      w < ((b g).dvars e).card ∧ ¬ (b g).Killed e ρ).card ≤ 3 ^ w * 4 ^ L := by
    by_cases hg : w < ((b g).dvars e).card
    · simp only [hg, true_and]
      rw [BGate.card_not_killed, Fintype.card_fin]
      have ha : ((b g).dvars e).card ≤ L := by
        simpa using Finset.card_le_univ ((b g).dvars e)
      generalize ((b g).dvars e).card = a at hg ha
      have h4 : 4 ^ L = 4 ^ w * 4 ^ (a - w) * 4 ^ (L - a) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have h3 : 3 ^ a = 3 ^ w * 3 ^ (a - w) := by
        rw [← pow_add]; congr 1; omega
      have hle : 3 ^ (a - w) ≤ 4 ^ (a - w) := Nat.pow_le_pow_left (by norm_num) _
      rw [h4, h3]
      calc 4 ^ w * (3 ^ w * 3 ^ (a - w) * 4 ^ (L - a))
          = (4 ^ w * 3 ^ w * 4 ^ (L - a)) * 3 ^ (a - w) := by ring
        _ ≤ (4 ^ w * 3 ^ w * 4 ^ (L - a)) * 4 ^ (a - w) := Nat.mul_le_mul_left _ hle
        _ = _ := by ring
    · simp [hg]
  have hswap : ∑ ρ : Fin L → Bool × Bool, (univ.filter fun g =>
      w < ((b g).dvars e).card ∧ ¬ (b g).Killed e ρ).card =
      ∑ g, (univ.filter fun ρ : Fin L → Bool × Bool =>
        w < ((b g).dvars e).card ∧ ¬ (b g).Killed e ρ).card := by
    simp only [card_filter]
    exact sum_comm
  have hsum : 4 ^ w * ∑ ρ : Fin L → Bool × Bool, (univ.filter fun g =>
      w < ((b g).dvars e).card ∧ ¬ (b g).Killed e ρ).card ≤
      Fintype.card Γ * (3 ^ w * 4 ^ L) := by
    rw [hswap, mul_sum]
    calc _ ≤ ∑ _g : Γ, 3 ^ w * 4 ^ L := sum_le_sum fun g _ => hterm g
      _ = _ := by rw [sum_const, card_univ, smul_eq_mul]
  have h6 : 6 * ∑ ρ : Fin L → Bool × Bool, (univ.filter fun g =>
      w < ((b g).dvars e).card ∧ ¬ (b g).Killed e ρ).card ≤ 4 ^ L := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n := w) (by norm_num : 0 < 4))
    calc _ = 6 * (4 ^ w * ∑ ρ : Fin L → Bool × Bool, (univ.filter fun g =>
          w < ((b g).dvars e).card ∧ ¬ (b g).Killed e ρ).card) := by ring
      _ ≤ 6 * (Fintype.card Γ * (3 ^ w * 4 ^ L)) := Nat.mul_le_mul_left _ hsum
      _ = (6 * Fintype.card Γ * 3 ^ w) * 4 ^ L := by ring
      _ ≤ 4 ^ w * 4 ^ L := Nat.mul_le_mul_right _ hG
  by_contra hne
  push Not at hne
  have hlt : ∀ ρ : Fin L → Bool × Bool, 3 * (univ.filter fun a => (ρ a).1 = true).card <
      L + 3 * L * (univ.filter fun g =>
        w < ((b g).dvars e).card ∧ ¬ (b g).Killed e ρ).card := by
    intro ρ
    by_cases h : L ≤ 3 * (univ.filter fun a => (ρ a).1 = true).card
    · obtain ⟨g, hg1, hg2⟩ := hne ρ h
      have hpos : 1 ≤ (univ.filter fun g =>
          w < ((b g).dvars e).card ∧ ¬ (b g).Killed e ρ).card :=
        card_pos.mpr ⟨g, mem_filter.mpr ⟨mem_univ _, hg1, hg2⟩⟩
      have hfl : (univ.filter fun a => (ρ a).1 = true).card ≤ L := by
        simpa using Finset.card_le_univ (univ.filter fun a : Fin L => (ρ a).1 = true)
      have := Nat.mul_le_mul_left (3 * L) hpos
      omega
    · omega
  have hc : Fintype.card (Fin L → Bool × Bool) = 4 ^ L := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have hs := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin L → Bool × Bool)))
    univ_nonempty fun ρ _ => hlt ρ
  rw [sum_add_distrib, sum_const, card_univ, hc, smul_eq_mul, ← mul_sum, ← mul_sum] at hs
  have := Nat.mul_le_mul_left L h6
  nlinarith

/-- Replace the free auxiliaries by `x`, pin the others as `ρ` says. -/
def fill {k m L : ℕ} (ρ : Fin L → Bool × Bool) (y : Var k m L → Bool)
    (x : {a : Fin L // (ρ a).1 = true} → Bool) : Var k m L → Bool
  | .inl s => y (.inl s)
  | .inr (.inl t) => y (.inr (.inl t))
  | .inr (.inr a) => if h : (ρ a).1 = true then x ⟨a, h⟩ else (ρ a).2

private theorem odd_add (m n : ℕ) :
    decide ((m + n) % 2 = 1) = (decide (m % 2 = 1) ^^ decide (n % 2 = 1)) := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one n with h' | h' <;> simp [Nat.add_mod, h, h']

theorem auxParity_fill {k m L : ℕ} (ρ : Fin L → Bool × Bool) (y : Var k m L → Bool)
    (x : {a : Fin L // (ρ a).1 = true} → Bool) :
    auxParity (fill ρ y x) = (ParityFiber.parity x ^^
      decide ((univ.filter fun a => (ρ a).1 = false ∧ (ρ a).2 = true).card % 2 = 1)) := by
  classical
  rw [ParityFiber.parity_eq_odd]
  unfold auxParity
  have hset : (univ.filter fun a : Fin L => fill ρ y x (.aux a) = true) =
      ((univ.filter fun f : {a : Fin L // (ρ a).1 = true} => x f = true).map
        (Function.Embedding.subtype _)) ∪
      (univ.filter fun a => (ρ a).1 = false ∧ (ρ a).2 = true) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_map,
      Function.Embedding.coe_subtype]
    change (if h : (ρ a).1 = true then x ⟨a, h⟩ else (ρ a).2) = true ↔ _
    by_cases h : (ρ a).1 = true
    · simp only [h, ↓reduceDIte]
      constructor
      · exact fun hx => Or.inl ⟨⟨a, h⟩, hx, rfl⟩
      · rintro (⟨f, hf, rfl⟩ | ⟨h', _⟩)
        · exact hf
        · exact absurd h' (by decide)
    · simp only [h]
      constructor
      · exact fun hx => Or.inr ⟨by simp, hx⟩
      · rintro (⟨f, _, rfl⟩ | ⟨_, h'⟩)
        · exact absurd f.2 h
        · exact h'
  have hdis : Disjoint
      ((univ.filter fun f : {a : Fin L // (ρ a).1 = true} => x f = true).map
        (Function.Embedding.subtype _))
      (univ.filter fun a => (ρ a).1 = false ∧ (ρ a).2 = true) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨f, _, rfl⟩ := mem_map.mp ha
    have := (mem_filter.mp hb).2.1
    rw [Function.Embedding.coe_subtype, f.2] at this
    exact absurd this (by decide)
  rw [hset, card_union_of_disjoint hdis, card_map, odd_add]

theorem ext_fill_congr {k m L : ℕ} {V : Type} {ι : Var k m L → V} (hι : Function.Injective ι)
    (ρ : Fin L → Bool × Bool) (y : Var k m L → Bool) (v : V)
    (x x' : {a : Fin L // (ρ a).1 = true} → Bool)
    (h : ∀ a (ha : (ρ a).1 = true), ι (.aux a) = v → x ⟨a, ha⟩ = x' ⟨a, ha⟩) :
    ext ι (fill ρ y x) v = ext ι (fill ρ y x') v := by
  by_cases hv : ∃ u, ι u = v
  · obtain ⟨u, rfl⟩ := hv
    rw [ext_apply hι, ext_apply hι]
    rcases u with s | t | a
    · rfl
    · rfl
    · change (if h : (ρ a).1 = true then x ⟨a, h⟩ else (ρ a).2) =
        (if h : (ρ a).1 = true then x' ⟨a, h⟩ else (ρ a).2)
      split
      · exact h a _ rfl
      · rfl
  · unfold ext
    rw [Function.extend_apply' _ _ _ hv, Function.extend_apply' _ _ _ hv]

open ParityFiber in
/-- Lemma 3: the auxiliaries can be fixed so that every reached column of the output table
is non-constant in the binary score. -/
theorem aux_fixing {k m' L w : ℕ} {V Γ I D : Type} [Fintype V] [DecidableEq V] [Fintype Γ]
    [Fintype I] [Fintype D] (R : Rep V Γ I Unit D)
    (ι : Var k (16 * m') L → V) (hι : Function.Injective ι)
    (hR : ∀ y, R.eval (ext ι y) = fam k m' L y) (hw : 1 ≤ w)
    (hG : 6 * Fintype.card Γ * 3 ^ w ≤ 4 ^ w) (hD : 24 * (Fintype.card D * w) < L) :
    ∃ σ : Fin L → Bool, ∀ y : Var k (16 * m') L → Bool, (∀ a, y (.aux a) = σ a) →
      R.table (fun _ => 0) (fun d => R.terScore d (ext ι y)) ≠
        R.table (fun _ => 1) (fun d => R.terScore d (ext ι y)) := by
  classical
  have hL : 0 < L := by omega
  obtain ⟨ρ, hfree, hgate⟩ := exists_restriction R.bottom (fun a => ι (.aux a)) hG hL
  refine ⟨fun a => if (ρ a).1 then false else (ρ a).2, fun y hy => ?_⟩
  let F := {a : Fin L // (ρ a).1 = true}
  let z : (F → Bool) → V → Bool := fun x => ext ι (fill ρ y x)
  have hy0 : fill ρ y (fun _ => false) = y := by
    funext v
    rcases v with s | t | a
    · rfl
    · rfl
    · change (if h : (ρ a).1 = true then false else (ρ a).2) = y (.aux a)
      rw [hy a]
      by_cases h : (ρ a).1 = true <;> simp [h]
  have hin (v : V) : Low w (fun x : F → Bool => (bitv (z x v) : ZMod 3)) := by
    refine Low.junta (univ.filter fun f : F => ι (.aux f.1) = v) ?_ ?_
    · refine le_trans (Finset.card_le_one.mpr ?_) hw
      intro a ha b hb
      have := hι ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      exact Subtype.ext (Sum.inr.inj (Sum.inr.inj this))
    · intro x x' h
      change bitv (ext ι (fill ρ y x) v) = bitv (ext ι (fill ρ y x') v)
      rw [ext_fill_congr hι ρ y v x x' fun a ha hv =>
        h ⟨a, ha⟩ (mem_filter.mpr ⟨mem_univ _, hv⟩)]
  have hbot (g : Γ) : Low w (fun x : F → Bool => (bitv (R.bot g (z x)) : ZMod 3)) := by
    rcases hgate g with hc | hk
    · refine Low.junta
        (univ.filter fun f : F => f.1 ∈ (R.bottom g).dvars fun a => ι (.aux a)) ?_ ?_
      · refine le_trans (Finset.card_le_card_of_injOn (fun f : F => f.1) ?_ ?_) hc
        · intro f hf
          exact (mem_filter.mp hf).2
        · exact fun a _ b _ h => Subtype.ext h
      · intro x x' h
        change bitv ((R.bottom g).eval (z x)) = bitv ((R.bottom g).eval (z x'))
        rw [BGate.eval_congr]
        intro p hp
        refine ext_fill_congr hι ρ y p.1 x x' fun a ha hv => h ⟨a, ha⟩ ?_
        refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, p.2, ?_⟩⟩
        change (ι (.aux a), p.2) ∈ _
        rw [hv]
        exact hp
    · refine Low.junta ∅ (by simp) ?_
      intro x x' _
      have hx (x : F → Bool) : (R.bottom g).eval (z x) = (R.bottom g).isOr :=
        BGate.eval_of_killed _ _ hk _ fun a ha => by
          change ext ι (fill ρ y x) (ι (.aux a)) = _
          rw [ext_apply hι]
          change (if h : (ρ a).1 = true then x ⟨a, h⟩ else (ρ a).2) = _
          simp [ha]
      change bitv ((R.bottom g).eval (z x)) = bitv ((R.bottom g).eval (z x'))
      rw [hx, hx]
  have hmidArg (i : I) : Low w (fun x : F → Bool => R.midArg i (z x)) :=
    ((Low.const (R.midOff i)).add (Low.sum univ _ fun g _ => (hbot g).scale (R.midBot i g))).add
      (Low.sum univ _ fun v _ => (hin v).scale (R.midIn i v))
  have hmid (i : I) : Low (w + w) (fun x : F → Bool => (bitv (R.mid i (z x)) : ZMod 3)) :=
    (hmidArg i).ternary fun a => bitv (R.midAcc i a)
  have hter (d : D) : Low (w + w) (fun x : F → Bool => R.terScore d (z x)) :=
    (((Low.const (R.terOff d)).add
      (Low.sum univ _ fun i _ => (hmid i).scale (R.terMid d i))).add
      (Low.sum univ _ fun g _ => ((hbot g).mono (by omega)).scale (R.terBot d g))).add
      (Low.sum univ _ fun v _ => ((hin v).mono (by omega)).scale (R.terIn d v))
  have hcard : Fintype.card F = (univ.filter fun a => (ρ a).1 = true).card :=
    Fintype.card_subtype _
  have harith : Fintype.card D * (w + w + (w + w)) = 4 * (Fintype.card D * w) := by ring
  have key := no_constant_column (ι := F) (κ := D) (d := w + w)
    (t := fun x d => R.terScore d (z x)) (p := fun x => decide (R.binScore () (z x) = 1))
    (A := fun b v => R.table (fun _ => if b then 1 else 0) v)
    (c := (decide ((univ.filter fun a => (ρ a).1 = false ∧ (ρ a).2 = true).card % 2 = 1) ^^
      decide (xorWeight y ≤ m'))) hter (by rw [hcard, harith]; omega) ?_ (fun _ => false)
  · have e0 : z (fun _ => false) = ext ι y := congrArg (ext ι) hy0
    have key' : R.table (fun _ => 0) (fun d => R.terScore d (z fun _ => false)) ≠
        R.table (fun _ => 1) (fun d => R.terScore d (z fun _ => false)) := key
    rw [e0] at key'
    exact key'
  · intro x
    have h2 : ∀ a : ZMod 2, a = if decide (a = 1) = true then 1 else 0 := by decide
    have h := hR (fill ρ y x)
    rw [Rep.eval, fam, auxParity_fill,
      show xorWeight (fill ρ y x) = xorWeight y from rfl] at h
    rw [← Bool.xor_assoc, ← h]
    change R.table _ _ = R.table _ _
    congr 1
    funext b
    exact (h2 _).symm

end VectorScores
