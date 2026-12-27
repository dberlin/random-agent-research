module

public import Model
public import VectorRank

@[expose] public section

/-!
Glue between the circuit model (`Rep`) and the separated three-party form (`Circuit`):
when every bottom gate and every input bit depends on at most one of the three word
arguments, every affine form of the representation separates.
-/

namespace VectorScores

/-- A Boolean function of three arguments that depends on at most one of them. -/
def Sep1 {X Y Z : Type} (φ : X → Y → Z → Bool) : Prop :=
  (∃ f : X → Bool, ∀ x y z, φ x y z = f x) ∨ (∃ f : Y → Bool, ∀ x y z, φ x y z = f y) ∨
    (∃ f : Z → Bool, ∀ x y z, φ x y z = f z)

/-- A function of three arguments that is a sum of a row, a column and a mode function. -/
def IsSplit {X Y Z A : Type} [Add A] (ψ : X → Y → Z → A) : Prop :=
  ∃ s : Split X Y Z A, ∀ x y z, ψ x y z = s.eval z x y

theorem IsSplit.const {X Y Z A : Type} [AddMonoid A] (c : A) :
    IsSplit fun (_ : X) (_ : Y) (_ : Z) => c :=
  ⟨⟨fun _ => c, fun _ => 0, fun _ => 0⟩, fun _ _ _ => by simp [Split.eval]⟩

theorem IsSplit.bit {X Y Z A : Type} [Semiring A] (c : A) {φ : X → Y → Z → Bool}
    (h : Sep1 φ) : IsSplit fun x y z => c * bitv (φ x y z) := by
  rcases h with ⟨f, hf⟩ | ⟨f, hf⟩ | ⟨f, hf⟩
  · exact ⟨⟨fun x => c * bitv (f x), fun _ => 0, fun _ => 0⟩, fun x y z => by
      simp [Split.eval, hf x y z]⟩
  · exact ⟨⟨fun _ => 0, fun y => c * bitv (f y), fun _ => 0⟩, fun x y z => by
      simp [Split.eval, hf x y z]⟩
  · exact ⟨⟨fun _ => 0, fun _ => 0, fun z => c * bitv (f z)⟩, fun x y z => by
      simp [Split.eval, hf x y z]⟩

theorem IsSplit.add {X Y Z A : Type} [AddCommMonoid A] {f g : X → Y → Z → A}
    (hf : IsSplit f) (hg : IsSplit g) : IsSplit fun x y z => f x y z + g x y z := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨⟨fun x => s.row x + t.row x, fun y => s.col y + t.col y,
    fun z => s.mode z + t.mode z⟩, fun x y z => ?_⟩
  simp only [hs, ht, Split.eval]
  abel

theorem IsSplit.sum {X Y Z A ι : Type} [AddCommMonoid A] [Fintype ι]
    {f : ι → X → Y → Z → A} (hf : ∀ i, IsSplit (f i)) :
    IsSplit fun x y z => ∑ i, f i x y z := by
  choose s hs using hf
  refine ⟨⟨fun x => ∑ i, (s i).row x, fun y => ∑ i, (s i).col y,
    fun z => ∑ i, (s i).mode z⟩, fun x y z => ?_⟩
  simp only [hs, Split.eval, Finset.sum_add_distrib]

theorem Rep.exists_circuit {V Γ I B D X Y Z : Type} [Fintype V] [Fintype Γ] [Fintype I]
    (R : Rep V Γ I B D) (e : X → Y → Z → V → Bool)
    (hbot : ∀ g, Sep1 fun x y z => R.bot g (e x y z))
    (hin : ∀ v, Sep1 fun x y z => e x y z v) :
    ∃ (N : Circuit X Y Z I D) (P : B → Circuit X Y Z I D),
      (∀ b, (P b).raw = N.raw) ∧ (∀ b, (P b).test = N.test) ∧
      (∀ b, (P b).parityWeight = R.binMid b) ∧
      (∀ z x y, N.score z x y = fun d => R.terScore d (e x y z)) ∧
      (∀ b z x y, (P b).score z x y = fun d => R.terScore d (e x y z)) ∧
      (∀ b z x y, (P b).parity z x y = R.binScore b (e x y z)) := by
  have hmid : ∀ i, IsSplit fun x y z => R.midArg i (e x y z) := fun i =>
    show IsSplit fun x y z => R.midOff i + ∑ g, R.midBot i g * bitv (R.bot g (e x y z)) +
      ∑ v, R.midIn i v * bitv (e x y z v) from
    ((IsSplit.const _).add (IsSplit.sum fun g => IsSplit.bit _ (hbot g))).add
      (IsSplit.sum fun v => IsSplit.bit _ (hin v))
  have hbin : ∀ b, IsSplit fun x y z => R.binOff b +
      ∑ g, R.binBot b g * bitv (R.bot g (e x y z)) + ∑ v, R.binIn b v * bitv (e x y z v) :=
    fun b => ((IsSplit.const _).add (IsSplit.sum fun g => IsSplit.bit _ (hbot g))).add
      (IsSplit.sum fun v => IsSplit.bit _ (hin v))
  have hter : ∀ d, IsSplit fun x y z => R.terOff d +
      ∑ g, R.terBot d g * bitv (R.bot g (e x y z)) + ∑ v, R.terIn d v * bitv (e x y z v) :=
    fun d => ((IsSplit.const _).add (IsSplit.sum fun g => IsSplit.bit _ (hbot g))).add
      (IsSplit.sum fun v => IsSplit.bit _ (hin v))
  choose raw hraw using hmid
  choose ps hps using hbin
  choose ts hts using hter
  let skip : Split X Y Z (D → ZMod 3) :=
    ⟨fun x d => (ts d).row x, fun y d => (ts d).col y, fun z d => (ts d).mode z⟩
  let mk : (I → ZMod 2) → Split X Y Z (ZMod 2) → Circuit X Y Z I D := fun w p =>
    { raw := raw, test := R.midAcc, parityWeight := w, scoreWeight := fun i d => R.terMid d i,
      paritySkip := p, scoreSkip := skip }
  have hraw' : ∀ i x y z, (raw i).eval z x y = R.midArg i (e x y z) :=
    fun i x y z => (hraw i x y z).symm
  have hscore : ∀ w p z x y, (mk w p).score z x y = fun d => R.terScore d (e x y z) := by
    intro w p z x y
    funext d
    have hsum : (∑ i, (mk w p).scoreTerm i ((raw i).eval z x y)) d =
        ∑ i, R.terMid d i * bitv (R.mid i (e x y z)) := by
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (if R.midAcc i ((raw i).eval z x y) = true then (fun d => R.terMid d i) else 0) d =
        R.terMid d i * bitv (R.midAcc i (R.midArg i (e x y z)))
      rw [hraw']
      cases R.midAcc i (R.midArg i (e x y z)) <;> simp [bitv]
    have hsk : skip.eval z x y d = (ts d).eval z x y := rfl
    have key : (mk w p).score z x y d =
        skip.eval z x y d + (∑ i, (mk w p).scoreTerm i ((raw i).eval z x y)) d := rfl
    rw [key, hsum, hsk, ← hts]
    simp only [Rep.terScore]
    abel
  refine ⟨mk 0 ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩, fun b => mk (R.binMid b) (ps b),
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun z x y => hscore _ _ z x y,
    fun b z x y => hscore _ _ z x y, fun b z x y => ?_⟩
  have hsum : (∑ i, (mk (R.binMid b) (ps b)).parityTerm i ((raw i).eval z x y)) =
      ∑ i, R.binMid b i * bitv (R.mid i (e x y z)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if R.midAcc i ((raw i).eval z x y) = true then R.binMid b i else 0) =
      R.binMid b i * bitv (R.midAcc i (R.midArg i (e x y z)))
    rw [hraw']
    cases R.midAcc i (R.midArg i (e x y z)) <;> simp [bitv]
  have key : (mk (R.binMid b) (ps b)).parity z x y =
      (ps b).eval z x y + ∑ i, (mk (R.binMid b) (ps b)).parityTerm i ((raw i).eval z x y) := rfl
  rw [key, hsum, ← hps]
  simp only [Rep.binScore]
  abel

end VectorScores
