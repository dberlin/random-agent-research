module
public import MixtureExpr

@[expose] public section
namespace Adjacent.Mixture
open Printable Machine Formula

/-- A printer sees only loop indices. Its eventual assignment must satisfy the
input constraints `hold`, which the printer itself cannot inspect. -/
structure World where
  carrier : Type
  env : carrier → Env
  hold : carrier → Tape → Prop

instance : CoeSort World Type := ⟨World.carrier⟩
variable {X Y Z : World}

def V (a : X → ℕ) : Prop := ∃ f, Numeric f ∧ ∀ x, f (X.env x) = a x

structure Hom (X Y : World) where
  map : X → Y
  var : ∀ {a : Y → ℕ}, V a → V (fun x => a (map x))
  hold : ∀ x t, X.hold x t → Y.hold (map x) t

instance : CoeFun (Hom X Y) (fun _ => X → Y) := ⟨Hom.map⟩

def ident (X : World) : Hom X X := ⟨id,fun h => h,fun _ _ h => h⟩
def Hom.comp (p : Hom Y X) (q : Hom Z Y) : Hom Z X :=
  ⟨fun z => p (q z),fun h => q.var (p.var h),fun z t h => p.hold _ _ (q.hold z t h)⟩

variable {a b : X → ℕ}
theorem V.const (k : ℕ) : V (X := X) (fun _ => k) := ⟨_,.const k,fun _ => rfl⟩

theorem V.add (ha : V a) (hb : V b) : V (fun x => a x + b x) := by
  obtain ⟨_,hf,ef⟩ := ha; obtain ⟨_,hg,eg⟩ := hb
  exact ⟨_,hf.add hg,by simp [ef,eg]⟩

theorem V.mul (ha : V a) (hb : V b) : V (fun x => a x * b x) := by
  obtain ⟨_,hf,ef⟩ := ha; obtain ⟨_,hg,eg⟩ := hb
  exact ⟨_,hf.mul hg,by simp [ef,eg]⟩

theorem V.sub (ha : V a) (hb : V b) : V (fun x => a x - b x) := by
  obtain ⟨_,hf,ef⟩ := ha; obtain ⟨_,hg,eg⟩ := hb
  exact ⟨_,hf.sub hg,by simp [ef,eg]⟩

theorem V.pair (ha : V a) (hb : V b) : V (fun x => Nat.pair (a x) (b x)) := by
  obtain ⟨_,hf,ef⟩ := ha; obtain ⟨_,hg,eg⟩ := hb
  refine ⟨_,(hg.sub hf).branch (((hf.mul hf).add hf).add hg) ((hg.mul hg).add hf),?_⟩
  intro x
  simp only [ef,eg,Nat.pair,Nat.sub_eq_zero_iff_le]
  split_ifs <;> omega

/-- A pool of uniformly addressable witness wires, splittable into as many
independent subpools as a loop needs. -/
def Pool (s : X → ℕ → ℕ) := ∀ ⦃Y : World⦄ (p : Hom Y X) {a : Y → ℕ},
  V a → V (fun y => s (p y) (a y))

theorem Pool.slice {s : X → ℕ → ℕ} (hs : Pool s) (p : Hom Y X) {i : Y → ℕ} (hi : V i) :
    Pool (fun y k => s (p y) (Nat.pair (i y) k)) :=
  fun _ q _ hk => hs (p.comp q) ((q.var hi).pair hk)

def fills (s : ℕ → ℕ) (t w : Tape) := ∀ i, t (s i) = w i

def R (P : X → Prop) := ∀ ⦃Y : World⦄ (p : Hom Y X) {s : Y → ℕ → ℕ}, Pool s →
  ∃ F, Printed F ∧ ∀ y,
    (P (p y) → ∃ w, ∀ t, Y.hold y t → fills (s y) t w → Sat t (F (Y.env y))) ∧
    (∀ t, Y.hold y t → Sat t (F (Y.env y)) → P (p y))

variable {P Q : X → Prop}
theorem R.pull (h : R P) (p : Hom Y X) : R (fun y => P (p y)) :=
  fun _ q _ hs => h (p.comp q) hs

theorem R.congr (h : R P) (e : ∀ x, P x ↔ Q x) : R Q := funext (fun x => propext (e x)) ▸ h

theorem R.literal (b : Bool) (ha : V a) (h : ∀ x t, X.hold x t → (P x ↔ t (a x) = b)) : R P := by
  intro Y p s _
  obtain ⟨f,hf,e⟩ := p.var ha
  refine ⟨_,print_literal b hf,fun y => ?_⟩
  have eq (t : Tape) (ht : Y.hold y t) :
      Sat t (if b then .var (f (Y.env y)) else .neg (.var (f (Y.env y)))) ↔ P (p y) := by
    rw [h _ _ (p.hold _ _ ht),e]
    cases b <;> simp [Sat]
  exact ⟨fun hp => ⟨fun _ => false,fun t ht _ => (eq _ ht).mpr hp⟩,fun t ht => (eq t ht).mp⟩

theorem R.branch (ha : V a) (h : R P) (g : R Q) : R (fun x => if a x = 0 then P x else Q x) := by
  intro Y p s hs
  obtain ⟨f,hf,e⟩ := p.var ha
  obtain ⟨F,hF,u⟩ := h p hs
  obtain ⟨G,hG,v⟩ := g p hs
  refine ⟨fun r => if f r = 0 then F r else G r,?_,fun y => ?_⟩
  · unfold Printed
    simp only [apply_ite encode]
    exact Prints.branch hf hF hG
  simp only [e]
  split
  · exact u y
  exact v y

theorem R.constant (P : Prop) : R (X := X) (fun _ => P) := by
  classical
  intro Y p s _
  refine ⟨fun _ => if P then truth else .neg truth,Prints.const _,fun y => ?_⟩
  have e (t : Tape) : Sat t (if P then truth else .neg truth) ↔ P := by
    by_cases h : P <;> simp [h,truth,Sat]
  exact ⟨fun h => ⟨fun _ => false,fun t _ _ => (e _).mpr h⟩,fun t _ => (e t).mp⟩

theorem V.zero (h : V a) : R (fun x => a x = 0) :=
  (R.branch h (R.constant True) (R.constant False)).congr (by simp)

theorem V.le (h : V a) (g : V b) : R (fun x => a x ≤ b x) :=
  (h.sub g).zero.congr (by intro x; omega)

theorem V.lt (h : V a) (g : V b) : R (fun x => a x < b x) := (h.add (.const 1)).le g

theorem V.eq (h : V a) (g : V b) : R (fun x => a x = b x) :=
  ((h.sub g).add (g.sub h)).zero.congr (by intro x; omega)

theorem R.and (h : R P) (g : R Q) : R (fun x => P x ∧ Q x) := by
  intro Y p s hs
  obtain ⟨F,hF,u⟩ := h p (hs.slice (ident Y) (.const 0))
  obtain ⟨G,hG,v⟩ := g p (hs.slice (ident Y) (.const 1))
  refine ⟨_,print_bin false hF hG,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨hp,hq⟩
    obtain ⟨a,ha⟩ := (u y).1 hp
    obtain ⟨b,hb⟩ := (v y).1 hq
    refine ⟨fun i => if i.unpair.1 = 0 then a i.unpair.2 else b i.unpair.2,fun t ht w => ?_⟩
    rw [Sat,ite_eq_right (by decide)]
    exact ⟨ha t ht (fun k => by simpa [ident] using w (Nat.pair 0 k)),
      hb t ht (fun k => by simpa [ident] using w (Nat.pair 1 k))⟩
  intro t ht hsat
  simp only [Sat,Bool.false_eq_true,ite_false] at hsat
  exact ⟨(u y).2 t ht hsat.1,(v y).2 t ht hsat.2⟩

theorem R.or (h : R P) (g : R Q) : R (fun x => P x ∨ Q x) := by
  intro Y p s hs
  obtain ⟨F,hF,u⟩ := h p hs
  obtain ⟨G,hG,v⟩ := g p hs
  refine ⟨_,print_bin true hF hG,fun y => ?_⟩
  simp only [Sat,ite_true]
  constructor
  · rintro (hp|hq)
    · obtain ⟨w,hw⟩ := (u y).1 hp
      exact ⟨w,fun t ht e => Or.inl (hw t ht e)⟩
    obtain ⟨w,hw⟩ := (v y).1 hq
    exact ⟨w,fun t ht e => Or.inr (hw t ht e)⟩
  exact fun t ht => Or.imp ((u y).2 t ht) ((v y).2 t ht)

/-- Fresh assignment wires are existential, unlike a loop variable. -/
def Bits (f : X → Tape) := ∀ ⦃Y : World⦄ (p : Hom Y X) {i : Y → ℕ}, V i →
  ∀ b : Bool, R (fun y => f (p y) (i y) = b)

theorem R.guess {P : X → Tape → Prop}
    (h : ∀ {Y : World} (p : Hom Y X) (f : Y → Tape), Bits f → R (fun y => P (p y) (f y))) :
    R (fun x => ∃ t, P x t) := by
  intro Y p s hs
  let Z : World := ⟨Y × Tape,fun z => Y.env z.1,fun z t => Y.hold z.1 t ∧
    fills (fun k => s z.1 (Nat.pair 0 k)) t z.2⟩
  let q : Hom Z Y := ⟨Prod.fst,by
    rintro a ⟨f,hf,e⟩; exact ⟨f,hf,fun z => e z.1⟩,fun _ _ h => h.1⟩
  have b : Bits (X := Z) Prod.snd := by
    intro W r i hi c
    apply R.literal c ((hs.slice q (.const 0)) r hi)
    intro x t ht
    rw [(r.hold _ _ ht).2 (i x)]
  obtain ⟨F,hF,u⟩ := h (p.comp q) _ b (ident Z) (hs.slice q (.const 1))
  refine ⟨F,hF,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb⟩ := (u (y,a)).1 ha
    refine ⟨fun i => if i.unpair.1 = 0 then a i.unpair.2 else b i.unpair.2,fun t ht w => ?_⟩
    exact hb t ⟨ht,fun k => by simpa using w (Nat.pair 0 k)⟩
      (fun k => by simpa using w (Nat.pair 1 k))
  intro t ht hsat
  let a := fun k => t (s y (Nat.pair 0 k))
  exact ⟨a,(u (y,a)).2 t ⟨ht,fun _ => rfl⟩ hsat⟩

#print axioms R.guess
end Adjacent.Mixture
