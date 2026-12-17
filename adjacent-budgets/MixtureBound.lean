module
public import MixtureLogic
public import NumericOps

@[expose] public section
namespace Adjacent.Mixture
open Printable Machine Formula
variable {X Y Z : World} {a b : X → ℕ} {P Q : X → Prop}

theorem V.div (ha : V a) (hb : V b) : V (fun x => a x / b x) := by
  obtain ⟨_,hf,ef⟩ := ha; obtain ⟨_,hg,eg⟩ := hb
  exact ⟨_,hf.div hg,by simp [ef,eg]⟩

theorem V.mod (ha : V a) (hb : V b) : V (fun x => a x % b x) := by
  obtain ⟨_,hf,ef⟩ := ha; obtain ⟨_,hg,eg⟩ := hb
  exact ⟨_,hf.mod hg,by simp [ef,eg]⟩

theorem V.clog (ha : V a) : V (fun x => Nat.clog 2 (a x)) := by
  obtain ⟨_,hf,ef⟩ := ha
  exact ⟨_,hf.clog,by simp [ef]⟩

theorem V.pow (ha : V a) (e : ℕ) : V (fun x => a x ^ e) := by
  induction e with
  | zero => simp only [pow_zero]; exact .const _
  | succ e ih => simp only [pow_succ]; exact ih.mul ha

theorem V.min (ha : V a) (hb : V b) : V (fun x => min (a x) (b x)) := by
  have eq : (fun x => Min.min (a x) (b x)) = (fun x => a x - (a x - b x)) := by funext x; omega
  rw [eq]; exact ha.sub (ha.sub hb)

theorem R.quant (op : Bool) {Q : ∀ x, Fin (a x) → Prop} (ha : V a)
    (h : ∀ ⦃Y : World⦄ (p : Hom Y X) (i : ∀ y, Fin (a (p y))),
      V (fun y => (i y).val) → R (fun y => Q (p y) (i y))) :
    R (fun x => if op then ∃ i, Q x i else ∀ i, Q x i) := by
  intro Y p s hs
  obtain ⟨n,hn,e⟩ := p.var ha
  let Z : World := ⟨Σ y : Y, Fin (a (p y)),fun z => z.2.val :: Y.env z.1,
    fun z => Y.hold z.1⟩
  let q : Hom Z Y := ⟨Sigma.fst,by
    rintro f ⟨g,hg,u⟩; exact ⟨_,hg.tail,fun z => u z.1⟩,fun _ _ h => h⟩
  have hi : V (X := Z) (fun z => z.2.val) := ⟨_,.get 0,fun z => rfl⟩
  obtain ⟨F,hF,u⟩ := h (p.comp q) (fun z => z.2) hi (ident Z) (hs.slice q hi)
  refine ⟨_,print_chain op hn hF,fun y => ?_⟩
  simp only [sat_chain,e]
  cases op
  · simp only [Bool.false_eq_true,ite_false]
    constructor
    · intro hQ
      choose w hw using fun i => (u ⟨y,i⟩).1 (hQ i)
      refine ⟨fun j => if h : j.unpair.1 < a (p y) then w ⟨_,h⟩ j.unpair.2 else false,
        fun t ht v i => hw i t ht (fun k => ?_)⟩
      have he := v (Nat.pair i.val k)
      simp only [Nat.unpair_pair,dite_eq_left i.isLt] at he
      exact he
    exact fun t ht hu i => (u ⟨y,i⟩).2 t ht (hu i)
  simp only [ite_true]
  constructor
  · rintro ⟨i,hQ⟩
    obtain ⟨w,hw⟩ := (u ⟨y,i⟩).1 hQ
    refine ⟨fun j => w j.unpair.2,fun t ht v => ⟨i,hw t ht (fun k => ?_)⟩⟩
    have he := v (Nat.pair i.val k)
    simp only [Nat.unpair_pair] at he
    exact he
  rintro t ht ⟨i,hi⟩
  exact ⟨i,(u ⟨y,i⟩).2 t ht hi⟩

theorem R.all {Q : ∀ x, Fin (a x) → Prop} (ha : V a)
    (h : ∀ ⦃Y : World⦄ (p : Hom Y X) (i : ∀ y, Fin (a (p y))),
      V (fun y => (i y).val) → R (fun y => Q (p y) (i y))) :
    R (fun x => ∀ i, Q x i) := R.quant false ha h

theorem R.ex {Q : ∀ x, Fin (a x) → Prop} (ha : V a)
    (h : ∀ ⦃Y : World⦄ (p : Hom Y X) (i : ∀ y, Fin (a (p y))),
      V (fun y => (i y).val) → R (fun y => Q (p y) (i y))) :
    R (fun x => ∃ i, Q x i) := R.quant true ha h

/-- Restriction to a verified branch adds no information to the printer. -/
theorem R.guard (h : R Q) (k : ∀ ⦃Y : World⦄ (p : Hom Y X),
    (∀ y, Q (p y)) → R (fun y => P (p y))) : R (fun x => Q x ∧ P x) := by
  intro Y p s hs
  let Z : World := ⟨{y : Y // Q (p y)},fun z => Y.env z.1,fun z => Y.hold z.1⟩
  let q : Hom Z Y := ⟨Subtype.val,by
    rintro a ⟨f,hf,e⟩; exact ⟨f,hf,fun z => e z.1⟩,fun _ _ h => h⟩
  obtain ⟨F,hF,u⟩ := h p (hs.slice (ident Y) (.const 0))
  obtain ⟨G,hG,v⟩ := k (p.comp q) (fun z => z.2) (ident Z) (hs.slice q (.const 1))
  refine ⟨_,print_bin false hF hG,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨hq,hp⟩
    obtain ⟨a,ha⟩ := (u y).1 hq
    obtain ⟨b,hb⟩ := (v ⟨y,hq⟩).1 hp
    refine ⟨fun i => if i.unpair.1 = 0 then a i.unpair.2 else b i.unpair.2,fun t ht w => ?_⟩
    simp only [Sat,Bool.false_eq_true,ite_false]
    exact ⟨ha t ht (fun k => by simpa [ident] using w (Nat.pair 0 k)),
      hb t ht (fun k => by simpa using w (Nat.pair 1 k))⟩
  intro t ht hsat
  simp only [Sat,Bool.false_eq_true,ite_false] at hsat
  have hq := (u y).2 t ht hsat.1
  exact ⟨hq,(v ⟨y,hq⟩).2 t ht hsat.2⟩

theorem R.split (h : R Q) (g : R (fun x => ¬Q x))
    (yes : ∀ ⦃Y : World⦄ (p : Hom Y X), (∀ y, Q (p y)) → R (fun y => P (p y)))
    (no : ∀ ⦃Y : World⦄ (p : Hom Y X), (∀ y, ¬Q (p y)) → R (fun y => P (p y))) : R P :=
  ((h.guard (P := P) yes).or (g.guard (P := P) no)).congr (by intro x; tauto)

theorem R.byLt (ha : V a) (hb : V b)
    (yes : ∀ ⦃Y : World⦄ (p : Hom Y X), (∀ y, a (p y) < b (p y)) → R (fun y => P (p y)))
    (no : ∀ ⦃Y : World⦄ (p : Hom Y X), (∀ y, b (p y) ≤ a (p y)) → R (fun y => P (p y))) : R P :=
  R.split (ha.lt hb) ((hb.le ha).congr fun _ => not_lt.symm) yes
    (fun _ p h => no p (fun y => le_of_not_gt (h y)))

theorem R.byEq (ha : V a) (hb : V b)
    (yes : ∀ ⦃Y : World⦄ (p : Hom Y X), (∀ y, a (p y) = b (p y)) → R (fun y => P (p y)))
    (no : ∀ ⦃Y : World⦄ (p : Hom Y X), (∀ y, a (p y) ≠ b (p y)) → R (fun y => P (p y))) : R P :=
  R.split (ha.eq hb) (((ha.lt hb).or (hb.lt ha)).congr fun _ => by omega) yes no

/-- Dynamic numbers become printer variables only inside correct graph tests. -/
def D (a : X → ℕ) := ∀ ⦃Y : World⦄ (p : Hom Y X) {P : Y → Prop},
  (∀ ⦃Z : World⦄ (q : Hom Z Y), V (fun z => a (p (q z))) → R (fun z => P (q z))) → R P

theorem D.pull (h : D a) (p : Hom Y X) : D (fun y => a (p y)) := fun _ q => @h _ (p.comp q)
theorem D.bind (h : D a) (k : ∀ ⦃Y : World⦄ (p : Hom Y X), V (fun y => a (p y)) →
    R (fun y => P (p y))) : R P := h (ident X) k
theorem V.d (h : V a) : D a := fun Y p _ k => k (ident Y) (p.var h)

def B (f : X → Bool) := ∀ b : Bool, R (fun x => f x = b)
variable {f g : X → Bool}
theorem B.pull (h : B f) (p : Hom Y X) : B (fun y => f (p y)) := fun b => (h b).pull p
theorem B.const (b : Bool) : B (X := X) (fun _ => b) := fun _ => R.constant _

theorem B.bind (h : B f) (k : ∀ ⦃Y : World⦄ (p : Hom Y X) (b : Bool), (∀ y, f (p y) = b) →
    R (fun y => P (p y))) : R P :=
  R.split (h true) ((h false).congr (by simp)) (fun _ p => k p true)
    (fun _ p e => k p false (by simpa using e))

theorem B.eq (h : B f) (hg : B g) : R (fun x => f x = g x) := by
  apply h.bind
  intro Y p b e
  exact ((hg.pull p) b).congr fun y => by rw [e]; exact eq_comm

#print axioms R.all
#print axioms R.guard
end Adjacent.Mixture
