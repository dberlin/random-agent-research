module

public import DenseHCTables

@[expose] public section

namespace DenseHC.Factor.Circuit
open scoped Classical

variable {X : Type}

noncomputable def bit (P : Prop) : ℕ := if P then 1 else 0

/-- Least significant bit first. A witness is actual already-paid wires,
not a mathematical integer supplied as an additional input. -/
def Word (S : Env X) : ℕ → (X → ℕ) → Prop
  | 0, f => ∀ x, f x = 0
  | k + 1, f => ∃ p : Test X, ∃ g : X → ℕ, Wire S p ∧ Word S k g ∧
      ∀ x, f x = 2 * g x + bit (p x)

variable {S T : Env X} {k l n : ℕ} {f g : X → ℕ} {p q r : Test X}

theorem Word.save (h : Word S k f) (e : Spent S T n) : Word T k f := by
  induction k generalizing f with
  | zero => exact h
  | succ k ih =>
    obtain ⟨b,g,hb,hg,eq⟩ := h
    exact ⟨b,g,hb.save e,ih hg,eq⟩

theorem Word.eq (h : Word S k f) (e : ∀ x, f x = g x) : Word S k g := funext e ▸ h

theorem Word.bounded (h : Word S k f) (x : X) : f x < 2 ^ k := by
  induction k generalizing f with
  | zero => rw [h x]; norm_num
  | succ k ih =>
    obtain ⟨p,g,_,hg,eq⟩ := h
    rw [eq,pow_succ]
    have le := ih hg
    unfold bit; split <;> omega

theorem constant (ready : Ready S) (a : ℕ) (le : a < 2 ^ k) : Word S k (fun _ => a) := by
  induction k generalizing a with
  | zero => intro _; change a = 0; rw [pow_zero] at le; omega
  | succ k ih =>
    rw [pow_succ] at le
    refine ⟨_,_,ready.const (a % 2 = 1),ih (a / 2) (by omega),?_⟩
    intro _
    change a = 2 * (a / 2) + bit (a % 2 = 1)
    unfold bit; split <;> omega

theorem Word.pad (h : Word S k f) (ready : Ready S) (le : k ≤ l) : Word S l f := by
  induction k generalizing f l with
  | zero => exact (constant ready 0 (by positivity : 0 < 2 ^ l)).eq (fun x => (h x).symm)
  | succ k ih =>
    obtain ⟨p,g,hp,hg,eq⟩ := h
    cases l with
    | zero => omega
    | succ l => exact ⟨p,g,hp,ih hg (by omega),eq⟩

theorem Wire.word (h : Wire S p) : Word S 1 (fun x => bit (p x)) :=
  ⟨p,fun _ => 0,h,fun _ => rfl,fun _ => by simp⟩

theorem full_adder (hp : Wire S p) (hq : Wire S q) (hr : Wire S r) :
    ∃ T, Spent S T 5 ∧ ∃ lo hi, Wire T lo ∧ Wire T hi ∧ ∀ x,
      bit (p x) + bit (q x) + bit (r x) = 2 * bit (hi x) + bit (lo x) := by
  obtain ⟨T,t,xor⟩ := gate (r := fun x => ¬ (p x ↔ q x)) hp hq (· ^^ ·)
    (by intro x; by_cases a : p x <;> by_cases b : q x <;> simp [a,b])
  obtain ⟨U,u,lo⟩ := gate (r := fun x => ¬ ((¬ (p x ↔ q x)) ↔ r x)) xor (hr.save t) (· ^^ ·)
    (by intro x; by_cases a : p x <;> by_cases b : q x <;> by_cases c : r x <;> simp [a,b,c])
  obtain ⟨A,a,both⟩ := conj ((hp.save t).save u) ((hq.save t).save u)
  obtain ⟨B,b,carry⟩ := conj ((xor.save u).save a) (((hr.save t).save u).save a)
  obtain ⟨D,d,hi⟩ := disj (both.save b) carry
  refine ⟨D,(((t.thenPay u).thenPay a).thenPay b).thenPay d,_,_,
    ((lo.save a).save b).save d,hi,?_⟩
  intro x
  by_cases h1 : p x <;> by_cases h2 : q x <;> by_cases h3 : r x <;>
    norm_num [bit,h1,h2,h3]

theorem Word.addCarry (hf : Word S k f) (hg : Word S k g) (hp : Wire S p) :
    ∃ T, Spent S T (5 * k) ∧ Word T (k + 1) (fun x => f x + g x + bit (p x)) := by
  induction k generalizing S f g p with
  | zero =>
    exact ⟨S,Spent.same _,hp.word.eq (fun x => by rw [hf x,hg x]; simp)⟩
  | succ k ih =>
    obtain ⟨b,v,hb,hv,ev⟩ := hf
    obtain ⟨c,w,hc,hw,ew⟩ := hg
    obtain ⟨T,t,lo,hi,hlo,hhi,eq⟩ := full_adder hb hc hp
    obtain ⟨U,u,high⟩ := ih (hv.save t) (hw.save t) hhi
    refine ⟨U,t.join u (by omega),lo,_,hlo.save u,high,?_⟩
    intro x
    change f x + g x + bit (p x) = 2 * (v x + w x + bit (hi x)) + bit (lo x)
    rw [ev,ew]
    have e := eq x
    omega

theorem Word.add (hf : Word S k f) (hg : Word S k g) (ready : Ready S) :
    ∃ T, Spent S T (5 * k) ∧ Word T (k + 1) (fun x => f x + g x) := by
  obtain ⟨T,t,h⟩ := hf.addCarry hg ready.2
  exact ⟨T,t,h.eq (by intro x; simp [bit])⟩

theorem Word.compare (hf : Word S k f) (hg : Word S k g) (hp : Wire S p) :
    ∃ T, Spent S T (4 * k) ∧ Wire T (fun x => f x < g x ∨ (f x = g x ∧ p x)) := by
  induction k generalizing S f g p with
  | zero => exact ⟨S,Spent.same _,hp.eq (fun x => by rw [hf x,hg x]; simp)⟩
  | succ k ih =>
    obtain ⟨b,v,hb,hv,ev⟩ := hf
    obtain ⟨c,w,hc,hw,ew⟩ := hg
    obtain ⟨T,t,same⟩ := agree hb hc
    obtain ⟨U,u,low⟩ := mux same (hp.save t) (hc.save t)
    obtain ⟨W,e,high⟩ := ih (hv.save (t.thenPay u)) (hw.save (t.thenPay u)) low
    refine ⟨W,(t.thenPay u).join e (by omega),high.eq ?_⟩
    intro x
    rw [ev,ew]
    by_cases h1 : b x <;> by_cases h2 : c x <;> by_cases h3 : p x <;>
      simp [bit,h1,h2,h3] <;> omega

theorem Word.le (hf : Word S k f) (hg : Word S k g) (ready : Ready S) :
    ∃ T, Spent S T (4 * k) ∧ Wire T (fun x => f x ≤ g x) := by
  obtain ⟨T,t,w⟩ := hf.compare hg ready.1
  exact ⟨T,t,w.eq (by intro x; simp only [and_true,le_iff_lt_or_eq])⟩

theorem Word.choose (hp : Wire S p) (hf : Word S k f) (hg : Word S k g) :
    ∃ T, Spent S T (3 * k) ∧ Word T k (fun x => if p x then f x else g x) := by
  induction k generalizing S f g with
  | zero =>
    refine ⟨S,Spent.same _,?_⟩
    intro x
    change (if p x then f x else g x) = 0
    split
    · exact hf x
    · exact hg x
  | succ k ih =>
    obtain ⟨b,v,hb,hv,ev⟩ := hf
    obtain ⟨c,w,hc,hw,ew⟩ := hg
    obtain ⟨T,t,same⟩ := mux hp hb hc
    obtain ⟨U,u,high⟩ := ih (hp.save t) (hv.save t) (hw.save t)
    refine ⟨U,t.join u (by omega),_,_,same.save u,high,?_⟩
    intro x
    by_cases hx : p x <;> simp [hx,ev,ew]

end DenseHC.Factor.Circuit
