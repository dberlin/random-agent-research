module

public import DenseHCHidden

@[expose] public section

namespace DenseHC.Factor.Circuit
open scoped Classical
open Finset

abbrev Env (X : Type) := Signal X → Prop
abbrev Test (X : Type) := X → Prop

variable {X I J : Type} {S T U : Env X} {a b c : ℕ}

/-- Multi-output straight-line fragments. The continuation quantifies over all
later circuits. Every fragment retains all earlier signals. -/
structure Spent (S T : Env X) (c : ℕ) : Prop where
  keep : ∀ f, S f → T f
  run : ∀ {f : Signal X} {m : ℕ}, Steps T m f → ∃ n ≤ c + m, Steps S n f

namespace Spent

theorem same (S : Env X) : Spent S S 0 :=
  ⟨fun _ h => h,fun {f m} h => ⟨m,by omega,h⟩⟩

theorem le (e : Spent S T a) (h : a ≤ b) : Spent S T b := by
  refine ⟨e.keep,?_⟩
  intro f m hm
  obtain ⟨n,hn,d⟩ := e.run hm
  exact ⟨n,by omega,d⟩

theorem thenPay (e : Spent S T a) (f : Spent T U b) : Spent S U (a + b) := by
  refine ⟨fun _ h => f.keep _ (e.keep _ h),?_⟩
  intro out m hm
  obtain ⟨i,hi,di⟩ := f.run hm
  obtain ⟨j,hj,dj⟩ := e.run di
  exact ⟨j,by omega,dj⟩

theorem join (e : Spent S T a) (f : Spent T U b) (le : a + b ≤ c) : Spent S U c :=
  (e.thenPay f).le le

theorem binary {f g : Signal X} (op : Bool → Bool → Bool) (hf : S f) (hg : S g) :
    Spent S (extend S (fun x => op (f x) (g x))) 1 := by
  refine ⟨fun _ h => Or.inl h,?_⟩
  intro out n h
  exact ⟨n+1,by omega,Steps.gate op hf hg h⟩

end Spent

/-- Boolean signals have a proposition-valued interface; no proof bit is
available to the circuit. In particular there is no uncharged negation. -/
def Wire (S : Env X) (p : Test X) := S (fun x => decide (p x))

def Ready (S : Env X) := Wire S (fun _ => True) ∧ Wire S (fun _ => False)

def Tagged (S : Env X) (f : X → I) := ∀ i, Wire S (fun x => f x = i)

variable {p q r : Test X}

theorem Wire.eq (w : Wire S p) (e : ∀ x, p x ↔ q x) : Wire S q :=
  (show p = q from funext fun x => propext (e x)) ▸ w

theorem Wire.save (w : Wire S p) (e : Spent S T a) : Wire T p := e.keep _ w

theorem Ready.save (w : Ready S) (e : Spent S T a) : Ready T := ⟨w.1.save e,w.2.save e⟩

theorem Tagged.save {f : X → I} (w : Tagged S f) (e : Spent S T a) : Tagged T f :=
  fun i => (w i).save e

theorem Ready.const (h : Ready S) (P : Prop) : Wire S (fun _ => P) := by
  by_cases hp : P
  · exact h.1.eq fun _ => iff_of_true trivial hp
  · exact h.2.eq fun _ => iff_of_false id hp

theorem seed (A : Type) [Nonempty A] : ∃ S : Env (A → Bool), Spent Inputs S 2 ∧ Ready S := by
  obtain ⟨i⟩ := ‹Nonempty A›
  have h : Inputs (fun x : A → Bool => x i) := ⟨i,rfl⟩
  have one := Spent.binary (fun _ _ => true) h h
  have zero := Spent.binary (fun _ _ => false) (one.keep _ h) (one.keep _ h)
  refine ⟨_,one.thenPay zero,zero.keep _ (Or.inr ?_),Or.inr ?_⟩
  · funext; simp
  · funext; simp

theorem input {A : Type} (i : A) : Wire Inputs (fun x : A → Bool => x i = true) := by
  exact ⟨i,by funext x; simp⟩

theorem promise {A : Type} {T : Env (A → Bool)} {P F Good : Test (A → Bool)}
    (e : Spent Inputs T c) (w : Wire T P) (correct : ∀ x, Good x → (P x ↔ F x)) :
    PromiseCircuit Good F c := by
  obtain ⟨n,hn,steps⟩ := e.run (Steps.output w)
  exact ⟨n,hn,_,steps,fun x h => (decide_eq_true_iff).trans (correct x h)⟩

theorem gate (hp : Wire S p) (hq : Wire S q) (op : Bool → Bool → Bool)
    (ok : ∀ x, op (decide (p x)) (decide (q x)) = true ↔ r x) :
    ∃ T, Spent S T 1 ∧ Wire T r := by
  refine ⟨_,Spent.binary op hp hq,Or.inr ?_⟩
  funext x
  apply Bool.eq_iff_iff.mpr
  exact decide_eq_true_iff.trans (ok x).symm

theorem nand (hp : Wire S p) (hq : Wire S q) :
    ∃ T, Spent S T 1 ∧ Wire T (fun x => ¬ (p x ∧ q x)) :=
  gate hp hq (fun a b => !(a && b)) (by intro x; by_cases h : p x <;> simp [h])

theorem neg (hp : Wire S p) : ∃ T, Spent S T 1 ∧ Wire T (fun x => ¬ p x) :=
  gate hp hp (fun a _ => !a) (by intro x; simp)

theorem conj (hp : Wire S p) (hq : Wire S q) :
    ∃ T, Spent S T 1 ∧ Wire T (fun x => p x ∧ q x) :=
  gate hp hq (· && ·) (by intro x; simp)

theorem disj (hp : Wire S p) (hq : Wire S q) :
    ∃ T, Spent S T 1 ∧ Wire T (fun x => p x ∨ q x) :=
  gate hp hq (· || ·) (by intro x; simp)

theorem agree (hp : Wire S p) (hq : Wire S q) :
    ∃ T, Spent S T 1 ∧ Wire T (fun x => p x ↔ q x) :=
  gate hp hq (· == ·) (by intro x; by_cases h : p x <;> by_cases k : q x <;> simp [h,k])

/-- Maps over an arbitrary finite set. The body can use all previous results,
but it suffices to know the original environment has been retained. -/
theorem batch {P : Env X → I → Prop} (s : Finset I) (cost : ℕ)
    (keep : ∀ {T U : Env X} {n i}, Spent T U n → P T i → P U i)
    (body : ∀ {T : Env X} {n}, Spent S T n → ∀ i ∈ s, ∃ U, Spent T U cost ∧ P U i) :
    ∃ T, Spent S T (s.card * cost) ∧ ∀ i ∈ s, P T i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨S,(Spent.same _).le (Nat.zero_le _),by simp⟩
  | @insert i s hi ih =>
    obtain ⟨T,t,h⟩ := ih (fun e j hj => body e j (mem_insert_of_mem hj))
    obtain ⟨U,u,k⟩ := body t i (mem_insert_self _ _)
    refine ⟨U,t.join u (by rw [card_insert_of_notMem hi,Nat.succ_mul]),?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|old
    · exact k
    · exact keep u (h _ old)

theorem parallel [Fintype I] {P : Env X → I → Prop} (cost : ℕ)
    (keep : ∀ {T U : Env X} {n i}, Spent T U n → P T i → P U i)
    (body : ∀ {T : Env X} {n}, Spent S T n → ∀ i, ∃ U, Spent T U cost ∧ P U i) :
    ∃ T, Spent S T (Fintype.card I * cost) ∧ ∀ i, P T i := by
  obtain ⟨T,t,h⟩ := batch (P := P) univ cost keep (fun e i _ => body e i)
  rw [card_univ] at t
  exact ⟨T,t,fun i => h i (mem_univ _)⟩

theorem wires [Fintype I] (p : I → Test X) (cost : ℕ)
    (body : ∀ {T : Env X} {n}, Spent S T n → ∀ i, ∃ U, Spent T U cost ∧ Wire U (p i)) :
    ∃ T, Spent S T (Fintype.card I * cost) ∧ ∀ i, Wire T (p i) :=
  parallel (P := fun T i => Wire T (p i)) cost (fun e h => h.save e) body

end DenseHC.Factor.Circuit
