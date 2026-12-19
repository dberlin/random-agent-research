module
public import SearchGain
@[expose] public section
namespace MissingWord.Quantum.Block
open Matrix Finset Function
open scoped Classical
noncomputable section
variable {X U V A B D Z : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B] [Fintype D]
  {c : ℕ}

abbrev reg (U : Type) [Fintype U] : Register := ⟨U,inferInstance⟩

def vacuum : Amp Unit Unit := 1

def Physical (c : ℕ) (p : X → X → Amp U V) : Prop :=
  ∀ (Z : Type) (n : ℕ) (P : Prob X Z (reg U) (reg V)),Runs X Z (reg U) (reg V) n P →
    ∃ Q : Prob X Z (reg Unit) (reg Unit),Runs X Z _ _ (c+n) Q ∧ ∀ x y,Q x y vacuum=P x y (p x y)

namespace Physical
variable {p : X → X → Amp U V}

theorem gates (h : Physical c p) (L : X → Amp A U) (R : X → Amp B V)
    (a : ∀ x,Isometry (L x)) (b : ∀ y,Isometry (R y)) :
    Physical c (fun x y => L x*p x y*(R y)ᴴ) := by
  intro Z n P t; exact h _ _ _ (Runs.gates (U:=reg U) (V:=reg V) L R a b t)

theorem send1 {p : X → X → Amp (Bool × U) V} (h : Physical c p) :
    Physical (c+1) (fun x y => send (p x y)) := by
  intro Z n P t; rw [show c+1+n=c+(n+1) by omega]
  exact h _ _ _ (Runs.toBob (V:=reg V) (U:=reg U) t)

theorem back1 {p : X → X → Amp U (Bool × V)} (h : Physical c p) :
    Physical (c+1) (fun x y => back (p x y)) := by
  intro Z n P t; rw [show c+1+n=c+(n+1) by omega]
  exact h _ _ _ (Runs.toAlice (V:=reg V) (U:=reg U) t)
end Physical

def enc (e : U ↪ V) : Amp V U := Matrix.of fun i j => if e j=i then 1 else 0

omit [Fintype U] in
theorem enc_iso (e : U ↪ V) : Isometry (enc e) := by
  ext i j
  rw [Matrix.one_apply]
  simp [Matrix.mul_apply,enc,eq_comm]

omit [Fintype U] [Fintype B] in
theorem right_enc (p : Amp B V) (e : U ↪ V) (i j) : (p*enc e) i j=p i (e j) := by
  simp [Matrix.mul_apply,enc,mul_ite]

omit [Fintype V] [Fintype B] in
theorem enc_left (p : Amp U B) (e : U ↪ V) (i j) : (enc e*p) (e i) j=p i j := by
  simp [Matrix.mul_apply,enc,ite_mul]

theorem iso_one (A : Type) [Fintype A] : Isometry (1 : Amp A A) := by simp [Isometry]

omit [Fintype U] in
theorem compose_iso {L : Amp A U} {R : Amp B A} (l : Isometry L) (r : Isometry R) :
    Isometry (R*L) := by
  rw [Isometry,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Rᴴ R L,r,Matrix.one_mul,l]

def splitEmb (e : U ↪ V) : V ↪ U ⊕ V where
  toFun v := if h : ∃ u,e u=v then Sum.inl h.choose else .inr v
  inj' := by
    intro v w; dsimp only; split <;> rename_i h <;> split <;> rename_i g <;> simp
    intro t; exact h.choose_spec.symm.trans ((congrArg e t).trans g.choose_spec)

omit [Fintype V] in
theorem split_in (e : U ↪ V) (i : U) : splitEmb e (e i)=Sum.inl i := by
  simp [splitEmb]

def leftIn (U V : Type) : U ↪ U ⊕ V := Embedding.inl

def pad (e : U ↪ V) (L : Amp A U) : Amp (A ⊕ V) V :=
  fromBlocks L 0 0 1 * enc (splitEmb e)

theorem pad_iso (e : U ↪ V) {L : Amp A U} (h : Isometry L) : Isometry (pad e L) := by
  refine compose_iso (enc_iso _) ?_
  simp [Isometry,fromBlocks_conjTranspose,fromBlocks_multiply,show Lᴴ*L=1 from h,fromBlocks_one]
  congr 3; exact Subsingleton.elim ..

theorem pad_apply (e : U ↪ V) (L : Amp A U) : pad e L*enc e=enc (leftIn A V)*L := by
  ext i j; rw [right_enc,pad,right_enc,split_in]
  cases i with
  | inl i => exact (enc_left L (leftIn A V) i j).symm
  | inr i => simp [Matrix.mul_apply,leftIn,enc]

/-- Logical registers have injective local basis encodings. The unused
part of each physical space is retained, never traced out or postselected. -/
def Reach (c : ℕ) (p : X → X → Amp U V) : Prop :=
  ∃ (A B : Register) (e : X → U ↪ A) (d : X → V ↪ B),
    Physical c (fun x y => enc (e x)*p x y*(enc (d y))ᴴ)

namespace Reach
variable {p : X → X → Amp U V}

theorem start (X : Type) : Reach 0 (fun _ _ : X => vacuum) := by
  refine ⟨reg Unit,reg Unit,fun _ => Embedding.refl _,fun _ => Embedding.refl _,?_⟩
  intro Z n P t; rw [zero_add]; refine ⟨P,t,fun x y => ?_⟩
  have h : enc (Embedding.refl Unit)=1 := by ext i j; simp [enc]
  simp [h]

theorem gates (h : Reach c p) (L : X → Amp A U) (R : X → Amp B V)
    (a : ∀ x,Isometry (L x)) (b : ∀ y,Isometry (R y)) :
    Reach c (fun x y => L x*p x y*(R y)ᴴ) := by
  obtain ⟨D,E,e,d,t⟩ := h
  refine ⟨reg (A ⊕ D),reg (B ⊕ E),fun _ => leftIn ..,fun _ => leftIn ..,?_⟩
  have r := t.gates (fun x => pad (e x) (L x)) (fun y => pad (d y) (R y))
    (fun x => pad_iso _ (a x)) (fun y => pad_iso _ (b y))
  simp only [← Matrix.mul_assoc,pad_apply] at r ⊢
  simp only [Matrix.mul_assoc,← conjTranspose_mul,pad_apply] at r ⊢
  exact r

theorem left (h : Reach c p) (L : X → Amp A U) (a : ∀ x,Isometry (L x)) :
    Reach c (fun x y => L x*p x y) := by
  simpa only [conjTranspose_one,Matrix.mul_one] using h.gates L (fun _ => 1) a (fun _ => iso_one V)

theorem right (h : Reach c p) (R : X → Amp B V) (a : ∀ y,Isometry (R y)) :
    Reach c (fun x y => p x y*(R y)ᴴ) := by
  simpa only [Matrix.one_mul] using h.gates (fun _ => 1) R (fun _ => iso_one U) a

theorem shrink (e : X → U ↪ A) (d : X → V ↪ B)
    (h : Reach c (fun x y => enc (e x)*p x y*(enc (d y))ᴴ)) : Reach c p := by
  obtain ⟨D,E,f,g,t⟩ := h
  have k {I J K : Type} [Fintype J] (a : I ↪ J) (b : J ↪ K) : enc (a.trans b) = enc b * enc a := by
    ext i j; rw [right_enc]; rfl
  refine ⟨D,E,fun x => (e x).trans (f x),fun y => (d y).trans (g y),?_⟩
  simpa only [k,conjTranspose_mul,Matrix.mul_assoc] using t

theorem measure {Z : Type} (h : Reach c p) (g : X → U → Option Z) :
    ∃ Q : Prob X Z (reg Unit) (reg Unit),Runs X Z _ _ c Q ∧
      ∀ x y,Q x y vacuum = readout (g x) (p x y) := by
  obtain ⟨D,E,e,d,t⟩ := h
  let out := fun x i => Sum.elim (g x) (fun _ => none) (splitEmb (e x) i)
  obtain ⟨Q,q,a⟩ := t _ _ _ (Runs.alice (U:=reg D) (V:=reg E) out)
  refine ⟨Q,q,fun x y => ?_⟩
  rw [a]; funext z; rw [as_dot,as_dot]
  have k : mask (out x) z * enc (e x) = enc (e x) * mask (g x) z := by
    ext i j; rw [mask,mask,diagonal_mul,mul_diagonal]; by_cases b : e x j=i
    · subst i; simp [out,split_in,enc]
    · simp [enc,b]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,k,Matrix.mul_assoc (enc (e x)),dot,dot]
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [trace_mul_comm (enc (d y))]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc (enc (e x))ᴴ (enc (e x)),
    show (enc (e x))ᴴ*enc (e x)=1 from enc_iso _,Matrix.one_mul]
  rw [show (enc (d y))ᴴ*enc (d y)=1 from enc_iso _,Matrix.mul_one]
end Reach

#print axioms Reach.measure
#print axioms Reach.gates
end
end MissingWord.Quantum.Block
