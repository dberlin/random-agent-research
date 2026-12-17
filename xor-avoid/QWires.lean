module
public import QFlow
@[expose] public section
namespace MissingWord.Quantum.Block
open Matrix Function Finset
open scoped Classical
noncomputable section
variable {X U V A B I Z : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B] [Fintype I]
  {c m : ℕ}

theorem swapRun {D E : Register} {P : Prob X Z D E} (h : Runs X Z D E c P) :
    Runs X Z E D c (fun y x p => P x y pᴴ) := by
  induction h with
  | alice g => exact Runs.bob g
  | bob g => simp only [conjTranspose_conjTranspose]; exact Runs.alice g
  | @gates U V _ _ _ _ L R l r _ ih =>
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using
      (Runs.gates (U:=V) (V:=U) R L r l ih)
  | toBob _ ih => exact Runs.toAlice ih
  | toAlice _ ih => exact Runs.toBob ih

theorem Physical.swap {p : X → X → Amp U V} (h : Physical c p) :
    Physical c (fun y x => (p x y)ᴴ) := by
  intro Z n P t; obtain ⟨Q,q,e⟩ := h _ _ _ (swapRun t)
  refine ⟨_,swapRun q,fun y x => ?_⟩
  rw [show vacuumᴴ=vacuum by simp [vacuum]]; exact e _ _

theorem Reach.swap {p : X → X → Amp U V} (h : Reach c p) :
    Reach c (fun y x => (p x y)ᴴ) := by
  obtain ⟨D,E,e,d,t⟩ := h
  refine ⟨E,D,d,e,?_⟩
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using t.swap

def terms (a : I → U) (b : I → V) (v : I → ℝ) : Amp U V := ∑ i,single (a i) (b i) (v i : ℂ)

omit [Fintype U] [Fintype V] in
theorem terms_adj (a : I → U) (b : I → V) (v : I → ℝ) : (terms a b v)ᴴ = terms b a v := by
  simp [terms,conjTranspose_sum,conjTranspose_single]

omit [Fintype A] [Fintype V] in
theorem enc_terms (e : U ↪ A) (a : I → U) (b : I → V) (v : I → ℝ) :
    enc e * terms a b v = terms (fun i => e (a i)) b v := by
  unfold terms; rw [Matrix.mul_sum]; apply sum_congr rfl; intro i _; ext j k
  by_cases h : k=b i
  · subst k; rw [mul_single_apply_same]; simp [enc,single_apply,ite_mul]
  · rw [mul_single_apply_of_ne _ _ _ _ _ h]; simp [Ne.symm h]

omit [Fintype U] [Fintype B] in
theorem terms_enc (e : V ↪ B) (a : I → U) (b : I → V) (v : I → ℝ) :
    terms a b v * (enc e)ᴴ = terms a (fun i => e (b i)) v := by
  rw [← conjTranspose_conjTranspose (terms a b v * _),conjTranspose_mul,
    conjTranspose_conjTranspose,terms_adj,enc_terms,terms_adj]

abbrev Stream (X I : Type) := X → X → I → ℝ

def Paths (c : ℕ) (a : X → X → I → U) (b : X → X → I → V) (v : Stream X I) :=
  Reach c (fun x y => terms (a x y) (b x y) (v x y))

namespace Paths
variable {a : X → X → I → U} {b : X → X → I → V} {v : Stream X I}

theorem swap (t : Paths c a b v) : Paths c (fun y x => b x y) (fun y x => a x y) (fun y x => v x y) := by
  unfold Paths at *; simpa only [terms_adj] using t.swap

theorem map (t : Paths c a b v) (e : X → U ↪ A) (d : X → V ↪ B) :
    Paths c (fun x y i => e x (a x y i)) (fun x y i => d y (b x y i)) v := by
  unfold Paths at *
  simpa only [enc_terms,terms_enc] using t.gates (fun x => enc (e x)) (fun y => enc (d y))
    (fun _ => enc_iso _) (fun _ => enc_iso _)

theorem drop (e : X → U ↪ A) (d : X → V ↪ B)
    (t : Paths c (fun x y i => e x (a x y i)) (fun x y i => d y (b x y i)) v) : Paths c a b v := by
  unfold Paths at *; apply Reach.shrink e d; simpa only [enc_terms,terms_enc] using t

def peel (e : Bool × U ↪ A) : A ↪ Bool × (U ⊕ A) :=
  (splitEmb e).trans ⟨Sum.elim (fun p => (p.1,.inl p.2)) (fun i => (false,.inr i)),by
    rintro (⟨i,j⟩|a) (⟨k,l⟩|b) <;> simp⟩

omit [Fintype U] [Fintype V] in
theorem send_terms (a : I → Bool × U) (b : I → V) (v : I → ℝ) :
    send (terms a b v) = terms (fun i => (a i).2) (fun i => ((a i).1,b i)) v := by
  ext j ⟨k,l⟩; simp only [send,of_apply,terms,Matrix.sum_apply,single_apply,Prod.mk.injEq]
  apply sum_congr rfl; intro i _; rcases a i with ⟨d,r⟩; simp [and_assoc,and_left_comm]

theorem moveBit {f : X → X → I → Bool}
    (t : Paths c (fun x y i => (f x y i,a x y i)) b v) :
    Paths (c+1) a (fun x y i => (f x y i,b x y i)) v := by
  obtain ⟨D,E,e,d,q⟩ := t
  have z := (q.gates (fun x => enc (peel (e x))) (fun _ => 1) (fun _ => enc_iso _) (fun _ => iso_one E)).send1
  refine ⟨reg (U ⊕ D),reg (Bool × E),fun _ => leftIn ..,fun y => (Embedding.refl Bool).prodMap (d y),?_⟩
  have r (x : X) (w : Bool × U) : peel (e x) (e x w)=(w.1,Sum.inl w.2) := by
    change Sum.elim _ _ (splitEmb _ _) = _; rw [split_in]; rfl
  simp only [enc_terms,terms_enc,conjTranspose_one,Matrix.mul_one,send_terms,r] at z ⊢
  exact z

def headWire (m : ℕ) (U : Type) : (Wire (m+1) × U) ≃ Bool × Wire m × U :=
  ((Fin.consEquiv (fun _ : Fin (m+1) => Bool)).symm.prodCongr (Equiv.refl U)).trans (Equiv.prodAssoc ..)

def lastWire (m : ℕ) (V : Type) : Wire m × Bool × V ≃ Wire (m+1) × V :=
  (Equiv.prodAssoc ..).symm.trans (((Equiv.prodComm ..).trans (Fin.consEquiv (fun _ => Bool))).prodCongr (Equiv.refl V))

theorem move {f : X → X → I → Wire m}
    (t : Paths c (fun x y i => (f x y i,a x y i)) b v) :
    Paths (c+m) a (fun x y i => (f x y i,b x y i)) v := by
  induction m generalizing c V with
  | zero =>
    let e : Wire 0 × U ↪ U := ⟨Prod.snd,fun p q h => Prod.ext (Subsingleton.elim ..) h⟩
    let d : V ↪ Wire 0 × V := ⟨fun j => (default,j),fun _ _ h => congrArg Prod.snd h⟩
    have h : f=fun _ _ _ => default := by funext x y i; exact Subsingleton.elim ..
    subst f; exact t.map (fun _ => e) (fun _ => d)
  | succ m ih =>
    let g := fun x y i => (Fin.consEquiv (fun _ : Fin (m+1) => Bool)).symm (f x y i)
    have t₁ : Paths c (fun x y i => ((g x y i).1,((g x y i).2,a x y i))) b v :=
      t.map (fun _ => (headWire m U).toEmbedding) (fun _ => Embedding.refl _)
    have t₂ := ih (f := fun x y i => (g x y i).2) t₁.moveBit
    have t₃ := t₂.map (fun _ => Embedding.refl _) (fun _ => (lastWire m V).toEmbedding)
    have l (i : Wire (m+1)) (k : V) : lastWire m V (((Fin.consEquiv (fun _ => Bool)).symm i).2,
        ((Fin.consEquiv (fun _ => Bool)).symm i).1,k) = (i,k) := by
      change ((Fin.consEquiv (fun _ => Bool)) ((Fin.consEquiv (fun _ => Bool)).symm i),k) = _
      rw [Equiv.apply_symm_apply]
    change Paths (c+1+m) a (fun x y i => lastWire m V ((g x y i).2,(g x y i).1,b x y i)) v at t₃
    simp only [g,l,show c+1+m=c+(m+1) by omega] at t₃; exact t₃

theorem returnWord {f : X → X → I → Wire m}
    (t : Paths c a (fun x y i => (f x y i,b x y i)) v) :
    Paths (c+m) (fun x y i => (f x y i,a x y i)) b v :=
  (move (f:=fun y x => f x y) (a:=fun y x => b x y) t.swap).swap
end Paths
#print axioms Paths.move
#print axioms Paths.returnWord
end
end MissingWord.Quantum.Block
