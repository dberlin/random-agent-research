module
public import MixtureFast
public import MixtureWord
public import HashWordOps
public import UniversalWord
public import FastSat

@[expose] public section
namespace Adjacent.Mixture
open StackCode Machine Hash
variable {X : World} {s : X → ℕ} {x y : ∀ a, Word (s a)}

private theorem cut {n : ℕ} (v : Word n) : HashWord.slice (List.ofFn v) 0 n = v := by
  funext i; simp [HashWord.slice]

private theorem cut_dot {n : ℕ} (v w : Word n) (m : ℕ) (h : m = n) :
    hashBit (HashWord.slice (List.ofFn v) 0 m) (HashWord.slice (List.ofFn w) 0 m) =
      hashBit v w := by subst m; rw [cut,cut]

private theorem cut_choose {n : ℕ} (v : Label n) (m : ℕ) (h : m = n) :
    Hash.choose (HashWord.slice (List.ofFn v) 0 (Nat.clog 2 m)) m =
      Hash.choose v n := by subst m; rw [cut]

theorem W.dot (hx : W x) (hy : W y) (hs : V s) :
    B (fun a => hashBit (x a) (y a)) := by
  have h := NatFn.length (Fast.get 0)
  have check := Fast.hashBit ((Fast.get 1).slice (NatFn.const 0) h)
    ((Fast.get 2).slice (NatFn.const 0) h)
  have ready := ((Ready.nil.cons (hy.list hs)).cons (hx.list hs)).cons (L.replicate hs.d true)
  have e := funext fun a => cut_dot (x a) (y a) _ (List.length_replicate (a := true))
  rw [← e]
  exact (fast check ready).head

theorem W.choose {u : ∀ a, Label (s a)} (h : W u) (hs : V s) :
    D (fun a => Hash.choose (u a) (s a)) := by
  have n := NatFn.length (Fast.get 0)
  have check := NatFn.choose ((Fast.get 1).slice (NatFn.const 0) n.clog) n
  have ready := (Ready.nil.cons (h.list hs.clog)).cons (L.replicate hs.d true)
  have e := funext fun a => cut_choose (u a) _ (List.length_replicate (a := true))
  rw [← e]
  have len : ∀ i, (StackCode.unary i).length = i := fun _ => List.length_replicate
  have out := (fast check ready).1
  simp only [len] at out
  exact out

private theorem universal_ofFn {n : ℕ} (p k : ℕ) (w : Word n) :
    List.ofFn (Machine.universal (List.ofFn w).length p k (List.ofFn w).get) =
      List.ofFn (Machine.universal n p k w) := by
  generalize h : List.ofFn w = l
  have he : l.length = n := by rw [← h,List.length_ofFn]
  subst n
  have e : w = l.get := List.ofFn_injective (h.trans (List.ofFn_get l).symm)
  rw [e]

theorem W.sim {p k : X → ℕ} (hx : W x) (hs : V s) (hp : D p) (hk : D k) :
    W (fun a => Machine.universal (s a) (p a) (k a) (x a)) := by
  have check := Fast.universal (Fast.get 0) (NatFn.length (Fast.get 1)) (NatFn.length (Fast.get 2))
  have ready := ((Ready.nil.cons (L.replicate hk true)).cons (L.replicate hp true)).cons (hx.list hs)
  apply L.word
  simpa only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    List.length_replicate,universal_ofFn] using fast check ready

private theorem sat_ofFn {n : ℕ} (w v : Word n) :
    Compute.satCheck (List.ofFn w).length (List.ofFn w).get
      (fun i => (List.ofFn v)[i.val]?.getD false) = Compute.satCheck n w v := by
  generalize h : List.ofFn w = l
  have he : l.length = n := by rw [← h,List.length_ofFn]
  subst n
  have e : w = l.get := List.ofFn_injective (h.trans (List.ofFn_get l).symm)
  have d : (fun i : Fin l.length => (List.ofFn v)[i.val]?.getD false) = v := by funext i; simp
  rw [e,d]

theorem W.sat (hx : W x) (hy : W y) (hs : V s) :
    R (fun a => Compute.accept (s a) (x a) (y a)) := by
  have check := Fast.satCheck (Fast.get 0) (Fast.get 1)
  have ready := (Ready.nil.cons (hy.list hs)).cons (hx.list hs)
  simpa only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    sat_ofFn,List.headD_cons,Compute.accept] using (fast check ready).head true

private theorem binary_at (n v : ℕ) (i : Fin n) :
    binary n v i = v.testBit (n-1-i.val) := by
  induction n generalizing v with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.lastCases with
    | last => simp [binary,Nat.testBit_zero]
    | cast i =>
      rw [binary,Fin.snoc_castSucc,ih,Nat.testBit_div_two]
      congr 1; simp only [Fin.val_castSucc]; omega

theorem W.label {v : X → ℕ} (hs : V s) (hv : V v) :
    W (fun a => Hash.label (s a) (v a)) := by
  intro Y p i hi b
  have addr := ((p.var hs.clog).sub (.const 1)).sub hi
  have val : V (fun y => (Hash.label (s (p y)) (v (p y)) (i y)).toNat) := by
    obtain ⟨_,hf,ef⟩ := p.var hv
    obtain ⟨_,hg,eg⟩ := addr
    exact ⟨_,hf.testBit hg,by intro y; simp only [Hash.label,binary_at,ef,eg]⟩
  have e (v u : Bool) : v.toNat = u.toNat ↔ v = u := by cases v <;> cases u <;> decide
  exact (val.eq (V.const b.toNat)).congr fun _ => e _ _

#print axioms W.dot
#print axioms W.sim
#print axioms W.sat
end Adjacent.Mixture
