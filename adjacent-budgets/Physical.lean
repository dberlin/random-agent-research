module
public import Lengths
public import Queries
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Adjacent
open Finset
open scoped Classical
noncomputable section

def Certificate {N : ℕ} (f : Word N → Bool) (x : Word N) (s : Finset (Fin N)) :=
  ∀ y, (∀ i ∈ s, x i = y i) → f x = f y

def Exact {N : ℕ} (f : Word N → Bool) (K : ℕ) :=
  (∀ x, ∃ s, Certificate f x s ∧ s.card ≤ K) ∧
  (∃ x, ∀ s, Certificate f x s → K ≤ s.card)

abbrev Coord (p g a m n r : ℕ) :=
  Fin p ⊕ Fin g ⊕ (Fin a × Fin r) ⊕ (Fin (m+1) × Slot n r)

variable {p g a m n r N : ℕ}

/-- Explicit mixed-radix offsets, including challenge bits. -/
def offsets (h : p + (g + a*r + (2*r+1)*((m+1)*n)) = N) :
    Coord p g a m n r ≃ Fin N :=
  let pair : Bool × Fin r ≃ Fin (2*r) :=
    (finTwoEquiv.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  let opt := (Equiv.optionCongr pair).trans (finSuccEquiv _).symm
  let slot : Slot n r ≃ Fin (n*(2*r+1)) :=
    ((Equiv.refl _).prodCongr opt).trans finProdFinEquiv
  let rows : Fin (m+1) × Slot n r ≃ Fin ((m+1)*(n*(2*r+1))) :=
    ((Equiv.refl _).prodCongr slot).trans finProdFinEquiv
  let tail := (finProdFinEquiv.sumCongr rows).trans finSumFinEquiv
  let rem := ((Equiv.refl (Fin g)).sumCongr tail).trans finSumFinEquiv
  (((Equiv.refl (Fin p)).sumCongr rem).trans finSumFinEquiv).trans
    (finCongr (by rw [← h]; ring))

variable (e : Coord p g a m n r ≃ Fin N)

def splitBits (x : Word N) : Input p g a m n r :=
  ⟨fun i => x (e (.inl i)), fun i => x (e (.inr (.inl i))),
   fun i j => x (e (.inr (.inr (.inl (i,j))))),
   fun i j => x (e (.inr (.inr (.inr (i,j)))))⟩

def atBit (x : Input p g a m n r) : Coord p g a m n r → Prop
  | .inl i => x.data i
  | .inr (.inl i) => x.gate i
  | .inr (.inr (.inl (i,j))) => x.bank i j
  | .inr (.inr (.inr (i,j))) => x.rows i j

def joinBits (x : Input p g a m n r) : Word N := fun i => decide (atBit x (e.symm i))

theorem split_join (x : Input p g a m n r) : splitBits e (joinBits e x) = x := by
  simp [splitBits,joinBits,atBit]

theorem bitEquiv (x : Word N) (i : Coord p g a m n r) :
    atBit (splitBits e x) i ↔ x (e i) = true := by
  rcases i with i|i|⟨i,j⟩|⟨i,j⟩ <;> rfl

def splitMask (s : Finset (Fin N)) : Mask p g a m n r :=
  ⟨univ.filter (fun i => e (.inl i) ∈ s),univ.filter (fun i => e (.inr (.inl i)) ∈ s),
    fun i => univ.filter (fun j => e (.inr (.inr (.inl (i,j)))) ∈ s),
    fun i => univ.filter (fun j => e (.inr (.inr (.inr (i,j)))) ∈ s)⟩

def pinned (s : Mask p g a m n r) : Coord p g a m n r → Prop
  | .inl i => i ∈ s.data
  | .inr (.inl i) => i ∈ s.gate
  | .inr (.inr (.inl (i,j))) => j ∈ s.bank i
  | .inr (.inr (.inr (i,j))) => j ∈ s.rows i

def joinMask (s : Mask p g a m n r) := univ.filter (fun i => pinned s (e.symm i))

theorem split_join_mask (s : Mask p g a m n r) : splitMask e (joinMask e s) = s := by
  cases s
  simp only [splitMask,Mask.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> ext <;>
    rw [Finset.mem_filter,joinMask,Finset.mem_filter,Equiv.symm_apply_apply,
      and_iff_right (mem_univ _),and_iff_right (mem_univ _)] <;> rfl

theorem split_cost (s : Finset (Fin N)) : cost (splitMask e s) = s.card := by
  have h := e.sum_comp (fun i => if i ∈ s then 1 else (0 : ℕ))
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simpa [cost,splitMask,sum_boole,add_assoc] using h

def physical (V : Family p m n) (x : Word N) := decide (eval V (splitBits e x))

theorem physical_cert (V : Family p m n) (x : Word N) (s : Finset (Fin N)) :
    Certificate (physical e V) x s ↔ Cert V (splitBits e x) (splitMask e s) := by
  have eq (y : Word N) : Matches (splitBits e x) (splitMask e s) (splitBits e y) ↔
      ∀ i ∈ s, x i = y i := by
    simp only [Matches,Agree,splitMask,splitBits,mem_filter,mem_univ,true_and,← Bool.eq_iff_iff]
    constructor
    · rintro ⟨hd,hg,hb,hr⟩ k
      obtain ⟨i,rfl⟩ := e.surjective k
      rcases i with i|i|⟨i,j⟩|⟨i,j⟩
      · exact hd i
      · exact hg i
      · exact hb i j
      · exact hr i j
    · exact fun h => ⟨fun i => h _,fun i => h _,fun i j => h _,fun i j => h _⟩
  constructor
  · intro h y
    rw [← split_join e y,eq]
    intro hy
    simpa [physical] using h _ hy
  · intro h y hy
    simpa [physical] using h _ ((eq y).mpr hy)

theorem join_correct (V : Family p m n) (x : Word N) (s : Mask p g a m n r) {k : ℕ}
    (h : Cert V (splitBits e x) s ∧ cost s ≤ k) :
    Certificate (physical e V) x (joinMask e s) ∧ (joinMask e s).card ≤ k := by
  rw [physical_cert,← split_cost e,split_join_mask]
  exact h

theorem physical_exact (V : Family p m n)
    (h : (∀ x : Input p g a m n r, ∃ s, Cert V x s ∧ cost s ≤ p+g) ∧
         (∃ x : Input p g a m n r, ∀ s, Cert V x s → p+g ≤ cost s)) :
    Exact (physical e V) (p+g) := by
  constructor
  · intro x
    obtain ⟨s,hs⟩ := h.1 (splitBits e x)
    exact ⟨_,join_correct e V x s hs⟩
  · obtain ⟨x,hx⟩ := h.2
    refine ⟨joinBits e x,fun s hs => ?_⟩
    rw [physical_cert,split_join] at hs
    rw [← split_cost e]
    exact hx _ hs

open Layout

abbrev Source := ∀ s p : ℕ, Problems p (s^6) (2*s)

def Handles (f : Word N → Bool) (K : ℕ) (A : Word N → Finset (Fin N)) :=
  ∀ x, Certificate f x (A x) ∧ (A x).card ≤ K+2

/-- No selection of a truth table or of row witnesses is used here. -/
def physicalAt (S I : Source) (s m p : ℕ) [NeZero (width s)] [NeZero m]
    [NeZero (gate s m)] [NeZero (bank s m)] (h : p + body s m = N) :=
  let e := offsets (m := m) (n := width s) (r := m) (a := bank s m) (g := gate s m) h
  let V := questions (S s p) (I s p) m
  (physical e V,fun x => joinMask e (bypassSelector V (splitBits e x)))

theorem at_spec (S I : Source) (s m p : ℕ) [NeZero (width s)] [NeZero m]
    [NeZero (gate s m)] [NeZero (bank s m)] (h : p + body s m = N) :
    Exact (physicalAt S I s m p h).1 (p + gate s m) ∧
    Handles (physicalAt S I s m p h).1 (p + gate s m) (physicalAt S I s m p h).2 := by
  let e := offsets (m := m) (n := width s) (r := m) (a := bank s m) (g := gate s m) h
  have fit : Fits (gate s m) (bank s m) m (width s) m := parameters
  let : NeZero (s^6*(2*s)+s^6*(2*s)) := (inferInstance : NeZero (width s))
  exact ⟨physical_exact e _ (question_complexity (S s p) (I s p) fit),
    fun x => join_correct e _ x _ (deterministic_bypass _ _ fit)⟩

theorem physical_family (S I : Source) (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ N : ℕ, ∃ f : Word N → Bool, ∃ K : ℕ, ∃ A : Word N → Finset (Fin N),
      Exact f K ∧ (K : ℝ) ≤ (N : ℝ)^(1/2+ε) ∧ Handles f K A ∧
      (base b 2000 ≤ N →
        let s := index b N
        let m := groups s N
        let p := parityWidth s N
        ∃ e : Coord p (gate s m) (bank s m) m (width s) m ≃ Fin N,
          f = physical e (questions (S s p) (I s p) m) ∧ K = p + gate s m) := by
  obtain ⟨b,hb,h⟩ := layout_bound ε he
  refine ⟨b,hb,fun N => ?_⟩
  by_cases hn : base b 2000 ≤ N
  · let s := index b N
    let m := groups s N
    let p := parityWidth s N
    obtain ⟨hs,hm,_,eq,_,bound⟩ := h N hn
    have hs' : 0 < s := by omega
    have hm' : 0 < m := (Nat.one_le_pow b s hs').trans hm
    let : NeZero m := ⟨hm'.ne'⟩
    let : NeZero (width s) := ⟨by unfold width; positivity⟩
    let : NeZero (gate s m) := ⟨by unfold gate; positivity⟩
    let : NeZero (bank s m) := ⟨by unfold bank literals width; positivity⟩
    have H := at_spec S I s m p eq
    exact ⟨_,_,_,H.1,bound,H.2,fun _ =>
      ⟨offsets (m := m) (n := width s) (r := m) (a := bank s m) (g := gate s m) eq,rfl,rfl⟩⟩
  refine ⟨fun _ => false,0,fun _ => ∅,?_,?_,?_,fun h' => (hn h').elim⟩
  · exact ⟨fun _ => ⟨∅,fun _ _ => rfl,le_rfl⟩,⟨fun _ => false,fun _ _ => Nat.zero_le _⟩⟩
  · simp only [Nat.cast_zero]; positivity
  · exact fun _ => ⟨fun _ _ => rfl,Nat.zero_le _⟩

#print axioms physical_family
#print axioms physical_cert
end
end Adjacent
