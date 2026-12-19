module

public import Wire
public import Bottleneck

@[expose] public section
noncomputable section
open Neighbors Neighbors.Var Finset Classical
namespace Wire.Hard

/-- Truth-table expansion of one lifted parity constraint. Slots need not be distinct. -/
abbrev Pattern := Fin 6 → Bool → Bool
abbrev Index (n : ℕ) := Row n × Pattern
variable {n : ℕ}

def decode (z : Pattern) (k : Fin 6) := xor (z k false) (z k true)
def localBits (f : Map6 n) (v : State) (i : Row n) : Pattern := fun k d => v (loc (f (i,k),d))
def forbidden (y : Row n → Bit) : Finset (Index n) :=
  univ.filter fun p => parity (decode p.2) ≠ y p.1

def block (f : Map6 n) (p : Index n) : Clause :=
  (univ : Finset (Fin 6 × Bool)).image fun kd => (loc (f (p.1,kd.1),kd.2), !p.2 kd.1 kd.2)

theorem block_iff (f : Map6 n) (v : State) (p : Index n) :
    Holds v (block f p) ↔ localBits f v p.1 ≠ p.2 := by
  constructor
  · rintro ⟨l,hl,he⟩ e
    obtain ⟨⟨k,d⟩,_,rfl⟩ := mem_image.mp hl
    have hh := congrFun (congrFun e k) d
    simp only [localBits] at hh
    simp [hh] at he
  · intro ne
    by_contra hn
    apply ne
    funext k d
    by_contra h
    refine hn ⟨_,mem_image_of_mem _ (mem_univ (k,d)),?_⟩
    exact Bool.eq_not_iff.mpr h

theorem impossible (f : Map6 n) (y : Row n → Bit) (hy : ∀ x, output f x ≠ y)
    (v : State) : ¬ ∀ p ∈ forbidden y, Holds v (block f p) := by
  intro h
  let x := fun j : Fin n => xor (v (loc (j,false))) (v (loc (j,true)))
  apply hy x
  funext i
  by_contra ne
  have he : (i,localBits f v i) ∈ forbidden y := mem_filter.mpr ⟨mem_univ _,ne⟩
  exact (block_iff _ _ _).mp (h _ he) rfl

theorem cancel (x : Bool) (p : Pair) : xor (mix x p false) (mix x p true) = x := by
  rcases p with ⟨u,v⟩; cases u <;> cases v <;> cases x <;> rfl

theorem initial {r : ℕ} (hr : 0 < r) (f : Map6 n) (y : Row n → Bit) (ρ : Mask n)
    (p : Index n) (hp : p ∈ forbidden y) : Small f y ρ r (block f p) := by
  refine ⟨{p.1},by rw [card_singleton]; exact hr,?_⟩
  intro x hx
  rw [block_iff]
  intro e
  apply (mem_filter.mp hp).2
  rw [← e,← hx p.1 (mem_singleton_self _)]
  unfold output
  congr 1
  funext k
  simp only [decode,localBits,embed_at,cancel]

def number (p : Index n) := (Fintype.equivFin (Index n) p).val

theorem number_inj : Function.Injective (number (n := n)) :=
  fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)

/-- A linear-volume contradiction with a proved exponential lower bound. -/
theorem family (k : ℕ) (hk : 0 < k) :
    ∃ (I X : Finset ℕ) (row : ℕ → Clause),
      (∀ i ∈ I, ∀ l ∈ row i, ∃ j ∈ X, l.1 = raw j) ∧
      (∑ i ∈ I, ((row i).card + 1)) + X.card + 1 ≤ 106499 * (65536 * k) ∧
      (∀ v, ¬ ∀ i ∈ I, Holds v (row i)) ∧
      (∀ m, Refutes (I.image row) m → 2^k ≤ m) := by
  let N := 65536 * k
  have hn : 0 < N := by unfold N; omega
  obtain ⟨f,hf⟩ := expanding (n := N) (2*k) hn (by unfold N; omega)
  obtain ⟨y,hy⟩ := missing f hn
  let I := (forbidden y).image number
  let X := (univ : Finset (Fin N × Bool)).image address
  let row := Function.extend number (block f) (fun _ => (∅ : Clause))
  have e (p : Index N) : row (number p) = block f p := number_inj.extend_apply _ _ _
  refine ⟨I,X,row,?_,?_,?_,?_⟩
  · intro i hi l hl
    obtain ⟨p,_,rfl⟩ := mem_image.mp hi
    rw [e] at hl
    obtain ⟨⟨j,d⟩,_,rfl⟩ := mem_image.mp hl
    exact ⟨_,mem_image_of_mem _ (mem_univ (f (p.1,j),d)),rfl⟩
  · have hx : X.card ≤ N*2 := card_image_le.trans (by simp)
    have hi : I.card ≤ (2*N)*4096 := by
      apply card_image_le.trans
      apply (card_le_univ _).trans
      simp [Index,Row,Pattern]
    have hrow (i) (hi : i ∈ I) : (row i).card + 1 ≤ 13 := by
      obtain ⟨p,_,rfl⟩ := mem_image.mp hi
      rw [e]; exact Nat.succ_le_succ (card_image_le.trans (by simp))
    have he := sum_le_sum hrow
    rw [sum_const,smul_eq_mul] at he
    change _ ≤ 106499*N
    omega
  · intro v hv
    apply impossible f y hy v
    intro p hp
    rw [← e]; exact hv _ (mem_image_of_mem _ hp)
  · intro m hm
    have start (ρ : Mask N) (C) (hc : C ∈ I.image row) : Small f y ρ (2*k) C := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      rw [e]; exact initial (by omega) _ _ _ _ hp
    simpa using exponential hf y start m hm

/-- Completeness in the same DAG calculus, so lower bounds are not vacuous. -/
theorem complete (P : Pool) (h : ¬ ∃ v, Models v P) : ∃ m, Refutes P m := by
  let V := P.biUnion fun C => C.image Prod.fst
  have aux (S : Finset Var) (C : Clause)
      (cov : ∀ j ∈ V, j ∉ S → ∃ d, (j,d) ∈ C) : ∃ m, Der P {C} m := by
    induction S using Finset.induction_on generalizing C with
    | empty =>
      let v : State := fun j => decide ((j,false) ∈ C)
      have he : ∃ D ∈ P, ¬ Holds v D := by
        by_contra! hn; exact h ⟨v,hn⟩
      obtain ⟨D,hd,hn⟩ := he
      refine ⟨0,Der.one ⟨D,hd,?_⟩⟩
      rintro ⟨j,d⟩ hl
      have hj : j ∈ V := mem_biUnion.mpr ⟨D,hd,mem_image_of_mem Prod.fst hl⟩
      have ne : v j ≠ d := fun e => hn ⟨_,hl,e⟩
      obtain ⟨c,hc⟩ := cov j hj (by simp)
      cases d <;> cases c <;> simp_all [v]
    | @insert j S _ ih =>
      have step (d : Bool) : ∃ m, Der P {insert (j,d) C} m := by
        apply ih
        intro u hu hk
        by_cases e : u = j
        · subst u; exact ⟨d,mem_insert_self _ _⟩
        obtain ⟨c,hc⟩ := cov u hu (by simp [e,hk])
        exact ⟨c,mem_insert_of_mem hc⟩
      obtain ⟨m,hm⟩ := step true
      obtain ⟨l,hl⟩ := step false
      exact ⟨m+l+1,.seq (hm.both hl le_rfl)
        (Neighbors.Input.single (j,true) (known (by simp)) (known (by simp [Neighbors.flip]))) le_rfl⟩
  exact aux V ∅ (by simp)

end Wire.Hard

namespace Wire.Base
open Wire.Hard

/-- Unconditional one-wire separation at every positive scale, with a unique common input. -/
theorem headline (k : ℕ) (hk : 0 < k) :
    ∃ B : Base,
      (∀ v, Models v (B.circuit false) ↔ Models v (B.circuit true)) ∧
      (∀ x u d s h, Models (state x u u (!u) d (B.values x u) s) (B.circuit h)) ∧
      (∀ h, Minimal (B.full h) ∧ weight (B.full h) ≤ 66 * (106499 * (65536 * k)) ∧
        (∃ v, Models v ((B.full h).erase B.challenge)) ∧
        (∀ v, Models v ((B.full h).erase B.challenge) →
          v a = true ∧ v b = true ∧ v w = false ∧ v t = false ∧
          (∀ i ∈ B.I, v (q i) = true) ∧ (∀ j ∈ B.X, v (raw j) = false) ∧
          (∀ C ∈ B.core, v (sel (B.code C)) = false))) ∧
      Refutes (B.full false) (11 * (106499 * (65536 * k))) ∧
      (∃ m, Refutes (B.full true) m) ∧
      (∀ m, Refutes (B.full true) m → 2^k ≤ m) := by
  obtain ⟨I,X,row,data,size,bad,lower⟩ := family k hk
  obtain ⟨B,same,both,easy',hard'⟩ := from_any I X row k _ data size bad lower
  exact ⟨B,same,B.wires,fun h => ⟨(both h).1,(both h).2.1,B.origin h⟩,easy',
    Hard.complete _ (B.minimal true).1,hard'⟩

#print axioms headline
end Wire.Base
