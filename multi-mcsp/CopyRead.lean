module

public import CopyRaw
import all CopyRaw
public import PrismWriterSelector
import all ReferenceSelector
import all PrismWriterSelector

@[expose] public section
noncomputable section
namespace Multi.CopyPadded
open Finset Classical Lookup Clone Reference PrismWriter.Selector

attribute [local instance high] Reference.tableEq

variable {e n k m o : ℕ}

def index (i : Fin (4*e)) : Fin e := ⟨i.val % e, Nat.mod_lt _ (by have := i.isLt; omega)⟩

theorem pack_index (i : Fin (4*e)) : pack (lane i) (index i) = i :=
  Fin.ext (Nat.mod_add_div i.val e)

/-- Replacing within-copy indices by an increasing list preserves the order
of the entire four-copy list, including transitions between copies. -/
def copies (v : Fin e → Fin n) (i : Fin (4*e)) := pack (lane i) (v (index i))

theorem copies_pack (v : Fin e → Fin n) (c : Fin 4) (j : Fin e) :
    copies v (pack c j) = pack c (v j) := by
  have h : lane (pack c j) = c := Fin.ext (pack_high ..)
  have h' : index (pack c j) = j := Fin.ext (pack_low ..)
  rw [copies, h, h']

theorem copies_mono {v : Fin e → Fin n} (hv : Monotone v) : Monotone (copies v) := by
  intro i j h
  have le : lane i ≤ lane j := Nat.div_le_div_right (show i.val ≤ j.val from h)
  rcases le.eq_or_lt with eq | lt
  · have ij : index i ≤ index j := by
      have base : pack (lane i) (index i) ≤ pack (lane j) (index j) := by
        rw [pack_index, pack_index]
        exact h
      rw [eq] at base
      exact Nat.le_of_add_le_add_right (show (index i).val + e*(lane j).val ≤
        (index j).val + e*(lane j).val from base)
    unfold copies
    rw [eq]
    exact Nat.add_le_add (show (v (index i)).val ≤ (v (index j)).val from hv ij) le_rfl
  · have gap := Nat.mul_le_mul_left n (show (lane i).val + 1 ≤ (lane j).val from lt)
    rw [Nat.mul_succ] at gap
    change (v (index i)).val + n*(lane i).val ≤ (v (index j)).val + n*(lane j).val
    omega

/-- Saturate the unused part of each lane at its last vertex. -/
def clip (hn : 0 < n) (j : Fin (block e)) : Fin n :=
  ⟨min j.val (n-1), by omega⟩

theorem clip_mono (hn : 0 < n) : Monotone (clip (e := e) hn) :=
  fun i j h => min_le_min (show i.val ≤ j.val from h) le_rfl

private def embed (j : Fin e) : Fin (block e) :=
  Fin.castLE (Nat.le_pow_clog (by decide) e) j

private theorem right_eq (hn : 0 < n) (hne : n ≤ e) (y : Fin e → Fin n) (i : Fin (4*e)) :
    copies (clip hn) (remap (fun j => Fin.castLE hne (y j)) (copies embed i)) = copies y i := by
  have eq : remap (fun j => Fin.castLE hne (y j)) (copies embed i) =
      pack (lane i) (embed (Fin.castLE hne (y (index i)))) :=
    remap_pack (fun j => Fin.castLE hne (y j)) (lane i) (index i)
  rw [eq, copies_pack]
  apply congrArg (pack (lane i))
  apply Fin.ext
  exact min_eq_left (show (y (index i)).val ≤ n - 1 by omega)

/-- One arbitrary endpoint lookup on the unreplicated edge list. The two
monotone transformations remove the internal padding before the address is used. -/
private theorem rightRead (outer : Scale k m (4*block e)) (inner : Scale k (4*block e) (4*n))
    (raw : Scale k (block (4*n)) (4*n))
    (hne : n ≤ e) (y : Fin e → Fin n) (lim : o + 4*e ≤ m) :
    Reads m o (fun i => mono (code (4*n) (copies y i) ∩ univ)) (e + 6*unitCost k) := by
  have hn : 0 < n := by have := inner.pos; omega
  have small : e ≤ 4096*2^k := by have := outer.mBound; omega
  have base := orderedRead inner (rawRead raw) (copies (clip (e := e) hn))
    (copies_mono (clip_mono hn)) (by omega : 0 + 4*block e ≤ 4*block e)
  let v := fun j => Fin.castLE hne (y j)
  obtain ⟨pins,cost,spec⟩ := pin_cost (D := CodeBit (4*n)) outer.large outer.batch small v
  have rem := viaLookup (o := 0) base (remap v) pins cost (by
    intro i b u hu
    exact spec i b u (by simpa only [hit, zero_add] using hu))
  have r := orderedRead outer rem (copies embed) (copies_mono (fun _ _ h => h)) lim
  refine r.change (by omega) ?_
  intro i b u
  rw [show copies (clip hn) (remap v (copies embed i)) = copies y i from right_eq hn hne y i]

/-- Cost of the actual copy-major edge segment, zero outside its interval. -/
theorem edges (hk : 4096 ≤ k) (hj : 12 * Nat.clog 2 k ≤ k)
    (hm : m ≤ 4096*2^k) (hn : 0 < n) (hne : n ≤ e)
    (hb : 4*block e ≤ 4096*2^k) (lim : o + 4*e ≤ m)
    (x y : Fin e → Fin n) (hx : Monotone x) :
    Cost (segment m o (List.ofFn fun i => edge (code (4*n))
      {copies x i, copies y i})) (e + 11*unitCost k) := by
  have he := Nat.le_pow_clog (by decide : 1 < 2) e
  have hN : 4*n ≤ 4096*2^k := by unfold block at hb; omega
  have scale : Scale k m (4*n) := ⟨hk,hj,hm,hN,by omega⟩
  have outer : Scale k m (4*block e) := ⟨hk,hj,hm,hb,by unfold block; omega⟩
  have inner : Scale k (4*block e) (4*n) := ⟨hk,hj,hb,hN,by omega⟩
  have bound : block (4*n) ≤ 4096*2^k := by
    have le := widthBound hN
    have p := Nat.pow_le_pow_right (by decide : 0 < 2) le
    rw [pow_add, Nat.mul_comm (2^k) (2^12)] at p
    exact p
  have raw : Scale k (block (4*n)) (4*n) := ⟨hk,hj,bound,hN,by omega⟩
  have a := orderedRead scale (rawRead raw) (copies x) (copies_mono hx) lim
  have b := rightRead outer inner raw hne y lim
  have a' : Reads m o (fun i => mono (code (4*n) (copies x i).rev.rev ∩ univ))
      (3*unitCost k + unitCost k) := by simpa only [Fin.rev_rev] using a
  have b' : Reads m o (fun i => mono (code (4*n) (copies y i).rev.rev ∩ univ))
      (e + 6*unitCost k) := by simpa only [Fin.rev_rev] using b
  have c := finish (pairRead (x := fun i => (copies x i).rev)
    (y := fun i => (copies y i).rev) a' b') lim rfl
  simp only [pairAt, Fin.rev_rev] at c
  exact cost_le c (by have := scale.bounds.2.1; omega)

#print axioms copies_mono
#print axioms edges
end Multi.CopyPadded
end
