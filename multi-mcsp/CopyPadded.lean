module

public import ReferenceSelector
import all ReferenceSelector

@[expose] public section
noncomputable section
namespace Multi.CopyPadded
open Finset Classical Lookup Clone Reference

attribute [local instance high] Reference.tableEq

variable {D : Type} {e k B : ℕ}

/-- Embed a within-copy address into a bus with four equal lanes. -/
def pack (c : Fin 4) (j : Fin B) : Fin (4*B) :=
  ⟨j.val + B*c.val, by
    have h := Nat.mul_le_mul_left B (show c.val+1 ≤ 4 from c.isLt)
    rw [Nat.mul_succ, Nat.mul_comm B 4] at h
    omega⟩

theorem pack_low (c : Fin 4) (j : Fin B) : (pack c j).val % B = j.val := by
  simp [pack, Nat.mod_eq_of_lt j.isLt]

theorem pack_high (c : Fin 4) (j : Fin B) : (pack c j).val / B = c.val := by
  have hb : 0 < B := Nat.zero_lt_of_lt j.isLt
  simp [pack, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt j.isLt]

def lane (i : Fin (4*B)) : Fin 4 :=
  ⟨i.val / B, (Nat.div_lt_iff_lt_mul (by have := i.isLt; omega : 0 < B)).mpr i.isLt⟩

abbrev block (e : ℕ) := 2 ^ Nat.clog 2 e

/-- Only the low bits are replaced. A hole in any copy maps to its own first vertex. -/
def low (v : Fin e → Fin e) (j : ℕ) : Fin (block e) :=
  if h : j < e then Fin.castLE (Nat.le_pow_clog (by decide) e) (v ⟨j,h⟩)
  else ⟨0, Nat.two_pow_pos _⟩

def remap (v : Fin e → Fin e) (i : Fin (4*block e)) :=
  pack (lane i) (low v (i.val % block e))

theorem remap_pack (v : Fin e → Fin e) (c : Fin 4) (j : Fin e) :
    let emb := Fin.castLE (Nat.le_pow_clog (by decide : 1 < 2) e)
    remap v (pack c (emb j)) = pack c (emb (v j)) := by
  intro emb
  have eq : lane (pack c (emb j)) = c := Fin.ext (pack_high ..)
  rw [remap, eq, pack_low]
  simp [low, emb, j.isLt]

/-- The pin bundle costs one unrestricted table of `e` words, not four.
The two copy bits are original inputs, included in the very same program. -/
theorem pin_cost (hk : 4096 ≤ k) (hj : 12 * Nat.clog 2 k ≤ k)
    (he : e ≤ 4096 * 2^k) (v : Fin e → Fin e) :
    let P := 4 * block e
    ∃ pins : Addr P → Table (D ⊕ Addr P), Fits (univ.image pins) (e + unitCost k) ∧
      ∀ (i : Fin P) b u, matchBits Sum.inr (binaryCode _ i.val) b u →
        ∀ j, pins j b u ↔ (remap v i).val.testBit j.val = true := by
  intro P
  have cap : e ≤ block e := Nat.le_pow_clog (by decide) e
  have lim : e ≤ P := by unfold P; omega
  let pos (j : Addr e) : D ⊕ Addr P := Sum.inr (Fin.castLE (Nat.clog_mono_right 2 lim) j)
  let word := fun i (j : Addr e) => (v i).val.testBit j.val
  let pins := fun j : Addr P => if h : j.val < Nat.clog 2 e then
    binaryTable pos word ⟨j.val,h⟩ else mono {Sum.inr j}
  refine ⟨pins, ?_, ?_⟩
  · have hr : Fintype.card (Addr e) ≤ k+13 := by
      rw [Fintype.card_fin]; have := widthBound he; omega
    obtain ⟨p,hp,np,all⟩ := fullLookup hk hj he hr pos word
    refine ⟨p,hp,np,?_⟩
    intro g hg
    obtain ⟨j,_,rfl⟩ := mem_image.mp hg
    unfold pins
    split
    · exact all _ (mem_image_of_mem _ (mem_univ _))
    · exact .inl (.inr ⟨_,rfl⟩)
  intro i b u hu j
  dsimp only [pins]
  split
  · next h =>
      have matchLow : matchBits pos (binaryCode _ (i.val % block e)) b u := by
        intro r _
        simpa [pos, binaryCode, block, Nat.testBit_mod_two_pow, r.isLt] using
          hu (Fin.castLE (Nat.clog_mono_right 2 lim) r) (mem_univ _)
      have bits : (remap v i).val.testBit j.val = (low v (i.val % block e)).val.testBit j.val := by
        have r := congrArg (fun x : ℕ => x.testBit j.val) (pack_low (lane i) (low v (i.val % block e)))
        simpa only [remap, block, Nat.testBit_mod_two_pow, h, decide_true, Bool.true_and] using r
      rw [bits]
      by_cases lt : i.val % block e < e
      · rw [binaryTable_at pos word _ cap ⟨_,lt⟩ matchLow]
        simp [word, low, lt]
      · have miss := binaryTable_unused pos word ⟨j.val,h⟩ (le_of_not_gt lt)
          (Nat.mod_lt i.val (Nat.two_pow_pos _)) matchLow
        simp [miss, low, lt]
  · next h =>
      have eq : (remap v i).val / block e = i.val / block e := pack_high ..
      have bits := congrArg (fun x : ℕ => x.testBit (j.val - Nat.clog 2 e)) eq
      simp only [block, Nat.testBit_div_two_pow, Nat.sub_add_cancel (le_of_not_gt h)] at bits
      rw [bits]
      simpa [mono,binaryCode] using hu j (mem_univ _)

#print axioms remap_pack
#print axioms pin_cost
end Multi.CopyPadded
end
