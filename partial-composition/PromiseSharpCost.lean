module

public import PromiseSharpExample
public import PromiseSuffixLower
public import PromiseMajorityBlocks

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset Suffix ParityReset Weighted
open scoped Classical
variable {G q : ℕ} {k : Fin G → ℕ}

def bits : Class G → ℕ
  | none => 2^(G-1)
  | some i => MajoritySeed.width (2^i.val)

abbrev bundle (a : Signs G q) := Fin (bits a.1)

def gate : (a : Signs G q) → Promise (Cube (bundle a))
  | (none,_) => parity (2^(G-1))
  | (some i,_) => MajoritySeed.vote (MajoritySeed.width (2^i.val))

lemma gate_defined : Defined (gate (G:=G) (q:=q)) := by
  rintro ⟨_|i,j⟩ x <;> exact ⟨_,rfl⟩

lemma gate_bounds (a : Signs G q) :
    2^level a.1 ≤ 36*actual gate a ∧ actual gate a ≤ 2^level a.1 := by
  rcases a with ⟨_|i,j⟩
  · change 2^(G-1) ≤ 36*bdeg (parity (2^(G-1))) ∧ bdeg (parity (2^(G-1))) ≤ 2^(G-1)
    rw [bdeg_parity]; omega
  let v : ℕ := 2^i.val
  have h : MajoritySeed.half v ≤ 12*bdeg (MajoritySeed.vote (MajoritySeed.width v)) :=
    MajoritySeed.vote_lower (by unfold MajoritySeed.half; omega)
  have bound : v ≤ 3*MajoritySeed.half v := by unfold MajoritySeed.half; omega
  refine ⟨?_,(MajoritySeed.vote_upper (MajoritySeed.width v)).trans (MajoritySeed.width_le
    (show 0 < v by unfold v; positivity))⟩
  change v ≤ 36*bdeg (MajoritySeed.vote (MajoritySeed.width v))
  omega

lemma gate_pos (a : Signs G q) : 0 < actual gate a := by
  have h := (gate_bounds a).1
  have p : 0 < (2:ℕ)^level a.1 := by positivity
  omega

private lemma filter_count {I : Type} [Fintype I] {φ : Cube I → ℝ} {n : ℕ}
    (p : I → Prop) [DecidablePred p] (req : Requires φ (univ.filter p) n)
    (S : Finset I) (hit : (∑ z, φ z * ProductLaw.walsh S z) ≠ 0) :
    n ≤ (S.filter p).card := by
  have e : S ∩ (univ.filter p) = S.filter p := by ext; simp
  rw [← e]
  exact req S hit

namespace Example
variable (E : Example q k)

def W (M : ℕ) := price (actual (repeatInner M (gate (G:=G) (q:=q)))) (E.finalOuter M)

/-- A character seen by the all-total witness pays for every suffix on
its *actual* support. There is only one geometric loss, not one per copy. -/
theorem actual_lower (M : ℕ) :
    M*(∑ r : Fin G, 2^r.val*need k r) ≤ 72*E.W M := by
  let w := actual (repeatInner M (gate (G:=G) (q:=q)))
  let b := fun a : Fin M × Signs G q => level a.2.1
  let K := fun j => if h : j < G then M*need k ⟨j,h⟩ else 0
  obtain ⟨law,req⟩ := E.all_total M
  obtain ⟨S,hit,cheap⟩ := law.cheap (w:=w) (fun a => gate_pos a.2)
  have many (j) (hj : j ∈ range G) : K j ≤ (S.filter fun a => j ≤ b a).card := by
    have lt := mem_range.mp hj
    rw [show K j = M*need k ⟨j,lt⟩ from dite_eq_left lt]
    exact filter_count (fun a => j ≤ b a) (req ⟨j,lt⟩) S hit
  have cum := suffix_count (b:=b) (w:=fun a => 36*w a) S (range G)
    (fun a => (gate_bounds a.2).1) many
  rw [← mul_sum,← Fin.sum_univ_eq_sum_range] at cum
  have eq (r : Fin G) : 2^r.val*K r.val = M*(2^r.val*need k r) := by
    dsimp only [K]; rw [dite_eq_left r.isLt,mul_left_comm]
  simp_rw [eq] at cum
  rw [← mul_sum] at cum
  change _ ≤ 72 * price w (E.finalOuter M)
  calc
    _ ≤ 2*(36*∑ a ∈ S, w a) := cum
    _ = 72*∑ a ∈ S, w a := by ring
    _ ≤ _ := Nat.mul_le_mul_left 72 cheap

end Example
end PartialComposition.Sharp
