module

public import DenseHCFactor
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

/-- Directed upper envelope. Both orientations touching an exceptional vertex
remain exactly as in G. No symmetry of the supergraph is required. -/
noncomputable def mask {V I : Type} (G : DGraph V) (p : Labels V I) (Z : Finset V) (A : I → I → Prop) :
    DGraph V := fun i j => i ≠ j ∧ if i ∈ Z ∨ j ∈ Z then G i j else A (p.row i) (p.col j)

abbrev Color (K d : ℕ) := Fin K × (Fin K → Bool) × Option (Fin d) ×
  (Fin d → Bool) × (Fin d → Bool)

namespace Color
variable {K d : ℕ} {V : Type}

def link (u v : Color K d) : Bool :=
  match v.2.2.1 with
  | some j => u.2.2.2.1 j
  | none => match u.2.2.1 with
    | some i => v.2.2.2.2 i
    | none => u.2.1 v.1

def decode (c : V → Color K d) : DGraph V := fun i j => i ≠ j ∧ link (c i) (c j) = true

/-- One label per vertex suffices: store its column group and its row's entire
permission vector, exception index, and incoming/outgoing incidence vectors. -/
theorem encode {k : ℕ} (G : DGraph V) (p : Labels V (Fin k)) (Z : Finset V)
    (A : Fin k → Fin k → Prop) (hk : k ≤ K) (hd : Z.card ≤ d) :
    ∃ c : V → Color K d, decode c = mask G p Z A := by
  let group := Fin.castLEEmb hk
  let slot := (Fintype.equivFin Z).toEmbedding.trans
    (Fin.castLEEmb (show Fintype.card Z ≤ d by simpa using hd))
  let idZ := fun i : V => if h : i ∈ Z then some (slot ⟨i,h⟩) else none
  let out := fun i s => decide (∃ z : Z, slot z = s ∧ G i z)
  let inn := fun i s => decide (∃ z : Z, slot z = s ∧ G z i)
  let allow := fun i s => decide (∃ j, group j = s ∧ A (p.row i) j)
  let c : V → Color K d := fun i => (group (p.col i), allow i, idZ i, out i, inn i)
  refine ⟨c, ?_⟩
  funext i j
  apply propext
  by_cases hj : j ∈ Z
  · simp [decode, mask, link, c, idZ, hj, out, slot.injective.eq_iff]
  · by_cases hi : i ∈ Z
    · simp [decode, mask, link, c, idZ, hj, hi, inn, slot.injective.eq_iff]
    · simp [decode, mask, link, c, idZ, hj, hi, allow, group.injective.eq_iff]

noncomputable def family (K d n : ℕ) : Finset (DGraph (Fin n)) :=
  univ.image (decode (V := Fin n) (K := K) (d := d))

noncomputable def rate (K d : ℕ) := Fintype.card (Color K d)

theorem family_size (K d n : ℕ) : (family K d n).card ≤ 2 ^ (rate K d * n) := by
  have le : ∀ a : ℕ, a ≤ 2 ^ a := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ]
      have h : 0 < (2 : ℕ) ^ a := by positivity
      omega
  calc
    _ ≤ (univ : Finset (Fin n → Color K d)).card := card_image_le
    _ = rate K d ^ n := by simp [rate]
    _ ≤ (2 ^ rate K d) ^ n := Nat.pow_le_pow_left (le _) _
    _ = _ := (pow_mul _ _ _).symm

/-- Below the structural threshold, give every vertex an exception slot. -/
theorem small {n : ℕ} (hn : n ≤ d) (hk : 1 ≤ K) {G : DGraph (Fin n)} (h : Legal false G) :
    G ∈ family K d n := by
  let p : Labels (Fin n) (Fin 1) := ⟨fun _ => 0, fun _ => 0⟩
  obtain ⟨c, hc⟩ := encode G p univ (fun _ _ => False) hk
    (by simpa using hn : (univ : Finset (Fin n)).card ≤ d)
  refine mem_image.mpr ⟨c, mem_univ _, hc.trans ?_⟩
  funext i j
  apply propext
  simp only [mask, mem_univ, or_self, ite_true]
  exact ⟨And.right, fun hg => ⟨fun e => h.1 j (e ▸ hg), hg⟩⟩

end Color
end DenseHC.Factor
