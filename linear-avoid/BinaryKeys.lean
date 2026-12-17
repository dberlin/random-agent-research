module

public import LinearAvoid
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.OfFn

@[expose] public section

namespace LinearAvoid
noncomputable section
abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Good (n L : ℕ) := { k : Key n (Bits n) // Valid L k }
abbrev Packet (n L : ℕ) :=
  (Fin n × Bits n × Bool × Fin L × Bits L) ⊕ (Fin n × Head n (Bits n) × Fin n × Bits n × Bool)

variable {n L s : ℕ}

def pad (k : ℕ) (bs : List Bool) : Bits k := fun i => bs[i.val]?.getD false

theorem unpad (bs : List Bool) (h : bs.length ≤ L) :
    (List.ofFn (pad L bs)).take bs.length = bs := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i _ hi
    simp [pad, List.getElem?_eq_getElem hi]

def packet : Good n L → Packet n L
  | ⟨.push d x b bs, h⟩ => .inl (d,x,b,⟨bs.length,h⟩,pad L bs)
  | ⟨.merge d p t x b,h⟩ => .inr (d,p,⟨t,h⟩,x,b)

def unpack : Packet n L → Key n (Bits n)
  | .inl (d,x,b,k,v) => .push d x b ((List.ofFn v).take k.val)
  | .inr (d,p,t,x,b) => .merge d p t.val x b

theorem packet_round (k : Good n L) : unpack (packet k) = k.val := by
  obtain ⟨k,h⟩ := k
  cases k with
  | push d x b bs =>
    change bs.length < L at h
    simp only [packet, unpack, unpad bs h.le]
  | merge => rfl

theorem packet_inj : Function.Injective (@packet n L) := by
  intro k u h
  apply Subtype.ext
  rw [← packet_round k, ← packet_round u, h]

instance : Finite (Good n L) := Finite.of_injective packet packet_inj

theorem packet_size (n L : ℕ) : Fintype.card (Packet n L) =
    n * (2^n * (2 * (L * 2^L))) + n * (((n+1) * 2^n) * (n * (2^n * 2))) := by
  simp [Packet, Bits, Head]

def binaryCodec {Y : Type} [Nonempty Y] (e : Y ↪ Bits L) : Codec Y L where
  pack y := List.ofFn (e y)
  read bs := Function.invFun e (pad L bs)
  size _ := List.length_ofFn
  round y := by
    have hp : pad L (List.ofFn (e y)) = e y := by
      funext i
      simp [pad]
    rw [hp]; exact Function.leftInverse_invFun e.injective y

def binary (hn : 0 < n) (hs : n+1 ≤ 2^s) (g : Bits n → Bits n × Bool) :
    Model n (s+n) (Bits n) where
  pos := hn
  wide := by omega
  word := binaryCodec (Function.Embedding.refl _)
  head := binaryCodec (Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Head, Bits, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_bool, pow_add]
    exact Nat.mul_le_mul_right _ hs)))
  index z := (Fintype.equivFin (Bits n) z).val
  bit z d := if h : d < n then z ⟨d,h⟩ else false
  address a i := decide (i.val ∈ a)
  flip z i := !(z i)
  changes z := by
    intro h
    have he := congrFun h ⟨0,hn⟩
    cases hz : z ⟨0,hn⟩ <;> simp [hz] at he
  g := g

theorem route_mem {X : Type} (m : Model n L X) (z : X) (i d : ℕ) :
    i ∈ route m z d ↔ i < d ∧ m.bit z i = true := by
  induction d with
  | zero => simp [route]
  | succ d ih =>
    rw [route]
    by_cases eq : i = d
    · subst i; cases h : m.bit z d <;> simp [h,ih]
    · cases h : m.bit z d <;> simp [eq,ih,show i < d+1 ↔ i < d by omega]

theorem binary_inv (hn : 0 < n) (hs : n+1 ≤ 2^s) (g : Bits n → Bits n × Bool) (z : Bits n) :
    let m := binary hn hs g
    m.address (route m z n) = z := by
  funext i
  change decide (i.val ∈ route (binary hn hs g) z n) = z i
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, route_mem]
  simp [binary, i.isLt]

/-- The finite order may break equal scores in any way. -/
theorem binary_minimum (hn : 0 < n) (hs : n+1 ≤ 2^s) (g : Bits n → Bits n × Bool) :
    let m := binary hn hs g
    ∃ k : Good n (s+n), (∀ u : Good n (s+n), value m k.val ≤ value m u.val) ∧
      output k.val ∉ Set.range g := by
  let m := binary hn hs g
  let z : Bits n := fun _ => false
  let _ : Nonempty (Good n (s+n)) := ⟨⟨leaf m (special z), ready_valid m _ _ _⟩⟩
  obtain ⟨k,hk⟩ := Finite.exists_min (fun u : Good n (s+n) => value m u.val)
  exact ⟨k,hk,minimum_avoids m (binary_inv hn hs g) k.val k.property (fun u hu => hk ⟨u,hu⟩)⟩

#print axioms packet_inj
#print axioms packet_size
#print axioms binary_inv
#print axioms binary_minimum
end
end LinearAvoid
