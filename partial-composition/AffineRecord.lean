module
public import AffineFields
public import AffinePack
public import AffinePrivacy
public import RankCompact
public import AddressProbes

@[expose] public section
namespace PartialComposition.Secret.Linear.LocalRead
open OrderedFiber
variable {N : ℕ}

theorem half_add (v : Valid N) (j : Group N) (a b r s : ℕ) :
    halfBit v j (a ^^^ b) (r ^^^ s) = (halfBit v j a r ^^ halfBit v j b s) := by
  have eq (x y : ℕ) : halfBit v j x y =
      (bucket v (x % 2^labels N) (y % 2^(groups N-labels N))).testBit j.val := by
    rw [← compact_half, Table.half, table_lookup v _ _ (Nat.mod_lt _ (by positivity))
      (Nat.mod_lt _ (by positivity))]
  rw [eq,eq,eq,Nat.xor_mod_two_pow,Nat.xor_mod_two_pow,
    bucket_add v _ _ _ _ (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)),
    Nat.testBit_xor]

private theorem step_affine (v : Valid N) (t : ℕ) (l : List ℕ) (j : Group N)
    (a b c x y z r s u i k m : ℕ) :
    assemble v t l j (a ^^^ b ^^^ c) (x ^^^ y ^^^ z) (r ^^^ s ^^^ u) (i ^^^ k ^^^ m) =
      assemble v t l j a x r i ^^^ assemble v t l j b y s k ^^^ assemble v t l j c z u m := by
  simp only [assemble,half_add,finish_affine]

theorem decode_affine (v : Valid N) (l : List ℕ) (p : Place N l) (x y z : ℕ → Bool) :
    (decode v l p (fun i => x i ^^ y i ^^ z i)).2 =
      (decode v l p x).2 ^^^ (decode v l p y).2 ^^^ (decode v l p z).2 := by
  induction l generalizing x y z with
  | nil =>
    simp only [decode]
    cases x 0 <;> cases y 0 <;> cases z 0 <;> rfl
  | cons t l ih =>
    simp only [decode, readField_add]
    rw [ih p.1 (fun i => x (block N t l+i)) (fun i => y (block N t l+i))
      (fun i => z (block N t l+i)), step_affine]

abbrev Input (N : ℕ) := Fin (indexBits N (plan N)) → Bool

def seed (N : ℕ) : Fin (indexBits N (plan N)) :=
  ⟨_, Nat.sub_lt (indexBits_pos N (plan N)) Nat.one_pos⟩

def record (large : 16 ≤ depth N) (x : Input N) : Position N → ℕ :=
  address large (bitIndex N (plan N) x)

theorem record_color (large : 16 ≤ depth N) (x : Input N) :
    (emitTerm N large (bitIndex N (plan N) x)).1 = x (seed N) :=
  bitIndex_seed _ _ _

theorem record_injective (large : 16 ≤ depth N) : Function.Injective (record large) := by
  intro x y h
  apply (bitIndex N (plan N)).injective
  apply recover_index large
  ext i hi
  exact congrFun h ⟨i,hi⟩

/-- The actual ordered address vector is an affine map on the full binary index. -/
theorem record_affine (large : 16 ≤ depth N) (x y z : Input N) (j : Position N) :
    record large (fun i => x i ^^ y i ^^ z i) j =
      record large x j ^^^ record large y j ^^^ record large z j := by
  have e (b : Input N) : record large b j = (literal large j b).2 :=
    (congrArg Prod.snd ((local_access large j).2.2.2 b)).symm
  simp only [e, literal, extend_add]
  exact decode_affine (valid large) (plan N) (position N (plan N) j)
    (extend x) (extend y) (extend z)

theorem projection_dichotomy (large : 16 ≤ depth N) (S : Set (Position N)) :
    ColorMask (record large) (seed N) S ∨ AffineColorPredictor (record large) (seed N) S :=
  affine_color_dichotomy _ _ _ (record_affine large)

#check half_add
#print axioms half_add
#check decode_affine
#print axioms decode_affine
#check record_color
#print axioms record_color
#check record_injective
#print axioms record_injective
#check record_affine
#print axioms record_affine
#check projection_dichotomy
#print axioms projection_dichotomy
end PartialComposition.Secret.Linear.LocalRead
