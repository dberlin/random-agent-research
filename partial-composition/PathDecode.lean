module
public import PathOffsets
public import PathCharge
public import LinearExplicit

@[expose] public section
namespace PartialComposition.Secret.Linear
namespace LocalRead
variable {N t : ℕ} {l : List ℕ}

/-- The only bit passed from a directory lookup to the new address. -/
def halfBit (v : Valid N) (j : Group N) (old rank : ℕ) : Bool :=
  let s := Fin.ofNat (2^labels N) (old+1)
  let pat := selectPattern (reader N) s (v.count s) v.le (Fin.ofNat _ rank)
  pat.val j

def finish (t : ℕ) (l : List ℕ) (j : Group N) (slot low : ℕ) (bit : Bool) : ℕ :=
  let w := weight (bits N) l
  have hw : NeZero w := ⟨by unfold w; rw [weight_dyadic]; positivity⟩
  let m := Fintype.card (Letter t) / 2
  have hm : NeZero m := ⟨by
    unfold m
    rw [show Fintype.card (Letter t) = alphabet t from Fintype.card_fin _, alphabet]
    exact (Nat.div_pos (Nat.le_self_pow (by omega : 2*(t+12) ≠ 0) 2) (by decide)).ne'⟩
  let a := (halves t).symm (bit, Fin.ofNat m low)
  (flatten N t w ((Fin.ofNat w slot,()), j, a)).val

/-- Assemble a literal from one directory lookup, not a word of sibling letters. -/
def assemble (v : Valid N) (t : ℕ) (l : List ℕ) (j : Group N)
    (old slot rank low : ℕ) : ℕ :=
  finish t l j slot low (halfBit v j old rank)

theorem assemble_eq (v : Valid N) (j : Group N) (old : ℕ)
    (a : Fin (weight (bits N) l) × Digit N t) :
    assemble v t l j old a.1.val a.2.1.val (a.2.2 j).val =
      (flatten N t (weight (bits N) l) ((a.1,()), j, symbol v t old a.2 j)).val := by
  simp only [assemble, finish, halfBit, symbol, Fin.ofNat_val_eq_self]

/-- The parent stream starts just above this stage's block. -/
def decode (v : Valid N) : (l : List ℕ) → Place N l → (ℕ → Bool) → Bool × ℕ
  | [], _, b => (b 0, (b 0).toNat)
  | t :: l, p, b =>
    let prev := decode v l p.1 (fun i => b (block N t l+i))
    let s := start N t l p.1
    let u := 2*t+23
    let h := u*groups N
    let k := groups N-labels N
    (prev.1, assemble v t l p.2 prev.2 (readField b (s+(h+k)) (weightBits (bits N) l))
      (readField b (s+h) k) (readField b (s+u*p.2.val) u))

def stream (x j : ℕ) : Bool := x / 2^j % 2 == 1

theorem decode_stream (v : Valid N) (l : List ℕ) (p : Place N l) (i : Fin (termCount N l)) :
    decode v l p (stream i.val) = (colorAt N l (unpack N l i), keyAt v l (unpack N l i) p) := by
  induction l with
  | nil =>
    change (stream i.val 0, (stream i.val 0).toNat) = (finTwoEquiv i, (finTwoEquiv i).toNat)
    exact (by decide : ∀ j : Fin 2, (stream j.val 0, (stream j.val 0).toNat) =
      (finTwoEquiv j, (finTwoEquiv j).toNat)) i
  | cons t l ih =>
    have shift : (fun j => stream i.val (block N t l+j)) = stream (parent i).val := by
      funext j
      rw [parent_val, stream, stream, Nat.div_div_eq_div_mul, pow_add]
    obtain ⟨slot,pat,low⟩ := fields i p.1 p.2
    rw [decode, shift, ih, colorAt, keyAt]
    have read (a w : ℕ) : readField (stream i.val) a w = window i.val a w :=
      readField_spec _ _ _
    rw [read, read, read, ← slot, ← pat, ← low, assemble_eq]
    rfl

def spanBits (a w : ℕ) := (List.range w).map (a+·)

/-- The trace depends only on the requested position and schedule. -/
def sites (N : ℕ) : (l : List ℕ) → Place N l → List ℕ
  | [], _ => [0]
  | t :: l, p =>
    let s := start N t l p.1
    let u := 2*t+23
    let h := u*groups N
    let k := groups N-labels N
    (sites N l p.1).map (block N t l+·) ++
      (spanBits (s+(h+k)) (weightBits (bits N) l) ++ spanBits (s+h) k) ++
      spanBits (s+u*p.2.val) u

theorem sites_length (p : Place N l) : (sites N l p).length = pathBits N l := by
  induction l with
  | nil => rfl
  | cons t l ih => simp only [sites, List.length_append, List.length_map, ih, spanBits,
      List.length_range, pathBits]

theorem sites_lt (p : Place N l) {i : ℕ} (mem : i ∈ sites N l p) : i < indexBits N l := by
  induction l generalizing i with
  | nil => simp [sites] at mem; simp [mem,indexBits]
  | cons t l ih =>
    have cap := fits (t:=t) p.1
    have child := within (t:=t) p.2
    unfold radixBits at cap
    change i < indexBits N l + block N t l
    simp only [sites, List.mem_append, spanBits, List.mem_map, List.mem_range] at mem
    rcases mem with ((⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩) | ⟨j,hj,rfl⟩)
    · have := ih p.1 hj; omega
    all_goals omega

theorem decode_congr (v : Valid N) (p : Place N l) {b c : ℕ → Bool}
    (h : ∀ i ∈ sites N l p, b i = c i) : decode v l p b = decode v l p c := by
  induction l generalizing b c with
  | nil => rw [decode, decode, h 0 (by simp [sites])]
  | cons t l ih =>
    simp only [sites, List.mem_append] at h
    have agree (a w : ℕ) (sub : ∀ i ∈ spanBits a w, b i = c i) :
        readField b a w = readField c a w :=
      readField_congr fun j hj => sub _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
    rw [decode, decode, ih p.1 (b:=fun i => b (block N t l+i)) (c:=fun i => c (block N t l+i))
      (fun i hi => h _ (.inl (.inl (List.mem_map.mpr ⟨i,hi,rfl⟩)))),
      agree _ _ (fun i hi => h i (.inl (.inr (.inl hi)))),
      agree _ _ (fun i hi => h i (.inl (.inr (.inr hi)))),
      agree _ _ (fun i hi => h i (.inr hi))]

#check decode_stream
#print axioms decode_stream
#check sites_length
#print axioms sites_length
#check sites_lt
#print axioms sites_lt
#check decode_congr
#print axioms decode_congr
end LocalRead
end PartialComposition.Secret.Linear
