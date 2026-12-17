import ModularCircuit

/-! Literal substitutions with a common *expanded* box. Taking one extra lift
in each block covers every promised integer without exceptions. Outside the
ordinary box we simply read low bits. Off the slice the coins inject into one
common box, independent of the hidden prime. This avoids a TV error term. -/
namespace ModularFactorBounds
open Finset
open scoped Classical
noncomputable section
variable {m L C r R n k p : ℕ}

private def pack (L : ℕ) : {m : ℕ} → ℕ → (Fin m → ℕ) → ℕ
  | 0, a, _ => a
  | _+1, a, w => 2^L * pack L a (fun i => w i.succ) + w 0

private theorem unpack {N : ℕ} (h : N < C * (2^L)^m) :
    ∃ a : Fin C, ∃ w : Fin m → Fin (2^L), pack L a (fun i => w i) = N := by
  induction m generalizing N with
  | zero =>
    simp only [pow_zero, mul_one] at h
    exact ⟨⟨N,h⟩,Fin.elim0,rfl⟩
  | succ m ih =>
    rw [pow_succ, ← mul_assoc] at h
    obtain ⟨a,w,he⟩ := ih ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^L)).mpr h)
    refine ⟨a,Fin.cons ⟨N % 2^L, Nat.mod_lt _ (by positivity)⟩ w,?_⟩
    simp only [pack, Fin.cons_succ, Fin.cons_zero, he, Nat.div_add_mod]

private theorem packed (L a : ℕ) (w : Fin m → ℕ) :
    pack L a w = 2^(L*m)*a + ∑ i, 2^(L*i.val)*w i := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    rw [pack, ih, Fin.sum_univ_succ, Nat.mul_succ, pow_add]
    simp only [Fin.val_zero, mul_zero, pow_zero, one_mul, Fin.val_succ, Nat.mul_succ,
      pow_add, mul_add, mul_sum]
    have eq (i : Fin m) : 2^L*(2^(L*i.val)*w i.succ) = 2^(L*i.val)*2^L*w i.succ := by ring
    simp only [eq]; ring

private theorem packed_digit {M : ℕ} (a : ℕ) (w : Fin M → Cube m → Fin (2^L))
    (hw : ∀ i j, BDeg p coords 1 (fun x => (w i x).val.testBit j)) (j : ℕ) :
    BDeg p coords 1 (fun x => (pack L a (fun i => (w i x).val)).testBit j) := by
  induction M generalizing j with
  | zero => simp only [pack]; exact Deg.c _
  | succ M ih =>
    simp only [pack, Nat.testBit_two_pow_mul_add _ (Fin.isLt _)]
    split
    · exact hw _ _
    · exact ih (fun i => w i.succ) (fun i => hw i.succ) _

abbrev Box (m L C R : ℕ) := Fin (C+R) × (Fin m → Fin (2^L+R))
def readBox (u : Box m L C R) := pack L u.1 (fun i => (u.2 i).val % 2^L)

abbrev Coin (m L C r : ℕ) :=
  (ZMod r × (Fin m → ZMod r)) × Fin (C/r+1) × (Fin m → Fin (2^L/r+1))

private def liftBlock [NeZero r] (hr : r ≤ R) (s B : ℕ) (j : Fin (B/r+1)) (z : ZMod r) : Fin (B+R) :=
  ⟨block s j z, (block_lt _ _ _ j.isLt z).trans_le (by rw [Nat.mul_succ]; exact Nat.add_le_add (Nat.mul_div_le ..) hr)⟩

private theorem lift_inj [NeZero r] (hr : r ≤ R) (ho : Odd r) {s B : ℕ} {j j' : Fin (B/r+1)}
    {z z' : ZMod r} (h : liftBlock hr s B j z = liftBlock hr s B j' z') : z = z' ∧ j = j' := by
  have he : block s j z = block s j' z' := congrArg Fin.val h
  exact Prod.mk.inj ((block_bijective ho s (B/r+1)).injective (a₁ := (z,j)) (a₂ := (z',j'))
    (Fin.ext he))

private theorem lift_surj [NeZero r] (ho : Odd r) (s B : ℕ) (a : Fin B) :
    ∃ z : ZMod r, ∃ j : Fin (B/r+1), block s j z = a.val := by
  have h : a.val < r * (B/r+1) := by
    have hd := (Nat.div_lt_iff_lt_mul (NeZero.pos r)).mp (Nat.lt_succ_self (B/r))
    rw [mul_comm] at hd; exact a.isLt.trans hd
  obtain ⟨⟨z,j⟩,he⟩ := (block_bijective ho s (B/r+1)).surjective ⟨a,h⟩
  exact ⟨z,j,congrArg Fin.val he⟩

def boxMap [NeZero r] (hr : r ≤ R) (t : ℕ) (x : Cube m) (c : Coin m L C r) : Box m L C R :=
  (liftBlock hr (L*m) C c.2.1 (pivot 0 t c.1.1 c.1.2),
   fun i => liftBlock hr (L*i.val) (2^L) (c.2.2 i) (selected x c.1.1 c.1.2 i))

theorem box_injective [Fact r.Prime] (hr : r ≤ R) (ho : Odd r) (hm : m < r)
    {t : ℕ} {x : Cube m} (ht : t ≤ m) (hne : x.card ≠ t) :
    Function.Injective (boxMap (L := L) (C := C) hr t x) := by
  rintro ⟨ab,j,w⟩ ⟨ab',j',w'⟩ he
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  obtain ⟨hp,hj⟩ := lift_inj hr ho h1
  have hs (i) := lift_inj hr ho (congrFun h2 i)
  have hab : ab = ab' := (offSlice_bijective x 0 t hm ht hne).injective
    (Prod.ext hp (funext fun i => (hs i).1))
  exact Prod.ext hab (Prod.ext hj (funext fun i => (hs i).2))

theorem box_covers [NeZero r] (hr : r ≤ R) (ho : Odd r) {x : Cube m} {t N : ℕ}
    (hx : x.card = t) (hN : N < C*(2^L)^m) (hd : r ∣ N) (a : ZMod r) :
    ∃ c : Coin m L C r, c.1.1 = a ∧ readBox (boxMap hr t x c) = N := by
  obtain ⟨u,w,rfl⟩ := unpack hN
  obtain ⟨z,j,hz⟩ := lift_surj ho (L*m) C u
  choose v l hv using fun i => lift_surj ho (L*i.val) _ (w i)
  have hv' (i) : (↑(2^(L*i.val)*(w i).val) : ZMod r) = v i := by
    rw [← hv i]; simpa using block_residue ho (L*i.val) (l i) (v i)
  have hsum : (0 : ZMod r) + z + ∑ i, v i = a * (x.card - (t : ZMod r)) := by
    rw [← ZMod.natCast_eq_zero_iff, packed, Nat.cast_add, Nat.cast_sum, ← hz, block_residue ho] at hd
    simp only [hv'] at hd
    rw [hx, sub_self, mul_zero, zero_add]; exact hd
  obtain ⟨b,⟨hb,hb'⟩,_⟩ := slice_unique _ _ _ _ _ _ hsum
  refine ⟨((a,b),j,l),rfl,?_⟩
  simp only [readBox, boxMap, liftBlock, hb, hb', hz, hv, Nat.mod_eq_of_lt (Fin.isLt _)]

theorem box_literal [NeZero r] (hr : r ≤ R) (t : ℕ) (c : Coin m L C r) (i : Fin n) :
    BDeg p coords 1 (fun x => digits i (readBox (boxMap hr t x c))) := by
  let B (j : Fin m) (v : ZMod r) : Fin (2^L) :=
    ⟨block (L*j.val) (c.2.2 j) v % 2^L, Nat.mod_lt _ (by positivity)⟩
  refine packed_digit (p := p) (block (L*m) c.2.1 (pivot 0 t c.1.1 c.1.2))
    (fun j x => B j (selected x c.1.1 c.1.2 j)) ?_ i.val
  intro j s
  let f (b : Bool) := (B j (c.1.2 j + if b then c.1.1 else 0)).val.testBit s
  have h : BDeg p coords 1 (fun x => f (coords j x)) := by
    have ht := BDeg.test (A := Unit) (a := fun _ => coords j) (v := coords) (d := 1) (p := p)
      (fun _ => Deg.var _) (fun w => f (w ()))
    simpa using ht
  simpa [f, coords, selected] using h

/-- Counting form of the common-domination estimate. -/
theorem box_size (h : 2*(m+1) ≤ (2:ℕ)^k) (hl : k+k ≤ L) (hc : (2:ℕ)^L ≤ C) :
    Fintype.card (Box m L C (2^k)) ≤ 2*(C*(2^L)^m) := by
  let B : ℕ := 2^L
  let R : ℕ := 2^k
  have hR : R*R ≤ B := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hl
  have hb : R*(B+R) ≤ (R+1)*B := by nlinarith
  have hc' : R*(C+R) ≤ (R+1)*C := by nlinarith only [hR.trans hc]
  have aux (s : ℕ) : (R+1)^s * R ≤ R^s*R + (R+1)^s*s := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ, pow_succ R]
      nlinarith only [Nat.mul_le_mul_left R ih, Nat.zero_le ((R+1)^s*(s+1))]
  have hpow : (R+1)^(m+1) ≤ 2*R^(m+1) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < R)
    change 2*(m+1) ≤ R at h
    nlinarith only [aux (m+1), Nat.mul_le_mul_left ((R+1)^(m+1)) h]
  simp only [Box, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  change (C+R)*(B+R)^m ≤ 2*(C*B^m)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < R^(m+1))
  calc
    _ = (R*(C+R)) * (R*(B+R))^m := by rw [mul_pow, pow_succ]; ring
    _ ≤ ((R+1)*C) * ((R+1)*B)^m := Nat.mul_le_mul hc' (Nat.pow_le_pow_left hb _)
    _ = (R+1)^(m+1) * (C*B^m) := by rw [mul_pow, pow_succ]; ring
    _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right (C*B^m) hpow]

end
end ModularFactorBounds
