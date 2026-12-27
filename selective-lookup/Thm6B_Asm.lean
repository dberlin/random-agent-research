module

public import Thm6B_Blk
public import Thm6_Base

/-!
# Theorem 6, linear layers: assembling the net

Layer `0` holds the `B b` address bits (`var s` for `s < B b`, via `eA`) followed by the
`2^b` table bits (via `eT`). Above it sit the blocks of two address maps `D1`, `D2`, two
table maps `D3`, `D4` and an identity block for the table bits:
`bk = (W1 ∥ W2) ∥ ((T1 ∥ T2) ∥ I)`, and `net = bk.toNet (B b + 2^b) var`.

The rows are the layer-3 gates of `W1` (`rows1`) and `W2` (`rows2`); the coefficients
are `8` copies of the identity gates, `k3` copies of the gates of `T1` and `k4` copies of
those of `T2` (`coefs`). This file proves all structural fields of `GoodBase` and
expresses `rowSum`, `coefWeight`, the widths and the wires by the maps.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace Thm6B

open Finset Thm6

noncomputable section

/-! ### Layer 0 -/

/-- Indices of the address bits. -/
def eA (b B : ℕ) : Fin (B * b) ≃ Fin B × Fin b := finProdFinEquiv.symm

theorem card_word (b : ℕ) : Fintype.card (Word b) = 2 ^ b := by simp [Word]

/-- Indices of the table bits. -/
def eT (b : ℕ) : Word b ≃ Fin (2 ^ b) := Fintype.equivFinOfCardEq (card_word b)

/-- The layer-0 variables. -/
def var (b B : ℕ) (s : ℕ) : Var b B :=
  if h : s < B * b then .addr (eA b B ⟨s, h⟩).1 (eA b B ⟨s, h⟩).2
  else .table ((eT b).symm ⟨(s - B * b) % 2 ^ b, Nat.mod_lt _ (by positivity)⟩)

variable {b B : ℕ}

/-- The layer-0 values. -/
def zOf (x : LookupInput b B) (s : ℕ) : Bool := (var b B s).val x

theorem zOf_addr (x : LookupInput b B) (c : Fin (B * b)) :
    zOf x c = x.2 (eA b B c).1 (eA b B c).2 := by
  simp only [zOf, var, c.isLt, ↓reduceDIte, Fin.eta, Var.val]

theorem zOf_table (x : LookupInput b B) (k : Fin (2 ^ b)) :
    zOf x (B * b + k) = x.1 ((eT b).symm k) := by
  have h : ¬ (B * b + (k : ℕ) < B * b) := by omega
  simp [zOf, var, h, Var.val, Nat.mod_eq_of_lt k.2]

/-- The address bits as a vector. -/
def Xa (x : Fin B → Word b) : Fin (B * b) → Bool := fun c => x (eA b B c).1 (eA b B c).2

/-- The table bits as a vector. -/
def Yt (y : Word b → Bool) : Fin (2 ^ b) → Bool := fun k => y ((eT b).symm k)

theorem wt_Xa (x : Fin B → Word b) : wt (Xa x) = addrWeight x := by
  unfold wt addrWeight Xa
  exact Finset.card_equiv (eA b B) (by simp)

theorem wt_Yt (y : Word b → Bool) : wt (Yt y) = tableWeight y := by
  unfold wt tableWeight Yt
  exact Finset.card_equiv (eT b).symm (by simp)

theorem one_le_wt_Xa (x : Fin B → Word b) (hx : x ≠ fun _ _ => false) : 1 ≤ wt (Xa x) := by
  by_contra h
  have h0 : (univ.filter fun c => Xa x c = true) = ∅ := card_eq_zero.mp (by unfold wt at h; omega)
  apply hx
  funext i j
  by_contra hne
  have hv : Xa x ((eA b B).symm (i, j)) = true := by
    simp only [Xa, Equiv.apply_symm_apply]
    simpa using hne
  have hmem : (eA b B).symm (i, j) ∈ univ.filter fun c => Xa x c = true :=
    mem_filter.mpr ⟨mem_univ _, hv⟩
  rw [h0] at hmem
  simp at hmem

theorem one_le_wt_Yt (y : Word b → Bool) (hy : y ≠ Net.zeroTable) : 1 ≤ wt (Yt y) := by
  by_contra h
  have h0 : (univ.filter fun c => Yt y c = true) = ∅ := card_eq_zero.mp (by unfold wt at h; omega)
  apply hy
  funext u
  by_contra hne
  have hv : Yt y ((eT b) u) = true := by
    simp only [Yt, Equiv.symm_apply_apply]
    simpa [Net.zeroTable] using hne
  have hmem : (eT b) u ∈ univ.filter fun c => Yt y c = true :=
    mem_filter.mpr ⟨mem_univ _, hv⟩
  rw [h0] at hmem
  simp at hmem

theorem Xa_eq (Y : Word b → Bool) (x : Fin B → Word b) :
    (fun c : Fin (B * b) => zOf (Y, x) c) = Xa x := funext fun c => zOf_addr _ c

theorem Yt_eq (y : Word b → Bool) (x : Fin B → Word b) :
    (fun k : Fin (2 ^ b) => zOf (y, x) (B * b + k)) = Yt y := funext fun k => zOf_table _ k

/-! ### The relations of the two input types -/

/-- Equal address bits. -/
def rA (n0 : ℕ) (z z' : ℕ → Bool) : Prop := ∀ c < n0, z c = z' c

/-- Equal table bits. -/
def rT (n0 m : ℕ) (z z' : ℕ → Bool) : Prop := ∀ k < m, z (n0 + k) = z' (n0 + k)

theorem rA_of (Y Y' : Word b → Bool) (x : Fin B → Word b) :
    rA (B * b) (zOf (Y, x)) (zOf (Y', x)) := by
  intro c hc
  rw [show c = ((⟨c, hc⟩ : Fin (B * b)) : ℕ) from rfl, zOf_addr, zOf_addr]

theorem rT_of (Y : Word b → Bool) (x x' : Fin B → Word b) :
    rT (B * b) (2 ^ b) (zOf (Y, x)) (zOf (Y, x')) := by
  intro k hk
  rw [show k = ((⟨k, hk⟩ : Fin (2 ^ b)) : ℕ) from rfl, zOf_table, zOf_table]

theorem resp_mono (A : Blk) {r r' : (ℕ → Bool) → (ℕ → Bool) → Prop} (h : A.Resp r)
    (hr : ∀ z z', r' z z' → r z z') : A.Resp r' := fun z z' hz => h z z' (hr z z' hz)

/-! ### The blocks -/

section Blocks

variable {n0 m : ℕ} {a1 e1 S1 R1 a2 e2 S2 R2 a3 e3 S3 R3 a4 e4 S4 R4 : ℕ}
variable (D1 : GenData n0 a1 e1 S1 R1) (D2 : GenData n0 a2 e2 S2 R2)
  (D3 : GenData m a3 e3 S3 R3) (D4 : GenData m a4 e4 S4 R4)

/-- The address blocks. -/
def bA : Blk := (genBlk D1 fun c => (c : ℕ)).par (genBlk D2 fun c => (c : ℕ))

/-- The table blocks. -/
def bT : Blk :=
  ((genBlk D3 fun k => n0 + (k : ℕ)).par (genBlk D4 fun k => n0 + (k : ℕ))).par
    (idBlk m fun p => n0 + p)

/-- All blocks. -/
def bk : Blk := (bA D1 D2).par (bT (n0 := n0) D3 D4)

theorem bA_WF : (bA D1 D2).WF (n0 + m) :=
  Blk.par_WF _ _ (genBlk_WF _ _ _ fun c => by have := c.2; omega)
    (genBlk_WF _ _ _ fun c => by have := c.2; omega)

theorem bT12_WF : ((genBlk D3 fun k => n0 + (k : ℕ)).par (genBlk D4 fun k => n0 + (k : ℕ))).WF
    (n0 + m) :=
  Blk.par_WF _ _ (genBlk_WF _ _ _ fun c => by have := c.2; omega)
    (genBlk_WF _ _ _ fun c => by have := c.2; omega)

theorem bT_WF : (bT (n0 := n0) D3 D4).WF (n0 + m) :=
  Blk.par_WF _ _ (bT12_WF D3 D4) (idBlk_WF _ _ _ fun p hp => by omega)

theorem bk_WF : (bk D1 D2 D3 D4).WF (n0 + m) := Blk.par_WF _ _ (bA_WF D1 D2) (bT_WF D3 D4)

theorem bA_resp : (bA D1 D2).Resp (rA n0) :=
  Blk.par_resp _ _ (genBlk_WF _ _ n0 fun c => c.2) _
    (resp_mono _ (genBlk_resp _ _) fun _ _ h c => h c c.2)
    (resp_mono _ (genBlk_resp _ _) fun _ _ h c => h c c.2)

theorem bT_resp : (bT (n0 := n0) D3 D4).Resp (rT n0 m) :=
  Blk.par_resp _ _ (bT12_WF D3 D4) _
    (Blk.par_resp _ _ (genBlk_WF _ _ (n0 + m) fun c => by have := c.2; omega) _
      (resp_mono _ (genBlk_resp _ _) fun _ _ h c => h c c.2)
      (resp_mono _ (genBlk_resp _ _) fun _ _ h c => h c c.2))
    (resp_mono _ (idBlk_resp _ _) fun _ _ h p hp => h p hp)

theorem bk_typed2 : (bk D1 D2 D3 D4).Typed2 (rA n0) (rT n0 m) :=
  Blk.par_typed2 _ _ (bA_WF (m := m) D1 D2) _ _ (bA_resp D1 D2) (bT_resp D3 D4)

theorem bA_w3 : (bA D1 D2).w3 = 2 ^ a1 + 2 ^ a2 := rfl

theorem bT_w3 : (bT (n0 := n0) D3 D4).w3 = 2 ^ a3 + 2 ^ a4 + m := rfl

theorem bk_w3 : (bk D1 D2 D3 D4).w3 = 2 ^ a1 + 2 ^ a2 + (2 ^ a3 + 2 ^ a4 + m) := rfl

theorem v3_rows1 (z : ℕ → Bool) (p : Fin (2 ^ a1)) :
    (bk D1 D2 D3 D4).v3 z p = D1.row (fun c => z c) p := by
  have hp := p.2
  unfold bk
  rw [Blk.par_v3_left _ _ (bA_WF (m := m) D1 D2) z (by
    rw [bA_w3]; exact Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _))]
  unfold bA
  rw [Blk.par_v3_left _ _ (genBlk_WF D1 (fun c => (c : ℕ)) (n0 + m) fun c => by
    have := c.2; omega) z hp, genBlk_v3 _ _ _ hp]

theorem v3_rows2 (z : ℕ → Bool) (q : Fin (2 ^ a2)) :
    (bk D1 D2 D3 D4).v3 z (2 ^ a1 + q) = D2.row (fun c => z c) q := by
  have hq := q.2
  unfold bk
  rw [Blk.par_v3_left _ _ (bA_WF (m := m) D1 D2) z (by
    rw [bA_w3]; exact Nat.add_lt_add_left hq _)]
  unfold bA
  rw [show 2 ^ a1 + (q : ℕ) = (genBlk D1 fun c => (c : ℕ)).w3 + q from rfl, Blk.par_v3_right,
    genBlk_v3 _ _ _ hq]

theorem v3_T (z : ℕ → Bool) (i : ℕ) :
    (bk D1 D2 D3 D4).v3 z (2 ^ a1 + 2 ^ a2 + i) = (bT (n0 := n0) D3 D4).v3 z i := by
  unfold bk
  rw [show 2 ^ a1 + 2 ^ a2 + i = (bA D1 D2).w3 + i from rfl, Blk.par_v3_right]

theorem v3_c3 (z : ℕ → Bool) (p : Fin (2 ^ a3)) :
    (bk D1 D2 D3 D4).v3 z (2 ^ a1 + 2 ^ a2 + p) = D3.row (fun k => z (n0 + k)) p := by
  have hp := p.2
  rw [v3_T]
  unfold bT
  rw [Blk.par_v3_left _ _ (bT12_WF D3 D4) z (by
      show (p : ℕ) < 2 ^ a3 + 2 ^ a4
      exact Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _)),
    Blk.par_v3_left _ _ (genBlk_WF D3 (fun k => n0 + (k : ℕ)) (n0 + m) fun c => by
      have := c.2; omega) z hp, genBlk_v3 _ _ _ hp]

theorem v3_c4 (z : ℕ → Bool) (p : Fin (2 ^ a4)) :
    (bk D1 D2 D3 D4).v3 z (2 ^ a1 + 2 ^ a2 + 2 ^ a3 + p) = D4.row (fun k => z (n0 + k)) p := by
  have hp := p.2
  rw [show 2 ^ a1 + 2 ^ a2 + 2 ^ a3 + (p : ℕ) = 2 ^ a1 + 2 ^ a2 + (2 ^ a3 + p) by ring, v3_T]
  unfold bT
  rw [Blk.par_v3_left _ _ (bT12_WF D3 D4) z (by
      show 2 ^ a3 + (p : ℕ) < 2 ^ a3 + 2 ^ a4
      exact Nat.add_lt_add_left hp _),
    show 2 ^ a3 + (p : ℕ) = (genBlk D3 fun k => n0 + (k : ℕ)).w3 + p from rfl,
    Blk.par_v3_right, genBlk_v3 _ _ _ hp]

theorem v3_cI (z : ℕ → Bool) (p : ℕ) :
    (bk D1 D2 D3 D4).v3 z (2 ^ a1 + 2 ^ a2 + 2 ^ a3 + 2 ^ a4 + p) = z (n0 + p) := by
  rw [show 2 ^ a1 + 2 ^ a2 + 2 ^ a3 + 2 ^ a4 + p = 2 ^ a1 + 2 ^ a2 + (2 ^ a3 + 2 ^ a4 + p) by
    ring, v3_T]
  unfold bT
  rw [show 2 ^ a3 + 2 ^ a4 + p =
      ((genBlk D3 fun k => n0 + (k : ℕ)).par (genBlk D4 fun k => n0 + (k : ℕ))).w3 + p from rfl,
    Blk.par_v3_right, idBlk_v3]

/-- Wires plus widths of a block. -/
def cost (A : Blk) : ℕ := A.wires + (A.w1 + A.w2 + A.w3)

theorem cost_par (A A' : Blk) : cost (A.par A') = cost A + cost A' := by
  unfold cost
  rw [Blk.par_wires]
  simp only [Blk.par]
  ring

theorem cost_id (m' : ℕ) (ι' : ℕ → ℕ) : cost (idBlk m' ι') = 6 * m' := by
  unfold cost
  rw [idBlk_wires]
  simp only [idBlk]
  ring

theorem cost_bk : cost (bk D1 D2 D3 D4) = cost (genBlk D1 fun c => (c : ℕ)) +
    cost (genBlk D2 fun c => (c : ℕ)) + cost (genBlk D3 fun k => n0 + (k : ℕ)) +
    cost (genBlk D4 fun k => n0 + (k : ℕ)) + 6 * m := by
  unfold bk bA bT
  rw [cost_par, cost_par, cost_par, cost_par, cost_id]
  ring

end Blocks

/-! ### The net -/

section NetSec

variable {a1 e1 S1 R1 a2 e2 S2 R2 a3 e3 S3 R3 a4 e4 S4 R4 : ℕ}
variable (D1 : GenData (B * b) a1 e1 S1 R1) (D2 : GenData (B * b) a2 e2 S2 R2)
  (D3 : GenData (2 ^ b) a3 e3 S3 R3) (D4 : GenData (2 ^ b) a4 e4 S4 R4)

/-- The net. -/
def net : Net b B := (bk D1 D2 D3 D4).toNet (B * b + 2 ^ b) (var b B)

def rows1 (a1 : ℕ) : List ℕ := (List.finRange (2 ^ a1)).map fun p : Fin (2 ^ a1) => (p : ℕ)

def rows2 (a1 a2 : ℕ) : List ℕ := (List.finRange (2 ^ a2)).map fun p : Fin (2 ^ a2) => 2 ^ a1 + (p : ℕ)

def cs3 (a1 a2 a3 : ℕ) : List ℕ := (List.finRange (2 ^ a3)).map fun p : Fin (2 ^ a3) => 2 ^ a1 + 2 ^ a2 + (p : ℕ)

def cs4 (a1 a2 a3 a4 : ℕ) : List ℕ :=
  (List.finRange (2 ^ a4)).map fun p : Fin (2 ^ a4) => 2 ^ a1 + 2 ^ a2 + 2 ^ a3 + (p : ℕ)

def csI (b a1 a2 a3 a4 : ℕ) : List ℕ :=
  (List.finRange (2 ^ b)).map fun p : Fin (2 ^ b) => 2 ^ a1 + 2 ^ a2 + 2 ^ a3 + 2 ^ a4 + (p : ℕ)

/-- The coefficients. -/
def coefs (b a1 a2 a3 a4 k3 k4 : ℕ) : List ℕ :=
  (List.replicate 8 (csI b a1 a2 a3 a4)).flatten ++ (List.replicate k3 (cs3 a1 a2 a3)).flatten ++
    (List.replicate k4 (cs4 a1 a2 a3 a4)).flatten

theorem net_val3 (x : LookupInput b B) (i : ℕ) :
    (net D1 D2 D3 D4).val x 3 i = (bk D1 D2 D3 D4).v3 (zOf x) i :=
  Blk.toNet_val3 _ _ _ x i

theorem net_width3 : (net D1 D2 D3 D4).width 3 = 2 ^ a1 + 2 ^ a2 + (2 ^ a3 + 2 ^ a4 + 2 ^ b) := rfl

theorem net_wf : ∀ j, 1 ≤ j → j ≤ 3 → ∀ i < (net D1 D2 D3 D4).width j,
    ∀ s ∈ (net D1 D2 D3 D4).src j i, s < (net D1 D2 D3 D4).width (j - 1) := by
  intro j hj1 hj3 i hi s hs
  have hW := bk_WF D1 D2 D3 D4
  obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · exact hW.h1 i hi s hs
  · exact hW.h2 i hi s hs
  · exact hW.h3 i hi s hs

theorem net_typed : ∀ l ≤ 3, ∀ i < (net D1 D2 D3 D4).width l,
    (net D1 D2 D3 D4).AddrDep l i ∨ (net D1 D2 D3 D4).TableDep l i := by
  intro l hl i hi
  obtain ⟨t1, t2, t3⟩ := bk_typed2 D1 D2 D3 D4
  obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  · by_cases h : i < B * b
    · left
      intro Y Y' x
      simp only [Net.val_zero, net, Blk.toNet, var, h, ↓reduceDIte, Var.val]
    · right
      intro Y x x'
      simp only [Net.val_zero, net, Blk.toNet, var, h, ↓reduceDIte, Var.val]
  · rcases t1 i hi with h | h
    · left
      intro Y Y' x
      rw [net, Blk.toNet_val1, Blk.toNet_val1]
      exact h _ _ (rA_of Y Y' x)
    · right
      intro Y x x'
      rw [net, Blk.toNet_val1, Blk.toNet_val1]
      exact h _ _ (rT_of Y x x')
  · rcases t2 i hi with h | h
    · left
      intro Y Y' x
      rw [net, Blk.toNet_val2, Blk.toNet_val2]
      exact h _ _ (rA_of Y Y' x)
    · right
      intro Y x x'
      rw [net, Blk.toNet_val2, Blk.toNet_val2]
      exact h _ _ (rT_of Y x x')
  · rcases t3 i hi with h | h
    · left
      intro Y Y' x
      rw [net, Blk.toNet_val3, Blk.toNet_val3]
      exact h _ _ (rA_of Y Y' x)
    · right
      intro Y x x'
      rw [net, Blk.toNet_val3, Blk.toNet_val3]
      exact h _ _ (rT_of Y x x')

theorem addrDep_left (s : ℕ) (hs : s < 2 ^ a1 + 2 ^ a2) : (net D1 D2 D3 D4).AddrDep 3 s := by
  intro Y Y' x
  rw [net_val3, net_val3]
  unfold bk
  rw [Blk.par_v3_left _ _ (bA_WF (m := 2 ^ b) D1 D2) _ hs,
    Blk.par_v3_left _ _ (bA_WF (m := 2 ^ b) D1 D2) _ hs]
  exact (bA_resp D1 D2 _ _ (rA_of Y Y' x)).2.2 s hs

theorem tableDep_right (i : ℕ) (hi : i < 2 ^ a3 + 2 ^ a4 + 2 ^ b) :
    (net D1 D2 D3 D4).TableDep 3 (2 ^ a1 + 2 ^ a2 + i) := by
  intro Y x x'
  rw [net_val3, net_val3, v3_T, v3_T]
  exact (bT_resp D3 D4 _ _ (rT_of Y x x')).2.2 i hi

theorem rows1_ok : ∀ s ∈ rows1 a1, s < (net D1 D2 D3 D4).width 3 ∧ (net D1 D2 D3 D4).AddrDep 3 s := by
  intro s hs
  unfold rows1 at hs
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hs
  have := p.2
  have := Nat.zero_le (2 ^ a1); have := Nat.zero_le (2 ^ a2); have := Nat.zero_le (2 ^ a3)
  have := Nat.zero_le (2 ^ a4); have := Nat.zero_le (2 ^ b)
  exact ⟨by rw [net_width3]; omega, addrDep_left D1 D2 D3 D4 _ (by omega)⟩

theorem rows2_ok : ∀ s ∈ rows2 a1 a2,
    s < (net D1 D2 D3 D4).width 3 ∧ (net D1 D2 D3 D4).AddrDep 3 s := by
  intro s hs
  unfold rows2 at hs
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hs
  have := p.2
  have := Nat.zero_le (2 ^ a1); have := Nat.zero_le (2 ^ a2); have := Nat.zero_le (2 ^ a3)
  have := Nat.zero_le (2 ^ a4); have := Nat.zero_le (2 ^ b)
  exact ⟨by rw [net_width3]; omega, addrDep_left D1 D2 D3 D4 _ (by omega)⟩

theorem mem_flatten_replicate {β : Type} (k : ℕ) (L : List β) (s : β)
    (h : s ∈ (List.replicate k L).flatten) : s ∈ L := by
  rw [List.mem_flatten] at h
  obtain ⟨L', hL', hs⟩ := h
  rw [List.eq_of_mem_replicate hL'] at hs
  exact hs

theorem coefs_ok (k3 k4 : ℕ) : ∀ s ∈ coefs b a1 a2 a3 a4 k3 k4,
    s < (net D1 D2 D3 D4).width 3 ∧ (net D1 D2 D3 D4).TableDep 3 s := by
  intro s hs
  simp only [coefs, List.mem_append] at hs
  rcases hs with (hs | hs) | hs
  · have hs' := mem_flatten_replicate _ _ _ hs
    unfold csI at hs'
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hs'
    have := p.2
    have := Nat.zero_le (2 ^ a1); have := Nat.zero_le (2 ^ a2); have := Nat.zero_le (2 ^ a3)
    have := Nat.zero_le (2 ^ a4); have := Nat.zero_le (2 ^ b)
    refine ⟨by rw [net_width3]; omega, ?_⟩
    rw [show 2 ^ a1 + 2 ^ a2 + 2 ^ a3 + 2 ^ a4 + (p : ℕ) = 2 ^ a1 + 2 ^ a2 + (2 ^ a3 + 2 ^ a4 + p)
      by ring]
    exact tableDep_right D1 D2 D3 D4 _ (by omega)
  · have hs' := mem_flatten_replicate _ _ _ hs
    unfold cs3 at hs'
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hs'
    have := p.2
    have := Nat.zero_le (2 ^ a1); have := Nat.zero_le (2 ^ a2); have := Nat.zero_le (2 ^ a3)
    have := Nat.zero_le (2 ^ a4); have := Nat.zero_le (2 ^ b)
    exact ⟨by rw [net_width3]; omega, tableDep_right D1 D2 D3 D4 _ (by omega)⟩
  · have hs' := mem_flatten_replicate _ _ _ hs
    unfold cs4 at hs'
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hs'
    have := p.2
    have := Nat.zero_le (2 ^ a1); have := Nat.zero_le (2 ^ a2); have := Nat.zero_le (2 ^ a3)
    have := Nat.zero_le (2 ^ a4); have := Nat.zero_le (2 ^ b)
    refine ⟨by rw [net_width3]; omega, ?_⟩
    rw [show 2 ^ a1 + 2 ^ a2 + 2 ^ a3 + (p : ℕ) = 2 ^ a1 + 2 ^ a2 + (2 ^ a3 + p) by ring]
    exact tableDep_right D1 D2 D3 D4 _ (by omega)

/-! ### Sums -/

theorem rowSum_rows1 (x : Fin B → Word b) :
    (net D1 D2 D3 D4).rowSum (rows1 a1) x = ∑ p, tableSign (D1.row (Xa x) p) := by
  unfold Net.rowSum rows1
  rw [List.map_map, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply]
  rw [net_val3, v3_rows1, Xa_eq]

theorem rowSum_rows2 (x : Fin B → Word b) :
    (net D1 D2 D3 D4).rowSum (rows2 a1 a2) x = ∑ p, tableSign (D2.row (Xa x) p) := by
  unfold Net.rowSum rows2
  rw [List.map_map, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply]
  rw [net_val3, v3_rows2, Xa_eq]

theorem countP_flatten_replicate {β : Type} (k : ℕ) (L : List β) (P : β → Bool) :
    (List.replicate k L).flatten.countP P = k * L.countP P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.countP_append, ih]
    ring

theorem length_flatten_replicate {β : Type} (k : ℕ) (L : List β) :
    (List.replicate k L).flatten.length = k * L.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    ring

theorem coefs_length (k3 k4 : ℕ) :
    (coefs b a1 a2 a3 a4 k3 k4).length = 8 * 2 ^ b + k3 * 2 ^ a3 + k4 * 2 ^ a4 := by
  simp only [coefs, List.length_append, length_flatten_replicate, csI, cs3, cs4, List.length_map,
    List.length_finRange]

theorem coefWeight_eq (k3 k4 : ℕ) (y : Word b → Bool) :
    (net D1 D2 D3 D4).coefWeight (coefs b a1 a2 a3 a4 k3 k4) y =
      8 * tableWeight y + k3 * wt (D3.row (Yt y)) + k4 * wt (D4.row (Yt y)) := by
  unfold Net.coefWeight coefs
  rw [List.countP_append, List.countP_append, countP_flatten_replicate,
    countP_flatten_replicate, countP_flatten_replicate]
  have hI : (csI b a1 a2 a3 a4).countP (fun s => (net D1 D2 D3 D4).val (y, fun _ _ => false) 3 s) =
      tableWeight y := by
    unfold csI
    rw [List.countP_map, ← wt_Yt]
    unfold wt
    rw [← countP_finRange]
    congr 1
    funext p
    simp only [Function.comp_apply]
    rw [net_val3, v3_cI, show B * b + (p : ℕ) = B * b + (p : ℕ) from rfl, zOf_table]
    rfl
  have h3 : (cs3 a1 a2 a3).countP (fun s => (net D1 D2 D3 D4).val (y, fun _ _ => false) 3 s) =
      wt (D3.row (Yt y)) := by
    unfold cs3
    rw [List.countP_map]
    unfold wt
    rw [← countP_finRange]
    congr 1
    funext p
    simp only [Function.comp_apply]
    rw [net_val3, v3_c3, Yt_eq]
  have h4 : (cs4 a1 a2 a3 a4).countP (fun s => (net D1 D2 D3 D4).val (y, fun _ _ => false) 3 s) =
      wt (D4.row (Yt y)) := by
    unfold cs4
    rw [List.countP_map]
    unfold wt
    rw [← countP_finRange]
    congr 1
    funext p
    simp only [Function.comp_apply]
    rw [net_val3, v3_c4, Yt_eq]
  rw [hI, h3, h4]

theorem size_eq : (∑ l ∈ range 4, (net D1 D2 D3 D4).width l) =
    B * b + 2 ^ b + ((bk D1 D2 D3 D4).w1 + (bk D1 D2 D3 D4).w2 + (bk D1 D2 D3 D4).w3) := by
  simp only [sum_range_succ, range_zero, sum_empty, net, Blk.toNet]
  simp
  ring

theorem size_add_wires : (∑ l ∈ range 4, (net D1 D2 D3 D4).width l) + (net D1 D2 D3 D4).lowWires =
    2 * (B * b + 2 ^ b) + cost (bk D1 D2 D3 D4) := by
  rw [size_eq, net, Blk.toNet_lowWires, cost]
  ring

end NetSec

end

end Thm6B

end SelectiveLookup
