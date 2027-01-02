module

public import ExteriorConeSnap

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Left
open Support

namespace FastNet

/-- The argument of `Binary.shift` has fewer than 256 significant bits.
Locate its binade by eight comparisons rather than one division per bit. -/
def jump (n a b : ℕ) := if 2^(a+b) ≤ n then a+b else a

def binade (n : ℕ) :=
  let a := jump n 0 128
  let b := jump n a 64
  let c := jump n b 32
  let d := jump n c 16
  let e := jump n d 8
  let f := jump n e 4
  let g := jump n f 2
  jump n g 1

private lemma narrow {n a : ℕ} (hn : n ≠ 0) (b : ℕ)
    (h : a ≤ n.log2 ∧ n.log2 < a + 2*b) :
    jump n a b ≤ n.log2 ∧ n.log2 < jump n a b + b := by
  unfold jump
  simp only [← Nat.le_log2 hn]
  split <;> omega

private lemma binade_eq {n : ℕ} (hn : n < 2^256) : binade n = n.log2 := by
  by_cases h : n = 0
  · subst n; decide
  have h₀ := narrow (a := 0) h 128 ⟨Nat.zero_le _,(Nat.log2_lt h).mpr hn⟩
  have h₁ := narrow h 64 h₀
  have h₂ := narrow h 32 h₁
  have h₃ := narrow h 16 h₂
  have h₄ := narrow h 8 h₃
  have h₅ := narrow h 4 h₄
  have h₆ := narrow h 2 h₅
  have h₇ := narrow h 1 h₆
  exact le_antisymm h₇.1 (Nat.le_of_lt_succ h₇.2)

def shift (d : ℕ) := 227 - binade (Binary.digits d * Binary.scale / Binary.denom d)

private lemma shift_eq (d : ℕ) : shift d = Binary.shift d := by
  have hd : Binary.digits d < 10^17 := Nat.mod_lt _ (by decide)
  have h : Binary.digits d * Binary.scale / Binary.denom d < 2^256 :=
    (Nat.div_le_self _ _).trans_lt ((Nat.mul_le_mul_right Binary.scale hd.le).trans_lt (by decide))
  rw [shift,binade_eq h,Binary.shift]

def scaled (d : ℕ) : ℤ :=
  let e := shift d
  let m := (Binary.digits d * 2^e + Binary.denom d/2) / Binary.denom d
  let a : ℤ := (m * 2^(175-e) : ℕ)
  if d < 10^19 then a else -a

private lemma scaled_eq (d : ℕ) : scaled d = Binary.scaled d := by
  simp only [scaled,shift_eq,Binary.scaled,Binary.mant,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

/-- The `l!` factor cancels the divisor in `fast_choose`. -/
def mode (s : Strip) (o a i j : ℕ) :=
  zsum (fun l => scaled (literal s i j (o+l)) *
    ((a.descFactorial l * (degree s-l).factorial : ℕ) : ℤ)) (a+1)

private lemma mode_eq (s : Strip) (o a : ℕ) : mode s o a = Lift.mode s o a := by
  funext i j
  simp only [mode,scaled_eq,Lift.mode,basis,← Nat.choose_eq_fast_choose,
    Nat.descFactorial_eq_factorial_mul_choose,mul_comm (Nat.factorial _) (Nat.choose _ _)]

def step (s : Strip) (o a i j : ℕ) :=
  (degree s : ℤ) * (mode s o (a+1) i j - mode s o a i j)

private lemma step_eq (s : Strip) (o a : ℕ) : step s o a = Lift.step s o a := by
  funext i j
  rw [step,mode_eq,mode_eq,Lift.step]

/-- Once the signed controls are formed, only natural additions are needed
for the absolute tail. -/
def data (s : Strip) (f : ℕ → ℕ → ℤ) : CubicData :=
  let rest := fun j => C16.total (fun i => (f (4+i) j).natAbs) (nr s-4)
  let tail := rest 0 + rest 1 + C16.total (fun j =>
    C16.total (fun i => (f i (2+j)).natAbs) (nr s)) (nt s-2)
  ⟨lowRow f 0, lowRow f 1, tail⟩

private lemma cast_total (f : ℕ → ℕ) (m : ℕ) :
    (C16.total f m : ℤ) = zsum (fun i => (f i : ℤ)) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [C16.total,Nat.cast_add,ih,zsum]

private lemma data_eq (s : Strip) (f : ℕ → ℕ → ℤ) : data s f = cubicData s f := by
  simp only [data,cubicData,Nat.cast_add,cast_total,Int.natCast_natAbs]

def entry (s : Strip) (j i : ℕ) : CubicData :=
  data s <| match j with
    | 0 => mode s 0 0
    | 1 => mode s 1 i
    | 2 => mode s (2+degree s) i
    | 3 => mode s (3+2*degree s) i
    | 4 => step s 1 i
    | _ => step s (2+degree s) i

theorem entry_eq (s : Strip) (j i : ℕ) : entry s j i = modeData s j i := by
  simp only [entry,data_eq,mode_eq,step_eq,modeData]
  rfl

end FastNet

def fastControlCheck (s : Strip) (j i : ℕ) (p : Net) : Bool :=
  Snap.same (p.get j i) (FastNet.entry s j i)

def fastNetCheck (s : Strip) (j : ℕ) (p : Net) : Bool :=
  (List.range (length s j)).all fun i => fastControlCheck s j i p

variable {s : Strip} {p : Net}

theorem fast_valid_of_controls
    (h : ∀ j < 6, ∀ i < length s j, fastControlCheck s j i p = true) : p.Valid s := by
  intro j hj i hi
  exact (Snap.same_eq.mp (h j hj i hi)).trans (FastNet.entry_eq s j i)

theorem fast_valid (h : ∀ j < 6, fastNetCheck s j p = true) : p.Valid s := by
  apply fast_valid_of_controls
  intro j hj i hi
  exact List.all_eq_true.mp (h j hj) i (List.mem_range.mpr hi)

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Left
