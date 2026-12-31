module

public import TwistedLadder

@[expose] public section
noncomputable section
namespace Multi.Hard
open Classical Finset Multi.ParityEdges Multi.TwistedLadder

/-- The shift avoids small invalid parameters without omitting any sufficiently
    large dyadic size. No chain and no level-dependent choices are needed. -/
def dyadic (j : ℕ) : Params where
  r := 2^(j+1)
  eta := 0
  d := 0
  heta := by decide
  hd := by
    change 2 ≤ 2^(j+1)
    rw [pow_succ]
    have := Nat.one_le_pow j 2 (by decide)
    omega

private theorem dyadic_t (j : ℕ) : (dyadic j).t = 0 := by
  change (0:ℕ) / 2 = 0
  decide

private theorem dyadic_h (j : ℕ) : (dyadic j).h = 0 := by
  rw [Params.h,dyadic_t]
  rfl

theorem dyadic_chain (j : ℕ) : (dyadic j).chainLen = 0 := by
  rw [Params.chainLen,dyadic_t,dyadic_h]
  rfl

theorem dyadic_bits (j : ℕ) : (dyadic j).b = 2^(j+2) := by
  rw [Params.b,Params.R,dyadic_t,dyadic_h]
  change 2 * 2^(j+1) = 2^(j+2)
  exact (pow_succ' 2 (j+1)).symm

theorem dyadic_size (j : ℕ) : (dyadic j).n = 2^(j+3) := by
  rw [(dyadic j).n_eq,dyadic_bits,dyadic_chain,Nat.add_zero]
  exact (pow_succ' 2 (j+2)).symm

def oddWord (j : ℕ) : Cube (dyadic j).b := fun i => decide (i.val = 0)

theorem odd_parity (j : ℕ) : parity (oddWord j) = true := by
  let z : Fin (dyadic j).b := ⟨0,(dyadic j).b_pos⟩
  have h (i : Fin (dyadic j).b) : (oddWord j i).toNat = if i = z then 1 else 0 := by
    by_cases hi : i = z
    · subst i; simp [oddWord,z]
    · have he : i.val ≠ 0 := fun eq => hi (Fin.ext eq)
      simp [oddWord,he,hi]
  simp [parity,h]

theorem cover_test (j : ℕ) (x : Cube (dyadic j).b) :
    (∃ C, IsVertexCover (dyadic j) x C ∧ C.card ≤ (dyadic j).n / 2) ↔ parity x = false :=
  (twistedLadder_vertex_cover (dyadic j) x).2.2

theorem all_rungs (j : ℕ) (v : Vertex (dyadic j)) : ∃ i s, v = .rung i s := by
  cases v with
  | rung i s => exact ⟨i,s,rfl⟩
  | int w =>
    have h : Fintype.card (Internal (dyadic j)) = 0 := (card_internal _).trans (dyadic_chain j)
    exact ((Fintype.card_pos_iff.mpr ⟨w⟩).ne' h).elim

/-- Vertex numbers are 2i+s, so the colour classes run A,B,C,D in order. -/
def number {j : ℕ} (i : Fin (dyadic j).b) (s : Bool) := 2*i.val + s.toNat

theorem number_lt {j : ℕ} (i : Fin (dyadic j).b) (s : Bool) : number i s < (dyadic j).n := by
  have := (dyadic j).n_eq
  have := Bool.toNat_le s
  unfold number
  omega

theorem number_color {j : ℕ} (i : Fin (dyadic j).b) (s : Bool) :
    (color (dyadic j) (.rung i s)).val = number i s % 4 := by
  rw [color,number]
  by_cases h : i.val % 2 = 0 <;> cases s <;> simp [h] <;> omega

def forward (P : Params) (x : Cube P.b) (a b : ℕ) : Prop :=
  b / 2 = (a / 2 + 1) % P.b ∧
    (b % 2 = a % 2 ↔ x ⟨a / 2 % P.b, Nat.mod_lt _ P.b_pos⟩ = false)

def entry (P : Params) (x : Cube P.b) (a b : ℕ) : Prop :=
  (a / 2 = b / 2 ∧ a % 2 ≠ b % 2) ∨ forward P x a b ∨ forward P x b a

/-- Row-major adjacency, with no implicit vertex permutation. -/
def adjacency (j : ℕ) (x : Cube (dyadic j).b) : List Bool :=
  let P := dyadic j
  (List.range (P.n*P.n)).map fun z => decide (entry P x (z / P.n) (z % P.n))

variable {j : ℕ} (x : Cube (dyadic j).b) (i k : Fin (dyadic j).b) (s t : Bool)

private theorem half : number i s / 2 = i.val := by unfold number; have := Bool.toNat_le s; omega
private theorem low : number i s % 2 = s.toNat := by unfold number; have := Bool.toNat_le s; omega

private theorem forward_iff : forward (dyadic j) x (number i s) (number k t) ↔
    k = nextRung (dyadic j) i ∧ t = xor s (x i) := by
  have e : (⟨number i s / 2 % (dyadic j).b, Nat.mod_lt _ (dyadic j).b_pos⟩ : Fin (dyadic j).b) = i :=
    Fin.ext (by change number i s / 2 % (dyadic j).b = i.val; rw [half, Nat.mod_eq_of_lt i.isLt])
  rw [forward,e,half,half,low,low]
  have eq : k.val = (i.val+1) % (dyadic j).b ↔ k = nextRung (dyadic j) i :=
    ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  rw [eq]
  cases s <;> cases t <;> cases x i <;> simp

theorem entry_iff : entry (dyadic j) x (number i s) (number k t) ↔
    twistedLadder (dyadic j) x (.rung i s) (.rung k t) := by
  have chain := dyadic_chain j
  have same : (s.toNat ≠ t.toNat) ↔ t = !s := by cases s <;> cases t <;> decide
  rw [entry,forward_iff,forward_iff,half,half,low,low,same,← Fin.ext_iff]
  constructor
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inl ⟨_,_,Or.inr chain,rfl,rfl⟩)
    · exact Or.inl ⟨_,_,Or.inl ⟨rfl,rfl⟩⟩
    · exact Or.inl ⟨_,_,Or.inr ⟨rfl,rfl⟩⟩
  · rintro (⟨a,b,h|h⟩ | ⟨a,b,_,e,f⟩ | path | ⟨w,e,_⟩)
    · obtain ⟨rfl,rfl⟩ := Vertex.rung.inj h.1
      exact Or.inr (Or.inl (Vertex.rung.inj h.2))
    · obtain ⟨rfl,rfl⟩ := Vertex.rung.inj h.1
      exact Or.inr (Or.inr (Vertex.rung.inj h.2))
    · obtain ⟨rfl,rfl⟩ := Vertex.rung.inj e
      exact Or.inl ⟨(Vertex.rung.inj f).1.symm,(Vertex.rung.inj f).2⟩
    · rcases path with ⟨hp,_⟩|⟨_,hp,_⟩ <;> omega
    · cases e

theorem adjacency_read :
    (adjacency j x)[number i s * (dyadic j).n + number k t]?.getD false = true ↔
      twistedLadder (dyadic j) x (.rung i s) (.rung k t) := by
  let n := (dyadic j).n
  have lt : number k t < n := number_lt k t
  have np : 0 < n := Nat.zero_lt_of_lt lt
  have len : number i s * n + number k t < n*n := by
    refine (Nat.add_lt_add_left lt _).trans_le ?_
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (number_lt i s)
  have idx : number i s * n + number k t = number k t + n * number i s := by ring
  have div : (number i s * n + number k t) / n = number i s := by
    rw [idx,Nat.add_mul_div_left _ _ np,Nat.div_eq_of_lt lt,zero_add]
  have rem : (number i s * n + number k t) % n = number k t := by
    rw [idx,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
  rw [List.getElem?_eq_getElem (by simpa [adjacency,n] using len)]
  simp only [adjacency,List.getElem_map,List.getElem_range,Option.getD_some,decide_eq_true_eq]
  rw [div,rem,entry_iff]

end Multi.Hard
