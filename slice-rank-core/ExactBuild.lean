module
public import ExactSchedule
public import ExactOdd
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.AuxPencil.Stair
open Classical Finset
variable {n m k : ℕ} {F : Type} [Field F]
local instance (priority := high) (n : ℕ) : DecidableEq (Fin n) := fun _ _ => propDecidable _

def contractions (k : ℕ) : ℕ → ℕ
  | 0 => k
  | m+1 => contractions k m * (k^2 * contractions k m + 1)

def side (k m : ℕ) := k^2 * contractions k m + 1

def fee : ℕ → ℕ
  | 0 => 1
  | m+1 => 2 * fee m + 5

/-- The first two widths here are the quotient widths. Singleton padding
is added only after universal non-spanning on these inputs is proved. -/
def width (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, h, l => if l = 0 then h*k else k
  | m+1, h, l => if l = 2*m+2 then side k m else
      if l = 2*m+3 then side k m + 1 else width k m (h*2) l

theorem width_pos (hk : 0 < k) (m h l : ℕ) (hh : 0 < h) : 0 < width k m h l := by
  induction m generalizing h with
  | zero => simp only [width]; split <;> positivity
  | succ m ih =>
    simp only [width]; split
    · unfold side; omega
    split
    · omega
    exact ih _ (by omega)

theorem contractions_pos (hk : 0 < k) (m : ℕ) : 0 < contractions k m := by
  induction m with
  | zero => exact hk
  | succ m ih => rw [contractions]; positivity

theorem side_lower (k m : ℕ) : k^(3*2^m) ≤ side k m := by
  apply Nat.le_succ_of_le
  induction m with
  | zero => simp [contractions,show k^2*k = k^3 from (pow_succ _ _).symm]
  | succ m ih =>
    rw [pow_succ 2 m,← mul_assoc,pow_mul,pow_two,contractions,← mul_assoc]
    exact Nat.mul_le_mul ih (ih.trans (Nat.le_succ _))

def prefixSet (n m : ℕ) := (univ : Finset (Fin n)).filter fun i => i.val < 2*m+2

theorem step (fit : 2*m+4 ≤ n) : prefixSet n (m+1) =
    insert ⟨2*m+2,by omega⟩ (insert ⟨2*m+3,by omega⟩ (prefixSet n m)) := by
  ext i; simp [prefixSet,Fin.ext_iff]; omega

theorem first (fit : 2 ≤ n) : prefixSet n 0 = {⟨0,by omega⟩,⟨1,by omega⟩} := by
  ext i; simp [prefixSet,Fin.ext_iff]; omega

theorem build {H : Type} [Fintype H] {X : Fin n → Type} [∀ i, Fintype (X i)]
    (x : Tuple X) (hk : 0 < k) (hn : 3 ≤ n) (fit : 2*m+2 ≤ n)
    (sizes : ∀ i ∈ prefixSet n m, Fintype.card (X i) = width k m (Fintype.card H) i.val) :
    Tight X (prefixSet n m) H (contractions k m) (Fintype.card H * fee m * k^2) F := by
  induction m generalizing H with
  | zero =>
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    let U : Axes X ∅ i j (H × Fin k) (Fin k) := {
      fresh := by simp
      other := by simp
      ne := by simp [i,j,Fin.ext_iff]
      left := Fintype.equivOfCardEq (by rw [sizes i (by simp [prefixSet,i])]; simp [width,i])
      right := Fintype.equivOfCardEq (by rw [sizes j (by simp [prefixSet,j])]; simp [width,j]) }
    rw [first (by omega),fee,mul_one,contractions]
    exact start_tight x U hk ⟨⟨2,by omega⟩,by simp [Fin.ext_iff]⟩
  | succ m ih =>
    let i : Fin n := ⟨2*m+2,by omega⟩
    let j : Fin n := ⟨2*m+3,by omega⟩
    let U : Axes X (prefixSet n m) i j (Fin (side k m)) (Fin (side k m+1)) := {
      fresh := by simp [prefixSet,i]
      other := by simp [prefixSet,j]
      ne := by simp [i,j,Fin.ext_iff]
      left := Fintype.equivOfCardEq (by rw [sizes i (by simp [prefixSet,i])]; simp [i,width])
      right := Fintype.equivOfCardEq (by rw [sizes j (by simp [prefixSet,j]; omega)]; simp [j,width]) }
    have old := ih (H := H × Bool) (by omega) (by
      intro l hl
      have lt := (mem_filter.mp hl).2
      rw [sizes l (by simp [prefixSet]; omega),width,ite_eq_right (by omega),ite_eq_right (by omega),
        Fintype.card_prod,Fintype.card_bool])
    have more := old.next U (contractions_pos hk m) (t := k^2) rfl
    rw [step (by omega),contractions]
    obtain ⟨K,R,fK,fR,C,c,cost,rest⟩ := more
    refine ⟨K,R,fK,fR,C,c,cost.trans ?_,rest⟩
    rw [Fintype.card_prod,Fintype.card_bool,fee]
    have bound := Nat.mul_le_mul_left (Fintype.card H) (show 3 ≤ 3*k^2 by
      have : 0 < k^2 := by positivity
      omega)
    ring_nf at bound ⊢
    omega

#check build
#print axioms build
#print axioms side_lower
end SliceCore.Block.Joint.TwoList.AuxPencil.Stair
