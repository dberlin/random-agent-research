module

public import ToeplitzCode
public import SeedFamily

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Toeplitz
open Finset
open scoped Classical
variable {M m n k w : ℕ} {d : ℝ}

abbrev Index (M : ℕ) := Seed.Entry (pick (names (fit M)))

def terms (F : Fin M → Finset (Fin n × Bool)) (e : Index M) :=
  Seed.seedTerm F (pick (names (fit M))) (pack _) e

def color (e : Index M) := tint (support (fit M)) e.val.1 e.val.2

def task (F : Fin M → Finset (Fin n × Bool)) := colored (live (terms F)) (fun _ => true) color

lemma count (hM : 0 < M) : Fintype.card (Index M) ≤ (4*M)^5*M := by
  refine (Fintype.card_subtype_le _).trans ?_
  rw [Fintype.card_prod,Fintype.card_fin]
  apply Nat.mul_le_mul_right
  refine (Fintype.card_le_of_embedding (pack _)).trans ?_
  change Fintype.card (Fin (width (levels M)) → Bool) ≤ _
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,five,mul_comm 5,pow_mul]
  exact Nat.pow_le_pow_left (Seed.range_bound _ hM) _

theorem price {F : Fin M → Finset (Fin n × Bool)} (hM : 0 < M)
    (hw : ∀ i, (F i).card ≤ w) (many : M ≤ n^k) (large : 288*(k+1) ≤ n) (wide : 2*(w:ℝ) ≤ d)
    (hard : Seed.Hard F d) : d/4 ≤ (bdeg (task F):ℝ) := by
  have pos : 0 < Fintype.card (Fin M) := by simpa using hM
  obtain ⟨p,deg,err⟩ := encoded F pos hw (by rw [Fintype.card_fin]) (names (fit M))
    (support (fit M)) (pack _)
  exact hard.price pos (k:=k) (by simpa using many) (by simpa using large) wide deg
    (by simpa only [Fintype.card_fin] using err)

theorem list {F : Fin M → Finset (Fin n × Bool)} (hM : 0 < M)
    (hw : ∀ i, (F i).card ≤ w) (many : M ≤ n^k) (large : 288*(k+1) ≤ n) (wide : 2*(w:ℝ) ≤ d)
    (hard : Seed.Hard F d) :
    let b := width (levels M)
    b = 5*levels M ∧ b ≤ 5*(1+Nat.clog 2 n*k) ∧
    Fintype.card (Index M) ≤ (4*n^k)^5*n^k ∧ (∀ e, (terms F e).card ≤ w+b) ∧
    d/4 ≤ (bdeg (task F):ℝ) ∧
    Deg (ordinary _).coord (w+b) (Seed.signed (terms F) (fun _ => true) color) ∧
    ∀ x u, task F x = some u → Seed.signed (terms F) (fun _ => true) color x = sgn u := by
  have bound (e : Index M) := Seed.width hw (pick (names (fit M))) (pack _) e
  refine ⟨five _,(five _).le.trans (Nat.mul_le_mul_left _ (Seed.scale_bound many)),
    (count hM).trans ?_,bound,price hM hw many large wide hard,Seed.exact_signed bound _ _⟩
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ many) _) many

end PartialComposition.Isolation.Toeplitz
