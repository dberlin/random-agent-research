module

public import SeedHardness
public import SeedSigned

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Seed
open Filter
open scoped Classical

/-- External DNF input only. This is a family hypothesis, not an
    algorithm for finding that family. -/
def Source (n w k : ℕ) (d : ℝ) :=
  ∃ M : ℕ, 0 < M ∧ M ≤ n^k ∧ ∃ F : Fin M → Finset (Fin n × Bool),
    (∀ i, (F i).card ≤ w) ∧ Hard F d

lemma large_degree {ε A : ℝ} (he : ε < 1) (ha : 0 < A) (w k : ℕ) :
    ∀ᶠ n : ℕ in atTop, 288*(k+1) ≤ n ∧ 2*(w:ℝ) ≤ A*(n:ℝ)^(1-ε) := by
  have l : Tendsto (fun n : ℕ => (n:ℝ)^(1-ε)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr he)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  exact (eventually_ge_atTop _).and ((l.const_mul_atTop ha).eventually (eventually_ge_atTop _))

/-- The two versions of Theorem 2 from Sherstov's family. The 4m-bit
    version here is the finite-field list, not a field-generation clock. -/
theorem families {ε A : ℝ} {w k : ℕ} (he : ε < 1) (ha : 0 < A)
    (external : ∀ᶠ n : ℕ in atTop, Source n w k (A*(n:ℝ)^(1-ε))) :
    ∀ᶠ n : ℕ in atTop,
      Separation (Fin n) (n^k) w (A/4*(n:ℝ)^(1-ε)) ∧
      ∃ m ≤ 1+Nat.clog 2 n*k,
        Separation (Fin n ⊕ Fin (4*m)) ((4*n^k)^4*n^k) (w+4*m) (A/4*(n:ℝ)^(1-ε)) := by
  filter_upwards [large_degree he ha w k,external] with n large h
  obtain ⟨M,hm,many,F,width,hard⟩ := h
  obtain ⟨⟨s,σ,low⟩,size,L,ft,P,c,count,maxWidth,price⟩ := both F
    (by simpa only [Fintype.card_fin] using hm) width (k:=k)
    (by simpa only [Fintype.card_fin] using many) (by simpa only [Fintype.card_fin] using large.1)
    large.2 hard
  rw [show A/4*(n:ℝ)^(1-ε) = A*(n:ℝ)^(1-ε)/4 by ring]
  refine ⟨⟨Fin M,inferInstance,F,s,σ,by simpa only [Fintype.card_fin] using many,width,low,
    exact_signed width s σ⟩,_,?_,L,ft,P,fun _ => true,c,count.trans ?_,maxWidth,price,
    exact_signed maxWidth _ c⟩
  · rwa [Fintype.card_fin n] at size
  · rw [Fintype.card_fin]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 many) _) many

end PartialComposition.Isolation.Seed
