module

public import CoverRaw
public import HardTransducer

@[expose] public section
noncomputable section
namespace Multi.CoverScan
open Exec Finset Classical OrderReversal

/-- Section 3, with no supplied reduction columns. The transducer reads
    an incidence graph and accepted gate truth columns. The cover is the
    same for all enumerations of the graph. The clock is polynomial on
    all input tapes, including malformed strings. -/
theorem graph_extraction : ∃ F, TM.Prints F ∧
    ∀ {n : ℕ} (E : Finset (Finset (Fin n))) (he : Graph E), 2 ≤ n →
      (∀ v, #{e ∈ E | v ∈ e} = 3) → ∀ s (l : List (Bits (CodeBit n))),
      verify (columns E) s l = true →
      let J := base E + coverPrice E he
      ∃ C : Finset (Fin n), Cover E C ∧ base E + C.card ≤ l.length ∧ l.length ≤ s ∧
        J ≤ 1030 * coverPrice E he ∧ C.card - coverPrice E he ≤ l.length - J ∧
        (∀ L, F (graphCertificate E s l L) = List.ofFn fun v : Fin n => decide (v ∈ C)) ∧
        ∀ ε : ℝ, 0 ≤ ε → (l.length : ℝ) ≤ (1+ε)*J →
          (C.card : ℝ) ≤ coverPrice E he + ε*J ∧
          (C.card : ℝ) ≤ (1+1030*ε)*coverPrice E he := by
  obtain ⟨f,hf,prepare⟩ := graph_to_packed
  obtain ⟨w,hw,_,scan⟩ := verified_extraction
  have input : TM.C List.length (fun x : List Bool => [x]) id :=
    TM.C.pick 0 (fun _ => rfl) (TM.Bound.input _)
  refine ⟨_,TM.prints (Hard.compose hw (Hard.compose hf input)),?_⟩
  intro n E he hn cubic s l ok J
  obtain ⟨C,cover,low,len,factor,loss,output⟩ := scan E he hn cubic s l ok
  refine ⟨C,cover,low,len,factor,loss,?_,?_⟩
  · intro L
    exact (congrArg (TM.emitted w) (prepare E hn s l L)).trans (output _ _)
  intro ε hε close
  have h : (J : ℝ) ≤ 1030 * (coverPrice E he : ℝ) := by exact_mod_cast factor
  have cost : (base E : ℝ) + C.card ≤ l.length := by exact_mod_cast low
  have eq : (J : ℝ) = base E + (coverPrice E he : ℝ) := Nat.cast_add ..
  constructor <;> linarith only [close,h,cost,eq,mul_le_mul_of_nonneg_left h hε]

end Multi.CoverScan
