module

public import DenseHCShape
public import DenseHCEconomical
public import DenseHCUndirected
public import DenseHCOrder

@[expose] public section

namespace DenseHC

/-- The same symmetric output works also for a circuit required to accept
    all loopless directed inputs with the prescribed margins. -/
theorem fill_order {I B V : Type} [Fintype V] [Nonempty V] [Nonempty (I × B)]
    {G : (I × B → Bool) → DGraph V} (hg : Uniform G)
    (ok : ∀ x, Hamiltonian (G x) ↔ ¬Distinct x) (u : Bool) (n : ℕ)
    (size : 3 * Fintype.card V ≤ n) : Nonempty (SignedReduction I B (Fin n) u) := by
  obtain ⟨i⟩ := ‹Nonempty V›
  have av : ∀ x, Pad.Available (triple (G x)) (tin i) (mid i) := by
    intro x h
    obtain ⟨f,hf⟩ := (triple_iff _).mp h
    exact ⟨along f,along_iff.mpr hf,rfl⟩
  have sz : Fintype.card (Triple V) ≤ n := by
    simp only [Triple,Fintype.card_sum]
    omega
  obtain ⟨J,hj,sy,he⟩ := Pad.any_order hg.triples (fun x => triple_symm (G x))
    (tin i) (mid i) (tout i) (by simp) (by simp) (fun _ => Eq.refl _) av n sz
  refine ⟨⟨matrix J,hj.signed,?_,?_,?_⟩⟩
  · intro x
    rw [graph_matrix]
    exact ⟨hj.simple x,fun _ => sy x⟩
  · intro x
    rw [graph_matrix,graph_matrix]
    exact hj.fixed x
  · intro x
    rw [graph_matrix,he,triple_iff,ok]

def areaFactor : ℕ := 9 * Parameters.factor

theorem areaFactor_pos : 1 ≤ areaFactor := by
  change 0 < 9 * Parameters.factor
  unfold Parameters.factor
  positivity

/-- All positive input widths, including the exceptional small alphabets. -/
theorem square_root (u : Bool) : SquareRootFamily u areaFactor := by
  classical
  intro w n hw area
  obtain ⟨k,m,t,hb,ht,hm,cost⟩ := Parameters.shape w hw
  let I := Fin (2^w)
  let B := Fin (2*w)
  let M := Fin m
  let T := Fin t
  let K := Fin k
  have : Nonempty I := ⟨⟨0, by positivity⟩⟩
  have : Nonempty B := ⟨⟨0, by omega⟩⟩
  have eq : Fintype.card I = Fintype.card (M × M × T) := by
    simp only [I,M,T,Fintype.card_prod,Fintype.card_fin]
    rw [← Nat.mul_assoc,hm]
  have colors : Fintype.card T ≤ Fintype.card (K → Pair (2*k)) := by
    simpa only [T,K,Fintype.card_fun,Fintype.card_fin] using ht
  have positions : Fintype.card B ≤ Fintype.card (K → Bool) := by
    simpa only [B,K,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using hb
  obtain ⟨color⟩ := Function.Embedding.nonempty_of_card_le colors
  obtain ⟨pos⟩ := Function.Embedding.nonempty_of_card_le positions
  obtain ⟨V,fv,hv,G,hg,ok,lim⟩ := economical (Fintype.equivOfCardEq eq) color pos
  simp only [M,T,B,K,Fintype.card_fin] at lim
  have sq : (3*Fintype.card V)^2 ≤ n^2 := by
    rw [mul_pow]
    calc
      _ ≤ 9 * (Parameters.factor * (2^w * (2*w))) :=
        Nat.mul_le_mul_left 9 ((Nat.pow_le_pow_left lim 2).trans cost)
      _ ≤ n^2 := by rw [← Nat.mul_assoc]; exact area
  apply fill_order hg ok u n
  by_contra! h
  nlinarith

end DenseHC
