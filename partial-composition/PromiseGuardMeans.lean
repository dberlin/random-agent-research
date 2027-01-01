module

public import PromiseGuardWords

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard
open Unbounded.PromiseCode
open Finset
open scoped Classical

variable {G A : Type} {J : G → Type} [Fintype G] [Fintype A] [∀ i, Fintype (J i)]

variable {I : Type} [Fintype I] {d : ℕ} {K : Wire J I → Type}

/-- Ordinary arithmetic mean on physical input signs; this is defined at
all blocks regardless of their promise status. -/
def average {U : Type} [Fintype U] (x : Cube U) := (∑ i, bit i x) / Fintype.card U

lemma average_unit {U : Type} [Fintype U] [Nonempty U] (x : Cube U) : |average x| ≤ 1 := by
  rw [average,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card U)),div_le_iff₀ (by positivity)]
  apply (abs_sum_le_sum_abs ..).trans
  simp [bit,abs_sgn]

lemma average_degree {T : Type} {W : T → Type} [∀ j, Fintype (W j)] (j : T) :
    Deg (blocks W).coord 1 (fun x => average (x j)) :=
  (Deg.sum univ (fun k x => (blocks W).coord ⟨j,k⟩ x) (fun _ _ => Deg.var _)).div _

variable [∀ i, Nonempty (J i)] [Nonempty I] [∀ j, Fintype (K j)] [∀ j, Nonempty (K j)]

/-- A generic relation on signed physical means includes the singleton
level of the partial block and the interval of the total majority block. -/
theorem Frame.means (F : Frame J I A d) (g : ∀ j, Promise (Cube (K j)))
    (S : G → ℝ → Prop)
    (price : ∀ α ∈ F.P.support, ∑ i, α i ≤ 8*d)
    (main : ∀ i j x b, g (.inl ⟨i,j⟩) x = some b → S i (sgn b * average x))
    (aux : ∀ j x b, g (.inr j) x = some b → average x = sgn b)
    (stable : ∀ i (f : J i → ℝ), (∀ j, S i (f j)) → S i ((∑ j, f j)/Fintype.card (J i)))
    (peak : ∀ t, (∀ i, |t i| ≤ 1) → (∀ i, S i (t i)) → 19/20 ≤ F.P.value t) :
    degree (blocks K) (composition F.only g) ≤ 48*d := by
  let y := fun (x : Blocks K) i j => average (x (.inl ⟨i,j⟩))
  let z := fun (x : Blocks K) j => average (x (.inr j))
  have p : F.supportPrice (fun _ => 1) (8*d) := fun α h => by simpa using price α h
  rw [show 48*d = 32*d + 2*(8*d) by ring]
  apply F.physical (blocks K) _ y z p (fun i j => average_degree _) (fun j => average_degree _)
    (fun _ _ _ => average_unit _) (fun _ _ => average_unit _)
  intro x b h
  unfold composition at h
  split at h
  · rename_i q
    obtain ⟨a,word_eq,label_eq⟩ := legal_outer h
    have complete' : complete g x (F.bits a) := by rw [word_eq]; exact q.choose_spec
    refine ⟨a,label_eq,funext (fun j => aux j _ _ (complete' (.inr j))),peak _ ?_ ?_⟩
    · exact fun i => Unbounded.PromiseCode.range (c:=F.main i) a (fun _ => average_unit _)
    intro i
    exact stable i (fun j => word (F.main i) a j*y x i j)
      (fun j => main i j _ _ (complete' (.inl ⟨i,j⟩)))
  contradiction

/-- This accepts exact levels as well as larger margins. -/
theorem Frame.blocks_degree (F : Frame J I A d) (g : ∀ j, Promise (Cube (K j)))
    (price : ∀ α ∈ F.P.support, ∑ i, α i ≤ 8*d)
    (main : ∀ i j x b, g (.inl ⟨i,j⟩) x = some b → 1/(F.v i:ℝ) ≤ sgn b * average x)
    (aux : ∀ j x b, g (.inr j) x = some b → average x = sgn b)
    (peak : ∀ t, (∀ i, |t i| ≤ 1) → (∀ i, 1/(F.v i:ℝ) ≤ t i) → 19/20 ≤ F.P.value t) :
    degree (blocks K) (composition F.only g) ≤ 48*d := by
  apply F.means g (fun i t => 1/(F.v i:ℝ) ≤ t) price main aux _ peak
  intro i f low
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _j : J i, 1/(F.v i:ℝ) := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun j _ => low j

theorem Frame.levels_degree (F : Frame J I A d) (g : ∀ j, Promise (Cube (K j)))
    (price : ∀ α ∈ F.P.support, ∑ i, α i ≤ 8*d)
    (main : ∀ i j x b, g (.inl ⟨i,j⟩) x = some b → sgn b * average x = 1/(F.v i:ℝ))
    (aux : ∀ j x b, g (.inr j) x = some b → average x = sgn b)
    (peak : 19/20 ≤ F.P.value (fun i => 1/(F.v i:ℝ))) :
    degree (blocks K) (composition F.only g) ≤ 48*d := by
  apply F.means g (fun i t => t = 1/(F.v i:ℝ)) price main aux
  · intro i f equal
    simp_rw [equal]
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]
  intro t _ e
  rwa [funext e]

end PartialComposition.PromiseGuard
