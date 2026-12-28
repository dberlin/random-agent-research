module

public import PowerMatchBox
public import PowerBalancedCover
public import PowerMatchingLimit

/-! Exact fractional price and attaining examples, with every mixed and
active edge present. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Prescribed.Matching
open Classical Finset Passive Filter Topology

variable {I : Type} {X : I → Type} {n b : ℕ} {A : Finset I} [Fintype I]
  (u : ∀ i : A, X i.val ≃ Key A n) (v : ∀ i : PassiveAxis A, X i.val ≃ Fin n)
  [∀ i, Fintype (X i)] (F : Type) [Field F]

theorem exact_price (ha : A.Nonempty) (ht : 0 < Fintype.card (PassiveAxis A))
    (hn : n = Fintype.card (PassiveAxis A)*b) (hb : 0 < b) :
    let t := Fintype.card (PassiveAxis A)
    let T := tensor u v F
    let a := label u v
    let r := maximumRank A T ⊤ a ha
    let K := completionRank A T ⊤ a ha
    K = n.descFactorial t ∧ r = b^t ∧ (K : ℝ)/r = tau (passiveGraph A ⊤) (passiveLabel A a) := by
  intro t T a r K
  let H : SimpleGraph (PassiveAxis A) := passiveGraph A ⊤
  let z := passiveLabel A a
  let c : Fin n ↪ Labels A n := ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩
  have he (i : PassiveAxis A) (y : X i.val) : z i y = c (v i y) := passive u v i y
  have complete (i j : PassiveAxis A) (ne : i ≠ j) : H.Adj i j :=
    (show i.val ≠ j.val from fun e => ne (Subtype.ext e))
  obtain ⟨B,bs⟩ := exists_balanced_box H z c v he hn
  have size : r = b^t := by
    have le := maximum_upper u v F ha ht
    have eq : (n : ℝ)/Fintype.card (PassiveAxis A) = b := by
      rw [hn,Nat.cast_mul,mul_comm,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr ht.ne')]
    rw [eq] at le
    refine le_antisymm (by exact_mod_cast le) ?_
    have lo := maximum_lower u v F ha B
    simpa only [bs,prod_const,card_univ] using lo
  have hnK : K = n.descFactorial t := completion u v F ha
  refine ⟨hnK,size,?_⟩
  rw [hnK,size,Nat.cast_pow]
  exact (tau_balanced H z complete c v he hn hb (balanced_volume u v ht hn)).symm

def Alphabet (A : Finset I) (n : ℕ) (i : I) : Type := if i ∈ A then Key A n else Fin n

instance (A : Finset I) (n : ℕ) (i : I) : Fintype (Alphabet A n i) := by
  unfold Alphabet
  split <;> infer_instance

def activeEquiv (A : Finset I) (n : ℕ) (i : A) : Alphabet A n i.val ≃ Key A n :=
  Equiv.cast (by simp [Alphabet,i.property])

def passiveEquiv (A : Finset I) (n : ℕ) (i : PassiveAxis A) : Alphabet A n i.val ≃ Fin n :=
  Equiv.cast (by simp [Alphabet,i.property])

def ratio (A : Finset I) (ha : A.Nonempty) (b : ℕ) : ℝ :=
  let n := Fintype.card (PassiveAxis A)*b
  let T := tensor (activeEquiv A n) (passiveEquiv A n) F
  let a := label (activeEquiv A n) (passiveEquiv A n)
  (completionRank A T ⊤ a ha : ℝ) / maximumRank A T ⊤ a ha

theorem sharp (ha : A.Nonempty) (ht : 0 < Fintype.card (PassiveAxis A)) :
    let t := Fintype.card (PassiveAxis A)
    Tendsto (ratio F A ha) atTop (𝓝 ((t : ℝ)^t)) := by
  intro t
  apply (matchingRatio_tendsto t ht).congr'
  filter_upwards [eventually_gt_atTop 0] with b hb
  obtain ⟨hK,hr,_⟩ := exact_price (activeEquiv A (t*b)) (passiveEquiv A (t*b)) F ha ht rfl hb
  unfold ratio
  dsimp only
  rw [hK,hr,Nat.cast_pow]

#print axioms exact_price
#print axioms sharp
end SliceCore.TensorTransport.Power.Prescribed.Matching
