module
public import LinearTranscript

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset
open scoped Classical
noncomputable section

variable {Ω A J R : Type} [Fintype Ω] {D d : ℕ}

/-- After spending `d` factors, an additional local test is allowed whenever
    its positions and the factors together still cost less than `D`. -/
private def cancels (record : Ω → J → A) (D d : ℕ) (μ : Ω → ℝ) :=
  ∀ S : Finset J, S.card + d < D → ∀ f : Ω → ℝ,
    (∀ i i', (∀ j ∈ S, record i j = record i' j) → f i = f i') → ∑ i, μ i * f i = 0

private theorem spend {record : Ω → J → A} {pos : R → J} {read : R → A → ℝ}
    {p : Ω → ℝ} (deg : Deg (fun r i => read r (record i (pos r))) d p) :
    ∀ {b : ℕ} {μ : Ω → ℝ}, cancels record D b μ → cancels record D (b+d) (fun i => μ i * p i) := by
  induction deg with
  | const a =>
    intro b μ h S small f localTest
    simp only [mul_assoc]
    exact h S small (fun i => a * f i) (fun i j eq => congrArg (a * ·) (localTest i j eq))
  | var r =>
    intro b μ h S small f localTest
    simp only [mul_assoc]
    apply h (insert (pos r) S) (by have := card_insert_le (pos r) S; omega)
    intro i i' eq
    rw [eq _ (mem_insert_self ..), localTest i i' (fun j hj => eq j (mem_insert_of_mem hj))]
  | add _ _ ih ig =>
    intro b μ h S small f localTest
    simp only [mul_add, add_mul, sum_add_distrib]
    rw [ih h S small f localTest, ig h S small f localTest, add_zero]
  | mul _ _ ih ig =>
    intro b μ h
    simp only [← Nat.add_assoc, ← mul_assoc]
    exact ig (ih h)
  | mono _ le ih =>
    intro b μ h S small f localTest
    exact ih h S (by omega) f localTest

/-- The variable at `r` can depend on a whole symbol, provided a single
    fixed location determines it. No independence of locations is needed. -/
theorem local_orthogonal (color : Ω → Bool) (x : R → Ω → ℝ)
    (swap : ∀ S : Finset R, S.card < D → ∃ e : Equiv.Perm Ω, ∀ i,
      color (e i) = Bool.not (color i) ∧ ∀ r ∈ S, x r (e i) = x r i)
    {p : Ω → ℝ} (deg : Deg x d p) (small : d < D) :
    ∑ i, sgn (color i) * p i = 0 := by
  let μ (i : Ω) := sgn (color i)
  let record (i : Ω) (r : R) := x r i
  have h : cancels record D 0 μ := by
    intro S size f localTest
    obtain ⟨e,he⟩ := swap S size
    have neg (i : Ω) : μ (e i) * f (e i) = -(μ i * f i) := by
      rw [localTest (e i) i (he i).2]
      have flip : μ (e i) = -μ i := by
        unfold μ; rw [(he i).1]; cases color i <;> simp [sgn]
      rw [flip, neg_mul]
    have eq := Equiv.sum_comp e (fun i => μ i * f i)
    simp only [neg, sum_neg_distrib] at eq
    linarith
  have zero := spend (record:=record) (pos:=id) (read:=fun _ => id) deg h ∅
    (by simpa using small) (fun _ => 1) (fun _ _ _ => rfl)
  simpa only [μ, mul_one] using zero

variable {N : ℕ}

def address (large : 16 ≤ depth N) (i : Index N) (j : Position N) :=
  (emitTerm N large i).2.1[j.val]

/-- An arbitrary real feature may read one complete address. The coordinates
    may repeat positions; no bound on the polynomial is needed. -/
theorem address_orthogonal (large : 16 ≤ depth N) (pos : R → Position N) (read : R → ℕ → ℝ)
    {p : Index N → ℝ} (deg : Deg (fun r i => read r (address large i (pos r))) d p)
    (small : d < threshold N) : ∑ i, sgn (emitTerm N large i).1 * p i = 0 := by
  refine local_orthogonal (fun i => (emitTerm N large i).1) _ ?_ deg small
  intro S size
  have bound : (S.image pos).card < threshold N := card_image_le.trans_lt size
  obtain ⟨e,he⟩ := indexed_swap large (S.image pos) (thin_of_card _ (by rw [card_map]; exact bound))
  exact ⟨e, fun i => ⟨(he i).1, fun r hr =>
    congrArg (read r) ((he i).2 _ (mem_image_of_mem pos hr))⟩⟩

theorem address_degree (large : 16 ≤ depth N) (pos : R → Position N) (read : R → ℕ → ℝ)
    {p : Index N → ℝ} (deg : Deg (fun r i => read r (address large i (pos r))) d p)
    (predict : ∀ i, 0 < sgn (emitTerm N large i).1 * p i) : threshold N ≤ d := by
  by_contra! small
  have posCount : 0 < termCount N (plan N) := by rw [termCount_dyadic]; positivity
  have : Nonempty (Index N) := Fin.pos_iff_nonempty.mp posCount
  exact (sum_pos (fun i _ => predict i) univ_nonempty).ne' (address_orthogonal large pos read deg small)

#check local_orthogonal
#print axioms local_orthogonal
#check address_orthogonal
#print axioms address_orthogonal
#check address_degree
#print axioms address_degree
end
end PartialComposition.Secret.Linear
