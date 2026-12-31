module

public import DenseHCDesign

@[expose] public section

namespace DenseHC.Factor.Design
open scoped Classical

variable {α : ℝ} (d : Design α)

/-- Geometric data kept for the hidden-label recovery, plus exact truth of
completion in the input graph. Nothing in this predicate is a circuit input. -/
structure Target {n k : ℕ} (G R : DGraph (Fin n)) (D j : ℕ) (ε : ℝ)
    (p : Labels (Fin n) (Fin k)) (g : Fin k → Fin k) : Prop where
  count : k ≤ d.K
  scale_le : scale j ≤ d.τ
  blocks : Blocks R p d.c (d.c * scale j) d.τ
  columns : ∀ a, 4 * d.c * n ≤ size (p.Y a)
  paired : ∀ a, |size (p.X a) - size (p.Y a)| ≤ ε * n
  off : Flow.crossing (normalized R D) p ≤ ε * n
  balanced : Imbalance (p.map g) d.imbalanceCap
  trueCompletion : Hamiltonian (virtual G (p.map g)) ↔ Hamiltonian G

variable {n k D j : ℕ} {G R : DGraph (Fin n)} {p : Labels (Fin n) (Fin k)}
    {ρ ν σ ε : ℝ}

theorem calibrate (hn : 3 ≤ n) (legal : Legal false G) (sub : Contains G R)
    (reg : Regular R D) (deg : α * n ≤ D) (hj : scale j ≤ d.τ) (hν : scale j ≤ ν)
    (part : Partition R D ρ ν d.τ p) (hr : 0 < ρ) (small : 4 * ρ ≤ α)
    (pair : 2 * ρ ≤ ε) (tiny : d.coeffOff * ρ ≤ ε) (win : d.Window j n σ)
    (sparse : d.coeffOff * ρ ≤ σ) :
    ∃ m, ∃ q : Labels (Fin n) (Fin m), ∃ g, d.Target G R D j ε q g := by
  have nn : 0 < n := by omega
  let _ : NeZero n := ⟨nn.ne'⟩
  let _ : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩⟩
  have card : Nat.card (Fin n) = n := by simp
  have pn : 0 < Nat.card (Fin n) := by rw [card]; exact nn
  have deg' : α * Nat.card (Fin n) ≤ D := by rw [card]; exact deg
  have kp : 0 < k := (Nat.zero_le _).trans_lt (p.row 0).isLt
  have dp := (mul_pos d.density (show (0 : ℝ) < n by positivity)).trans_le deg
  have maxK := (part.part_count d.density deg' small pn).trans d.parts
  have bound : k ≤ d.K := Nat.cast_le.mp maxK
  have lb : 4 * d.c * Nat.card (Fin n) ≤ D / (k : ℝ) := by
    have le := (mul_le_mul_of_nonneg_left maxK (show 0 ≤ 4 * d.c from
      mul_nonneg (by norm_num) d.small.le)).trans d.degree
    rw [le_div_iff₀ (by positivity : 0 < (k : ℝ))]
    linarith [mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (Nat.card (Fin n)))]
  obtain ⟨m,mle,q,e,rest⟩ := restrict_labels p
  have blocks := rest.blocks part d.small pn (scale_pos j) hν lb
  have uniform := normalized_uniform reg d.density deg' dp
  have light := rest.light (part.light uniform dp (one_div_le_one_div_of_le (by positivity) maxK))
  have off : Flow.crossing (normalized R D) q ≤ d.coeffOff * ρ * Nat.card (Fin n) := by
    rw [rest.crossing]
    apply (part.off_mass uniform d.density deg' dp hr.le).trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_right _ hr.le
    unfold coeffOff
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) maxK 2)
      (by norm_num))
  have count : Fintype.card (Fin m) ≤ d.K := by rw [Fintype.card_fin]; exact mle.trans bound
  have use : Installable d.c d.τ (d.c * scale j) (Nat.card (Fin n)) := by rw [card]; exact win.install
  obtain ⟨ℓ,_,cap,_,g,_,imb,eq⟩ := true_grouping legal sub count blocks uniform light
    (fun i j pw => sub _ _ (normalized_pos pw))
    (off.trans (mul_le_mul_of_nonneg_right sparse (Nat.cast_nonneg _))) d.heavy win.repair
    (by rw [card]; exact win.fit) (by rw [Fintype.card_fin]; exact win.thin) use
  refine ⟨m,q,g,mle.trans bound,hj,blocks,?_,?_,?_,?_,eq⟩
  · intro a
    rw [rest.Y]
    have h := lb.trans (part.active (by positivity) _ (rest.used a)).2
    rw [card] at h
    exact h
  · intro a
    rw [rest.X,rest.Y]
    have h := part.paired (e a)
    rw [card] at h
    exact h.trans (mul_le_mul_of_nonneg_right pair (Nat.cast_nonneg _))
  · rw [card] at off
    exact off.trans (mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg _))
  · intro A
    exact (imb A).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _)

end DenseHC.Factor.Design
