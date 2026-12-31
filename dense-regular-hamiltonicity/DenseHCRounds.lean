module

public import DenseHCBatches

@[expose] public section

namespace DenseHC.Factor.Approx
open scoped Classical

variable {V : Type} [Fintype V] {G A R : DGraph V} {d m : ℕ} {θ : ℝ} {f : V → Fin m}

noncomputable def round (θ : ℝ) (f : V → Fin m) (d : ℕ) (G A : DGraph V) :=
  toggle A (selected θ f (rounded m θ d G A))

noncomputable def run (θ : ℝ) (f : V → Fin m) (d : ℕ) (G : DGraph V) : ℕ → DGraph V
  | 0 => fun _ _ => False
  | t + 1 => round θ f d G (run θ f d G t)

noncomputable def dropRate (θ : ℝ) (m : ℕ) : ℝ := θ / 4 * (θ / (4 * (m : ℝ) ^ 2))

structure Schedule (θ : ℝ) (f : V → Fin m) : Prop where
  width : 32 ≤ θ * m
  bins : 0 < m
  positive : 0 < θ
  order : 0 < Nat.card V
  capacity : ∀ a, size (fun i => f i = a) ≤ θ * Nat.card V / 4

theorem schedule {n : ℕ} (hm : 0 < m) (le : m ≤ n) (width : 32 ≤ θ * m) (hp : 0 < θ) :
    Schedule θ (bucket n hm) := by
  refine ⟨width,hm,hp,?_,?_⟩
  · rw [Nat.card_eq_fintype_card,Fintype.card_fin]; exact hm.trans_le le
  · intro a; rw [Nat.card_eq_fintype_card,Fintype.card_fin]; exact bucket_size hm le width a

theorem round_actual (θ : ℝ) (f : V → Fin m) (d : ℕ) (sub : Contains G A) :
    Contains G (round θ f d G A) := toggle_subset sub (fun _ _ h => h.1.1)

theorem run_actual (θ : ℝ) (f : V → Fin m) (d : ℕ) (G : DGraph V) (t : ℕ) :
    Contains G (run θ f d G t) := by
  induction t with
  | zero => exact fun _ _ h => False.elim h
  | succ t ih => exact round_actual _ _ _ ih

theorem Schedule.drop (s : Schedule θ f) (sub : Contains G A) (hr : Contains G R)
    (reg : Regular R d) (hd : d ≤ Nat.card V) :
    energy (round θ f d G A) d ≤ energy A d ∧
    (θ * (Nat.card V : ℝ) ^ 3 < energy A d →
      energy (round θ f d G A) d + dropRate θ m * (Nat.card V : ℝ) ^ 3 ≤ energy A d) := by
  let E := rounded m θ d G A
  let F := selected θ f E
  have elig : Eligible G A E d θ := rounded_eligible s.bins s.order s.width d G A
  obtain ⟨rows,cols⟩ := selected_degree s.capacity E
  have drop := elig.drop (F := F) (fun _ _ h => h.1) rows cols
  have nn : 0 ≤ θ * Nat.card V := mul_nonneg s.positive.le (Nat.cast_nonneg _)
  change energy (toggle A F) d ≤ _ ∧ (_ → energy (toggle A F) d + _ ≤ _)
  refine ⟨by linarith [mul_nonneg nn (entries_nonneg F)],?_⟩
  intro big
  have many := selected_many s.bins f (elig.many sub hr reg hd s.positive s.order big)
  have le := mul_le_mul_of_nonneg_left many nn
  change θ * Nat.card V * _ ≤ θ * Nat.card V * entries F at le
  unfold dropRate
  simp only [div_eq_mul_inv] at le ⊢
  linarith only [drop,le]

theorem Schedule.converges (s : Schedule θ f) (hr : Contains G R) (reg : Regular R d)
    (hd : d ≤ Nat.card V) {t : ℕ} (time : 2 < t * dropRate θ m) :
    energy (run θ f d G t) d ≤ θ * (Nat.card V : ℝ) ^ 3 := by
  let N := (Nat.card V : ℝ) ^ 3
  have np : 0 < N := pow_pos (Nat.cast_pos.mpr s.order) _
  have past : ∀ i, θ * N < energy (run θ f d G i) d →
      energy (run θ f d G i) d + i * dropRate θ m * N ≤ 2 * N := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Nat.cast_zero,zero_mul,zero_mul,add_zero]
      exact empty_energy hd
    | succ i ih =>
      intro large
      rw [run] at large ⊢
      obtain ⟨down,progress⟩ := s.drop (run_actual θ f d G i) hr reg hd
      have earlier := large.trans_le down
      have step := progress earlier
      change _ + dropRate θ m * N ≤ _ at step
      rw [Nat.cast_succ]
      linarith only [step,ih earlier]
  by_contra! bad
  exact (not_lt.mpr (past t bad)) ((mul_lt_mul_of_pos_right time np).trans_le
    (le_add_of_nonneg_left (energy_nonneg _ _)))

theorem rounds (pos : 0 < θ) : ∃ m t : ℕ, 0 < m ∧ 32 ≤ θ * m ∧ 2 < t * dropRate θ m := by
  obtain ⟨m,hm⟩ := exists_nat_gt (32 / θ)
  have mp : 0 < m := Nat.cast_pos.mp ((by positivity : 0 < 32 / θ).trans hm)
  have rp : 0 < dropRate θ m := by unfold dropRate; positivity
  obtain ⟨t,ht⟩ := exists_nat_gt (2 / dropRate θ m)
  exact ⟨m,t,mp,by linarith [(div_lt_iff₀ pos).mp hm],(div_lt_iff₀ rp).mp ht⟩

end DenseHC.Factor.Approx
