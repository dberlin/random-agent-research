module

public import DenseHCWalkBack

@[expose] public section

namespace DenseHC.Factor.Walk
open Sample Finset
open scoped Classical

variable {V I : Type} [Fintype V] [Nonempty V] {R : DGraph V} {p : Labels V I}
  {u v τ c α ε : ℝ} {D : ℕ}

/-- Lower bound for extending walks through any set all of whose points
already have the indicated walk fraction. -/
theorem extend_ge {A : DGraph V} {W : Flow V} (h : UnitRange W) {S : V → Prop} {i j : V}
    {b : ℝ} (pos : 0 ≤ b) (reach : ∀ z, S z → b ≤ W i z)
    (many : v * Nat.card V ≤ inFrom A j S) : b * v ≤ extend A W i j := by
  have point (k : V) : b * ind (S k ∧ A k j) ≤ W i k * ind (A k j) := by
    by_cases hit : S k ∧ A k j
    · simpa [ind,hit.1,hit.2] using reach k hit.1
    · rw [ind,ite_eq_right hit,mul_zero]; exact mul_nonneg (h i k).1 (ind_nonneg _)
  have le := sum_le_sum (s := univ) fun k _ => point k
  rw [← mul_sum,← size_sum] at le
  rw [extend,mean,le_div_iff₀ (denominator V),mul_assoc]
  exact (mul_le_mul_of_nonneg_left many pos).trans le

structure Mix (R : DGraph V) (p : Labels V I) (c u τ v : ℝ) : Prop where
  positive : 0 < v
  gain : v ≤ u
  small : u ≤ c
  tau : 0 < τ
  tiny : τ ≤ c
  blocks : Blocks R p c u τ
  reverse : ∀ a S, (∀ j, S j → p.Y a j) →
    size S ≤ size (back R p a S v) + u / 2 * Nat.card V

omit [Nonempty V] in
theorem mix (reg : Regular R D) (ha : 0 < α) (deg : α * Nat.card V ≤ D) (hd : 0 < (D : ℝ))
    (off : Flow.crossing (normalized R D) p ≤ ε * Nat.card V)
    (blocks : Blocks R p c u τ) (vp : 0 < v) (vu : v ≤ u) (uc : u ≤ c)
    (tp : 0 < τ) (tc : τ ≤ c) (ve : ε + v / α ≤ u / 2) : Mix R p c u τ v :=
  ⟨vp,vu,uc,tp,tc,blocks,fun a _ sub => (reverse_mass reg ha deg hd off a sub vp).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ve (Nat.cast_nonneg _)))⟩

def forward (R : DGraph V) (p : Labels V I) (a : I) (B : V → Prop) (u : ℝ) :=
  fun j => p.Y a j ∧ u * Nat.card V ≤ inFrom R j B

omit [Nonempty V] in
theorem Mix.full {a : I} {S : V → Prop} (h : Mix R p c u τ v)
    (near : (1-τ) * size (p.X a) < size (back R p a S v)) :
    forward R p a (back R p a S v) u = p.Y a := by
  have nn : (0 : ℝ) ≤ Nat.card V := Nat.cast_nonneg _
  funext j; apply propext
  refine ⟨And.left,fun hj => ⟨hj,?_⟩⟩
  have lift := almost_all (X := p.X a) (S := back R p a S v) (fun _ e => e.1) (fun i => R i j)
  change inFrom R j (p.X a) ≤ inFrom R j (back R p a S v) + _ at lift
  have tiny := mul_le_mul_of_nonneg_right h.tiny nn
  have large := mul_le_mul_of_nonneg_left (size_le (p.X a)) h.tau.le
  linarith only [large,tiny,mul_le_mul_of_nonneg_right h.small nn,
    mul_nonneg h.tau.le nn,lift,near,h.blocks.inn a j hj]

omit [Nonempty V] in
theorem Mix.expand {a : I} {S : V → Prop} (h : Mix R p c u τ v) (sub : ∀ j, S j → p.Y a j)
    (large : 4 * c * Nat.card V ≤ size S) :
    let T := forward R p a (back R p a S v) u
    T = p.Y a ∨ (S ≠ p.Y a ∧ size S + u / 2 * Nat.card V ≤ size T) := by
  let B := back R p a S v
  have nn : (0 : ℝ) ≤ Nat.card V := Nat.cast_nonneg _
  have un := mul_le_mul_of_nonneg_right h.small nn
  have tn := mul_le_mul_of_nonneg_right h.tiny nn
  have cn := mul_nonneg (h.tau.trans_le h.tiny).le nn
  have tb := mul_le_mul_of_nonneg_left (size_le (p.X a)) h.tau.le
  have rev : size S ≤ size B + u / 2 * Nat.card V := h.reverse a S sub
  by_cases high : (1-τ) * size (p.X a) < size B
  · exact Or.inl (h.full high)
  have low : τ * size (p.X a) ≤ size B := by linarith only [un,tn,cn,tb,rev,large]
  have grow := h.blocks.growth a B (fun _ e => e.1) low (le_of_not_gt high)
  have gain : size S + u / 2 * Nat.card V ≤ size (forward R p a B u) := by
    exact (show size S + u / 2 * Nat.card V ≤ size B + u * Nat.card V by linarith only [rev]).trans grow
  by_cases isAll : S = p.Y a
  · have e : B = p.X a := by
      funext i; apply propext
      refine ⟨And.left,fun hi => ⟨hi,?_⟩⟩
      rw [isAll]
      linarith only [h.blocks.out a i hi,cn,un,mul_le_mul_of_nonneg_right h.gain nn]
    left
    change forward R p a B u = _
    rw [e]
    funext j; apply propext
    exact ⟨And.left,fun hj => ⟨hj,by linarith only [h.blocks.inn a j hj,cn,un]⟩⟩
  · exact Or.inr ⟨isAll,gain⟩

theorem Mix.step {a : I} {S : V → Prop} (h : Mix R p c u τ v) (sub : ∀ j, S j → p.Y a j)
    {i : V} {k : ℕ} (reach : ∀ j, S j → (v*v)^k ≤ odd (internal R p) k i j) :
    ∀ j, forward R p a (back R p a S v) u j → (v*v)^(k+1) ≤ odd (internal R p) (k+1) i j := by
  let B := back R p a S v
  let A := internal R p
  have vp := h.positive
  have first (z : V) (hz : B z) : (v*v)^k * v ≤ extend (flip A) (odd A k) i z := by
    apply extend_ge (odd_range _ _) (by positivity) reach
    refine hz.2.trans (size_mono ?_)
    exact fun y hy => ⟨hy.1,hy.2,hz.1.trans (sub y hy.1).symm⟩
  intro j hj
  rw [pow_succ,← mul_assoc,odd]
  apply extend_ge ((odd_range _ _).extend_bound _) (by positivity) first
  refine (mul_le_mul_of_nonneg_right h.gain (Nat.cast_nonneg _)).trans (hj.2.trans (size_mono ?_))
  exact fun z hz => ⟨hz.1,hz.2,hz.1.1.trans hj.1.symm⟩

theorem Mix.saturate (h : Mix R p c u τ v) (k : ℕ) (time : 2 < k * u) (i j : V)
    (same : p.row i = p.col j) : (v*v)^k ≤ odd (internal R p) k i j := by
  let a := p.row i
  have loop : ∀ t : ℕ, ∃ S : V → Prop, (∀ y, S y → p.Y a y) ∧
      (∀ y, S y → (v*v)^t ≤ odd (internal R p) t i y) ∧
      (S = p.Y a ∨ 4 * c * Nat.card V + t * (u / 2 * Nat.card V) ≤ size S) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun y => p.Y a y ∧ R i y,fun _ e => e.1,?_,Or.inr ?_⟩
      · intro y hy
        have e : internal R p i y := ⟨hy.2,Eq.symm hy.1⟩
        simp [odd,edge,ind,e]
      · rw [Nat.cast_zero,zero_mul,add_zero]
        exact h.blocks.out a i rfl
    | succ t ih =>
      obtain ⟨S,sub,reach,large⟩ := ih
      have base : 4 * c * Nat.card V ≤ size S := by
        rcases large with all|lower
        · rw [all]; exact (h.blocks.out a i rfl).trans (size_mono fun _ e => e.1)
        · have up := h.positive.trans_le h.gain
          exact (le_add_of_nonneg_right (by positivity)).trans lower
      refine ⟨forward R p a (back R p a S v) u,fun _ e => e.1,h.step sub reach,?_⟩
      rcases h.expand sub base with all|⟨ne,inc⟩
      · exact Or.inl all
      · right
        rw [Nat.cast_succ]
        linarith only [large.resolve_left ne,inc]
  obtain ⟨S,_,reach,all|le⟩ := loop k
  · exact reach j (by rw [all]; exact same.symm)
  · have np := denominator V
    have cp := h.tau.trans_le h.tiny
    exfalso
    linarith only [le,size_le S,mul_pos cp np,mul_lt_mul_of_pos_right time np]

end DenseHC.Factor.Walk
