module

public import RankPivot
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace PartitionRank.Probe
open Classical Finset

variable {X J K : Type*} [Field K] [Fintype X]

def dot (a b : X → K) := ∑ x, a x * b x

private theorem dot_map (φ : K →+* K) {a b : X → K}
    (ha : ∀ x, φ (a x) = a x) (hb : ∀ x, φ (b x) = b x) : φ (dot a b) = dot a b := by
  simp only [dot,map_sum,map_mul,ha,hb]

private theorem dot_left (a b w : X → K) (c : K) :
    dot (fun x => a x - c * b x) w = dot a w - c * dot b w := by
  simp only [dot,mul_sum,sub_mul,sum_sub_distrib,mul_assoc]

private theorem dot_right (a b w : X → K) (c : K) :
    dot w (fun x => a x - c * b x) = dot w a - c * dot w b := by
  simp only [dot,mul_sum,mul_sub,sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  ring

/-- Freshness can be tested without transcendence bases or a field tower:
for each coordinate of a column we can translate precisely that coordinate
by one while fixing the constraint matrix. -/
def Fresh (s : Finset J) (M U : J → X → K) : Prop :=
  ∀ j ∈ s, ∀ x : X, ∃ φ : K →+* K,
    (∀ k ∈ s, ∀ y, φ (M k y) = M k y) ∧
    (∀ k ∈ s, ∀ y, φ (U k y) = U k y + if k = j ∧ y = x then 1 else 0)

private theorem pivot_zero {s : Finset J} {M U : J → X → K} (h : Fresh s M U)
    {j : J} (hj : j ∈ s) (hz : dot (M j) (U j) = 0) (w : X → K) : dot (M j) w = 0 := by
  have hm (x : X) : M j x = 0 := by
    obtain ⟨φ,hφ,hu⟩ := h j hj x
    have e := congrArg φ hz
    have e' : (∑ y, M j y * U j y) = 0 := hz
    simp only [dot,map_sum,map_mul,hφ j hj,hu j hj,map_zero] at e
    simpa [mul_add,mul_ite,sum_add_distrib,e'] using e
  simp [dot,hm]

/-- Solve the entire linear group in the given affine translate. The last
clause is the induction invariant that keeps every later probe column fresh.
There is no generic full-row-rank assumption: dependent equations are allowed. -/
theorem linear (s : Finset J) (M U : J → X → K) (a : X → K) (h : Fresh s M U) :
    ∃ (z : X → K) (v : J → K),
      (∀ x, z x = a x + ∑ j ∈ s, v j * U j x) ∧
      (∀ j ∈ s, dot (M j) z = 0) ∧
      ∀ φ : K →+* K, (∀ x, φ (a x) = a x) →
        (∀ j ∈ s, ∀ x, φ (M j x) = M j x) →
        (∀ j ∈ s, ∀ x, φ (U j x) = U j x) → ∀ x, φ (z x) = z x := by
  induction s using Finset.induction_on generalizing M with
  | empty => exact ⟨a,0,by simp,by simp,fun _ ha _ _ => ha⟩
  | @insert j s hj ih =>
    let p := dot (M j) (U j)
    let q (k : J) := dot (M k) (U j) / p
    let N (k : J) (x : X) := M k x - q k * M j x
    have nfix (φ : K →+* K) (hm : ∀ k ∈ insert j s, ∀ x, φ (M k x) = M k x)
        (hu : ∀ x, φ (U j x) = U j x) : ∀ k ∈ s, ∀ x, φ (N k x) = N k x := by
      intro k hk x
      have hj' := hm j (mem_insert_self _ _)
      have hk' := hm k (mem_insert_of_mem hk)
      simp only [N,q,p,map_sub,map_mul,map_div₀,dot_map φ hk' hu,dot_map φ hj' hu,hk',hj']
    have freshN : Fresh s N U := by
      intro k hk x
      obtain ⟨φ,hm,hu⟩ := h k (mem_insert_of_mem hk) x
      have ne : j ≠ k := fun e => hj (e.symm ▸ hk)
      exact ⟨φ,nfix φ hm (fun y => by simp [hu j (mem_insert_self _ _) y,ne]),
        fun l hl => hu l (mem_insert_of_mem hl)⟩
    obtain ⟨w,v,hw,hn,hfix⟩ := ih N freshN
    let c := dot (M j) w / p
    let z (x : X) := w x - c * U j x
    refine ⟨z, Function.update v j (-c), ?_, ?_, ?_⟩
    · intro x
      have e : (∑ k ∈ s, Function.update v j (-c) k * U k x) = ∑ k ∈ s, v k * U k x := by
        apply sum_congr rfl
        intro k hk
        rw [Function.update_of_ne (show k ≠ j from fun e => hj (e ▸ hk))]
      rw [sum_insert hj,Function.update_self,e]
      unfold z
      rw [hw]
      ring
    · intro k hk
      unfold z
      rw [dot_right]
      rcases mem_insert.mp hk with he | hk
      · subst k
        by_cases hp : p = 0
        · rw [pivot_zero h (mem_insert_self _ _) hp]
          change 0 - c * p = 0
          rw [hp,mul_zero,sub_zero]
        · exact sub_eq_zero.mpr (div_mul_cancel₀ _ hp).symm
      · have e := hn k hk
        unfold N at e
        rw [dot_left] at e
        rw [sub_eq_zero.mp e]
        unfold q c
        ring
    · intro φ ha hm hu x
      have hj' := hm j (mem_insert_self _ _)
      have hu' := hu j (mem_insert_self _ _)
      have hw' := hfix φ ha (nfix φ hm hu') (fun k hk => hu k (mem_insert_of_mem hk))
      simp only [z,c,p,map_sub,map_mul,map_div₀,dot_map φ hj' hw',dot_map φ hj' hu',hw',hu']

/-- The group at `i` consists of linear forms in slot `i`, with arbitrary
coefficients built from earlier slots. `stable` is the naturality of those
coefficient functions under a change of scalar variables. -/
theorem affine {k : ℕ} [Fintype J] (a : Fin k → X → K) (U : Fin k → J → X → K)
    (M : Fin k → (Fin k → X → K) → J → X → K)
    (τ : Fin k → J → X → K →+* K)
    (fixA : ∀ i j x t y, τ i j x (a t y) = a t y)
    (shift : ∀ i j x t l y, τ i j x (U t l y) =
      U t l y + if t = i ∧ l = j ∧ y = x then 1 else 0)
    (causal : ∀ i z w, (∀ t, t < i → z t = w t) → M i z = M i w)
    (stable : ∀ i j x t z l y, τ i j x (M t z l y) =
      M t (fun u b => τ i j x (z u b)) l y) :
    ∃ (z : Fin k → X → K) (v : Fin k → J → K),
      (∀ i x, z i x = a i x + ∑ j, v i j * U i j x) ∧
      ∀ i j, dot (M i z j) (z i) = 0 := by
  have partialSol (n : ℕ) (hn : n ≤ k) :
      ∃ (z : Fin k → X → K) (v : Fin k → J → K),
        (∀ i : Fin k, i.val < n → ∀ x, z i x = a i x + ∑ j, v i j * U i j x) ∧
        (∀ i : Fin k, i.val < n → ∀ j, dot (M i z j) (z i) = 0) ∧
        (∀ i : Fin k, n ≤ i.val → ∀ j x t y, τ i j x (z t y) = z t y) := by
    induction n with
    | zero => exact ⟨a,0,by simp,by simp,fun i _ => fixA i⟩
    | succ n ih =>
      let t : Fin k := ⟨n,hn⟩
      obtain ⟨z,v,hv,he,hfixed⟩ := ih (by omega)
      have fixM (i : Fin k) (hi : n ≤ i.val) (j : J) (x : X) :
          ∀ l ∈ (univ : Finset J), ∀ y, τ i j x (M t z l y) = M t z l y := by
        intro l _ y
        rw [stable]
        simp only [hfixed i hi j x]
      have fresh : Fresh univ (M t z) (U t) := by
        intro j _ x
        refine ⟨τ t j x,fixM t le_rfl j x,?_⟩
        intro l _ y
        simp only [shift, true_and]
      obtain ⟨w,c,hw,hsolve,hreg⟩ := linear univ (M t z) (U t) (a t) fresh
      let z' := Function.update z t w
      have prev (i : Fin k) (hi : i.val ≤ n) : M i z' = M i z := by
        apply causal
        intro b hb
        have ne : b ≠ t := by
          change b.val < i.val at hb
          exact fun e => by subst b; change n < i.val at hb; omega
        simp [z',ne]
      refine ⟨z',Function.update v t c,?_,?_,?_⟩
      · intro i hi x
        by_cases h : i = t
        · subst i; simpa [z'] using hw x
        · have hlt : i.val < n := by
            have ne : i.val ≠ n := fun e => h (Fin.ext e)
            omega
          simpa [z',h] using hv i hlt x
      · intro i hi j
        rw [prev i (by omega)]
        by_cases h : i = t
        · subst i; simpa [z'] using hsolve j (mem_univ _)
        · have hlt : i.val < n := by
            have ne : i.val ≠ n := fun e => h (Fin.ext e)
            omega
          simpa [z',h] using he i hlt j
      · intro i hi j x b y
        by_cases hb : b = t
        · subst b
          have hn' : t ≠ i := fun e => by
            have ht : t.val = n := rfl
            rw [e] at ht
            omega
          have fixU : ∀ l ∈ (univ : Finset J), ∀ u, τ i j x (U t l u) = U t l u := by
            intro l _ u
            simp [shift,hn']
          simpa [z'] using hreg (τ i j x) (fixA i j x t) (fixM i (by omega) j x) fixU y
        · simpa [z',hb] using hfixed i (by omega) j x b y
  obtain ⟨z,v,hz,he,_⟩ := partialSol k le_rfl
  exact ⟨z,v,fun i => hz i i.isLt,fun i => he i i.isLt⟩

end PartitionRank.Probe
end
