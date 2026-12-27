module

public import Family
public import AC0Circuit

@[expose] public section

/-!
The two families have constant-depth AND/OR circuits with linearly many wires.

At scale `k` the counting trees have fan-in `b = 2^e` with `2k < b² ≤ 8k`, height `8` and
counters of `8e + 1` bits.
-/

namespace VectorScores

/-- Half the bit length of `2k`, rounded up. -/
def eP (k : ℕ) : ℕ := (Nat.size (2 * k) + 1) / 2

/-- The fan-in of the counting trees. -/
def bP (k : ℕ) : ℕ := 2 ^ eP k

/-- The width of the counters. -/
def wdP (k : ℕ) : ℕ := 8 * eP k + 1

instance (k : ℕ) : NeZero (bP k) := ⟨by unfold bP; positivity⟩

instance (k : ℕ) : NeZero (wdP k) := ⟨by unfold wdP; omega⟩

theorem two_mul_lt_bP_sq (k : ℕ) : 2 * k < bP k * bP k := by
  unfold bP
  rw [← pow_add]
  calc 2 * k < 2 ^ Nat.size (2 * k) := Nat.lt_size_self _
    _ ≤ 2 ^ (eP k + eP k) := Nat.pow_le_pow_right (by norm_num) (by unfold eP; omega)

theorem bP_sq_le {k : ℕ} (hk : 1 ≤ k) : 2 ^ eP k * 2 ^ eP k ≤ 8 * k := by
  have hs : 0 < Nat.size (2 * k) := Nat.size_pos.2 (by omega)
  have h1 : 2 ^ (Nat.size (2 * k) - 1) ≤ 2 * k := Nat.lt_size.1 (by omega)
  rw [← pow_add]
  calc 2 ^ (eP k + eP k) ≤ 2 ^ ((Nat.size (2 * k) - 1) + 2) :=
        Nat.pow_le_pow_right (by norm_num) (by unfold eP; omega)
    _ = 2 ^ (Nat.size (2 * k) - 1) * 4 := by rw [pow_add]; norm_num
    _ ≤ 8 * k := by omega

theorem le_bP_pow {k : ℕ} : 16 * k ^ 4 ≤ bP k ^ 8 := by
  calc 16 * k ^ 4 = (2 * k) ^ 4 := by ring
    _ ≤ (bP k * bP k) ^ 4 := Nat.pow_le_pow_left (le_of_lt (two_mul_lt_bP_sq k)) 4
    _ = bP k ^ 8 := by ring

theorem bP_pow_lt (k : ℕ) : bP k ^ 8 < 2 ^ wdP k := by
  unfold bP wdP
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem linear_le_two_pow {e : ℕ} (he : 9 ≤ e) : 32 * e + 8 ≤ 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e _ ih =>
    rw [pow_succ]
    omega

/-- The constant bounding the exponent of the tree cost at small scales. -/
def E8 : ℕ := 16777

theorem expo_le {k : ℕ} (hk : 1 ≤ k) :
    eP k * 8 + wdP k + wdP k * 2 ^ eP k + eP k ≤ E8 + (k + k) := by
  have hF := bP_sq_le hk
  unfold wdP E8
  generalize eP k = e at hF ⊢
  by_cases he : e ≤ 8
  · have hX : 2 ^ e ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) he
    have h1 : (8 * e + 1) * 2 ^ e ≤ 65 * 2 ^ 8 := Nat.mul_le_mul (by omega) hX
    omega
  · have hX : 32 * e + 8 ≤ 2 ^ e := linear_le_two_pow (by omega)
    have h4 : 4 * (17 * e + 1) + 4 * ((8 * e + 1) * 2 ^ e) ≤ 8 * k := by
      calc 4 * (17 * e + 1) + 4 * ((8 * e + 1) * 2 ^ e)
          = 4 * (17 * e + 1) + (32 * e + 4) * 2 ^ e := by ring
        _ ≤ 4 * 2 ^ e + (32 * e + 4) * 2 ^ e := Nat.add_le_add_right (by omega) _
        _ = (32 * e + 8) * 2 ^ e := by ring
        _ ≤ 2 ^ e * 2 ^ e := Nat.mul_le_mul_right _ hX
        _ ≤ 8 * k := hF
    omega

theorem pow_eight_le (k : ℕ) : k ^ 8 ≤ 8 ^ 8 * 2 ^ k := by
  have hj : k / 8 < 2 ^ (k / 8) := Nat.lt_two_pow_self
  have hk8 : k ≤ 8 * 2 ^ (k / 8) := by omega
  calc k ^ 8 ≤ (8 * 2 ^ (k / 8)) ^ 8 := Nat.pow_le_pow_left hk8 8
    _ = 8 ^ 8 * 2 ^ (k / 8 * 8) := by rw [mul_pow, ← pow_mul]
    _ ≤ 8 ^ 8 * 2 ^ k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self k 8))

/-- The wire constant. -/
def C0 : ℕ := 3 + 656 * 8 ^ 8 + 56 * 2 ^ E8

theorem wireBound_le {k m : ℕ} (hk : 4 ≤ k) (hm : m ≤ 16 * k ^ 4) :
    wireBound k m (bP k) 8 (wdP k) ≤ C0 * (2 ^ k * 2 ^ k) := by
  have hk1 : 1 ≤ k := by omega
  have hQ : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hk8 := pow_eight_le k
  have hm2 : m ≤ 16 * (8 ^ 8 * 2 ^ k) :=
    hm.trans (Nat.mul_le_mul_left 16
      ((Nat.pow_le_pow_right hk1 (by norm_num : 4 ≤ 8)).trans hk8))
  have hm3 : m ≤ 16 * (8 ^ 8 * (2 ^ k * 2 ^ k)) :=
    hm2.trans (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hQ)))
  have hmk : m * (k + 1) ≤ 32 * (8 ^ 8 * 2 ^ k) := by
    calc m * (k + 1) ≤ (16 * k ^ 4) * (2 * k) := Nat.mul_le_mul hm (by omega)
      _ = 32 * k ^ 5 := by ring
      _ ≤ 32 * k ^ 8 := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right hk1 (by norm_num))
      _ ≤ 32 * (8 ^ 8 * 2 ^ k) := Nat.mul_le_mul_left 32 hk8
  have h3 : 3 * (m * 2 ^ k) * (k + 1) ≤ 96 * (8 ^ 8 * (2 ^ k * 2 ^ k)) := by
    calc 3 * (m * 2 ^ k) * (k + 1) = 3 * (m * (k + 1)) * 2 ^ k := by ring
      _ ≤ 3 * (32 * (8 ^ 8 * 2 ^ k)) * 2 ^ k := by gcongr
      _ = 96 * (8 ^ 8 * (2 ^ k * 2 ^ k)) := by ring
  have h4 : 3 * m * 2 ^ k ≤ 48 * (8 ^ 8 * (2 ^ k * 2 ^ k)) := by
    calc 3 * m * 2 ^ k ≤ 3 * (16 * (8 ^ 8 * 2 ^ k)) * 2 ^ k := by gcongr
      _ = 48 * (8 ^ 8 * (2 ^ k * 2 ^ k)) := by ring
  have h5 : m * 2 ^ 3 * 3 ≤ 384 * (8 ^ 8 * (2 ^ k * 2 ^ k)) := by omega
  have h6 : m * 2 ^ 3 ≤ 128 * (8 ^ 8 * (2 ^ k * 2 ^ k)) := by omega
  -- the trees
  have hb : 1 ≤ bP k := Nat.pos_of_ne_zero (NeZero.ne _)
  have hA : 1 ≤ bP k ^ 8 := Nat.one_le_pow _ _ hb
  have hW0 : 1 ≤ 2 ^ wdP k := Nat.one_le_two_pow
  have hwW : wdP k + 1 ≤ 2 ^ wdP k := Nat.lt_two_pow_self
  have hwW' : wdP k ≤ 2 ^ wdP k := by omega
  have hWB : 2 ^ wdP k ≤ (2 ^ wdP k) ^ bP k := by
    calc 2 ^ wdP k = (2 ^ wdP k) ^ 1 := (pow_one _).symm
      _ ≤ (2 ^ wdP k) ^ bP k := Nat.pow_le_pow_right hW0 hb
  have hB : 1 ≤ (2 ^ wdP k) ^ bP k := hW0.trans hWB
  have hZ : bP k ^ 8 * 2 ^ wdP k * (2 ^ wdP k) ^ bP k * bP k ≤ 2 ^ E8 * (2 ^ k * 2 ^ k) := by
    have : bP k ^ 8 * 2 ^ wdP k * (2 ^ wdP k) ^ bP k * bP k =
        2 ^ (eP k * 8 + wdP k + wdP k * 2 ^ eP k + eP k) := by
      unfold bP
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    rw [this, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (expo_le hk1)
  unfold wireBound
  generalize bP k ^ 8 = A at hA hZ ⊢
  generalize (2 ^ wdP k) ^ bP k = B at hWB hB hZ ⊢
  generalize 2 ^ wdP k = W at hW0 hwW hwW' hWB hZ ⊢
  generalize bP k = b at hb hZ ⊢
  generalize wdP k = wd at hwW hwW' ⊢
  have h7 : 2 * ((8 + 1) * (A * wd)) * (B + 1) ≤ 36 * (A * W * B * b) := by
    calc 2 * ((8 + 1) * (A * wd)) * (B + 1) ≤ 2 * ((8 + 1) * (A * W)) * (B + B) := by gcongr
      _ = 36 * (A * W * B * 1) := by ring
      _ ≤ 36 * (A * W * B * b) := by gcongr
  have h8 : 2 * (8 * (A * B)) * (b * wd) ≤ 16 * (A * W * B * b) := by
    calc 2 * (8 * (A * B)) * (b * wd) ≤ 2 * (8 * (A * B)) * (b * W) := by gcongr
      _ = 16 * (A * W * B * b) := by ring
  have h9 : 2 * W * (wd + 1) ≤ 2 * (A * W * B * b) := by
    calc 2 * W * (wd + 1) ≤ 2 * W * B := Nat.mul_le_mul_left _ (hwW.trans hWB)
      _ = 2 * (1 * W * B * 1) := by ring
      _ ≤ 2 * (A * W * B * b) := by gcongr
  have h10 : 2 * W ≤ 2 * (A * W * B * b) := by
    calc 2 * W = 2 * (1 * W * 1 * 1) := by ring
      _ ≤ 2 * (A * W * B * b) := by gcongr
  calc _ ≤ 2 ^ k * 2 ^ k * 2 + (2 ^ k * 2 ^ k + (96 * (8 ^ 8 * (2 ^ k * 2 ^ k)) +
        (48 * (8 ^ 8 * (2 ^ k * 2 ^ k)) + (384 * (8 ^ 8 * (2 ^ k * 2 ^ k)) +
        (128 * (8 ^ 8 * (2 ^ k * 2 ^ k)) + (36 * (A * W * B * b) + (16 * (A * W * B * b) +
        (2 * (A * W * B * b) + 2 * (A * W * B * b))))))))) :=
      add_le_add le_rfl (add_le_add le_rfl (add_le_add h3 (add_le_add h4 (add_le_add h5
        (add_le_add h6 (add_le_add h7 (add_le_add h8 (add_le_add h9 h10))))))))
    _ = 3 * (2 ^ k * 2 ^ k) + 656 * (8 ^ 8 * (2 ^ k * 2 ^ k)) + 56 * (A * W * B * b) := by ring
    _ ≤ 3 * (2 ^ k * 2 ^ k) + 656 * (8 ^ 8 * (2 ^ k * 2 ^ k)) +
        56 * (2 ^ E8 * (2 ^ k * 2 ^ k)) := by gcongr
    _ = C0 * (2 ^ k * 2 ^ k) := by unfold C0; ring

/-- The circuit at one scale: depth below `25`, at most `C0 · 4^k` wires. -/
theorem scale_circuit {k m' L : ℕ} (hk : 4 ≤ k) (hm : 16 * m' ≤ 16 * k ^ 4)
    (hL : L ≤ 16 * k ^ 4) :
    ∃ (γ : Type) (_ : Fintype γ) (_ : DecidableEq γ) (c : ACircuit (Var k (16 * m') L) γ)
      (out : γ), (∀ g, c.level g < 25) ∧ c.wires ≤ C0 * (2 ^ k * 2 ^ k) ∧
        ∀ x, c.eval x out = fam k m' L x :=
  ⟨Gate k (16 * m') (bP k) 8 (wdP k), inferInstance, inferInstance,
    circ k (16 * m') L m' (bP k) 8 (wdP k), gOut, fun g => circ_level_lt g,
    (circ_wires _ _ _ _ _ _ _).trans (wireBound_le hk hm),
    fun x => circ_correct x (hm.trans le_bP_pow) (hL.trans le_bP_pow) (bP_pow_lt k)⟩

/-- A single OR gate without inputs: the constant `false`. -/
def falseCircuit (V : Type) : ACircuit V Unit where
  isOr := fun _ => true
  ins := fun _ => ∅
  level := fun _ => 0
  wf := by
    intro g p hp
    simp at hp

theorem falseCircuit_eval {V : Type} (x : V → Bool) : (falseCircuit V).eval x () = false := by
  rw [ACircuit.eval_eq]
  simp [falseCircuit]

theorem Spec.ac0 (S : Spec) (hw : ∀ k, 4 ≤ k → 16 * S.words k ≤ 16 * k ^ 4)
    (ha : ∀ k, 4 ≤ k → S.aux k ≤ 16 * k ^ 4) :
    ∃ C dep : ℕ, ∀ N : ℕ, ∃ (γ : Type) (_ : Fintype γ) (c : ACircuit (Fin N) γ) (out : γ),
      (∀ g, c.level g < dep) ∧ c.wires ≤ C * N ∧ ∀ x, c.eval x out = S.famN N x := by
  refine ⟨C0, 25, fun N => ?_⟩
  by_cases h : 4 ≤ S.scale N ∧ S.len (S.scale N) ≤ N
  · obtain ⟨γ, _, _, c, out, h1, h2, h3⟩ :=
      scale_circuit h.1 (hw _ h.1) (ha _ h.1)
    have hlen : 2 ^ S.scale N * 2 ^ S.scale N ≤ S.len (S.scale N) := by
      unfold Spec.len varCount
      omega
    refine ⟨γ, inferInstance, c.map (fun v => Fin.castLE h.2 (varEquiv _ _ _ v)), out, h1,
      (c.map_wires _).trans (h2.trans (Nat.mul_le_mul_left _ (hlen.trans h.2))), fun x => ?_⟩
    rw [ACircuit.map_eval, h3]
    simp [Spec.famN, h]
  · refine ⟨Unit, inferInstance, falseCircuit (Fin N), (), fun _ => by simp [falseCircuit],
      by simp [ACircuit.wires, falseCircuit], fun x => ?_⟩
    rw [falseCircuit_eval]
    simp [Spec.famN, h]

/-- The first family has constant-depth circuits with linearly many wires. -/
theorem spec1_ac0 : ∃ C dep : ℕ, ∀ N : ℕ, ∃ (γ : Type) (_ : Fintype γ)
    (c : ACircuit (Fin N) γ) (out : γ),
    (∀ g, c.level g < dep) ∧ c.wires ≤ C * N ∧ ∀ x, c.eval x out = spec1.famN N x := by
  refine spec1.ac0 (fun k hk => ?_) (fun k hk => ?_)
  · show 16 * (2 * k ^ 2) ≤ 16 * k ^ 4
    nlinarith [Nat.pow_le_pow_left hk 2, Nat.zero_le (k ^ 2)]
  · show 8 * k ^ 3 ≤ 16 * k ^ 4
    nlinarith [Nat.zero_le (k ^ 3)]

/-- The second family has constant-depth circuits with linearly many wires. -/
theorem spec2_ac0 : ∃ C dep : ℕ, ∀ N : ℕ, ∃ (γ : Type) (_ : Fintype γ)
    (c : ACircuit (Fin N) γ) (out : γ),
    (∀ g, c.level g < dep) ∧ c.wires ≤ C * N ∧ ∀ x, c.eval x out = spec2.famN N x := by
  refine spec2.ac0 (fun k hk => ?_) (fun k hk => ?_)
  · show 16 * (4 * k ^ 3) ≤ 16 * k ^ 4
    nlinarith [Nat.zero_le (k ^ 3)]
  · exact Nat.zero_le _

end VectorScores

