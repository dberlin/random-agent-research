import PrefixTree

/-! Theorem 7. A fresh prefix is selected at each node. Both subtrees retain
every nonlight label, even when the prefix test is off-promise. -/
namespace IntersectionProtocol.Layer
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
variable {Q : Finset (Finset α)} {r : Finset α → Finset α} {g h H : ℕ}

theorem Loads.phase (hc : Loads Q r g h H) (k L c : ℕ) (hg : Fintype.card α = 2*k+g)
    (many : 2 ≤ Q.card) (size : Q.card ≤ 2^L)
    (next : ∀ R ⊆ Q, 4*R.card ≤ 3*Q.card → Can c (inputs k R) (fun x y => x ∩ y)) :
    Can (c+prefixBits H L) (inputs k Q) (fun x y => x ∩ y) := by
  obtain ⟨A, ha, hmany, pos⟩ := hc.choose
  obtain ⟨I, hi, half, S, hs, hp, lo, out⟩ := cut A (by omega)
  have sub := hi.trans ha
  have nn (R) (hR : R ∈ I) := hc.nonempty R (sub hR) (hp.trans_le (lo R hR))
  obtain ⟨t, ht, he⟩ := prefix_tree A I (uniform r) k g S.card H L hg
    ((card_le_card sub).trans size) lo out (fun R _ => uniform_nn r R)
    (fun R hR => by rw [uniform_mass r R univ (subset_univ _)]; simp [nn R hR])
    (fun R hR => by rw [uniform_mass r R R (hc.sub R (sub hR))]; simp [nn R hR])
    (fun Z hz => pos Z hz I sub) (hc.negative I sub S.card hp lo)
  have step (x y) (hd : inputs k Q x y) : x ∩ y ∈ shield Q A I (t.eval x y) ∧
      4*(shield Q A I (t.eval x y)).card ≤ 3*Q.card := by
    refine shield_step Q A I _ _ hd.2.2 many ha hi hmany half ?_
    intro hZ
    rw [he x y ⟨hd.1, hd.2.1, hZ⟩, decide_eq_true_eq]
  refine Can.follow t _ ht ?_
  intro b
  by_cases used : ∃ x y, inputs k Q x y ∧ t.eval x y = b
  · obtain ⟨x, y, hd, rfl⟩ := used
    refine (next _ sdiff_subset (step x y hd).2).mono le_rfl ?_
    intro u v h
    exact ⟨h.1.1, h.1.2.1, h.2 ▸ (step u v h.1).1⟩
  · exact Can.constant ∅ fun x y h => absurd ⟨x, y, h⟩ used

def recoveryBits (H L : ℕ) := 3*(L+1)*prefixBits H L

/-- General load theorem. The cost is quadratic in `H` and `L+1`, as seen by
expanding the finite alphabet sizes in `prefixBits`. -/
theorem Loads.recover (hc : Loads Q r g h H) (k : ℕ) (hg : Fintype.card α = 2*k+g) :
    ∃ t : Tree (Finset α) (Finset α) (Finset α), t.depth ≤ recoveryBits H (Nat.clog 2 Q.card) ∧
      ∀ x y, x.card = k → y.card = k → x ∩ y ∈ Q → t.eval x y = x ∩ y := by
  let L := Nat.clog 2 Q.card
  have size : Q.card ≤ 2^L := Nat.le_pow_clog one_lt_two _
  have run (n : ℕ) (R : Finset (Finset α)) (sub : R ⊆ Q) (bd : R.card * 3^n < 4^n) :
      Can (n * prefixBits H L) (inputs k R) (fun x y => x ∩ y) := by
    induction n generalizing R with
    | zero =>
      simp only [pow_zero, mul_one] at bd
      exact Can.constant ∅ fun _ _ h => absurd (card_pos.mpr ⟨_, h.2.2⟩) (by omega)
    | succ n ih =>
      by_cases hm : 2 ≤ R.card
      case neg =>
        rcases R.eq_empty_or_nonempty with rfl | ⟨S, hs⟩
        · exact Can.constant ∅ fun _ _ h => absurd h.2.2 (notMem_empty _)
        · exact Can.constant S fun _ _ h => card_le_one.mp (by omega : R.card ≤ 1) _ hs _ h.2.2
      rw [Nat.succ_mul]
      refine (hc.mono sub).phase k L _ hg hm ((card_le_card sub).trans size) ?_
      intro U hu shrink
      refine ih U (hu.trans sub) ?_
      have h := Nat.mul_le_mul_right (3^n) shrink
      rw [pow_succ, pow_succ, ← mul_assoc] at bd
      rw [show 3*R.card*3^n = R.card*3^n*3 by ring, mul_assoc] at h
      omega
  have bound : Q.card * 3^(3*(L+1)) < 4^(3*(L+1)) := by
    calc _ ≤ 2^(L+1) * 3^(3*(L+1)) := Nat.mul_le_mul_right _
              (size.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      _ = (2 * 3^3)^(L+1) := by rw [mul_pow, pow_mul]
      _ < (4^3)^(L+1) := Nat.pow_lt_pow_left (by norm_num) (by omega)
      _ = _ := (pow_mul ..).symm
  obtain ⟨t, ht, he⟩ := run _ Q subset_rfl bound
  exact ⟨t, ht, fun x y hx hy hz => he x y ⟨hx, hy, hz⟩⟩

/-- Theorem 7, arbitrary nonempty sizes at the middle layer. -/
theorem recovery_protocol (P : Finset (Finset α)) (k g h : ℕ) (hg : Fintype.card α = 2*k+g)
    (hh : 0 < h) (freq : ∀ x, (P.filter (x ∈ ·)).card ≤ h)
    (large : ∀ S ∈ P, 0 < S.card → g ≤ S.card) :
    ∃ t : Tree (Finset α) (Finset α) (Finset α), t.depth ≤ recoveryBits h (Nat.clog 2 P.card) ∧
      ∀ x y, x.card = k → y.card = k → x ∩ y ∈ P → t.eval x y = x ∩ y := by
  have hload : Loads P id g h h := by
    refine ⟨hh, le_rfl, fun _ _ => subset_rfl, fun x _ => freq x, ?_⟩
    intro S hs hp
    simpa only [id_eq, mul_add, two_mul, add_mul] using
      Nat.mul_le_mul_left h (Nat.add_le_add_right (large S hs hp) S.card)
  exact hload.recover k hg

/-- With minimum positive size `s`, the load parameter is at most `h(1+g/s)`;
here division in the explicit bit bound rounds down. -/
theorem recovery_gap (P : Finset (Finset α)) (k g h s : ℕ) (hg : Fintype.card α = 2*k+g)
    (hh : 0 < h) (hs : 0 < s) (freq : ∀ x, (P.filter (x ∈ ·)).card ≤ h)
    (large : ∀ S ∈ P, 0 < S.card → s ≤ S.card) :
    ∃ t : Tree (Finset α) (Finset α) (Finset α),
      t.depth ≤ recoveryBits (h*(1+g/s)) (Nat.clog 2 P.card) ∧
      ∀ x y, x.card = k → y.card = k → x ∩ y ∈ P → t.eval x y = x ∩ y := by
  have hload : Loads P id g h (h*(1+g/s)) := by
    refine ⟨hh, Nat.le_mul_of_pos_right _ (Nat.add_pos_left Nat.one_pos _), fun _ _ => subset_rfl, fun x _ => freq x, ?_⟩
    intro S hS hp
    have hi : g ≤ (1+g/s)*S.card := by
      have m := Nat.mod_lt g hs
      have e := Nat.mod_add_div g s
      refine le_trans ?_ (Nat.mul_le_mul_left _ (large S hS hp))
      rw [add_mul, one_mul, mul_comm (g/s)]
      omega
    have hj : S.card ≤ (1+g/s)*S.card := Nat.le_mul_of_pos_left _ (Nat.add_pos_left Nat.one_pos _)
    calc _ ≤ h * ((1+g/s)*S.card + (1+g/s)*S.card) := Nat.mul_le_mul_left _ (Nat.add_le_add hi hj)
      _ = 2 * (h*(1+g/s)) * (id S).card := by simp only [id_eq]; ring
  exact hload.recover k hg
end IntersectionProtocol.Layer
