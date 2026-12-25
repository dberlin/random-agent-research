module

public import BandGeometry

@[expose] public section
noncomputable section
namespace SliceCore.Block.Band.Geometry
open Classical Finset TensorBasis

structure Threshold (k : ℕ) where
  a : ℝ
  b : ℝ
  c : ℝ
  simplex : 0 ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a + b + c ≤ 1
  small : b + c ≤ width k

def charge (L k : ℕ) (t : Threshold k) := retainedSites L (part k) t.a t.b t.c

theorem worst_exists (L k : ℕ) : ∃ t : Threshold k, ∀ u, charge L k u ≤ charge L k t := by
  let P n := ∃ t, charge L k t = n
  let N := savedSites L (part k) 0 0 0
  have bound (t) : charge L k t ≤ N := Nat.sub_le _ _
  let z : Threshold k := ⟨0,0,0,by norm_num,by simpa using width_nonneg k⟩
  obtain ⟨t,ht⟩ := Nat.findGreatest_spec (P := P) (bound z) ⟨z,rfl⟩
  refine ⟨t,fun u => ?_⟩
  rw [ht]
  exact le_of_not_gt fun lt => Nat.findGreatest_is_greatest lt (bound u) ⟨u,rfl⟩

/-- No single maximizer needs to serve two different portions. -/
def worst (L k : ℕ) := (worst_exists L k).choose

def rate (L k : ℕ) := charge L k (worst L k)

theorem rate_bound {L k : ℕ} (t : Threshold k) : charge L k t ≤ rate L k :=
  (worst_exists L k).choose_spec t

private theorem sort_rate {L k : ℕ} (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (tot : a+b+c ≤ 1) (small : min (a+b) (min (a+c) (b+c)) ≤ width k) :
    retainedSites L (part k) a b c ≤ rate L k := by
  have swap (x y z : ℝ) : retainedSites L (part k) x y z = retainedSites L (part k) y x z := by
    unfold retainedSites savedSites
    rw [omitted_card_swap L (part k) x y]
    omega
  have flip (x y z : ℝ) : retainedSites L (part k) x y z = retainedSites L (part k) x z y := by
    unfold retainedSites savedSites
    rw [omitted_card_swap L (part k) y z]
    omega
  have ordered (x y z : ℝ) (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
      (s : x+y+z ≤ 1) (w : y+z ≤ width k) : retainedSites L (part k) x y z ≤ rate L k :=
    rate_bound ⟨x,y,z,⟨hz,hzy,hyx,s⟩,w⟩
  simp only [min_le_iff] at small
  rcases le_total b a with h|h
  · rcases le_total c b with e|e
    · exact ordered a b c hc e h tot (by rcases small with t|t|t <;> linarith)
    rw [flip a b c]
    rcases le_total c a with f|f
    · exact ordered a c b hb e f (by linarith) (by rcases small with t|t|t <;> linarith)
    rw [swap a c b]
    exact ordered c a b hb h f (by linarith) (by rcases small with t|t|t <;> linarith)
  rw [swap a b c]
  rcases le_total c a with e|e
  · exact ordered b a c hc e h (by linarith) (by rcases small with t|t|t <;> linarith)
  rw [flip b a c]
  rcases le_total c b with f|f
  · exact ordered b c a ha e f (by linarith) (by rcases small with t|t|t <;> linarith)
  rw [swap b c a]
  exact ordered c b a ha h f (by linarith) (by rcases small with t|t|t <;> linarith)

def pair (a b c : ℕ) := min (a+b) (min (a+c) (b+c))

theorem raw_rate {a b c L k : ℕ} (hl : 0 < L) (sum : a+b+c ≤ L)
    (small : (pair a b c : ℝ) ≤ width k * L) :
    retainedSites L (part k) (a / (L : ℝ)) (b / (L : ℝ)) (c / (L : ℝ)) ≤ rate L k := by
  have pos : (0 : ℝ) < L := by exact_mod_cast hl
  apply sort_rate _ _ _ (by positivity) (by positivity) (by positivity)
  · rw [← add_div,← add_div,div_le_iff₀ pos,one_mul]
    exact_mod_cast sum
  unfold pair at small
  push_cast at small
  simpa only [min_le_iff,← add_div,div_le_iff₀ pos] using small

/-- Prices include the generator charge even on the padded empty columns of
rows zero and one, so that `tensor_portions` can be applied literally. -/
def priceAt (C q r k : ℕ) :=
  (if r ≤ 1 then (if k = 0 then (3*q)^3 else 0) else q * rate (side C q (r-1)) k) + 3*q^2

def price (C q : ℕ) (i : Index q) := priceAt C q i.1 i.2

private theorem sum_rate (L n : ℕ) : (∑ k ∈ range (n+2), rate L k) =
    retainedLayer L n (fun k => (worst L k).a) (fun k => (worst L k).b) (fun k => (worst L k).c) := by
  rw [Nat.add_comm n 2,sum_range_add,sum_range_succ,sum_range_one]
  simp_rw [show (fun i => rate L (2+i)) = (fun i => rate L (i+2)) by
    funext i; rw [Nat.add_comm 2]]
  rfl

private theorem row_price (C q j : ℕ) :
    (∑ k : Fin (2 * Nat.sqrt q + 2), (priceAt C q (j+2) k : ℝ)) =
    (q : ℝ) * retainedLayer (side C q (j+1)) (2 * Nat.sqrt q)
      (fun k => (worst (side C q (j+1)) k).a) (fun k => (worst (side C q (j+1)) k).b)
      (fun k => (worst (side C q (j+1)) k).c) + (2 + 2 * (Nat.sqrt q : ℝ)) * 3 * (q : ℝ)^2 := by
  simp only [priceAt,ite_eq_right (show ¬ j+2 ≤ 1 by omega),Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,sum_add_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  rw [show j+2-1 = j+1 by omega,Fin.sum_univ_eq_sum_range (fun i => (rate (side C q (j+1)) i : ℝ)),
    ← Nat.cast_sum,sum_rate]
  ring

private theorem first_rows {r : ℕ} (C q : ℕ) (hq : 0 < q) (hr : r ≤ 1) :
    (∑ k : Fin (2 * Nat.sqrt q + 2), (priceAt C q r k : ℝ)) ≤ 39 * (q : ℝ)^3 := by
  have h : (Nat.sqrt q : ℝ) ≤ q := by exact_mod_cast Nat.sqrt_le_self q
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [Fin.sum_univ_succ]
  simp [priceAt,hr]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (q : ℝ)),
    mul_le_mul_of_nonneg_right h1 (sq_nonneg (q : ℝ))]

theorem price_sum (C q : ℕ) (hq : 0 < q) :
    ((∑ i, price C q i : ℕ) : ℝ) ≤
      7193/24696 * √((C : ℝ)/27) * (q : ℝ)^3 * √q + 200 * (q : ℝ)^3 := by
  let L j := side C q (j+1)
  have h := lattice_positive_budget C q hq L (fun _ _ => positive_side hq (Nat.succ_pos _))
    (fun _ _ hl => side_edge (by unfold L at hl; omega))
    (fun j k => (worst (L j) k).a) (fun j k => (worst (L j) k).b) (fun j k => (worst (L j) k).c)
    (fun j _ k _ => (worst (L j) k).simplex) (fun j _ => (worst (L j) 1).small)
    (fun j _ k _ => (worst (L j) (k+2)).small)
  let R r := ∑ k : Fin (2 * Nat.sqrt q + 2), (priceAt C q r k : ℝ)
  have rows : (∑ i : Index q, (price C q i : ℝ)) = R 0 + (R 1 + ∑ j ∈ range (Nat.sqrt q), R (j+2)) := by
    rw [Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range (fun j => R (j+2))]
    change (∑ i : Fin (Nat.sqrt q + 2), R i) = _
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    rfl
  have h' : (∑ j ∈ range (Nat.sqrt q), R (j+2)) ≤
      7193/24696 * √((C : ℝ)/27) * (q : ℝ)^3 * √q + 122 * (q : ℝ)^3 := by
    unfold R
    simp_rw [row_price]
    exact h
  rw [Nat.cast_sum,rows]
  have e : R 0 ≤ 39 * (q : ℝ)^3 := first_rows C q hq (by decide)
  have f : R 1 ≤ 39 * (q : ℝ)^3 := first_rows C q hq (by decide)
  linarith only [h',e,f]

#check price_sum
#print axioms price_sum
#check raw_rate
#print axioms raw_rate
end SliceCore.Block.Band.Geometry
