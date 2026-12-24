module
public import WeightedGain
public import WeightedPlace
public import WeightedReflect

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset
open scoped Classical
variable {N k t l p u a c : ℕ} {J : Fin N → Type} [∀ i, Fintype (J i)]
  {f : Promise (Cube (Fin N))} {g : ∀ i, Promise (Cube (J i))} {b : Bool}

/-- The two complete layers as a promise, with the lower label specified. -/
def twoLayers (l a c : ℕ) (b : Bool) : Promise (Cube (Fin l)) := fun s =>
  if (sites s).card = a then some b else if (sites s).card = c then some (!b) else none

/-- Restrict a composition to full groups and a fixed legal suffix. -/
theorem grouped_degree [Nonempty (Fin t)] (e : Fin l × Fin t ↪ Fin N)
    (fit : l*t+u ≤ N) (pos : ∀ i, 0 < bdeg (g i))
    (lo : ∀ s, (sites s).card = (p-1)*t+u → f s = some b)
    (hi : ∀ s, (sites s).card = p*t+u → f s = some (!b)) :
    degree (blocks (fun i => (j : Fin t) × J (e (i,j))))
      (composition (twoLayers l (p-1) p b) (grouped e g)) ≤
      degree (blocks J) (composition f g) := by
  obtain ⟨B,size,away⟩ := filler e fit
  choose base legal using fun i => attain_of_bdeg_pos (pos i) (decide (i ∈ B))
  obtain ⟨q,dq,bq,mq⟩ := optimal (blocks J) (composition f g)
  apply minimum (p := fun x => q (placeBlocks e base x))
  refine ⟨place_degree e base dq, fun x => bq _, ?_⟩
  intro x w hw
  apply mq
  unfold composition at hw
  split at hw
  · rename_i h
    obtain ⟨z,hz,count⟩ := place_complete e g B away base legal x _ h.choose_spec
    rw [Spectral.complete_value f hz]
    unfold twoLayers at hw
    split at hw
    · rename_i low; exact (lo z (by rw [count,low,size])).trans hw
    · split at hw
      · rename_i high; exact (hi z (by rw [count,high,size])).trans hw
      · contradiction
  · contradiction

/-- Price of passing through agreement groups and the weighted adjacency bound. -/
def incidencePrice : ℝ := ((3*32768*3^12 : ℕ) : ℝ) * (192*3^12)

private theorem scaled_gain {I : Fin l → Type} [∀ i, Fintype (I i)]
    (q : ∀ i, Promise (Cube (I i))) (w : Fin l → ℝ) (hp : 0 < p) (b : Bool)
    (wp : ∀ i, 0 < w i)
    (cost : ∀ i, w i ≤ ((3*32768*3^12 : ℕ) : ℝ) * bdeg (q i))
    (x : Finset (Fin l) → ℝ) (hx : 0 < layerMass (p-1) x) {D : ℕ}
    {F : Fintype (Blocks I)}
    (cut : @degree _ _ _ F (blocks I) (composition (twoLayers l (p-1) p b) q) ≤ D) :
    gain w p x ≤ incidencePrice * D := by
  -- A concrete group can use decidable equality on a dependent sum, while
  -- the abstract adjacency theorem enumerates each block classically.
  rw [Subsingleton.elim F (inferInstance : Fintype (Blocks I))] at cut
  have lower := gain_le (f:=twoLayers l (p-1) p b) (g:=q)
    (Nat.cast_nonneg _) w wp cost hp b (fun z h => ite_eq_left h) (fun z h => by
      have ne : (sites z).card ≠ p-1 := by omega
      exact (ite_eq_right ne).trans (ite_eq_left h)) x hx
  rw [← mul_assoc] at lower
  have nn : 0 ≤ incidencePrice := by unfold incidencePrice; positivity
  exact lower.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cut) nn)

/-- Keep the arity of the group abstract when passing to the disjoint union:
the cube enumerations on dependent sums need not use the same equality test. -/
private theorem group_price {ι : Type} [Fintype ι] [Nonempty ι] {L : ι → Type}
    [∀ j, Fintype (L j)] (q : ∀ j, Promise (Cube (L j))) {m : ℕ}
    (bound : ∀ j, m ≤ bdeg (q j)) (F : Fintype (Cube (Sigma L))) :
    (m : ℝ) ≤ ((3*32768*3^12 : ℕ) : ℝ) *
      @degree _ _ _ F (ordinary (Sigma L)) (agreement q) := by
  rw [← Nat.cast_mul]
  apply Nat.cast_le.mpr
  have r := agreement_cost q bound
  rw [Subsingleton.elim F (inferInstance : Fintype (Cube (Sigma L)))]
  exact r

private theorem lower_half (ht : 0 < t) (half : 2*k+t ≤ N)
    (pos : ∀ i, 0 < bdeg (g i)) (order : Antitone (fun i => bdeg (g i)))
    (lo : ∀ s, (sites s).card = k → f s = some b)
    (hi : ∀ s, (sites s).card = k+t → f s = some (!b))
    (M : ℝ) (cap : ∀ i, (bdeg (g i) : ℝ) ≤ M) :
    gauge (fun i => (bdeg (g i) : ℝ)) (k+t) ≤
      (t : ℝ) * (M + 4 * incidencePrice * degree (blocks J) (composition f g)) := by
  let v := fun i => (bdeg (g i) : ℝ)
  have vp (i) : 0 < v i := Nat.cast_pos.mpr (pos i)
  have vo : Antitone v := fun _ _ h => Nat.cast_le.mpr (order h)
  obtain ⟨s,m,r,G,x,_,fit,hlo,hhi,hx,bound⟩ := pair_witness k t N ht half v vp vo
  have : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  have cut := grouped_degree (f:=f) (b:=b) (p:=s) G.place fit pos
    (by rw [← hlo]; exact lo) (by rw [← hhi]; exact hi)
  have lower := scaled_gain (I:=fun i => (j : Fin t) × J (G.place (i,j)))
    (grouped G.place g) (v ∘ G.endpoint) G.level b (fun i => vp (G.endpoint i))
    (fun i => group_price (fun j : Fin t => g (G.place (i,j)))
      (m:=bdeg (g (G.endpoint i))) (fun j => order (G.place_le i j)) _) x hx cut
  have first : v ⟨0,G.nonempty⟩ ≤ M := cap ⟨0,G.nonempty⟩
  have rest := mul_le_mul_of_nonneg_left lower (by norm_num : (0:ℝ) ≤ 4)
  rw [← mul_assoc] at rest
  exact bound.trans (mul_le_mul_of_nonneg_left (add_le_add first rest) (Nat.cast_nonneg t))

/-- Both orientations, without divisibility or a uniform block-size hypothesis. -/
theorem gap_bound (hac : a < c) (hc : c ≤ N)
    (pos : ∀ i, 0 < bdeg (g i)) (order : Antitone (fun i => bdeg (g i)))
    (lo : ∀ s, (sites s).card = a → f s = some b)
    (hi : ∀ s, (sites s).card = c → f s = some (!b))
    (M : ℝ) (cap : ∀ i, (bdeg (g i) : ℝ) ≤ M) :
    gauge (fun i => (bdeg (g i) : ℝ)) (min c (N-a)) ≤
      ((c-a : ℕ) : ℝ) * (M + 4 * incidencePrice * degree (blocks J) (composition f g)) := by
  by_cases h : a+c ≤ N
  · have e : a+(c-a) = c := by omega
    have u := lower_half (k:=a) (t:=c-a) (by omega) (by omega) pos order lo
      (by rw [e]; exact hi) M cap
    rw [min_eq_left (by omega : c ≤ N-a)]
    rwa [e] at u
  · obtain ⟨F,G,d,same,eq,L,H⟩ := reflect_layers f g hac hc lo hi
    have e : N-c+(c-a) = N-a := by omega
    have u := lower_half (k:=N-c) (t:=c-a) (g:=G) (by omega) (by omega)
      (by simp only [same]; exact pos) (by simp only [same]; exact order) L
      (by rw [e]; exact H) M (by simp only [same]; exact cap)
    rw [min_eq_right (by omega : N-a ≤ c)]
    simpa only [e, same, eq] using u

#check grouped_degree
#print axioms grouped_degree
#check gap_bound
#print axioms gap_bound
end PartialComposition.Weighted
