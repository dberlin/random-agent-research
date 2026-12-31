module

public import QueryPrice
public import QueryApproximation
public import QueryConjunctions

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum
open Finset Samples Comparison
open scoped Classical

/-- Finite inequalities for selecting the supports, binary tests and
    target labels. None involve a query protocol or a promised input. -/
structure Parameters (N k M L a : ℕ) where
  t : ℕ
  r : ℕ
  b : ℕ
  B : ℕ
  positive : 0 < M
  horizon : 0 < L
  room : 2*k ≤ N
  slots : t ≤ k
  ratio : k ≤ 16*t
  short : 2^64*L ≤ N
  rows : b ≤ M
  budget : L^2*b ≤ M
  saving : 2^N*M^b < ((2^32)^t)^b
  fit : 128*r ≤ k
  aligned : 4 ∣ k
  distance : 2*(t+1) < k/4
  alphabet : 2^r = 4096*M
  floor : 0 < B
  cap : B ≤ 2*M
  large : 2*2^N ≤ B.factorial
  degree : B ≤ a^2

variable {N k M L a : ℕ}

private lemma toSpread {I J : Type} [Fintype J] [d : DecidableEq I] {t : ℕ}
    (U : J → Finset I) (h : ∀ s : Finset I, s.card ≤ L →
      L^2 * #{j | t ≤ (s ∩ U j).card} ≤ Fintype.card J) : Spread U L t := by
  have hd : d = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  rw [hd] at h
  exact h

private def hits {P A : Type} [Fintype P] (q u : P → A) := #{i | q i = u i}

private lemma mass_bound {m : ℕ} (pos : 0 < m) {x : ℝ}
    (h : 39/40 * (m:ℝ) ≤ (↑(4096*m : ℕ):ℝ) * x) : 1/8192 ≤ x := by
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by exact_mod_cast pos)
  linarith only [h,Nat.cast_nonneg (α:=ℝ) m]

/-- Keep the input and syndrome alphabets abstract while applying the
    uniform laws. This uses exactly the cube enumerations in event_price. -/
private lemma joint {I J K R : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype R]
    [Nonempty J] {t B : ℕ} {H : K → R → Bool} {e : J → (K ↪ I)}
    (dist : Distance H) (wide : 2*(t+1) < Fintype.card K / 4) (pos : 0 < L)
    (spread : Spread (fun j => univ.map (e j)) L t)
    (alphabet : 2^Fintype.card R = 4096*Fintype.card J)
    (floor : 0 < B) (cap : B ≤ 2*Fintype.card J)
    (large : 2*2^Fintype.card I ≤ B.factorial) (fit : B ≤ a^2) :
    ∃ q : Bool × J → Cube R, (∀ x, hits q (tests H e x) < B) ∧
      (∀ b, 1/8192 ≤ ∑ x, if result (tests H e) q x = some b then fair x else 0) ∧
      L ≤ 15*(queries (result (tests H e) q)+1)*2 ∧
      bdeg (result (tests H e) q) ≤ a*Fintype.card K := by
  have c : Fintype.card (Cube R) = 4096*Fintype.card J := by
    simpa only [Cube,Fintype.card_fun,Fintype.card_bool] using alphabet
  have size : 2048 * Fintype.card (Bool × J) ≤ Fintype.card (Cube R) := by
    rw [c,Fintype.card_prod,Fintype.card_bool]
    omega
  have hb : B ≤ Fintype.card (Bool × J) := by
    simpa only [Fintype.card_prod,Fintype.card_bool] using cap
  have many : 2 * Fintype.card (Cube I) ≤ B.factorial := by
    simpa only [Cube,Fintype.card_fun,Fintype.card_bool] using large
  have nn (x : Cube I) : 0 ≤ fair x := by unfold fair; positivity
  obtain ⟨q,low,small⟩ := labels (tests H e) nn (fair_total I) size hb many
  refine ⟨q,low,?_,event_price dist wide pos spread small,?_⟩
  · intro b
    have h := Samples.density nn (normalized (e:=e) dist (by omega) q) small b
    rw [c] at h
    exact mass_bound Fintype.card_pos h
  · exact Amplifier.approximate floor fit (Amplifier.count_degree e (syndrome H) q) low

private lemma reindex {X : Type} {d d' : Fintype X} (f : X → ℝ)
    (h : 1/8192 ≤ ∑ x ∈ @Finset.univ X d, f x) : 1/8192 ≤ ∑ x ∈ @Finset.univ X d', f x := by
  rwa [Subsingleton.elim d' d]

private lemma witnesses (p : Parameters N k M L a) :
    ∃ (H : Fin k → Fin p.r → Bool) (e : Fin M → (Fin k ↪ Fin N)) (q : Bool × Fin M → Cube (Fin p.r)),
      Distance H ∧ Spread (fun j => univ.map (e j)) L p.t ∧
      (∀ x, #{j | q j = tests H e x j} < p.B) ∧
      (∀ b, 1/8192 ≤ ∑ x, if result (tests H e) q x = some b then fair x else 0) ∧
      L ≤ 15*(queries (result (tests H e) q)+1)*2 ∧ bdeg (result (tests H e) q) ≤ a*k := by
  let _ : NeZero M := NeZero.of_pos p.positive
  obtain ⟨H,dist⟩ := choose_matrix k p.r p.fit p.aligned (by have := p.distance; omega)
  obtain ⟨e,h⟩ := supports p.room p.slots p.ratio p.short p.rows p.budget p.saving
  have hs : Spread (fun j => univ.map (e j)) L p.t := by
    apply toSpread
    rw [Fintype.card_fin]
    exact h
  have wide : 2*(p.t+1) < Fintype.card (Fin k)/4 := by simpa only [Fintype.card_fin] using p.distance
  obtain ⟨q,low,mass,price,cheap⟩ := joint (e:=e) dist wide p.horizon hs
    (by simpa only [Fintype.card_fin] using p.alphabet) p.floor
    (by simpa only [Fintype.card_fin] using p.cap)
    (by simpa only [Fintype.card_fin] using p.large) p.degree
  rw [Fintype.card_fin] at cheap
  refine ⟨H,e,q,dist,hs,?_,?_,price,cheap⟩
  · intro x
    refine lt_of_le_of_lt (card_le_card ?_) (low x)
    intro j hj
    have matched := (mem_filter.mp hj).2
    let _ : DecidableEq (Cube (Fin p.r)) := fun x y => Classical.propDecidable (x = y)
    exact mem_filter.mpr ⟨mem_univ _,matched⟩
  · intro b
    exact reindex (fun x => if result (tests H e) q x = some b then fair x else 0) (mass b)

private lemma pack_terms {A : Type} (g : Cube (Fin k) → A) (q : Bool × Fin M → A)
    (e : Fin M → (Fin k ↪ Fin N)) :
    ∃ (T : Type) (_ : Fintype T) (D : ListWitness (Fin N) k T),
      D.describes (result (fun x p => g (x ∘ e p.2)) q) ∧ Fintype.card T ≤ 2*M*2^k := by
  refine ⟨term g q,inferInstance,expand g q e,expansion _ _ _,?_⟩
  simpa only [Fintype.card_fin] using term_count g q

/-- The unscaled finite conclusion, using the established machine model
    and its all-input-error minimum. Each color separately has positive
    uniform density; undefined words still enter the global polynomial bound. -/
theorem finite_list (p : Parameters N k M L a) :
    ∃ (T : Type) (_ : Fintype T) (D : ListWitness (Fin N) k T) (f : Promise (Cube (Fin N))),
      D.describes f ∧ Fintype.card T ≤ 2*M*2^k ∧
      (∀ b, 1/8192 ≤ ∑ x, if f x = some b then fair x else 0) ∧
      L ≤ 15*(queries f+1)*2 ∧ queries f ≤ N ∧ bdeg f ≤ a*k := by
  obtain ⟨H,e,q,_,_,_,mass,price,cheap⟩ := witnesses p
  obtain ⟨T,ft,D,desc,num⟩ := pack_terms (syndrome H) q e
  refine ⟨T,ft,D,result (tests H e) q,desc,num,mass,price,?_,cheap⟩
  simpa only [Fintype.card_fin] using (query_bounds (result (tests H e) q)).2

end PartialComposition.Quantum
