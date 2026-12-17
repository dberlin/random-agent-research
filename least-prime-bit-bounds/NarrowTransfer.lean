import NarrowPacking
import NarrowPromise
import NarrowPrimeDensity
import NarrowError
import NarrowTail

/-! Theorem 2. The narrow promise is fixed before choosing a program, a deadline,
or the rectangles. Only the second class permits composite cofactors. -/
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Real Filter Finset GrowingBudget AdaptiveDivisorBounds SieveModel
open scoped Classical
variable {A C k m w T d b : ℕ} {X Q : Finset ℕ} {c : ℝ}

def Transfer (A C : ℕ) (c : ℝ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ {k : ℕ}, 8 ≤ k → Large A m k →
    let d := bits A m k
    ∀ X Q, dyadic d X → dyadic d Q → Disjoint X Q → Numerous A m k X → Numerous A m k Q →
    let y := Y m d X
    let z := D m d (cap C k) Q
    y.Nonempty ∧ z.Nonempty ∧ ∀ {w T : ℕ} (P : BP m w), T+2*m ≤ k*m →
      (w:ℝ)^rounds A k ≤ (2:ℝ)^(size A m k/4096) →
      y.card ≤ 2*(y ∩ P.accepted T).card → c*d/(m+3:ℝ)*z.card ≤ ((z ∩ P.accepted T).card:ℝ)

private def all_yes (hm : 0 < m) : BP m 1 where
  start := 0
  query _ _ := ⟨0,hm⟩
  next _ _ _ := 0
  output _ := true

set_option maxHeartbeats 900000 in
theorem quantitative_transfer : ∃ c : ℝ, 0 < c ∧ ∀ᶠ A : ℕ in atTop,
    ∃ C : ℕ, 0 < C ∧ Transfer A C c := by
  obtain ⟨a,ha,hy⟩ := Y_density
  let γ := a/10^6
  have hg : 0 < γ := by unfold γ;positivity
  refine ⟨γ/10^6, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 100,low_error γ hg] with A hA lowE
  obtain ⟨C,hC,tailE⟩ := tail A hA γ hg
  refine ⟨C,hC,?_⟩
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hy,lowE,tailE,narrow_cover_density hg,ht.eventually (eventually_ge_atTop (10^20)),
    eventually_gt_atTop 0] with m hy he ht' hs hl mp k hk hm
  change 10^20 ≤ log m at hl
  intro d X Q dx dq dj nx nq y z
  let L := primes (low A m k)
  let H := (primes d \ (X ∪ Q)) \ L
  let Z := γ*2^m/((m:ℝ)+3)
  have zp : 0 < Z := by unfold Z;positivity
  have v := layer_data hA hk hm hl dx dq dj nx nq
  dsimp only at v
  have h1 : 4*d ≤ m := by have := v.rm;have := v.rd;unfold d;omega
  have hY : 10^6*Z*harmonic X ≤ y.card := by
    apply le_trans _ (hy d X v.hd.2.1 h1 dx)
    unfold Z γ;exact le_of_eq (by ring)
  have e : 32*k*(2:ℝ)^m*(2:ℝ)^(-2*size A m k/4096) ≤ Z*(2:ℝ)^(-size A m k/4096) := by
    unfold Z;rw [div_mul_eq_mul_div];exact hs hk hm
  obtain ⟨he1,he2⟩ := he k hk hm X Q dx dq dj
  have err : (∑ x, extra m (depth A m k) Q H L x) ≤ Z * harmonic Q * (G L * G H)^2 := by
    apply he1.trans;unfold Z;exact le_of_eq (by ring)
  have tail' : (∑ x ∈ bad m d (cap C k) Q, light Q (number x)) ≤ Z*harmonic Q := by
    unfold Z;rw [div_mul_eq_mul_div];exact ht' k hk hm Q dq
  have pack {w T : ℕ} (P : BP m w) (htm : T+2*m ≤ k*m)
      (hw : (w:ℝ)^rounds A k ≤ (2:ℝ)^(size A m k/4096))
      (ha' : y.card ≤ 2*(y ∩ P.accepted T).card) : Z*harmonic Q ≤ ((z ∩ P.accepted T).card:ℝ) :=
    packed v hA hk hm P htm hw zp (nx.mass dx) (nq.mass dq) e hY err tail' ha'
  have hy' : 0 < (y.card:ℝ) := (mul_pos (mul_pos (by norm_num) zp) v.xp).trans_le hY
  have hz : 0 < (z.card:ℝ) := by
    have ht0 : 0+2*m ≤ k*m := by rw [zero_add];exact Nat.mul_le_mul_right _ (by omega)
    have hw0 : ((1:ℕ):ℝ)^rounds A k ≤ (2:ℝ)^(size A m k/4096) := by
      rw [Nat.cast_one,one_pow];exact Real.one_le_rpow (by norm_num) (by unfold size rate;positivity)
    have hyes : (all_yes mp).accepted 0 = univ := by ext x;simp [BP.mem_accepted,all_yes]
    have h := pack (all_yes mp) ht0 hw0 (by rw [hyes,inter_univ];omega)
    rw [hyes,inter_univ] at h
    exact (mul_pos zp v.qp).trans_le h
  refine ⟨card_pos.mp (Nat.cast_pos.mp hy'),card_pos.mp (Nat.cast_pos.mp hz),?_⟩
  intro w T P htT hw hacc
  apply le_trans _ (pack P htT hw hacc)
  have h' : (z.card:ℝ)*d ≤ 10^6*2^m*harmonic Q := he2 _
  unfold Z
  conv_rhs => rw [div_mul_eq_mul_div]
  rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h' hg.le]

lemma specialize (hA : 100 ≤ A) (h : Transfer A C c) :
    ∀ᶠ m : ℕ in atTop, ∀ {k}, 8 ≤ k → Large A m k →
      let d := bits A m k
      let y := Y m d (classSet d false)
      let z := D m d (cap C k) (classSet d true)
      y.Nonempty ∧ z.Nonempty ∧ ∀ {w T : ℕ} (P : BP m w), T+2*m ≤ k*m →
      (w:ℝ)^rounds A k ≤ (2:ℝ)^(size A m k/4096) →
      y.card ≤ 2*(y ∩ P.accepted T).card → c*d/(m+3:ℝ)*z.card ≤ ((z ∩ P.accepted T).card:ℝ) := by
  obtain ⟨a,ha,hd⟩ := dyadic_density
  obtain ⟨M,hM⟩ := eventually_atTop.1 hd
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,bits_eventual A hA M,narrow_cover_density ha,ht.eventually (eventually_ge_atTop (10^20))]
    with m hm hd hs hl k hk hL
  have hn (b) := class_size b hA hk hL hl (hM _ (hd hk hL) b) (hs hk hL)
  exact hm hk hL _ _ (classes_dyadic _ false) (classes_dyadic _ true) (classes_disjoint _) (hn _) (hn _)

theorem class_transfer : ClassTransfer := by
  obtain ⟨c,hc,he⟩ := quantitative_transfer
  obtain ⟨A,hA,C,hC,h⟩ := (Filter.Eventually.and (eventually_ge_atTop 100) he).exists
  refine ⟨A,C,c,hA,hC,hc,?_⟩
  filter_upwards [specialize hA h] with m h k w T P hk hm ht hw
  obtain ⟨hy,hz,hs⟩ := h hk hm
  exact ⟨hy,hz,hs P ht hw⟩

lemma accepted_by {P : BP m w} (hp : Absorbs P) (x : Input m) :
    x ∈ P.accepted T ↔ By P T x := by
  refine ⟨fun h => ⟨T,le_rfl,h⟩,?_⟩
  rintro ⟨t,ht,hx⟩
  rw [BP.mem_accepted] at hx ⊢
  induction T,ht using Nat.le_induction with
  | base => exact hx
  | succ i hi ih => exact hp i _ _ ih

/-- The separator corollary, with a space upper bound rather than an
assumption about the number of nodes used on a consistent path. -/
theorem separator_space : ∀ᶠ A : ℕ in atTop, ∃ C : ℕ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    ∀ {k w T : ℕ} {S : ℝ} (P : BP m w), 8 ≤ k → Large A m k → T ≤ (k-2)*m →
    Absorbs P → 1 ≤ S → (w:ℝ) ≤ (2:ℝ)^S →
    let d := bits A m k
    (∀ x ∈ Y m d (classSet d false), By P T x) →
    (∀ x ∈ D m d (cap C k) (classSet d true), ¬ By P T x) →
    (m:ℝ)*(rate A k)^(4*k^2)/(10^6*(k:ℝ)^2) ≤ S := by
  obtain ⟨c,hc,he⟩ := quantitative_transfer
  filter_upwards [he,eventually_ge_atTop 100] with A hs hA
  obtain ⟨C,hC,h⟩ := hs
  refine ⟨C,hC,?_⟩
  filter_upwards [specialize hA h,bits_eventual A hA 1] with m hu hd k w T S P hk hm ht hp hS hw d hy hz
  apply width_consequence hk hw (by linarith)
  intro small
  let y := Y m d (classSet d false)
  let z := D m d (cap C k) (classSet d true)
  have ht' : T+2*m ≤ k*m := (Nat.add_le_add_right ht _).trans_eq (by rw [← add_mul,Nat.sub_add_cancel (by omega)])
  have h1 : y ∩ P.accepted T = y := inter_eq_left.mpr fun x hx => (accepted_by hp _).mpr (hy x hx)
  have h2 : z ∩ P.accepted T = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    hz x (mem_inter.mp hx).1 ((accepted_by hp _).mp (mem_inter.mp hx).2)
  obtain ⟨_,hne,imp⟩ := hu hk hm
  have hacc : y.card ≤ 2*(y ∩ P.accepted T).card := by rw [h1];omega
  have h3 : c*d/(m+3:ℝ)*z.card ≤ ((z ∩ P.accepted T).card:ℝ) := imp P ht' small hacc
  have dp : 0 < d := hd hk hm
  have zp : 0 < z.card := card_pos.mpr hne
  rw [h2,card_empty,Nat.cast_zero] at h3
  exact h3.not_gt (by positivity)

/-- Original by-deadline formulation. The two disjoint prime sets are chosen
before the program. The program can be partial off the two promised classes. -/
theorem by_transfer : ∃ c : ℝ, 0 < c ∧ ∀ᶠ A : ℕ in atTop, ∃ C : ℕ, 0 < C ∧
    ∀ᶠ m : ℕ in atTop, ∀ {k : ℕ}, 8 ≤ k → Large A m k →
    let d := bits A m k
    ∀ X Q, dyadic d X → dyadic d Q → Disjoint X Q → Numerous A m k X → Numerous A m k Q →
    let y := Y m d X
    let z := D m d (cap C k) Q
    y.Nonempty ∧ z.Nonempty ∧ ∀ {w : ℕ} {S : ℝ} (P : BP m w), Absorbs P →
    (w:ℝ) ≤ 2^S → S*rounds A k ≤ size A m k/4096 →
    y.card ≤ 2*(y.filter (By P ((k-2)*m))).card →
    c*d/(m+3:ℝ)*z.card ≤ ((z.filter (By P ((k-2)*m))).card:ℝ) := by
  obtain ⟨c,hc,he⟩ := quantitative_transfer
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with A h
  obtain ⟨C,hC,hu⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [hu] with m h k hk hm d X Q dx dq dj nx nq y z
  obtain ⟨hy,hz,imp⟩ := h hk hm X Q dx dq dj nx nq
  refine ⟨hy,hz,?_⟩
  intro w S P hp hw hs
  have ht : (k-2)*m+2*m ≤ k*m := by rw [← add_mul,Nat.sub_add_cancel (by omega)]
  have hw' : (w:ℝ)^rounds A k ≤ (2:ℝ)^(size A m k/4096) := by
    apply (pow_le_pow_left₀ (by positivity) hw _).trans
    rw [← rpow_mul_natCast (by norm_num)]
    exact rpow_le_rpow_of_exponent_le (by norm_num) hs
  have eq (U : Finset (Input m)) : U.filter (By P ((k-2)*m)) = U ∩ P.accepted ((k-2)*m) := by
    ext x;rw [mem_filter,mem_inter,accepted_by hp]
  rw [eq,eq];exact imp P ht hw'

#print axioms by_transfer
#print axioms quantitative_transfer
#print axioms class_transfer
#print axioms separator_space
end LeastPrimeBitBounds.Narrow
