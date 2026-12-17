module
public import SignedRectangles
public import RandomizedDivisorBounds

@[expose] public section

noncomputable section
namespace RandomizedDivisorBounds
open LeastPrimeBitBounds Finset GrowingBudget Real AdaptiveDivisorBounds
open scoped Classical

variable {m W k T h R : ℕ} {Q : Finset ℕ} {C : Type} [Fintype C]

def small (m k : ℕ) := exp (-s0 m k / 2^16)

def Marked (m W k T : ℕ) := ∀ P : BP m W, ∀ H : Finset (Input m), H ⊆ P.accepted T →
    (2:ℝ)^m * small m k ≤ H.card →
    ∃ R : Finset (Finset (Input m)), H.card ≤ 2*(H ∩ R.biUnion id).card ∧
      (∀ x, (R.filter (x ∈ ·)).card ≤ 2*k) ∧
      ∀ Q ∈ R, Q ⊆ P.accepted T ∧ ∃ A B z U V,
        Feet k A B ∧ side A.card ≤ U.card ∧ side B.card ≤ V.card ∧ Q = region A B z U V

private def asFamily (S : Finset (Finset (Input m))) (D : Finset (Input m)) :=
  if D ∈ S then D else ∅

private theorem extract (P : BP m W) (Y : Finset (Input m)) (F : ℕ → ℝ)
    (hm : Marked m W k T) (hk : 8 ≤ k)
    (he : ((exceptional F m k).card:ℝ) ≤ 2^m * exp (-s0 m k)) :
    ∃ cover : Finset (Input m) → Finset (Input m),
      (∀ x, overlap cover x ≤ 2*k * flag (answer P T x)) ∧
      (∀ D, ∑ x ∈ cover D, F (value x) ≤ (cover D).card * lossRate m k) ∧
      (((Y ∩ P.accepted T).card:ℝ) / 2 - 2^m * small m k ≤
        ∑ D, ((cover D ∩ Y).card:ℝ)) := by
  let H := (Y ∩ P.accepted T) \ exceptional F m k
  have hs : 0 ≤ s0 m k := by unfold s0; have := rate_pos hk; positivity
  have h1 : ((Y ∩ P.accepted T).card:ℝ) ≤ H.card + 2^m * small m k := by
    have e : (Y ∩ P.accepted T).card ≤ H.card + (exceptional F m k).card := by
      have sub : Y ∩ P.accepted T ⊆ H ∪ exceptional F m k := by
        intro x hx; by_cases g : x ∈ exceptional F m k
        · exact mem_union_right _ g
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,g⟩)
      exact (card_le_card sub).trans (card_union_le _ _)
    refine (show ((Y ∩ P.accepted T).card:ℝ) ≤ H.card + (exceptional F m k).card by exact_mod_cast e).trans ?_
    exact add_le_add le_rfl (he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)))
  by_cases g : (2:ℝ)^m * small m k ≤ H.card
  · obtain ⟨S,hc,hmul,hreg⟩ := hm P H (fun _ h => (mem_inter.mp (mem_sdiff.mp h).1).2) g
    let J := S.filter fun D => ∃ x ∈ D, x ∉ exceptional F m k
    refine ⟨asFamily J,?_,?_,?_⟩
    · intro x
      have eo : overlap (asFamily J) x = ((J.filter (x ∈ ·)).card:ℝ) := by
        rw [overlap,sum_boole]
        have e : univ.filter (fun i => x ∈ asFamily J i) = J.filter (x ∈ ·) := by
          ext D
          rw [mem_filter,mem_filter]
          by_cases hd : D ∈ J <;> simp [asFamily,hd]
        rw [e]
      rw [eo]
      by_cases hx : answer P T x = true
      · rw [flag,ite_eq_left hx,mul_one]
        exact_mod_cast (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hmul x)
      · have ej : J.filter (x ∈ ·) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro D h
          obtain ⟨hj,hd⟩ := mem_filter.mp h
          exact hx (P.mem_accepted.mp ((hreg D (mem_filter.mp hj).1).1 hd))
        simp [ej,flag,hx]
    · intro D
      by_cases hd : D ∈ J
      · obtain ⟨h',hg⟩ := mem_filter.mp hd
        obtain ⟨_,A,B,z,U,V,hf,hu,hv,rfl⟩ := hreg _ h'
        rw [asFamily,ite_eq_left hd]
        exact region_bound hf z U V hu hv hg
      · simp [asFamily,hd]
    · have sub : H ∩ S.biUnion id ⊆ univ.biUnion (fun D => asFamily J D ∩ Y) := by
        intro x hx
        obtain ⟨hh,hx⟩ := mem_inter.mp hx
        obtain ⟨D,hd,hx⟩ := mem_biUnion.mp hx
        have hj : D ∈ J := mem_filter.mpr ⟨hd,x,hx,(mem_sdiff.mp hh).2⟩
        exact mem_biUnion.mpr ⟨D,mem_univ _,mem_inter.mpr ⟨by simpa [asFamily,hj] using hx,
          (mem_inter.mp (mem_sdiff.mp hh).1).1⟩⟩
      have hb : (H.card:ℝ) ≤ 2 * ∑ D, ((asFamily J D ∩ Y).card:ℝ) := by
        exact_mod_cast hc.trans (Nat.mul_le_mul_left 2 ((card_le_card sub).trans card_biUnion_le))
      have hpos : 0 ≤ (2:ℝ)^m * small m k := by unfold small; positivity
      linarith
  · refine ⟨fun _ => ∅,fun x => ?_,by simp,?_⟩
    · simp [overlap,flag]; split <;> positivity
    · simp only [empty_inter,card_empty,Nat.cast_zero,sum_const_zero]
      linarith

def density (Y : Finset (Input m)) := (Y.card:ℝ) / 2^m

/-- Uniform positive mass of the signed test normalized to −1 off the
forbidden set. -/
def positiveDensity (m : ℕ) (Q : Finset ℕ) (R : ℕ) :=
  (∑ x : Input m, max (signed Q R (value x)) 0) / (2^m * normFactor R ^ 2)

/-- Charging errors after removing the simultaneous exceptional set. The
selected set and all retained rectangles can depend on the coin outcome. -/
theorem signed_tradeoff (P : RandomBP m W C) {Y : Finset (Input m)} {ε : ℝ}
    (hsep : P.Separates T Y (forbidden m) ε) (hY : Disjoint Y (forbidden m))
    (hm : Marked m W k T) (hk : 8 ≤ k)
    (hq : 0 < Q.card) (hr : 0 < R) (hr' : R ≤ 2^((m+1)/6))
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ q ≤ 2^((m+1)/6))
    (hh : 256 ≤ h) (hs : 2 * exp (-(h:ℝ)/64) ≤ unitRate k / 2)
    (ht : TraceEstimate m k h (fun n => test Q (coeff Q) n * square R n)) :
    (1-ε) * density Y / 2 ≤ small m k + 2*k * (ε * positiveDensity m Q R + lossRate m k) := by
  let G := normFactor R
  have hg : 1 ≤ G := norm_one hr
  have hp : 0 < G := by linarith
  let F := fun n => test Q (coeff Q) n * square R n
  let z := fun x : Input m => signed Q R (value x)
  let y := fun x => if x ∈ Y then G^2 else 0
  let a := fun c x => flag (answer (P.code c) T x)
  have hz (x) (hx : x ∉ forbidden m) : z x = -G^2 :=
    outside_forbidden hQ hq hr' hx
  have hy (D : Finset (Input m)) : ∑ x ∈ D, y x = (D ∩ Y).card * G^2 := by
    simp [y]
  have ha (c) : (∑ x, a c x * y x) = (Y ∩ (P.code c).accepted T).card * G^2 := by
    rw [inter_comm,← hy,BP.accepted,sum_filter]
    apply sum_congr rfl
    intro x _
    unfold a flag answer
    split <;> simp
  choose cover mult disc kept using fun c => extract (P.code c) Y F hm hk (exceptions ht hh hs)
  have small0 : 0 ≤ lossRate m k := (exp_pos _).le
  have charge := error_charge P.law a cover y z (2*k) ε (lossRate m k) (2^m*small m k*G^2)
    P.nonneg P.total (fun x => by unfold y; split <;> positivity)
    (fun x => by
      by_cases hx : x ∈ Y
      · rw [hz x (disjoint_left.mp hY hx),max_eq_right (by nlinarith)]
        simp [y,hx]
      · simp [y,hx])
    (fun c x => by unfold a flag; split <;> norm_num) (by positivity) small0
    (fun x hx => hsep.1 x (by by_contra h; simp [y,h] at hx))
    (fun x hx => hsep.2 x (by by_contra h; rw [hz x h] at hx; nlinarith)) mult
    (fun c D => by simpa [z,signed,F] using disc c D)
    (fun c => by
      rw [ha]
      simp_rw [hy,← sum_mul]
      linarith only [mul_le_mul_of_nonneg_right (kept c) (sq_nonneg G)])
  rw [hy,univ_inter,show Fintype.card (Input m) = 2^m by simp [Input],Nat.cast_pow,Nat.cast_ofNat] at charge
  change _ ≤ small m k + 2*k*(ε*((∑ x, max (z x) 0) / (2^m*G^2)) + lossRate m k)
  unfold density
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^m*G^2)
  have h1 : 1 ≤ G^2 := one_le_pow₀ hg
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 2^m*lossRate m k by positivity)
  have e : (1-ε)*(Y.card/2^m:ℝ)/2*(2^m*G^2) = (1-ε)*(Y.card*G^2:ℝ)/2 := by field_simp
  have e' : (small m k + 2*k*(ε*((∑ x, max (z x) 0)/(2^m*G^2)) + lossRate m k))*(2^m*G^2) =
      2^m*small m k*G^2 + 2*k*(ε*(∑ x, max (z x) 0)+2^m*lossRate m k*G^2) := by
    field_simp
  rw [e,e']
  linarith only [charge,mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 2*k by positivity)]

#print axioms signed_tradeoff
end RandomizedDivisorBounds
