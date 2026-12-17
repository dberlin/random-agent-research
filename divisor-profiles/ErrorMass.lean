module
public import ErrorSampling
public import ErrorFourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DivisorProfiles.Error
open Finset GrowingBudget GrowingBudget.FreqModel
noncomputable section
variable {A P : Finset ℕ} {d p q n l : ℕ}

def mass (U : Finset ℕ) := ∑ d ∈ U, 1/(d:ℝ)
def moduli (P : Finset ℕ) := P ∪ P.offDiag.image (fun t => t.1*t.2)
def score (A : Finset ℕ) (j d c : ℕ) := ‖amp A j d (c%d)‖ / d

theorem score_pos (A : Finset ℕ) (j d c : ℕ) : 0 ≤ score A j d c := by unfold score; positivity

theorem score_eq (A : Finset ℕ) (j d c : ℕ) : (d:ℝ)*score A j d c = ‖amp A j d c‖ := by
  by_cases hd : d = 0
  · simp [hd,amp,units]
  have eq : amp A j d (c%d) = amp A j d c := by
    rw [amp,amp]
    apply sum_congr rfl; intro k _
    have e : (k:ℝ)*(c/d) = (k:ℝ)*((↑(c%d):ℝ)/d) + (↑(k*(c/d):ℕ):ℝ) := by
      have he : (↑(c%d):ℝ)+d*(↑(c/d:ℕ):ℝ) = c := by exact_mod_cast Nat.mod_add_div c d
      rw [Nat.cast_mul]; field_simp; linarith only [congrArg (fun z : ℝ => (k:ℝ)*z) he]
    rw [e,phase_add,phase_nat,mul_one]
  rw [score,eq,mul_div_cancel₀ _ (by positivity)]

theorem score_single (A : Finset ℕ) (j c : ℕ) (hp : p.Prime) :
    |hit A j p c - A.card/(p:ℝ)| = score A j p c := by
  have pos := hp.pos
  apply mul_left_cancel₀ (show (p:ℝ) ≠ 0 by positivity)
  rw [score_eq,single_amp A j c hp,Complex.norm_real,Real.norm_eq_abs,
    show (p:ℝ)*hit A j p c - A.card = p*(hit A j p c - A.card/(p:ℝ)) by field_simp,
    abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)]
  
structure Band (P : Finset ℕ) (n l : ℕ) : Prop where
  pos : 2 ≤ n
  prime : ∀ p ∈ P, p.Prime
  small : ∀ p ∈ P, n^4 ≤ p
  big : ∀ p ∈ P, p ≤ 2^l

theorem cases_mod {d} (hd : d ∈ moduli P) : d ∈ P ∨ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = p*q := by
  rcases mem_union.mp hd with h|h
  · exact .inl h
  obtain ⟨⟨p,q⟩,hh,rfl⟩ := mem_image.mp h
  obtain ⟨u,v,e⟩ := mem_offDiag.mp hh
  exact .inr ⟨p,u,q,v,e,rfl⟩

theorem mem_pair (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q) : p*q ∈ moduli P :=
  mem_union_right _ (mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,ne⟩,rfl⟩)

theorem Band.all (h : Band P n l) (d) (hd : d ∈ moduli P) :
    0 < d ∧ Odd d ∧ d ≤ 2^(2*l) ∧ n^4 ≤ d := by
  have odd (p) (hp : p ∈ P) : Odd p := (h.prime p hp).odd_of_ne_two (by
    have := (Nat.pow_le_pow_left h.pos 4).trans (h.small p hp); omega)
  rcases cases_mod hd with hp|⟨p,hp,q,hq,_,rfl⟩
  · exact ⟨(h.prime _ hp).pos,odd _ hp,(h.big _ hp).trans (Nat.pow_le_pow_right (by decide) (by omega)),h.small _ hp⟩
  · exact ⟨Nat.mul_pos (h.prime _ hp).pos (h.prime _ hq).pos,(odd _ hp).mul (odd _ hq),
      (Nat.mul_le_mul (h.big _ hp) (h.big _ hq)).trans_eq (by rw [← pow_add,two_mul]),
      (h.small _ hp).trans (Nat.le_mul_of_pos_right _ (h.prime _ hq).pos)⟩

theorem mass_nonneg (P : Finset ℕ) : 0 ≤ mass P := sum_nonneg fun _ _ => by positivity

private theorem union_le (S T : Finset ℕ) : mass (S ∪ T) ≤ mass S + mass T := by
  unfold mass
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (mass_nonneg _)

theorem divide {I : Type} (T : Finset I) (f : I → ℝ) (a : ℝ) :
    (∑ i ∈ T, f i)/a = ∑ i ∈ T, f i/a := by simp only [div_eq_mul_inv,sum_mul]

theorem mass_mod (P : Finset ℕ) : mass (moduli P) ≤ mass P + mass P ^ 2 := by
  have sub : moduli P ⊆ P ∪ (P ×ˢ P).image (fun t => t.1*t.2) := by
    intro d hd
    rcases cases_mod hd with h|⟨p,hp,q,hq,_,rfl⟩
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,rfl⟩)
  unfold mass
  apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
  apply (union_le _ _).trans
  unfold mass
  apply add_le_add le_rfl
  apply (sum_image_le_of_nonneg (fun _ _ => by positivity)).trans
  rw [sq,sum_mul_sum,sum_product]
  simp only [Nat.cast_mul,one_div,mul_inv]; exact le_rfl

private theorem incident (h : Band P n l) (hp : p ∈ P) :
    mass ((moduli P).filter fun d => ¬p.Coprime d) ≤ (1+mass P)/(n:ℝ)^4 := by
  have sub : ((moduli P).filter fun d => ¬p.Coprime d) ⊆ {p} ∪ P.image (p*·) := by
    intro d hd
    obtain ⟨hd,ne⟩ := mem_filter.mp hd
    have dv := not_not.mp ((h.prime p hp).coprime_iff_not_dvd.not.mp ne)
    have eq (q) (hq : q ∈ P) (e : p ∣ q) := (Nat.prime_dvd_prime_iff_eq (h.prime p hp) (h.prime q hq)).mp e
    rcases cases_mod hd with a|⟨q,hq,r,hr,_,rfl⟩
    · exact mem_union_left _ (mem_singleton.mpr (eq d a dv).symm)
    apply mem_union_right
    rcases (h.prime p hp).dvd_mul.mp dv with u|u
    · exact mem_image.mpr ⟨r,hr,by rw [eq q hq u]⟩
    · exact mem_image.mpr ⟨q,hq,by rw [eq r hr u,mul_comm]⟩
  have n0 := h.pos
  apply le_trans _ (div_le_div_of_nonneg_left (by linarith [mass_nonneg P] : 0 ≤ 1+mass P)
    (by positivity : 0 < (n:ℝ)^4) (show (n:ℝ)^4 ≤ p by exact_mod_cast h.small p hp))
  unfold mass
  apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
  apply (union_le _ _).trans
  unfold mass
  rw [sum_singleton,add_div]
  apply add_le_add le_rfl
  apply (sum_image_le_of_nonneg (fun _ _ => by positivity)).trans
  rw [divide]; exact sum_le_sum fun q _ => by push_cast; simp [div_eq_mul_inv,mul_comm]

theorem collision (h : Band P n l) (hd : d ∈ moduli P) :
    mass ((moduli P).filter fun i => ¬d.Coprime i) ≤ 2*((1+mass P)/(n:ℝ)^4) := by
  rcases cases_mod hd with hp|⟨p,hp,q,hq,_,rfl⟩
  · exact (incident h hp).trans (by linarith [mass_nonneg ((moduli P).filter fun i => ¬d.Coprime i),incident h hp])
  rw [two_mul]
  apply le_trans _ (add_le_add (incident h hp) (incident h hq))
  simp only [mass,sum_filter,← sum_add_distrib,Nat.coprime_mul_iff_left]
  apply sum_le_sum; intro i _
  by_cases u : p.Coprime i <;> by_cases v : q.Coprime i <;> simp [u,v]

private theorem hit_le {M : ℕ} (hA : A ⊆ range M) (j c : ℕ) (odd : Odd d) (hd : d ≤ M) :
    (d:ℝ)*hit A j d c ≤ 2*M := by
  let T := A.filter (fun a => d ∣ c+2^j*a)
  have hi : T.card ≤ M/d + 1 := by
    rw [← card_range (M/d+1)]
    apply card_le_card_of_injOn (fun a => a/d)
    · intro a ha
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (hA (mem_filter.mp ha).1)).le))
    · intro a ha b hb e
      have f : Nat.ModEq d (c+2^j*a) (c+2^j*b) := (Nat.dvd_iff_mod_eq_zero.mp (mem_filter.mp ha).2).trans
        (Nat.dvd_iff_mod_eq_zero.mp (mem_filter.mp hb).2).symm
      exact (Nat.ext_div_modEq_iff _ _ _).mpr ⟨e,Nat.ModEq.cancel_left_of_coprime (odd.coprime_two_right.pow_right j)
        (f.add_left_cancel' c)⟩
  have k := Nat.mul_le_mul_right d hi
  rw [Nat.succ_mul] at k
  have : d*T.card ≤ 2*M := by rw [mul_comm]; have := Nat.div_mul_le_self M d; omega
  unfold hit; exact_mod_cast this

theorem amp_bound {M : ℕ} (h : Band P n l) (hm : 2^(2*l) ≤ M) (hA : A ⊆ range M) (j c : ℕ)
    (hd : d ∈ moduli P) : ‖amp A j d c‖ ≤ 8*M := by
  have mem (p) (hp : p ∈ P) : p ∈ moduli P := mem_union_left _ hp
  have cap (d) (hd : d ∈ moduli P) := hit_le hA j c (h.all d hd).2.1 ((h.all d hd).2.2.1.trans hm)
  have low (d : ℕ) : 0 ≤ (d:ℝ)*hit A j d c := by unfold hit; positivity
  have size : (A.card:ℝ) ≤ M := by exact_mod_cast (card_le_card hA).trans_eq (card_range _)
  have card := Nat.cast_nonneg (α := ℝ) A.card
  rcases cases_mod hd with hp|⟨p,hp,q,hq,ne,rfl⟩
  · rw [single_amp _ _ _ (h.prime _ hp),Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [low d,cap d hd]
  · rw [pair_amp _ _ _ (h.prime _ hp) (h.prime _ hq) ne,Complex.norm_real,Real.norm_eq_abs,abs_le]
    have hi := cap _ hd; have lo := low (p*q); rw [Nat.cast_mul] at hi lo
    constructor <;> linarith [low p,low q,cap p (mem _ hp),cap q (mem _ hq)]

theorem mean_sq (h : Band P n l) (hA : A ⊆ range (2^(2*(2*l)))) (j : ℕ) :
    (∑ d ∈ moduli P, (∑ c ∈ range d, score A j d c)/d)^2 ≤
      (mass P + mass P^2)/(n:ℝ)^4 * (16*(2:ℝ)^(2*(2*l))*A.card) := by
  let f (d : ℕ) := (∑ c ∈ range d, ‖amp A j d c‖)/d
  have le (d) (hd : d ∈ moduli P) : f d ^ 2 ≤ energy A j d := by
    have pos := (h.all d hd).1
    have hh := sum_mul_sq_le_sq_mul_sq (range d) (fun _ => (1:ℝ)) (fun c => ‖amp A j d c‖)
    simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at hh
    rw [parseval A j pos,← mul_assoc,← sq,mul_comm] at hh
    unfold f; rw [div_pow,div_le_iff₀ (by positivity)]; exact hh
  have eq (d) (hd : d ∈ moduli P) : (∑ c ∈ range d, score A j d c)/(d:ℝ) = 1/(d:ℝ)*f d := by
    have pos := (h.all d hd).1
    have aux : (d:ℝ) * ∑ c ∈ range d, score A j d c = ∑ c ∈ range d, ‖amp A j d c‖ := by
      rw [mul_sum]; exact sum_congr rfl fun c _ => score_eq A j d c
    unfold f; rw [← aux]; field_simp
  rw [sum_congr rfl eq]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  apply mul_le_mul _ _ (sum_nonneg fun _ _ => sq_nonneg _) (by have := mass_nonneg P; positivity)
  · apply le_trans _ (div_le_div_of_nonneg_right (mass_mod P) (by positivity))
    rw [mass,divide]
    apply sum_le_sum; intro d hd
    have a := h.pos
    have b : (n:ℝ)^4 ≤ d := by exact_mod_cast (h.all d hd).2.2.2
    have dp := (h.all d hd).1
    rw [sq,← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) b
  · exact (sum_le_sum le).trans (energy_sum (fun d hd => ⟨(h.all d hd).1,(h.all d hd).2.1,(h.all d hd).2.2.1⟩) j hA)

#print axioms mean_sq
#print axioms collision
end
end DivisorProfiles.Error
