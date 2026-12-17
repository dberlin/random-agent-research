module
public import ProfileSieve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DivisorProfiles.Error
open Finset GrowingBudget GrowingBudget.FreqModel
open scoped ComplexConjugate
noncomputable section
variable {A : Finset ℕ} {p q d : ℕ}

def units (d : ℕ) := (range d).filter (fun k => k.Coprime d)

def amp (A : Finset ℕ) (j d c : ℕ) :=
  ∑ k ∈ units d, phase (k*((c:ℝ)/d)) * wave A j (k/(d:ℚ))

def energy (A : Finset ℕ) (j d : ℕ) := ∑ k ∈ units d, ‖wave A j (k/(d:ℚ))‖^2

theorem parseval (A : Finset ℕ) (j : ℕ) (hd : 0 < d) :
    ∑ c ∈ range d, ‖amp A j d c‖^2 = d * energy A j d := by
  let v := fun k : ℕ => wave A j (k/(d:ℚ))
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj',amp,map_sum,
    Complex.ofReal_mul,Complex.ofReal_natCast,energy,Finset.sum_mul_sum,map_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl; intro k hk
  rw [sum_comm]
  have he (l : ℕ) (c : ℕ) :
      phase (k*((c:ℝ)/d))*v k * (conj (phase (l*((c:ℝ)/d))) * conj (v l)) =
      phase (k*((c:ℝ)/d))*star (phase (l*((c:ℝ)/d))) * (v k*conj (v l)) := by
    rw [show star = (conj : ℂ → ℂ) by rfl]; ring
  have t (l : ℕ) (hl : l ∈ units d) :
      ∑ c ∈ range d, phase (k*((c:ℝ)/d))*v k * (conj (phase (l*((c:ℝ)/d))) * conj (v l)) =
      (if k = l then (d:ℂ) else 0)*(v k*conj (v l)) := by
    simp only [he,← sum_mul,grid d hd,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hk).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hl).1)]
  rw [sum_congr rfl t,sum_eq_single_of_mem k hk,ite_eq_left rfl]
  intro l _ ne; rw [ite_eq_right (Ne.symm ne),zero_mul]

private def chars (d : ℕ) := (units d).image fun k : ℕ => k/(d:ℚ)
private theorem den (hd : 0 < d) {x : ℚ} (hx : x ∈ chars d) : 0 ≤ x ∧ x < 1 ∧ x.den = d := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  obtain ⟨hl,co⟩ := mem_filter.mp hk
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast mem_range.mp hl),?_⟩
  simpa using Rat.den_div_eq_of_coprime (a := k) (b := d) (by omega) (by simpa using co)

theorem energy_sum {U : Finset ℕ} {l : ℕ} (hU : ∀ d ∈ U, 0 < d ∧ Odd d ∧ d ≤ 2^l)
    (j : ℕ) (hA : A ⊆ range (2^(2*l))) :
    ∑ d ∈ U, energy A j d ≤ 16*(2:ℝ)^(2*l)*A.card := by
  have good : ∀ x ∈ U.biUnion chars, 0 ≤ x ∧ x < 1 ∧ Odd x.den ∧ x.den ≤ 2^l := by
    intro x hx
    obtain ⟨d,hd,hx⟩ := mem_biUnion.mp hx
    obtain ⟨ha,hb,e⟩ := den (hU d hd).1 hx
    rw [e]; exact ⟨ha,hb,(hU d hd).2⟩
  have dis : Set.PairwiseDisjoint (↑U) chars := by
    intro d hd e he ne
    exact disjoint_left.mpr fun _ hx hy => ne ((den (hU d hd).1 hx).2.2.symm.trans (den (hU e he).1 hy).2.2)
  apply le_trans _ (Windows.large_sieve good j A hA)
  rw [sum_biUnion dis]
  apply sum_le_sum; intro d hd
  have dp := (hU d hd).1
  have inj : Function.Injective fun k : ℕ => k/(d:ℚ) := fun a b h => by
    exact_mod_cast (div_left_inj' (by positivity : (d:ℚ) ≠ 0)).mp h
  rw [chars,sum_image inj.injOn]; exact le_rfl

private def character (d N : ℕ) := ∑ k ∈ units d, phase (N*((k:ℝ)/d))

private theorem expand (A : Finset ℕ) (j d c : ℕ) :
    amp A j d c = ∑ a ∈ A, character d (c+2^j*a) := by
  simp only [amp,wave,character,mul_sum,Rat.cast_div,Rat.cast_natCast]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun k _ => ?_
  rw [← phase_add]; push_cast; congr 1; ring

private theorem multiples (p q : ℕ) (hp : 0 < p) (N : ℕ) :
    ∑ k ∈ range (p*q) with p ∣ k, phase (N*((k:ℝ)/(p*q:ℕ))) =
      ∑ k ∈ range q, phase (N*((k:ℝ)/q)) := by
  have eq : (range (p*q)).filter (p ∣ ·) = (range q).image (p*·) := by
    ext k; simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hk,y,rfl⟩
      exact ⟨y,(Nat.mul_lt_mul_left hp).mp hk,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(Nat.mul_lt_mul_left hp).mpr hy,dvd_mul_right _ _⟩
  rw [eq,sum_image (fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hp)]
  apply sum_congr rfl; intro k _
  push_cast; rw [mul_div_mul_left _ _ (by positivity : (p:ℝ) ≠ 0)]

private theorem single (hp : p.Prime) (N : ℕ) :
    character p N = (if p ∣ N then (p:ℂ) else 0) - 1 := by
  have eq : units p = (range p).erase 0 := by
    ext i; simp only [units,mem_filter,mem_erase,mem_range]
    have h : i < p → (i.Coprime p ↔ i ≠ 0) := fun lt => by
      rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
      exact ⟨fun h e => h (e.symm ▸ dvd_zero p),fun h => Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h) lt⟩
    exact ⟨fun e => ⟨(h e.1).mp e.2,e.1⟩,fun e => ⟨e.2,(h e.2).mpr e.1⟩⟩
  rw [character,eq,sum_erase_eq_sub (mem_range.mpr hp.pos),ortho hp.pos]; simp

private theorem double (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (N : ℕ) :
    character (p*q) N = (if p*q ∣ N then ((p*q:ℕ):ℂ) else 0) -
      (if p ∣ N then (p:ℂ) else 0) - (if q ∣ N then (q:ℂ) else 0) + 1 := by
  let f := fun k : ℕ => phase (N*((k:ℝ)/(p*q:ℕ)))
  have co := (Nat.coprime_primes hp hq).mpr hne
  have val : character (p*q) N = (∑ k ∈ range (p*q), f k) -
      (∑ k ∈ range (p*q) with q ∣ k, f k) - (∑ k ∈ range (p*q) with p ∣ k, f k) +
      ∑ k ∈ range (p*q) with p*q ∣ k, f k := by
    simp only [character,units,sum_filter,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl; intro k _
    have v : k.Coprime (p*q) ↔ ¬p ∣ k ∧ ¬q ∣ k := by
      rw [Nat.coprime_comm,Nat.coprime_mul_iff_left,hp.coprime_iff_not_dvd,hq.coprime_iff_not_dvd]
    have u : p*q ∣ k ↔ p ∣ k ∧ q ∣ k := ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
      fun h => co.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [v,u,f]; split_ifs <;> first | ring1 | tauto
  have pq := Nat.mul_pos hp.pos hq.pos
  have one : ∑ k ∈ range (p*q) with p*q ∣ k, f k = 1 := by
    rw [sum_eq_single_of_mem 0 (mem_filter.mpr ⟨mem_range.mpr pq,dvd_zero _⟩)]
    · simp [f]
    · intro k hk ne
      exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ne) (mem_range.mp (mem_filter.mp hk).1)
        (mem_filter.mp hk).2).elim
  rw [val,one]; unfold f
  rw [ortho pq,multiples p q hp.pos,mul_comm p q,multiples q p hq.pos,ortho hp.pos,ortho hq.pos]

def hit (A : Finset ℕ) (j d c : ℕ) : ℝ := ((A.filter (fun a => d ∣ c + 2^j*a)).card:ℝ)

theorem single_amp (A : Finset ℕ) (j c : ℕ) (hp : p.Prime) :
    amp A j p c = (↑((p:ℝ)*hit A j p c - A.card):ℂ) := by
  rw [expand]; simp only [single hp,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,hit,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,mul_one,mul_comm]

theorem pair_amp (A : Finset ℕ) (j c : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    amp A j (p*q) c = (↑((p:ℝ)*q*hit A j (p*q) c - p*hit A j p c - q*hit A j q c + A.card):ℂ) := by
  rw [expand]; simp only [double hp hq hne,sum_add_distrib,sum_sub_distrib,← sum_filter,sum_const,
    nsmul_eq_mul,hit,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,
    Nat.cast_mul,mul_one,mul_comm]

#print axioms pair_amp
#print axioms parseval
#print axioms energy_sum
end
end DivisorProfiles.Error
