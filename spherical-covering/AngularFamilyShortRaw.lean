module

public import AngularFamilyShortSupport
public import AngularFamilyValueDot
import all AngularFamilyDot

/-! Signed parameter rows for the inverse test. Integer products use a
single common scale for every radial and spatial power. The contribution
of an atom is skipped unless its radial index is exactly the requested
one; no intermediate quotient rows are materialized. -/

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Short
open Divided Dot Dot.Acc Power Finset Radial

variable {bits a i k j : ℕ} {s : Samples} {u : Acc} {f : ℕ → ℝ}

def base : ℤ := 100^31 * 2^176

def amplitude (a i : ℕ) : ℤ := 233^a * 100^(31-a) * 7^i * 2^(176-i)

private lemma amplitude_eq (ha : a < 32) (hi : i < 177) :
    (amplitude a i:ℝ) = (base:ℝ) * 2.33^a * 3.5^i := by
  unfold amplitude base
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  rw [show (2.33:ℝ) = 233/100 by norm_num,show (3.5:ℝ) = 7/2 by norm_num,div_pow,div_pow,
    show (100:ℝ)^31 = 100^(31-a)*100^a by rw [← pow_add,Nat.sub_add_cancel (by omega)],
    show (2:ℝ)^176 = 2^(176-i)*2^i by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
  field_simp

def times (q : ℤ) (v : Ball) : Ball := ⟨q*v.mid,q.natAbs*v.err⟩

private lemma times_has {x : ℝ} {v : Ball} (q : ℤ) (h : v.Has bits x) :
    (times q v).Has bits (q*x) := by
  have he : (q.natAbs:ℝ) = |(q:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  simp only [Ball.Has,times,Int.cast_mul,Nat.cast_mul,he]
  rw [mul_left_comm,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- A normalized contribution, in units of `base` times the dyadic
moment denominator and the common `Power.denominator`. -/
def put (a d : ℕ) (q : ℤ) (row : List ℤ) (v : Ball) (u : Acc) : Acc :=
  if a = d then u.push row (times q v) else u

private lemma put_controls (ha : a < 32) (hi : i < 177) (d : ℕ) (q : ℤ) (row : List ℤ)
    {g : ℕ → ℝ} {v : Ball} (hv : v.Has bits (g i)) (hu : u.Controls bits f) :
    (put a d (q*amplitude a i) row v u).Controls bits
      (fun l => q*(base:ℝ)*atom (entry row) d g l a i + f l) := by
  unfold put
  split
  · next he =>
      subst d
      have h := hu.push_controls row (times_has (q*amplitude a i) hv)
      convert h using 1
      funext l
      rw [atom,ite_eq_left rfl,Int.cast_mul,amplitude_eq ha hi]
      ring
  · next he => simpa only [atom,ite_eq_right he,mul_zero,zero_add] using hu

def sampleM (s : Samples) (m j d i : ℕ) := sample 176 d i (s.M m j)

private lemma sampleM_has {m : ℕ} (hs : s.Valid bits i) (hm : m ≤ 31) (hj : j ≤ m) :
    (sampleM s m j 0 i).Has bits (cut (M m j) i) ∧
    (sampleM s m j 1 i).Has bits (shift 1 (cut (M m j)) i) := by
  have h (d : ℕ) (hd : d ≤ 1) : (sampleM s m j d i).Has bits (shift d (cut (M m j)) i) := by
    apply sample_has _ (fun l hl => by rw [cut,ite_eq_right hl])
    intro _ hi
    rw [cut,ite_eq_left hi]
    exact hs.M m hm j hj _ (by omega) (by omega) (by omega)
  exact ⟨by simpa only [shift,Nat.zero_le,↓reduceIte,Nat.sub_zero] using h 0 (by decide),h 1 le_rfl⟩

def dStep (s : Samples) (a i k j : ℕ) (u : Acc) : Acc :=
  let d := k-j
  let scale := 50*amplitude a i
  let v := factor c k j false
  if a = d then
    let w := u.push v (times (-scale) (sampleM s (k+1) j 1 i))
    w.push (factor h k j true) (times scale (sampleM s (k+1) (j+1) 0 i))
  else if a = d+1 then
    let x := times scale (sampleM s (k+1) j 0 i)
    (u.push v x).push (factor h k j false) (opposite x)
  else u

def eStep (s : Samples) (a i k j : ℕ) (u : Acc) : Acc :=
  let d := k-j
  let scale := amplitude a i
  let v := factor c k j false
  if a = d then
    let w := u.push v (times (11*scale) (sampleM s (k+1) j 1 i))
    let z := w.push (factor b k j false) (times (-50*scale) (sampleM s k j 0 i))
    z.push v (times (50*scale) (sampleM s (k+1) (j+1) 0 i))
  else if a = d+1 then u.push v (times (-11*scale) (sampleM s (k+1) j 0 i))
  else u

private noncomputable def dTerm (a i k j l : ℕ) := 50*(base:ℝ)*
  (atom (entry (factor h k j true)) (k-j) (cut (M (k+1) (j+1))) l a i -
   atom (entry (factor h k j false)) (k-j+1) (cut (M (k+1) j)) l a i - shortCorrection k j l a i)

private noncomputable def eTerm (a i k j l : ℕ) := 50*(base:ℝ)*
  (atom (entry (factor c k j false)) (k-j) (cut (M (k+1) (j+1))) l a i -
   atom (entry (factor b k j false)) (k-j) (cut (M k j)) l a i + theta*shortCorrection k j l a i)

private lemma dStep_controls (ha : a < 32) (hi : i < 177) (hs : s.Valid bits i)
    (hk : k ∈ range 31) (hj : j ∈ range (k+1)) (hu : u.Controls bits f) :
    (dStep s a i k j u).Controls bits (fun l => dTerm a i k j l+f l) := by
  have hk' := mem_range.mp hk
  have hj' := mem_range.mp hj
  have hm : k+1 ≤ 31 := by omega
  obtain ⟨h₀,h₁⟩ := sampleM_has hs hm (show j ≤ k+1 by omega)
  have hy := (sampleM_has hs hm (show j+1 ≤ k+1 by omega)).1
  have h₂ := put_controls ha hi (k-j+1) 50 (factor c k j false) h₀ hu
  have h₃ := put_controls ha hi (k-j) (-50) (factor c k j false) h₁ h₂
  have h₄ := put_controls ha hi (k-j+1) (-50) (factor h k j false) h₀ h₃
  have h₅ := put_controls ha hi (k-j) 50 (factor h k j true) hy h₄
  convert h₅ using 1
  · unfold dStep put
    dsimp only
    split_ifs <;> first | omega | rfl | simp [opposite,times,neg_mul]
  funext l
  simp only [dTerm,shortCorrection,Int.cast_neg,Int.cast_ofNat]
  ring

private lemma eStep_controls (ha : a < 32) (hi : i < 177) (hs : s.Valid bits i)
    (hk : k ∈ range 31) (hj : j ∈ range (k+1)) (hu : u.Controls bits f) :
    (eStep s a i k j u).Controls bits (fun l => eTerm a i k j l+f l) := by
  have hk' := mem_range.mp hk
  have hj' := mem_range.mp hj
  have hm : k+1 ≤ 31 := by omega
  obtain ⟨h₀,h₁⟩ := sampleM_has hs hm (show j ≤ k+1 by omega)
  have hy := (sampleM_has hs hm (show j+1 ≤ k+1 by omega)).1
  have hz := (sampleM_has hs (show k ≤ 31 by omega) (show j ≤ k by omega)).1
  have h₂ := put_controls ha hi (k-j+1) (-11) (factor c k j false) h₀ hu
  have h₃ := put_controls ha hi (k-j) 11 (factor c k j false) h₁ h₂
  have h₄ := put_controls ha hi (k-j) (-50) (factor b k j false) hz h₃
  have h₅ := put_controls ha hi (k-j) 50 (factor c k j false) hy h₄
  convert h₅ using 1
  · unfold eStep put
    dsimp only
    split_ifs <;> first | omega | rfl
  funext l
  simp only [eTerm,shortCorrection,theta,Int.cast_neg,Int.cast_ofNat]
  ring

def start (s : Samples) (bits a i : ℕ) : Acc :=
  if a = 0 then
    let g := sample 176 0 i (ValueDot.guideSample bits)
    let u := empty.push [denominator] (times (-50*amplitude a i) (sampleM s 0 0 0 i))
    u.push (factor [price] 0 0 false) (times (50*amplitude a i) g)
  else empty

private lemma start_controls (ha : a < 32) (hi : i < 177) (hb : bits ≤ 2304) (hs : s.Valid bits i) :
    (start s bits a i).Controls bits (fun l => 50*(base:ℝ)*
      (atom (entry (factor [price] 0 0 false)) 0 (cut guide) l a i -
       atom (fun m => if m = 0 then 1 else 0) 0 (cut (M 0 0)) l a i)) := by
  have hg : (sample 176 0 i (ValueDot.guideSample bits)).Has bits (cut guide i) := by
    rw [show cut guide i = shift 0 (cut guide) i by simp [shift]]
    apply sample_has _ (fun l hl => by rw [cut,ite_eq_right hl])
    intro _ hl
    rw [cut,ite_eq_left hl,guide,ite_eq_left (by omega)]
    exact Moments.quantize_has hb (Moments.guideAt_has _)
  have hm := (sampleM_has hs (by decide : 0 ≤ 31) le_rfl).1
  have h₀ := put_controls ha hi 0 (-50) [denominator] hm (empty_controls bits)
  have h₁ := put_controls ha hi 0 50 (factor [price] 0 0 false) hg h₀
  have he : entry [denominator] = fun m => if m = 0 then 1 else 0 := by
    have hd : (0:ℝ) < denominator := by exact_mod_cast denominator_pos
    funext m
    cases m <;> simp [entry,hd.ne']
  convert h₁ using 1
  · unfold start put
    split_ifs <;> rfl
  funext l
  rw [he,Int.cast_neg,Int.cast_ofNat]
  ring

def rawDRow (s : Samples) (bits a i : ℕ) : Acc :=
  if a < 32 ∧ i < 177 then
    foldRows (fun k => foldRows (dStep s a i k) (k+1)) 31 (start s bits a i)
  else empty

def rawERow (s : Samples) (a i : ℕ) : Acc :=
  if a < 32 ∧ i < 177 then
    foldRows (fun k => foldRows (eStep s a i k) (k+1)) 31 empty
  else empty

theorem rawDRow_controls (hb : bits ≤ 2304) (hs : s.Valid bits i) :
    (rawDRow s bits a i).Controls bits (fun l => 50*(base:ℝ)*shortRawD l a i) := by
  unfold rawDRow
  split
  · next h =>
      have hh := fold_controls (fun k => foldRows (dStep s a i k) (k+1))
        (fun k l => ∑ j ∈ range (k+1), dTerm a i k j l) 31
        (fun k hk _ _ hv => fold_controls _ (dTerm a i k) _
          (fun j hj => dStep_controls h.1 h.2 hs hk hj) hv) (start_controls h.1 h.2 hb hs)
      convert hh using 1
      funext l
      rw [shortRawD,mul_add,add_comm]
      simp only [dTerm,mul_sum]
  · next h =>
      simpa only [supportD _ a i (by omega),mul_zero] using empty_controls bits

theorem rawERow_controls (hs : s.Valid bits i) :
    (rawERow s a i).Controls bits (fun l => 50*(base:ℝ)*shortRawE l a i) := by
  unfold rawERow
  split
  · next h =>
      have hh := fold_controls (fun k => foldRows (eStep s a i k) (k+1))
        (fun k l => ∑ j ∈ range (k+1), eTerm a i k j l) 31
        (fun k hk _ _ hv => fold_controls _ (eTerm a i k) _
          (fun j hj => eStep_controls h.1 h.2 hs hk hj) hv) (empty_controls bits)
      simpa only [shortRawE,eTerm,mul_sum,add_zero] using hh
  · next h =>
      simpa only [supportE _ a i (by omega),mul_zero] using empty_controls bits

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Short
