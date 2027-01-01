module

public import PromiseSharpMesh

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset PromiseGuard.Annulus
open scoped Classical
variable {G : ℕ}

def L (G : ℕ) : ℝ := 2^G
def radius (G : ℕ) := (L G ^ 70)⁻¹
def err (G : ℕ) := 8/(L G ^ 20)

lemma room (G : ℕ) : (G:ℝ)+1 ≤ L G := by
  unfold L; exact_mod_cast (show G+1 ≤ 2^G from Nat.lt_two_pow_self)

lemma bigL (h : 0 < G) : 2 ≤ L G := by linarith [room G,show (1:ℝ) ≤ G by exact_mod_cast h]
lemma Lpos (G) : 0 < L G := by unfold L; positivity
lemma Lge (G) : 1 ≤ L G := by linarith [room G,Nat.cast_nonneg (α:=ℝ) G]
lemma G_le (G : ℕ) : (G:ℝ) ≤ L G := by linarith [room G]
lemma scale_eq (G) : scale G = L G ^ 100 := by rw [scale,L,Nat.mul_comm,pow_mul]

lemma enough_counts (i : Fin G) : L G ^ 90 ≤ (counts i:ℝ) := by
  have h := Nat.zero_lt_of_lt i.isLt
  have p := Lpos G
  have one := Lge G
  have sq : Real.sqrt G ≤ L G :=
    (Real.sqrt_le_self_iff.mpr (.inr (by exact_mod_cast h : (1:ℝ) ≤ G))).trans (G_le G)
  have v : (2:ℝ)^i.val ≤ L G := pow_le_pow_right₀ (by norm_num) i.isLt.le
  have factor : (128:ℝ) ≤ L G ^ 8 := le_trans (by norm_num)
    (pow_le_pow_left₀ (by norm_num) (bigL h) 8)
  have bound : 2*L G ^ 90 ≤ cut i := by
    rw [cut,le_div_iff₀ (by positivity)]
    calc
      _ ≤ 2*L G ^ 90*(64*L G*L G) := by gcongr
      _ = 128*L G^92 := by ring
      _ ≤ L G^8*L G^92 := mul_le_mul_of_nonneg_right factor (by positivity)
      _ = scale G := by rw [scale_eq]; ring
  have a : cut i < (counts i:ℝ)+1 := Nat.lt_floor_add_one _
  linarith only [a,bound,one_le_pow₀ (n:=90) one]

lemma near_cost (G) : tolerance G (radius G) ≤ err G := by
  have p := Lpos G
  have one := Lge G
  rw [tolerance,scale_eq,radius,err]
  calc
    _ ≤ L G*(L G^100*L G*((L G^70)⁻¹)^2+(L G^70)⁻¹) := by gcongr; exact G_le _; exact room _
    _ = (L G^38)⁻¹ + (L G^69)⁻¹ := by field_simp
    _ ≤ (L G^20)⁻¹ + (L G^20)⁻¹ := add_le_add
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ one (by decide)))
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ one (by decide)))
    _ ≤ _ := by rw [div_eq_mul_inv]; linarith only [show 0 < (L G^20)⁻¹ by positivity]

lemma far_cost (i : Fin G) : 8/(counts i*radius G) ≤ err G := by
  have p := Lpos G
  rw [err,radius]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),← pow_add]
  exact enough_counts i

lemma taylor_cost (h : 0 < G) :
    tol (4*2^(100*G)) + inflation (40*G) G ≤ err G := by
  have p := Lpos G
  have one := Lge G
  have fit : 40*G ≤ 4*2^(100*G) := by
    have a := Nat.lt_two_pow_self (n:=100*G); omega
  have eq : tol (40*G) = (L G ^ 40)⁻¹ := by rw [tol,one_div,inv_pow,L,← pow_mul,Nat.mul_comm 40]
  have first : tol (4*2^(100*G)) ≤ tol (40*G) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) fit
  have small : (G:ℝ)*(3*tol (40*G)) ≤ 1/2 := by
    rw [eq,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    have d : 6*(G:ℝ) ≤ L G^40 := by
      calc
        _ ≤ L G^3*L G := mul_le_mul (le_trans (by norm_num)
          (pow_le_pow_left₀ (by norm_num) (bigL h) 3)) (G_le G) (Nat.cast_nonneg _) (by positivity)
        _ = L G^4 := by ring
        _ ≤ _ := pow_le_pow_right₀ one (by decide)
    linarith
  apply (add_le_add first (inflation_small small)).trans
  rw [eq,← one_add_mul,← div_eq_mul_inv,err,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 8*L G^20*L G^20 := mul_le_mul_of_nonneg_right (by
      linarith only [room G,le_self_pow₀ one (by decide : 20 ≠ 0),
        Nat.cast_nonneg (α:=ℝ) G]) (by positivity)
    _ = _ := by ring

lemma full_cost (h : 0 < G) :
    4^G*err G + (4^G*err G + 2*(G*(err G*4^G))) ≤ 1/200 := by
  have p := Lpos G
  have e : (4:ℝ)^G = L G ^ 2 := by rw [L,← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have large : (3200:ℝ) ≤ L G^17 := le_trans (by norm_num)
    (pow_le_pow_left₀ (by norm_num) (bigL h) 17)
  rw [e,err]
  calc
    _ = 16*((G:ℝ)+1)*L G^2/L G^20 := by ring
    _ ≤ 16*L G*L G^2/L G^20 := by gcongr; exact room G
    _ = 16/L G^17 := by field_simp
    _ ≤ _ := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

end PartialComposition.Sharp
