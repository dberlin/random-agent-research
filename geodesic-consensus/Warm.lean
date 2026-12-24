module

public import Parameters

@[expose] public section

namespace GeodesicConsensus
open Finset
open scoped Classical
noncomputable section

variable {x A c : ℝ} {K u h : ℕ}

def initialDepth (x : ℝ) : ℕ := ⌈2^60*x^2*ell x⌉₊

def warmCost (u : ℕ) := 2^18*signCost u

lemma Window.initial_depth (w : Window u x) : initialDepth x ≤ 4^9*depth u := by
  apply Nat.ceil_le.mpr
  unfold depth
  push_cast
  have hx : 0 < x := by linarith [w.large]
  calc
    _ ≤ 2^60*x^2*((u:ℝ)+1) := mul_le_mul_of_nonneg_left w.logs.1 (by positivity)
    _ = 262144*(1024*(2^16*x)^2*((u:ℝ)+1)) := by ring
    _ ≤ _ := by gcongr; exact w.lo

variable {I : Type} [DecidableEq I] [Fintype I]

/-- A larger pin allowance suffices throughout the initial nine resets.
Only the target exponent changes, not the rate or the movement price. -/
lemma Refresh.warm {L : Set (Word I)} {D : Word I → Finset I}
    (plan : Refresh L D A) (hu : 1 ≤ u) (hA : 0 ≤ A) (wide : 64*A ≤ scale u)
    (lo : depth u ≤ h) (hi : h ≤ 2^18*depth u) (mass : (1/2:ℝ)^(4*h) ≤ density L) :
    ∃ R : Finset I, R.card ≤ warmCost u ∧ ∃ a, (1/2:ℝ)^h < density (cylinder L R a) := by
  have lower : (2:ℝ) ≤ scale u := by
    exact_mod_cast (show 2 ≤ scale u by have := scale_lower u; omega)
  have pos := scale_pos u
  have size : warmCost u + 8*scale u + 1 ≤ 2^(38+4*u) := by
    rw [show 38+4*u = 18+(20+4*u) by omega,pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_left (2^18) (reset_capacity u))
    unfold warmCost; omega
  have room : (↑(8*scale u+(38+4*u)+(38+4*u)*(2*(8*scale u))+2):ℝ) ≤
      (h:ℝ)*((1/(scale u:ℝ))/2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lo) (by positivity))
    unfold depth; push_cast
    rw [show 1024*(scale u:ℝ)^2*(u+1)*((1/(scale u:ℝ))/2) = 512*(scale u:ℝ)*(u+1) by field_simp; ring]
    have one : (1:ℝ) ≤ u := by exact_mod_cast hu
    nlinarith
  apply plan.restore (t := 1/(scale u:ℝ)) _ hA _ _ _ size room mass
  · exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) lower⟩
  · rw [← mul_div_assoc,div_le_iff₀ pos]; linarith
  · push_cast; field_simp; exact le_rfl
  · have bound : (h:ℝ) ≤ 2^18*(depth u:ℝ) := by exact_mod_cast hi
    unfold warmCost signCost; push_cast; field_simp; linarith

variable {J : Type} [DecidableEq J] [Fintype J] {owner : J → Option I}
  {orig : Word I → Word J} {f : Word J → Bool} {d : Bool} {C : Set (Word I)} {mark : Word J}

lemma Source.warm (src : Source owner orig f C K u c) (i : ℕ) (limit : i ≤ 9)
    {s : Slice owner orig} {n : ℕ} (paid : s.Pays mark n)
    (live : (1/2:ℝ)^(4^i*depth u) ≤ density (s.live f d)) :
    ∃ t : Slice owner orig, t.Pays mark (n+i*warmCost u) ∧ floorMass u ≤ density (t.live f d) := by
  induction i generalizing s n with
  | zero => simp only [pow_zero,one_mul] at live; exact ⟨s,by simpa using paid,live⟩
  | succ i ih =>
    let L := univ.filter fun x => f (s.read x) = d
    have mem (x) : x ∈ L ↔ f (s.read x) = d := by simp [L]
    have eq : s.live f d = (L : Set (Word I)) := by ext; exact (mem _).symm
    obtain ⟨plan,_⟩ := (s.chart src.base).refresh (s.keep src.base) mem src.low src.range src.mass
    have lo : depth u ≤ 4^i*depth u := by
      simpa using Nat.mul_le_mul_right (depth u) (show 1 ≤ 4^i from Nat.one_le_iff_ne_zero.mpr (by positivity))
    have hi : 4^i*depth u ≤ 2^18*depth u :=
      Nat.mul_le_mul_right _ (show 4^i ≤ 4^9 from Nat.pow_le_pow_right (by decide) (by omega))
    rw [eq,pow_succ',mul_assoc] at live
    have positive : 0 < price c := lt_of_lt_of_le (by norm_num) (price_ge src.range)
    obtain ⟨R,bound,a,good⟩ := plan.warm src.fits.pos (by positivity) src.fits.wide lo hi live
    have next : (1/2:ℝ)^(4^i*depth u) ≤ density ((s.put R (orig a)).live f d) := by
      rw [s.put_sign src.base,eq]; exact good.le
    obtain ⟨t,pt,lt⟩ := ih (by omega) (paid.put src.base R a) next
    exact ⟨t,pt.mono (by rw [Nat.succ_mul]; omega),lt⟩

lemma warm_budget (u : ℕ) : 9*warmCost u ≤ stageCost u := by
  have one : 1 ≤ scale u := by have := scale_lower u; omega
  have count : 9*2^18 ≤ batches u := by unfold batches; nlinarith
  unfold stageCost amplificationCost warmCost
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul count (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)

/-- The prescribed-block theorem at the original real parameters. The
coordinate type consists of all physical bits after fixing the exterior. -/
theorem Chart.prescribe (base : Chart owner univ orig) (hc : c ∈ Set.Ioc (0:ℝ) 1)
    (low : c ≤ density {x | W f (orig x) ≤ K}) (mark : Word J)
    (live : (1/2:ℝ)^initialDepth (weightPrice K c) ≤ density {x | f (orig x) = d}) :
    ∃ (P : Finset I) (a : Word I), (P.card:ℝ) ≤ 2^140*bill K c ∧
      f (fun j => if j ∈ bits owner Pᶜ then mark j else orig a j) = d := by
  obtain ⟨u,w⟩ := window_exists (weightPrice_ge K hc)
  have src : Source owner orig f {x | W f (orig x) ≤ K} K u c :=
    ⟨base,fun _ e => e,hc,low,w.fits hc⟩
  have initial := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) w.initial_depth).trans live
  obtain ⟨s,paid,good⟩ := src.warm 9 le_rfl (d := d) (Source.unpaid owner orig mark) initial
  obtain ⟨P,a,hp,ok⟩ := src.prescribeFrom paid good (w.enough hc)
  refine ⟨P,a,?_,ok⟩
  have total : P.card ≤ 2*((K+1)*stageCost u) := by
    have spare := warm_budget u
    rw [Nat.succ_mul K] at hp ⊢
    omega
  have realTotal : (P.card:ℝ) ≤ 2*↑((K+1)*stageCost u) := by exact_mod_cast total
  linarith only [realTotal,w.cost]

end
end GeodesicConsensus
