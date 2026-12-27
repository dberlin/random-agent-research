module

public import MultiAnchorModel

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Finset Real

variable {I J W Y : Type*}

def bits (d : ℕ) := log d / log 2
def tariff (s : Finset I) (d : ℕ) := (d : ℝ) * envelope s (bits d)

theorem bits_nn (d : ℕ) : 0 ≤ bits d := by
  cases d with
  | zero => simp [bits]
  | succ d => exact div_nonneg (log_nonneg (by exact_mod_cast Nat.succ_pos d)) (log_nonneg (by norm_num))

theorem bits_mono {d r : ℕ} (h : d ≤ r) : bits d ≤ bits r := by
  by_cases e : d = 0
  · simpa [e,bits] using bits_nn r
  exact div_le_div_of_nonneg_right (log_le_log (by positivity) (by exact_mod_cast h)) (log_nonneg (by norm_num))

theorem tariff_nn (s : Finset I) (d : ℕ) : 0 ≤ tariff s d :=
  mul_nonneg (Nat.cast_nonneg _) (nonneg _ _ (bits_nn _))

abbrev Pat (S : Finset W) (f : W → J → Y) := Set.range (fun l : S => f l.val)

variable [Fintype J]

def part (S : Finset W) (f : W → J → Y) (x : Pat S f) := S.filter fun l => f l = x.val

theorem part_pos (S : Finset W) (f : W → J → Y) (x : Pat S f) : 0 < (part S f x).card := by
  obtain ⟨l,e⟩ := x.property
  exact card_pos.mpr ⟨l.val,mem_filter.mpr ⟨l.property,e⟩⟩

theorem parts_sum (S : Finset W) (f : W → J → Y) {M : Type*} [AddCommMonoid M] (v : W → M) :
    ∑ x : Pat S f, ∑ l ∈ part S f x, v l = ∑ l ∈ S, v l := by
  simp only [part,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl; intro l hl
  let a : Pat S f := ⟨f l,⟨⟨l,hl⟩,rfl⟩⟩
  rw [sum_eq_single a]
  · exact ite_eq_left rfl
  · exact fun b _ ne => ite_eq_right (fun h => ne (Subtype.ext h.symm))
  · simp

theorem parts_card (S : Finset W) (f : W → J → Y) :
    ∑ x : Pat S f, ((part S f x).card : ℝ) = S.card := by
  simpa using parts_sum S f (fun _ => (1:ℝ))

theorem parts_price (s : Finset I) (S : Finset W) (f : W → J → Y) :
    ∑ x : Pat S f, tariff s (part S f x).card ≤ tariff s S.card := by
  unfold tariff
  conv => rhs; lhs; rw [← parts_card S f]
  rw [sum_mul]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (increasing s (bits_nn _) (bits_mono (card_le_card (filter_subset _ _)))) (Nat.cast_nonneg _)

def loss (s : Finset I) (S : Finset W) (f : W → J → Y) (j : J) (g : (J → Y) → Y) :=
  ∑ x : Pat S f, if x.val j = g x.val then 0 else tariff s (part S f x).card

variable [Nonempty Y]

set_option maxHeartbeats 800000 in
/-- Weight each atom by the cost of solving the remaining pairs on that
joint eigenspace. The reference distribution still counts columns. -/
theorem weighted (s : Finset I) (i : I) (hi : i ∉ s) (S : Finset W) (f : W → J → Y) :
    ∃ g : J → (J → Y) → Y, (∀ j, Blind j (g j)) ∧
      3 * tariff s S.card + ∑ j, loss s S f j (g j) ≤ tariff (insert i s) S.card := by
  let X := ↥(Pat S f)
  let b : X → J → Y := Subtype.val
  let d (x : X) : ℝ := (part S f x).card
  let w (x : X) := tariff s (part S f x).card
  have hd (x) : 0 < d x := by unfold d; exact_mod_cast part_pos S f x
  have pick (u : Finset X) (h : u.Nonempty) := u.exists_max_image w h
  let m (j : J) (x : X) := (pick (fiber b (univ.erase j) x) ⟨x,Anchor.inside _ _ _⟩).choose
  have mode : Mode b w m := by
    intro j x y hy
    have eq : fiber b (univ.erase j) y = fiber b (univ.erase j) x := by
      have e := (mem_filter.mp hy).2
      unfold fiber; rw [e]
    obtain ⟨hm,le⟩ := (pick (fiber b (univ.erase j) x) ⟨x,Anchor.inside _ _ _⟩).choose_spec
    refine ⟨?_,hm,le _ hy⟩
    unfold m; congr 2; rw [eq]
  let g (j : J) (z : J → Y) := if h : ∃ x, pattern b (univ.erase j) x = (fun k => z k.val) then
      b (m j h.choose) j else Classical.arbitrary Y
  have blind (j) : Blind j (g j) := by
    intro x y eq
    have e : (fun k : ↥(univ.erase j) => x k.val) = (fun k => y k.val) :=
      funext fun k => eq _ (mem_erase.mp k.property).1
    unfold g; simp only [e]
  have guess (j) (x : X) : g j (b x) = b (m j x) j := by
    have hx : ∃ y, pattern b (univ.erase j) y = fun k => b x k.val := ⟨x,rfl⟩
    rw [show g j (b x) = b (m j hx.choose) j from dite_eq_left hx]
    rw [(mode j x hx.choose (mem_filter.mpr ⟨mem_univ _,hx.choose_spec⟩)).1]
  have count (j) : loss s S f j (g j) = ∑ x, charge m w j x := by
    unfold loss
    apply sum_congr rfl; intro x _
    have same : b x j = b (m j x) j ↔ m j x = x := by
      refine ⟨fun e => Subtype.ext (funext fun k => ?_),fun h => by rw [h]⟩
      by_cases hk : k = j
      · exact hk.symm ▸ e.symm
      · exact (Anchor.mem _ _ _ _).mp (mode j x x (Anchor.inside _ _ _)).2.1 k (by simp [hk])
    change (if b x j = g j (b x) then 0 else w x) = _
    rw [guess,same,charge]
  refine ⟨g,blind,?_⟩
  have hl : 0 < 2 * log 2 := mul_pos (by norm_num) (log_pos (by norm_num))
  have h := entropy b Subtype.val_injective d hd w (fun _ => tariff_nn _ _) m mode
  rw [show ∑ x, d x = S.card from parts_card S f] at h
  simp only [count]
  apply (mul_le_mul_iff_right₀ hl).mp
  rw [mul_add]
  apply le_trans (add_le_add le_rfl h)
  let A := envelope s (bits S.card)
  let B := envelope (insert i s) (bits S.card)
  have point (x : X) : 2 * log 2 * (3 * (d x * A)) + w x * (log S.card - log (d x)) ≤
      2 * log 2 * (d x * B) := by
    let a := (part S f x).card
    have hab : bits a ≤ bits S.card := bits_mono (card_le_card (filter_subset _ _))
    have e := evolve s i hi (sub_nonneg.mpr hab) (sub_le_self _ (bits_nn a))
    rw [sub_sub_cancel] at e
    have scale : log S.card - log (d x) = (bits S.card - bits a) * log 2 := by
      rw [bits,bits,sub_mul,div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne',
        div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne']
    rw [scale]
    change _ + d x * envelope s (bits a) * _ ≤ _
    unfold A B
    linarith only [mul_le_mul_of_nonneg_left e (mul_pos hl (hd x)).le]
  have all := sum_le_sum (s := univ) (fun x _ => point x)
  simp only [sum_add_distrib,← mul_sum,← sum_mul,show ∑ x, d x = S.card from parts_card S f] at all
  exact all

theorem choose_orientation (s : Finset I) (i : I) (hi : i ∉ s) (r : ℕ)
    (S : (J → Bool) → Finset W) (f : (J → Bool) → W → J → Y) (size : ∀ z, (S z).card = r) :
    ∃ (z : J → Bool) (g : J → (J → Y) → Y), (∀ j, Blind j (g j)) ∧
      3 * tariff s r + ∑ j, loss s (S (flip j z)) (f (flip j z)) j (g j) ≤ tariff (insert i s) r := by
  choose g hg h using fun z => weighted s i hi (S z) (f z)
  simp only [size] at h
  let c j z := loss s (S z) (f z) j (g z j)
  have le : ∑ z, (3 * tariff s r + ∑ j, c j (flip j z)) ≤
      ∑ _z : J → Bool, tariff (insert i s) r := by
    apply le_trans _ (sum_le_sum (fun z _ => h z))
    rw [sum_add_distrib,sum_add_distrib,sum_comm (f := fun z j => c j (flip j z))]
    simp only [Equiv.sum_comp]
    rw [sum_comm (f := fun j z => c j z)]
  by_contra! bad
  apply not_lt_of_ge le
  apply sum_lt_sum_of_nonempty univ_nonempty
  exact fun z _ => bad z (fun j => g (flip j z) j) (fun j => hg _ j)

end Anchor.Multi
end
