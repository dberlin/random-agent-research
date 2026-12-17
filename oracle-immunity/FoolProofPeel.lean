module
public import FoolProofGate

@[expose] public section
noncomputable section
namespace Oracle.PH.Fool
open Finset
open scoped Classical
variable {n l k w d m r : ℕ}

inductive Joint (w d : ℕ) : ℕ → Test n → Prop where
  | nil (r : ℕ) : Joint w d r (fun _ => true)
  | cons {r : ℕ} {f g : Test n} (hf : Form w d f) (hg : Joint w d r g) :
    Joint w d (r+1) (fun x => f x && g x)

theorem Joint.pad {f : Test n} (h : Joint w d r f) : Joint w d (r+1) f := by
  induction h with
  | nil => exact .nil _
  | cons hf _ ih => exact .cons hf ih

theorem Joint.single {f : Test n} (hf : Form w d f) : Joint w d 1 f := by
  simpa using Joint.cons hf (.nil 0)

theorem Joint.flatten {f : Test n} (h : Joint w (d+1) r f) :
    ∃ s : Finset (Test n), s.card ≤ r*w ∧ (∀ g ∈ s, Form w d g) ∧ f = nor s := by
  induction h with
  | nil => exact ⟨∅,by simp,by simp,by funext x; simp [nor]⟩
  | @cons r f g hf _ ih =>
    obtain ⟨s,hs,hf,rfl⟩ := hf
    obtain ⟨z,hz,hg,rfl⟩ := ih
    refine ⟨s ∪ z,(card_union_le ..).trans (by rw [Nat.succ_mul]; omega),?_,?_⟩
    · intro a ha; exact (mem_union.mp ha).elim (hf a) (hg a)
    · funext x
      apply Bool.eq_iff_iff.mpr
      simp only [nor,Bool.and_eq_true,decide_eq_true_eq,mem_union]
      constructor
      · rintro ⟨h₁,h₂⟩ a ha; exact ha.elim (h₁ a) (h₂ a)
      exact fun h => ⟨fun a ha => h a (Or.inl ha),fun a ha => h a (Or.inr ha)⟩

theorem Tree.one_weight {f : Test n} (h : Tree 1 f) : Weight 1 (val f) := by
  refine ⟨fun x => by cases e : f x <;> simp [val,bit,e],?_⟩
  cases h with
  | const => exact ⟨∅,by simp,fun _ _ _ => rfl⟩
  | query i g hg =>
    refine ⟨{i},by simp,fun x y he => ?_⟩
    simp only [val,he i (mem_singleton_self _)]
    have hb := hg (y i)
    generalize g (y i) = a at hb ⊢
    cases hb; rfl

theorem bit_and (f g : Test n) (x : Cube n) :
    val (fun x => f x && g x) x = val f x * val g x := by
  cases e : f x <;> cases e' : g x <;> simp [val,bit,e,e']

theorem Joint.weight {f : Test n} (h : Joint w 0 r f) : Weight r (val f) := by
  induction h with
  | nil => exact weight_one _
  | @cons r f g hf _ ih =>
    change Tree 1 f at hf
    have he : val (fun x => f x && g x) = fun x => val f x * val g x := funext (bit_and f g)
    rw [he,Nat.add_comm]; exact hf.one_weight.mul ih

def Control (G : Fin l → Cube n) (w d r k : ℕ) (a : ℚ) (F : Fn n) :=
  ∀ g, Joint w d r g → ∀ z : Fn n, Weight k z →
    |disc G (fun x => z x * (val g x * F x))| ≤ a

theorem Weight.pad {f : Fn n} (h : Weight k f) (m : ℕ) : Weight (k+m) f :=
  ⟨h.1,by obtain ⟨s,hs,he⟩ := h.2; exact ⟨s,by omega,he⟩⟩

theorem peel {G : Fin l → Cube n} (s : Finset (Test n)) (hs : ∀ g ∈ s, Form w d g)
    {a : ℚ} {F : Fn n} (hc : Control G w d (r+1) (k+m) a F) :
    Control G w d r k ((1+s.card*(terms n m).card : ℚ)*a) (fun x => remn s m x * F x) := by
  intro g hg z hz
  let v := fun x => z x * (val g x * F x)
  let u := fun (b : Test n) x => z x * (low m (nor (before s b)) x *
    (val (fun y => b y && g y) x * F x))
  have h₁ : |disc G v| ≤ a := hc g hg.pad z (hz.pad _)
  have h₂ (b) (hb : b ∈ s) : |disc G (u b)| ≤ (terms n m).card * a :=
    disc_low G k m hz (nor (before s b)) _ (hc _ (.cons (hs b hb) hg))
  have he : (fun x => z x * (val g x * (remn s m x * F x))) =
      fun x => v x - ∑ b ∈ s, u b x := by
    funext x
    simp only [v,u,remn,bit_and,sub_mul,one_mul,mul_sub,sum_mul,mul_sum]
    congr 1
    exact sum_congr rfl (fun _ _ => by ring)
  rw [he,disc_sub]
  apply (abs_sub ..).trans
  exact (add_le_add h₁ (disc_sum G s u h₂)).trans_eq (by ring)

theorem control_gate {G : Fin l → Cube n} (s : Finset (Test n)) (hs : ∀ g ∈ s, Form w d g)
    {a e : ℚ} (hc : Control G w d 3 (k+m+m) a (fun _ => 1))
    (ht : ∀ g ∈ s, tail m (val (nor (before s g))) ≤ e)
    {z : Fn n} (hz : Weight k z) :
    |disc G (fun x => z x * val (nor s) x)| ≤
      (1+s.card : ℚ) * (1+s.card*(terms n m).card : ℚ)^2 * a + 2*(s.card : ℚ)^3 * e := by
  let B := (1+s.card*(terms n m).card : ℚ)
  have hh : Control G w d 1 k (B*(B*a)) (fun x => remn s m x * (remn s m x * 1)) :=
    peel (k := k) (m := m) s hs (peel (k := k+m) (m := m) s hs hc)
  have hr : |disc G (fun x => z x * remn s m x ^ 2)| ≤ B*(B*a) := by
    simpa [sq,val,bit] using hh _ (.nil 1) z hz
  have hd : |disc G (debt s m)| ≤ s.card * (B*(B*a)) := by
    apply disc_sum G s (fun g x => val g x * remn s m x ^ 2)
    intro g hg
    simpa [sq] using hh g (.single (hs g hg)) _ (weight_one _)
  exact (gate_bound G s m hz hr hd (avg_debt s m ht)).trans_eq (by unfold B; ring)

#print axioms control_gate
end Oracle.PH.Fool
