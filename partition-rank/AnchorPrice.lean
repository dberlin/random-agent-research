module

public import AnchorBasis

@[expose] public section
noncomputable section
namespace Anchor
open Classical Matrix Finset

variable {I W F : Type*} [Field F] {n m : ℕ}

/-- A full presentation; no restriction is imposed before summing. -/
def Price (T : Array I W F) (n : ℕ) : Prop :=
  ∃ (a b : Fin n → Option I → F) (c d : Fin n → W → F),
    ∀ x y u v, T x y u v = ∑ l, a l x * b l y * c l u * d l v

theorem Price.of_index {T : Array I W F} {J : Type*} [Fintype J]
    (a b : J → Option I → F) (c d : J → W → F)
    (h : ∀ x y u v, T x y u v = ∑ l, a l x * b l y * c l u * d l v) :
    Price T (Fintype.card J) := by
  let e := (Fintype.equivFin J).symm
  exact ⟨a ∘ e,b ∘ e,c ∘ e,d ∘ e,fun x y u v => (h x y u v).trans
    (Equiv.sum_comp e (fun l => a l x * b l y * c l u * d l v)).symm⟩

theorem Price.add {T U : Array I W F} (h : Price T n) (k : Price U m) :
    Price (T + U) (n+m) := by
  obtain ⟨a,b,c,d,h⟩ := h
  obtain ⟨a',b',c',d',k⟩ := k
  rw [← Fintype.card_fin n,← Fintype.card_fin m,← Fintype.card_sum]
  apply Price.of_index (Sum.elim a a') (Sum.elim b b') (Sum.elim c c') (Sum.elim d d')
  intro x y u v
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.add_apply,Matrix.add_apply,h,k]

theorem Price.sum {J : Type*} [Fintype J] (T : J → Array I W F) (n : J → ℕ)
    (h : ∀ j, Price (T j) (n j)) : Price (∑ j, T j) (∑ j, n j) := by
  suffices ∀ s : Finset J, Price (∑ j ∈ s, T j) (∑ j ∈ s, n j) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,by simp⟩
  | insert j s hj ih => rw [sum_insert hj,sum_insert hj]; exact (h j).add ih

variable [Fintype W] [DecidableEq W]

theorem Frame.price (B : Frame W F) (a b : Option I → W → F)
    (s : Finset W) (support : ∀ l, l ∉ s → ∀ x y, a x l * b y l = 0) :
    Price (fun x y => B.op (fun l => a x l * b y l)) s.card := by
  rw [← Fintype.card_coe]
  apply Price.of_index (fun l : s => fun x => a x l.val) (fun l => fun y => b y l.val)
    (fun l u => B.C u l.val) (fun l => B.D l.val)
  intro x y u v
  rw [entry]
  refine Eq.trans ?_ (Finset.sum_attach s (fun l => a x l * b y l * B.C u l * B.D l v)).symm
  exact (sum_subset (subset_univ s) (fun l _ hl => by simp [support l hl])).symm

theorem Frame.full (B : Frame W F) (a b : Option I → W → F) :
    Price (fun x y => B.op (fun l => a x l * b y l)) (Fintype.card W) := by
  simpa only [card_univ] using B.price a b univ (by simp)

def single (i : I) (p : W → F) (x : Option I) (l : W) : F := if x = some i then p l else 0

def keep (z : I → Bool) (b : Bool) (f : W → I → F) (x : Option I) (l : W) : F :=
  if Side z b x then value f x l else 0

def delta (f : W → I → F) (i : I) (g : (I → F) → F) (l : W) := f l i - g (f l)

def correction (z : I → Bool) (B : Frame W F) (f : W → I → F) (i : I)
    (g : (I → F) → F) (x y : Option I) :=
  if z i then B.op (fun l => keep z true f x l * single i (delta f i g) y l)
  else B.op (fun l => single i (delta f i g) x l * keep z false f y l)

theorem correction_price (z : I → Bool) (B : Frame W F) (f : W → I → F) (i : I)
    (g : (I → F) → F) : Price (correction z B f i g) (errors f i g).card := by
  have zero (l) (hl : l ∉ errors f i g) (x) : single i (delta f i g) x l = 0 := by
    simp [errors] at hl
    simp [single,delta,hl]
  unfold correction
  cases h : z i
  · simp only [Bool.false_eq_true,↓reduceIte]
    exact B.price (single i (delta f i g)) (keep z false f) _ (fun l hl x y => by rw [zero l hl,zero_mul])
  · simp only [↓reduceIte]
    exact B.price (keep z true f) (single i (delta f i g)) _ (fun l hl x y => by rw [zero l hl,mul_zero])

end Anchor
end
