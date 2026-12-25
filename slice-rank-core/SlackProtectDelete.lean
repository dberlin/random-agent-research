module

public import SlackProtectAxis
public import SlackProtectMove

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical Proxy
variable {I J F : Type} [Field F] {X : I → Type} {q e m : ℕ}

namespace Box
variable {D : Box F X} {s : I} {u : X s} {a b : X s → F}

/-- Update exactly one side, keeping the dependency of its decoder on the retained set. -/
private theorem replace_side (D : Box F X) (s : I) (S : Finset (X s)) (L : Decoder F S) :
    ∃ C : Box F X, C.letters s = S ∧ (C.decoder s).lift = L.lift ∧
      ∀ i, i ≠ s → C.letters i = D.letters i ∧ (C.decoder i).lift = (D.decoder i).lift := by
  let f (i : I) : Σ S : Finset (X i), Decoder F S := ⟨D.letters i,D.decoder i⟩
  let g := Function.update f s ⟨S,L⟩
  refine ⟨⟨fun i => (g i).1,fun i => (g i).2⟩,?_,?_,?_⟩
  · simp [g]
  · exact congrArg (fun z : Σ A : Finset (X s), Decoder F A => z.2.lift)
      (show g s = ⟨S,L⟩ by simp [g])
  · intro i ne
    exact ⟨by simp [g,f,ne],congrArg (fun z : Σ A : Finset (X i), Decoder F A => z.2.lift)
      (show g i = f i by simp [g,ne])⟩

variable [Fintype I] [∀ i, Fintype (X i)]

private theorem cut_box (D : Box F X) (s : I) (u : X s) (hu : u ∈ D.letters s)
    (a : X s → F) (one : a u = 1) (supp : ∀ v ∉ D.letters s, a v = 0) :
    ∃ (C : Box F X) (b : X s → F), C.letters ≤ D.letters ∧
      (C.letters s).card < (D.letters s).card ∧ (∀ v ∈ C.letters s, b v = 0) ∧
      (∀ A : Box F X, A.Inside D → u ∉ A.letters s → (∀ y, a ⬝ᵥ (A.decoder s).lift y = 0) → A.Inside C) ∧
      ∀ T : (∀ i, X i) → F, ∀ x, C.project T x = D.project T x -
        b (x s) * ∑ v, a v * D.project T (Function.update x s v) := by
  let b := (D.decoder s).lift (Pi.single u 1)
  obtain ⟨L,hL⟩ := erase_decoder (D.decoder s) u hu a one supp
  obtain ⟨C,coord,lift,rest⟩ := replace_side D s _ L
  have sub : C.letters ≤ D.letters := by
    intro i
    by_cases h : i = s
    · subst i; rw [coord]; exact Finset.erase_subset _ _
    · exact (rest i h).1.le
  refine ⟨C,b,sub,by rw [coord]; exact Finset.card_erase_lt_of_mem hu,?_,?_,?_⟩
  · intro v hv
    rw [coord] at hv
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hv
    simp [b,(D.decoder s).section_eq _ v mem,ne]
  · intro A h miss kill
    constructor
    · intro i
      by_cases k : i = s
      · subst i
        rw [coord]
        exact fun v hv => Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,h.coords s hv⟩
      · rw [(rest i k).1]; exact h.coords i
    · intro i y hy
      have fixed := (fixed_iff _ _).mp (h.images i hy)
      rw [fixed_iff]
      by_cases k : i = s
      · subst i
        rw [lift,hL,LinearMap.comp_apply,fixed]
        have hz := kill y
        rw [(fixed_iff _ _).mp hy] at hz
        change y - (a ⬝ᵥ y) • b = y
        rw [hz,zero_smul,sub_zero]
      · rw [(rest i k).2,fixed]
  · intro T x
    have eq : C.project T = C.axis s (D.project T) := by
      rw [← C.decode_eq T Finset.univ.toList (by simp)]
      apply Rect.reconstruct
      · intro y hy
        simp only [axis,LinearMap.coe_mk,AddHom.coe_mk,(C.decoder s).section_eq _ _ (hy s),
          Function.update_eq_self]
        exact D.project_agree T y (fun i => sub i (hy i))
      · intro i
        suffices C.axis i (C.axis s (D.project T)) = C.axis s (D.project T) from congrFun this
        by_cases k : i = s
        · subst i; exact (Inside.refl C).axis_fix _ _
        have same : C.axis i (D.project T) = D.project T := by
          funext z
          change (C.decoder i).lift (fun v => D.project T (Function.update z i v)) (z i) = _
          rw [(rest i k).2]
          exact congrFun (D.project_fix T i) z
        rw [axis_commute _ _ _ k,same]
      · simp
    have fixed : (D.decoder s).lift (fun v => D.project T (Function.update x s v)) =
        (fun v => D.project T (Function.update x s v)) := by
      funext v
      simpa only [axis,LinearMap.coe_mk,AddHom.coe_mk,Function.update_idem,Function.update_self]
        using congrFun (D.project_fix T s) (Function.update x s v)
    rw [eq]
    simp only [axis,LinearMap.coe_mk,AddHom.coe_mk,lift,hL,LinearMap.comp_apply,fixed,cut,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul,dotProduct,Function.update_eq_self,b]
    rw [mul_comm]

end Box

variable [Fintype I] [Nonempty I] [Fintype J] [∀ i, Fintype (X i)]
    (T : J → (∀ i, X i) → F)

def Good (q e : ℕ) (D : Box F X) : Prop :=
  ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E),
    Same q e (fun x => ∑ j, c j * g (T j x)) (fun x => ∑ j, c j * g (D.project (T j) x)) D.letters

private theorem decrease (hn : 3 ≤ Fintype.card I - 1) (A B D : Box F X)
    (ha : A.Inside D) (hb : B.Inside D) (hd : Good T q e D) (s : I)
    (hp : ProfileBound (fun j => D.project (T j)) s q e m)
    (large : m + 2*(A.side+B.side) < (D.letters s).card) :
    ∃ C : Box F X, A.Inside C ∧ B.Inside C ∧ Good T q e C ∧
      ∑ i, (C.letters i).card < ∑ i, (D.letters i).card := by
  obtain ⟨W,codim,kill⟩ := hp
  have bound : m + 2*((A.letters s).card+(B.letters s).card) < (D.letters s).card := by
    have := A.card_le_side s
    have := B.card_le_side s
    omega
  obtain ⟨u,hu,au,bu,a,hw,one,supp,pa,pb⟩ :=
    protected_relation (A.decoder s) (B.decoder s) W codim bound
  obtain ⟨C,b,sub,lt,off,inside,eq⟩ := Box.cut_box D s u hu a one supp
  refine ⟨C,inside A ha au pa,inside B hb bu pb,?_,Finset.sum_lt_sum
    (fun i _ => Finset.card_le_card (sub i)) ⟨s,Finset.mem_univ _,lt⟩⟩
  intro E _ g c
  apply (hd E g c).trans _ sub
  let U := fun x => ∑ j, c j * g (D.project (T j) x)
  let V := fun x => ∑ j, c j * g (C.project (T j) x)
  have step (x) : V x = U x - g (b (x s)) * ∑ v, g (a v) * U (Function.update x s v) := by
    simp only [V,U,eq,map_sub,map_mul,map_sum,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have zero (v) (hv : v ∈ C.letters s) : g (b v) = 0 := by rw [off v hv,map_zero]
  have k := kill a hw E g c
  change Same q e U V C.letters
  exact ⟨move (U := U) hn s (fun v => g (a v)) 0 (fun v => -g (b v)) k
      (fun v hv => by simp [zero v hv]) (by simp) (by simp [step,sub_eq_add_neg]),
    move (U := U) hn s (fun v => g (a v)) (fun v => g (b v)) (fun v => g (b v)) k
      zero step (by simp [step])⟩

/-- Minimize total side length among protected, transport-equivalent boxes.
Any oversized axis admits a strict decrease from its own profile kernel. -/
theorem good_box (hn : 3 ≤ Fintype.card I - 1) (A B : Box F X)
    (profiles : ∀ (U : J → (∀ i, X i) → F) (s : I), ProfileBound U s q e m) :
    ∃ C : Box F X, Good T q e C ∧ A.Inside C ∧ B.Inside C ∧ C.side ≤ m + 2*(A.side+B.side) := by
  let full : Box F X := ⟨fun _ => Finset.univ,
    fun _ => ⟨LinearMap.id,fun y z h => funext fun v => h v (Finset.mem_univ _),fun _ _ _ => rfl⟩⟩
  have inside (P : Box F X) : P.Inside full :=
    ⟨fun _ => Finset.subset_univ _,fun _ _ _ => (fixed_iff _ _).mpr rfl⟩
  have good : Good T q e full := by
    have eq (j) : full.project (T j) = T j := funext fun x => full.project_agree _ x (by simp [full])
    intro E _ g c
    simp only [eq]
    exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ => id,fun _ _ _ _ _ _ _ _ _ _ _ => id⟩
  have start : ∃ n, ∃ C : Box F X, A.Inside C ∧ B.Inside C ∧ Good T q e C ∧
      ∑ i, (C.letters i).card = n := ⟨_,full,inside A,inside B,good,rfl⟩
  obtain ⟨C,ca,cb,gc,hc⟩ := Nat.find_spec start
  refine ⟨C,gc,ca,cb,Finset.sup_le fun s _ => ?_⟩
  by_contra! big
  obtain ⟨D,da,db,gd,lt⟩ := decrease T hn A B C ca cb gc s (profiles _ s) big
  exact (Nat.find_min start (lt.trans_eq hc)) ⟨D,da,db,gd,rfl⟩

#check good_box
#print axioms good_box
end SliceCore.Block.Rectangular.Slack
