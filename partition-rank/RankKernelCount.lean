module

public import RankSequential

@[expose] public section
noncomputable section
namespace PartitionRank.Release
open Classical Finset

variable {F V W X : Type*} [Field F] [Fintype V] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [Fintype W] [Fintype X]

theorem kernel_count [DecidableEq W] (L : V →ₗ[F] W) :
    Fintype.card V ≤ Fintype.card W * Fintype.card {x : V // L x = 0} := by
  let R := Set.range L
  choose f hf using fun a : R => a.property
  let a (v : V) : R := ⟨L v,v,rfl⟩
  let g (v : V) : W × {x : V // L x = 0} :=
    (L v,⟨v - f (a v),by rw [map_sub,hf]; exact sub_self _⟩)
  rw [← Fintype.card_prod]
  apply Fintype.card_le_of_injective g
  intro v w e
  have h : a v = a w := Subtype.ext (congrArg Prod.fst e)
  have eq : v - f (a v) = w - f (a w) := congrArg (fun u => u.2.val) e
  rw [h] at eq; simpa using congrArg (· + f (a w)) eq

omit [Fintype W] [AddCommGroup W] [Module F W] in
theorem thin_image (g : V →ₗ[F] X → F) (m : ℕ)
    (cap : ∀ v, (univ.filter fun a => g v a ≠ 0).card ≤ m) :
    ∃ P : Finset X, P.card ≤ 2*m ∧ ∀ v a, a ∉ P → g v a = 0 := by
  let P := univ.filter fun a => ∃ v, g v a ≠ 0
  refine ⟨P,?_,fun v a ha => by_contra fun ne => ha (mem_filter.mpr ⟨mem_univ _,v,ne⟩)⟩
  let hit (a : X) (v : V) := if g v a ≠ 0 then 1 else (0:ℕ)
  have lower (a : X) (ha : a ∈ P) : Fintype.card V ≤ 2 * ∑ v, hit a v := by
    obtain ⟨w,hw⟩ := (mem_filter.mp ha).2
    have eq := Equiv.sum_comp (Equiv.addRight w) (hit a)
    rw [two_mul,← eq]
    conv => rhs; rhs; rw [eq]
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v : V, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro v _
        by_cases h : g v a = 0
        · simp [hit,h,hw]
        · rw [show hit a v = 1 by simp [hit,h]]; exact Nat.le_add_left _ _
  have upper (v : V) : ∑ a ∈ P, hit a v ≤ m := by
    unfold hit
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    exact (card_le_card (filter_subset_filter _ (subset_univ P))).trans (cap v)
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := V))
  calc
    _ = ∑ _a ∈ P, Fintype.card V := by simp
    _ ≤ ∑ a ∈ P, 2 * ∑ v, hit a v := sum_le_sum lower
    _ = 2 * ∑ v, ∑ a ∈ P, hit a v := by rw [← mul_sum,sum_comm]
    _ ≤ 2 * ∑ _v : V, m := Nat.mul_le_mul_left _ (sum_le_sum fun v _ => upper v)
    _ = _ := by simp [mul_assoc,mul_comm,mul_left_comm]

omit [Fintype V] [AddCommGroup V] [Module F V] in
theorem card_inc {p q : V → Prop} [Fintype {v // p v}] [Fintype {v // q v}]
    (h : ∀ v, p v → q v) : Fintype.card {v // p v} ≤ Fintype.card {v // q v} :=
  Fintype.card_le_of_injective (fun v => ⟨v.val,h _ v.property⟩)
    (fun _ _ e => Subtype.ext (congrArg (fun v : {v // q v} => v.val) e))

theorem sparse_kernel [Fintype F] {b m : ℕ} (L : V →ₗ[F] Fin b → F) (g : V →ₗ[F] X → F)
    (cap : ∀ v, L v = 0 → (univ.filter fun a => g v a ≠ 0).card ≤ m) :
    Fintype.card V ≤ Fintype.card F ^ (b + 2*m) * Fintype.card {v : V // g v = 0} := by
  let G := g.comp (LinearMap.ker L).subtype
  obtain ⟨P,hp,off⟩ := thin_image G m (fun v => cap _ v.property)
  let A : V →ₗ[F] (↥P → F) :=
    { toFun := fun v a => g v a
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have inc : ∀ v, (L.prod A) v = 0 → g v = 0 := by
    intro v h
    have hl : L v = 0 := congrArg Prod.fst h
    have ha : A v = 0 := congrArg Prod.snd h
    funext a
    by_cases e : a ∈ P
    · exact congrFun ha ⟨a,e⟩
    · exact off ⟨v,hl⟩ a e
  have c := kernel_count (L.prod A)
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    ← pow_add] at c
  refine c.trans (Nat.mul_le_mul (Nat.pow_le_pow_right Fintype.card_pos (Nat.add_le_add_left hp _)) ?_)
  exact card_inc inc

end PartitionRank.Release
end
