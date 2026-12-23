import FlatSelection
import FlatMatching

/-! Slicing on arbitrary extra equations costs at most four per new normal.
The variational cap descends to all subspaces in intrinsic coordinates. -/
namespace AffineCoverRank.Flats
open Finset Module
noncomputable section
variable {n m : ℕ}

lemma local_bottom (f : Cube n → ℝ) (b : Cube n) : sp f ≤ localSp f ⊥ b := by
  let a := (hasRep f ⊥ b).some
  have e : a.g = f := funext fun x => a.agree _ (by rw [perp_bot]; trivial)
  exact (congrArg sp e.symm).le.trans a.count.le

private lemma retain (f : Cube n → ℝ) (b : Cube n) (H K : Space n) :
    ∃ c, c+b ∈ perp H ∧ localSp f H b ≤ 4^dim K * localSp f (H ⊔ K) c := by
  classical
  let P := tr (inc K)
  let S := univ.filter fun x => x+b ∈ perp H
  obtain ⟨c,hc,hmax⟩ := exists_max_image S (localSp f (H ⊔ K))
    ⟨b,mem_filter.mpr ⟨mem_univ _,by simp [add_self_cube]⟩⟩
  let M := localSp f (H ⊔ K) c
  have ex (y : Cube (dim K)) : ∃ g : Cube n → ℝ, sp g ≤ M * 2^dim K ∧
      ∀ x ∈ S, g x = if y = P x then f x else 0 := by
    by_cases hy : ∃ z ∈ S, P z = y
    · obtain ⟨z,hz,rfl⟩ := hy
      let a := (hasRep f (H ⊔ K) z).some
      refine ⟨a.g * mask K z,(sp_mul_le _ _).trans
        (Nat.mul_le_mul (a.count.le.trans (hmax z hz)) (mask_sp K z)),fun x hx => ?_⟩
      have e : x+z ∈ perp K ↔ P z = P x := by
        rw [perp,LinearMap.mem_ker,map_add,add_eq_zero_iff_eq',eq_comm]
      rw [Pi.mul_apply,mask]
      split
      · next h =>
        have hxz : x+z ∈ perp (H ⊔ K) := by
          rw [perp_sup]; exact ⟨plus_mem (mem_filter.mp hx).2
            (by rw [add_comm]; exact (mem_filter.mp hz).2),h⟩
        rw [a.agree x hxz,mul_one,ite_eq_left (e.mp h)]
      · next h => rw [mul_zero,ite_eq_right (mt e.mpr h)]
    refine ⟨0,by simp [sp,wsupp,walsh],fun x hx => ?_⟩
    rw [ite_eq_right (fun h => hy ⟨x,hx,h.symm⟩)]; rfl
  choose g hg he using ex
  have eq (x) (hx : x+b ∈ perp H) : f x = (∑ y, g y) x := by
    rw [Finset.sum_apply]; simp [he _ x (mem_filter.mpr ⟨mem_univ _,hx⟩)]
  refine ⟨c,(mem_filter.mp hc).2,(local_le eq).trans ((sp_sum_le _ _).trans
    ((sum_le_sum (s := univ) fun y _ => hg y).trans_eq ?_))⟩
  rw [sum_const,card_univ,smul_eq_mul,show Fintype.card (Cube (dim K)) = 2^dim K by simp [ZMod.card]]
  change _ = 4^dim K * M
  rw [show (4:ℕ) = 2*2 by norm_num,mul_pow]; ring

lemma subslice (f : Cube n → ℝ) (b : Cube n) {H J : Space n} (h : H ≤ J) :
    ∃ c, c+b ∈ perp H ∧ 4^dim H * localSp f H b ≤ 4^dim J * localSp f J c := by
  obtain ⟨P,hp⟩ := H.exists_isCompl
  let K := P ⊓ J
  have eq : H ⊔ K = J := by
    change H ⊔ P ⊓ J = J
    rw [← sup_inf_assoc_of_le _ h,hp.sup_eq_top,top_inf_eq]
  have ez : H ⊓ K = ⊥ := by rw [show K = P ⊓ J from rfl,← inf_assoc,hp.inf_eq_bot,bot_inf_eq]
  have ed : dim H + dim K = dim J := by rw [dim_mod,eq,ez]; simp [dim]
  obtain ⟨c,hc,e⟩ := retain f b H K
  rw [eq] at e
  refine ⟨c,hc,(Nat.mul_le_mul_left _ e).trans_eq ?_⟩
  rw [← mul_assoc,← pow_add,ed]

private lemma map_rank (A : Cube n →ₗ[ZMod 2] Cube m) (W : Space n) :
    dim (W.map A) + dim (W ⊓ LinearMap.ker A) = dim W := by
  have h := (A.comp W.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp] at h
  have e := (W.equivSubtypeMap ((LinearMap.ker A).comap W.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype] at e
  rwa [e] at h

lemma rank_transfer (A : Cube n →ₗ[ZMod 2] Cube m) (W : Space n) (L : Space m) :
    (dim (W.map A ⊓ L) : ℝ) = dim (W ⊓ L.comap A) - (dim (W ⊓ LinearMap.ker A) : ℝ) := by
  have e : (W ⊓ L.comap A).map A = W.map A ⊓ L := by
    ext y; simp only [Submodule.mem_map,Submodule.mem_inf,Submodule.mem_comap]
    exact ⟨by rintro ⟨x,⟨hx,he⟩,rfl⟩; exact ⟨⟨x,hx,rfl⟩,he⟩,
      by rintro ⟨⟨x,hx,rfl⟩,he⟩; exact ⟨x,⟨hx,he⟩,rfl⟩⟩
  have h : LinearMap.ker A ≤ L.comap A := fun x hx => by
    rw [Submodule.mem_comap,LinearMap.mem_ker.mp hx]; exact L.zero_mem
  have he := map_rank A (W ⊓ L.comap A)
  rw [e,inf_assoc,inf_eq_right.mpr h] at he
  rw [eq_sub_iff_add_eq]; exact_mod_cast he

lemma spread_transfer {I : Type*} [Fintype I] (W : I → Space n) (H : Space n)
    (A : Cube n →ₗ[ZMod 2] Cube m) (hs : Function.Surjective A) (hk : LinearMap.ker A = H)
    (T : ℝ) (ht : 0 < T) (p : I → ℝ) (hn : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    (cap : ∀ J, H ≤ J → T * (∑ i, p i * ((dim (W i ⊓ J) : ℝ) - dim (W i ⊓ H))) ≤
      (dim J : ℝ) - dim H) : Spread (fun i => (W i).map A) T p := by
  refine ⟨ht,hn,hp,fun L => ?_⟩
  have h : H ≤ L.comap A := by
    rw [← hk]; intro x hx; rw [Submodule.mem_comap,LinearMap.mem_ker.mp hx]; exact L.zero_mem
  have e := rank_transfer A ⊤ L
  rw [Submodule.map_top,LinearMap.range_eq_top.mpr hs,top_inf_eq,top_inf_eq,top_inf_eq,hk] at e
  simp_rw [rank_transfer A, hk]
  exact (cap _ h).trans_eq e.symm

lemma local_pullback (f : Cube n → ℝ) (A : Cube m →ₗ[ZMod 2] Cube n) (b : Cube n)
    (W : Space n) (x : Cube m) :
    localSp (fun y => f (A y + b)) (W.map (tr A)) x ≤ localSp f W (A x + b) := by
  let a := (hasRep f W (A x + b)).some
  refine le_trans ?_ ((sp_affine a.g A b).trans a.count.le)
  apply local_le
  intro y hy
  rw [perp_map,Submodule.mem_comap,map_add] at hy
  exact (a.agree _ (by rw [add_add_add_comm,add_self_cube,add_zero]; exact hy)).symm

end
end AffineCoverRank.Flats
