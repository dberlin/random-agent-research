import HashedBatch
import SelectScopes
import ProjectRank
import FlattenScopes

/-! One width-halving step. Scope choices, equations and simultaneous
restriction maps are outputs, not assumptions. -/
namespace AffineCoverRank.Flats
open Finset
noncomputable section
variable {d w M : ℕ} {I : Type} [Fintype I]

/-- Given lists of the exceptional answers of the current tests, select at
most `2(r+w)/w` tests. A rank threshold `r` beyond the input support and
restriction cost forces either a direct bound or width halving. -/
theorem halve (h : Cube d → ℝ) (T : I → Cube d → ℝ) (W : I → Space d)
    (B : ∀ i, Finset (Cube (dim (W i)))) (a r : ℕ)
    (width : ∀ i, dim (W i) ≤ w)
    (depends : ∀ i x y, x+y ∈ perp (W i) → T i x = T i y)
    (bad : ∀ i x, T i x ≠ 1 → tr (inc (W i)) x ∈ B i)
    (sizes : ∀ i, (B i).card ^ 2 ≤ 2 ^ a) (price : ∀ i, sp (h*T i) ≤ M)
    (threshold : ∀ t : ℕ, t*w ≤ 2*(r+w) → 2^(t*a) * (2 * sp h) ≤ 2^r) :
    ∃ t : ℕ, t*w ≤ 2*(r+w) ∧
      (sp h ≤ 4^(t*a) * (2*(t*w)*M) ∨
       ∃ (g : Cube d → ℝ) (L : Cube d →ₗ[ZMod 2] Cube d) (c : Cube d),
         sp g ≤ sp h ∧ sp h ≤ 4^(t*a) * sp g ∧
         ∀ i, 2 * dim ((W i).map (tr L)) ≤ w ∧
           (∀ x y, x+y ∈ perp ((W i).map (tr L)) → T i (L x+c) = T i (L y+c)) ∧
           sp (g * (fun x => T i (L x+c))) ≤ (1 + 2^w * (2*(t*w))) * M) := by
  classical
  obtain ⟨S,count,chosen⟩ := select_scopes W width r
  let V := fun i : S => W i
  obtain ⟨n,group,v,hn,span,coords⟩ := flatten_scopes V
  have bits : (∑ _i : S, a) = S.card*a := by simp
  have equations : n ≤ S.card*w := by
    rw [hn]
    calc
      _ ≤ ∑ _i : S, w := sum_le_sum fun i _ => width i
      _ = _ := by simp
  have err : 2*n*M ≤ 2*(S.card*w)*M := by gcongr
  have step := hashed_batch h (fun i : S => T i) (fun i => dim (V i)) (fun _ => a)
    (fun i => tr (inc (V i))) (fun i => B i) group v coords
    (fun i => bad i) (fun i => sizes i) (fun i => price i)
  rw [bits,span] at step
  refine ⟨S.card,count,?_⟩
  rcases step with stop|⟨narrow,g,L,c,high,low,image,cost⟩
  · exact Or.inl (stop.trans (Nat.mul_le_mul_left _ err))
  have small : ∀ i, 2 * dim ((⨆ j, V j) ⊔ W i) ≤ 2 * dim (⨆ j, V j) + w := by
    apply chosen.resolve_left
    intro large
    exact (not_le_of_gt (narrow.trans_le (threshold _ count))) (Nat.pow_le_pow_right (by decide) large)
  have fiber (y) : (∃ x, L x + c = y) ↔ y+c ∈ perp (⨆ j, V j) := by
    rw [image,joint_zero]
    exact forall_congr' fun i => by rw [map_add,add_eq_zero_iff_eq']
  refine Or.inr ⟨g,L,c,high,low,fun i => ⟨?_,?_,?_⟩⟩
  · have := image_rank L c _ fiber (W i)
    have := small i
    omega
  · intro x y hxy
    rw [perp_map,Submodule.mem_comap,map_add] at hxy
    apply depends i
    rwa [add_add_add_comm,add_self_cube,add_zero]
  · have sparse := (small_test (T i) (W i) (depends i)).trans
      (Nat.pow_le_pow_right (by decide) (width i))
    exact (cost _).trans ((Nat.add_le_add (price i) (Nat.mul_le_mul sparse err)).trans_eq (by ring))

end
end AffineCoverRank.Flats
