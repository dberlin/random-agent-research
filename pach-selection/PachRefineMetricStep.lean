module

public import PachRefineSchur

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Matrix Real Module
open scoped InnerProductSpace
variable {d : ℕ}

def jac (P : Map d) (Y : Fin d → Space d) (S : Finset (Fin d)) := (gramOn (P ∘ Y) S).det

def potential (P : Fin d → Map d) (Y : Fin d → Space d) (S : Finset (Fin d)) :=
  ∑ i, log (jac (P i) Y S)

lemma residual_le (P : Map d) (large : ∀ v, ‖v‖ ≤ ‖P v‖) (Y : Fin d → Space d) (S : Finset (Fin d))
    (X : Space d) : ‖(sp Y S)ᗮ.starProjection X‖ ≤ ‖(sp (P ∘ Y) S)ᗮ.starProjection (P X)‖ := by
  obtain ⟨w,hw,eq⟩ := pull P Y S X
  rw [eq]
  have drop : (sp Y S)ᗮ.starProjection w = 0 := by
    rw [Submodule.starProjection_orthogonal_val,(sp Y S).starProjection_eq_self_iff.mpr hw,sub_self]
  have bound : ‖(sp Y S)ᗮ.starProjection (X-w)‖ ≤ ‖X-w‖ :=
    (sp Y S)ᗮ.norm_orthogonalProjectionOnto_apply_le _
  rw [map_sub,drop,sub_zero] at bound
  exact bound.trans (large _)

lemma jac_lower (P : Map d) (large : ∀ v, ‖v‖ ≤ ‖P v‖) (Y : Fin d → Space d) (S : Finset (Fin d)) :
    (gramOn Y S).det ≤ jac P Y S := by
  have inj : Set.InjOn Fin.val (↑S : Set (Fin d)) := fun _ _ _ _ e => Fin.ext e
  rw [jac,det_gramOn_eq_prod _ inj,det_gramOn_eq_prod _ inj]
  refine prod_le_prod₀ (fun i _ => sq_nonneg _) fun i _ => ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (residual_le P large Y (prev Fin.val S i) (Y i)) 2

lemma jac_update (P : Map d) (Y : Fin d → Space d) {i : Fin d} {S : Finset (Fin d)} (fresh : i ∉ S)
    (X : Space d) : jac P (Function.update Y i X) (insert i S) =
      ‖(sp (P ∘ Y) S)ᗮ.starProjection (P X)‖^2 * jac P Y S := by
  let Z := P ∘ Function.update Y i X
  have keep : (fun j : S => Z j) = fun j : S => (P ∘ Y) j := by
    funext j
    exact congrArg P (Function.update_of_ne (show j.val ≠ i from fun h => fresh (h ▸ j.property)) _ _)
  have span : sp Z S = sp (P ∘ Y) S := by unfold sp; rw [keep]
  have gram : gramOn Z S = gramOn (P ∘ Y) S := by unfold gramOn; rw [keep]
  change (gramOn Z (insert i S)).det = _
  rw [det_gramOn_insert _ fresh,span,gram,show Z i = P X by simp [Z],jac]

lemma potential_step {T : Fin d → Mat d} {P : Fin d → Map d} (metric : ∀ i, Dual (T i) (P i))
    {budget r : ℝ} (rp : 0 < r) (Y : Fin d → Space d) {S : Finset (Fin d)}
    (pos : 0 < (gramOn Y S).det) {i : Fin d} (fresh : i ∉ S) (X : Space d)
    {L : Plane d} (adm : admissible T budget L) (cut : L ≤ (sp Y S)ᗮ)
    (hit : r < ‖L.starProjection X‖^2) :
    0 < (gramOn (Function.update Y i X) (insert i S)).det ∧
    potential P Y S + d*log r-budget ≤ potential P (Function.update Y i X) (insert i S) := by
  obtain ⟨u,hu,unit,proj⟩ := witness cut (rp.trans hit)
  have projected (w) (hw : w ∈ sp Y S) : r ≤ ⟪u,X-w⟫_ℝ^2 := by rw [proj w hw]; exact hit.le
  constructor
  · have nz : (sp Y S)ᗮ.starProjection X ≠ 0 := by
      intro eq
      rw [Submodule.starProjection_orthogonal_val,sub_eq_zero] at eq
      have h := projected _ ((sp Y S).starProjection_apply_mem X)
      rw [← eq,sub_self,inner_zero_right] at h
      exact rp.not_ge (by simpa using h)
    have eq := jac_update (LinearMap.id : Map d) Y fresh X
    have gain : 0 < ‖(sp Y S)ᗮ.starProjection X‖^2 * (gramOn Y S).det :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.mpr nz)) pos
    exact lt_of_lt_of_eq gain eq.symm
  have lower (j) : log (jac (P j) Y S)+log r-log (quad (T j) u) ≤
      log (jac (P j) (Function.update Y i X) (insert i S)) := by
    have old := pos.trans_le (jac_lower (P j) (metric j).large Y S)
    have pay := (metric j).pos _ unit
    rw [jac_update _ _ fresh,add_sub_assoc,← log_div rp.ne' pay.ne',add_comm,
      ← log_mul (div_pos rp pay).ne' old.ne']
    exact log_le_log (mul_pos (div_pos rp pay) old)
      (mul_le_mul_of_nonneg_right (schur (metric j) Y S X u unit projected) old.le)
  have sum := sum_le_sum (s := univ) fun j _ => lower j
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  exact (sub_le_sub_left (adm _ hu unit) _).trans sum

end PachSelection.Refine
