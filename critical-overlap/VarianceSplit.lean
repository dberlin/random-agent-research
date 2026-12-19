module
public import MaskChannel

@[expose] public section
namespace CriticalOverlap.CriticalSource
noncomputable section
open Real
open scoped Classical

variable (s : CriticalSource)

def rho := s.r * (1 - s.r) * (log 2)^2 / s.walk.sigma^2

private lemma sigma_sq {α : Type} [Fintype α] (p : Walk α) :
    p.sigma ^ 2 = ∑ x, p.w x * p.z x ^ 2 := sq_sqrt p.spread.le

theorem blend_variance (ha : 1/2 < s.a) :
    (s.maskWalk.sigma / s.walk.sigma)^2 + ((s.inputWalk ha).sigma / s.walk.sigma)^2 = 1 := by
  rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 s.walk.sigma_pos.ne'), one_mul,
    sigma_sq, sigma_sq, sigma_sq]
  simp [Fintype.sum_prod_type, maskWalk, inputWalk, walk, bit, reveal]
  ring

private lemma mask_weight_sq : (s.maskWalk.sigma / s.walk.sigma)^2 = s.rho := by
  rw [div_pow, rho, sigma_sq]
  congr 1
  simp [maskWalk, reveal]
  ring

theorem rho_mem (ha : 1/2 < s.a) : 0 < s.rho ∧ s.rho < 1 := by
  rw [← s.mask_weight_sq]
  refine ⟨sq_pos_of_pos (div_pos s.maskWalk.sigma_pos s.walk.sigma_pos), ?_⟩
  exact lt_of_lt_of_eq (lt_add_of_pos_right _
    (sq_pos_of_pos (div_pos (s.inputWalk ha).sigma_pos s.walk.sigma_pos))) (s.blend_variance ha)

theorem mask_weight : s.maskWalk.sigma / s.walk.sigma = √s.rho := by
  rw [← s.mask_weight_sq, sqrt_sq (div_pos s.maskWalk.sigma_pos s.walk.sigma_pos).le]

theorem input_weight (ha : 1/2 < s.a) : (s.inputWalk ha).sigma / s.walk.sigma = √(1-s.rho) := by
  have h := s.blend_variance ha
  rw [s.mask_weight_sq, add_comm] at h
  rw [← eq_sub_of_add_eq h, sqrt_sq (div_pos (s.inputWalk ha).sigma_pos s.walk.sigma_pos).le]

end
end CriticalOverlap.CriticalSource
