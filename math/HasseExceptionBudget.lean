module

public import HassePrimeSupply

@[expose] public section

/-! Astra 6.2. Explicit power savings for the finite Hasse-interval
exception count at radius 1/(16√X). -/
noncomputable section
namespace HasseExceptionBudget

theorem floorWeight {L X : ℝ} (lp : 0<L) (xp : 0<X) (M : ℕ+) (fine : 64*L*Real.sqrt X≤(M:ℕ)) :
    let δ := RoundedPrimePhases.stride M L
    let m := ⌊1/(32*δ*Real.sqrt X)⌋₊
    1/(64*L*Real.sqrt X)≤(m:ℝ)/(M:ℕ) := by
  intro δ m
  have mp : 0<((M:ℕ):ℝ) := Nat.cast_pos.mpr M.pos
  have eq : 1/(32*δ*Real.sqrt X)=((M:ℕ):ℝ)/(32*L*Real.sqrt X) := by dsimp [δ,RoundedPrimePhases.stride];field_simp
  have two : 2≤1/(32*δ*Real.sqrt X) := by rw [eq,le_div_iff₀ (by positivity)];linarith only [fine]
  have fl := Nat.lt_floor_add_one (1/(32*δ*Real.sqrt X))
  change 1/(32*δ*Real.sqrt X)<(m:ℝ)+1 at fl
  rw [le_div_iff₀ mp,show 1/(64*L*Real.sqrt X)*(M:ℕ)=(1/(32*δ*Real.sqrt X))/2 by rw [eq];ring]
  linarith only [two,fl]

theorem power {A L X h B count : ℝ} (ap : 0<A) (lp : 0<L) (c₀ : 0≤count) (b₀ : 0≤B)
    (scale : X=A^100) (hmin : 1/(64*L*A^50)≤h) (bmax : B≤1/A^39) (period : L^2≤A^3)
    (bound : count*h≤1024*X*L*B^2) : count≤65536*A^75 := by
  have d : 0<64*L*A^50 := by positivity
  have z := (mul_le_mul_of_nonneg_left hmin c₀).trans bound
  rw [mul_one_div,div_le_iff₀ d] at z
  have zz := pow_le_pow_left₀ b₀ bmax 2
  have rr := mul_le_mul_of_nonneg_left zz (show 0≤1024*X*L by rw [scale];positivity)
  have cap := z.trans (mul_le_mul_of_nonneg_right rr d.le)
  rw [scale] at cap
  have eq : 1024*A^100*L*(1/A^39)^2*(64*L*A^50)=65536*A^72*L^2 := by field_simp [ap.ne'] <;> ring
  apply (cap.trans_eq eq).trans
  exact (mul_le_mul_of_nonneg_left period (by positivity : 0≤65536*A^72)).trans_eq (by ring)

end HasseExceptionBudget
#print axioms HasseExceptionBudget.floorWeight
#print axioms HasseExceptionBudget.power
