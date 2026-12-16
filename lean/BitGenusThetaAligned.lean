module

public import BitGenusThetaDisplayRank

@[expose] public section

/-! Normalize a pair of odd sections for simultaneous comparison.
The values vanish at different ordinary fibres. -/
noncomputable section
namespace BitGenusTheta
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
variable {X k K : Type} [Field k] [Field K]
open BitGenusThetaSections

namespace Display
variable {j : k →+* K} {P : k → K} (D : Display X j P)

structure Sheet (a : k) (f : X → K) : Prop where
  mem : f ∈ minus D.W D.i
  square : ∀ z, f z ^ 2 = branchValue P (D.q z) * linearValue j a (D.q z)^2

variable {D} {a b c : k} {f g : X → K}

theorem Sheet.vanish {x : X} (h : D.Sheet a f) (e : D.q x = some a) : f x = 0 := by
  apply eq_zero_of_pow_eq_zero (n := 2)
  simp [h.square,e,linearValue]

theorem Sheet.nonzero {x : X} (h : D.Sheet a f) (e : D.q x = some b) (n : P b ≠ 0)
    (ba : b ≠ a) : f x ≠ 0 := by
  intro z
  have t := h.square x
  rw [e,branchValue,linearValue,z,zero_pow (by decide : 2 ≠ 0)] at t
  exact mul_ne_zero n (pow_ne_zero _ ((map_ne_zero_iff j j.injective).mpr
    (sub_ne_zero.mpr ba))) t.symm

theorem Sheet.scale (h : D.Sheet a f) {r : K} (e : r^2 = 1) : D.Sheet a (r • f) :=
  ⟨(minus D.W D.i).smul_mem r h.mem,fun z => by
    rw [Pi.smul_apply,smul_eq_mul,mul_pow,e,one_mul,h.square]⟩

variable (D)

theorem sheet (ha : P a ≠ 0) : ∃ f, D.Sheet a f := by
  obtain ⟨f,m,h,s⟩ := D.odd _ ha
  exact ⟨f,⟨m,h⟩,s⟩

theorem aligned (ha : P a ≠ 0) (hb : P b ≠ 0) (ab : a ≠ b) :
    ∃ f g, D.Sheet a f ∧ D.Sheet b g ∧ ∀ z,
      f z * linearValue j b (D.q z) = g z * linearValue j a (D.q z) := by
  obtain ⟨c,hc,ne⟩ := D.many.exists_notMem_finite (show ({a,b} : Set k).Finite by simp)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at ne
  obtain ⟨x,hx⟩ := D.onto (some a)
  obtain ⟨y,hy⟩ := D.onto (some b)
  obtain ⟨u,hu⟩ := D.sheet ha
  obtain ⟨v,hv⟩ := D.sheet hb
  obtain ⟨w,hw⟩ := D.sheet (show P c ≠ 0 from hc)
  have ux := hu.vanish hx
  have vy := hv.vanish hy
  have vx := hv.nonzero hx ha ab
  have uy := hu.nonzero hy hb ab.symm
  let s := w y / u y
  let t := w x / v x
  let M := minus D.W D.i
  have linear : w = s • u + t • v := by
    apply sub_eq_zero.mp
    refine D.odd_zero hu.mem hv.mem ux uy vx vy
      (M.sub_mem hw.mem (M.add_mem (M.smul_mem _ hu.mem) (M.smul_mem _ hv.mem))) ?_ ?_
    · simp [ux,t,div_mul_cancel₀ _ vx]
    simp [vy,s,div_mul_cancel₀ _ uy]
  have hs : s^2 * (j b-j a)^2 = (j b-j c)^2 := by
    apply mul_left_cancel₀ hb
    rw [mul_left_comm,← map_sub,← map_sub]
    have r := hu.square y
    have q := hw.square y
    rw [hy,branchValue,linearValue] at r q
    rw [← r,← q,← mul_pow,show s * u y = w y from div_mul_cancel₀ _ uy]
  have ht : t^2 * (j a-j b)^2 = (j a-j c)^2 := by
    apply mul_left_cancel₀ ha
    rw [mul_left_comm,← map_sub,← map_sub]
    have r := hv.square x
    have q := hw.square x
    rw [hx,branchValue,linearValue] at r q
    rw [← r,← q,← mul_pow,show t * v x = w x from div_mul_cancel₀ _ vx]
  let r := s * ((j b - j a)/(j b - j c))
  let l := t * ((j a - j b)/(j a - j c))
  have align (z : X) : r^2 = 1 ∧ l^2 = 1 ∧
      r * u z * linearValue j b (D.q z) = l * v z * linearValue j a (D.q z) := by
    have form (k : _) : linearValue j k (D.q z) = j ((D.q z).getD 0) - j k := by
      cases D.q z <;> simp [linearValue]
    have U := hu.square z
    have V := hv.square z
    have W := hw.square z
    rw [linear,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at W
    simp only [form] at U V W ⊢
    exact odd_align (j.injective.ne ab.symm) (j.injective.ne ne.1) (j.injective.ne ne.2)
      hs ht U V W D.two
  exact ⟨_,_,hu.scale (align x).1,hv.scale (align x).2.1,fun z => (align z).2.2⟩

end Display
end BitGenusTheta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Display.aligned
