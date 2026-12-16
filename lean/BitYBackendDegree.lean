module

public import BitYBackendCall

@[expose] public section

/-! Every actual resident proposal uses subexponential bit widths and
has subexponentially many binary seeds. -/
namespace BitYBackend
open Filter Real IntegerInputScales
open LiteralPublicOrder (Word)
open BitArchiveProductCost (mass)
open LateAuxiliarySchedule (du)
open NativeInitializedField (Proposal)
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000

theorem binary {δ : ℝ} (pos : 0<δ) :
    BitYSparse.Small (fun N=>2^(ActualFieldDegree.degree δ N)) := by
  intro η hp
  let d := ActualFieldDegree.degree δ
  let v := fun N => (D N)^(1/3:ℝ)
  have lim : Tendsto (fun N => (d N:ℝ)/v N) atTop (𝓝 δ) :=
    (ActualFieldDegree.scale pos).1
  have price : Tendsto (fun N => (d N:ℝ)/v N*(log 2 * (lam N)⁻¹)) atTop (𝓝 0) := by
    simpa only [mul_zero] using! lim.mul (lamTop.inv_tendsto_atTop.const_mul (log 2))
  filter_upwards [geometry,price.eventually (gt_mem_nhds hp)] with N geo cost
  have vp : 0<v N := Real.rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _
  have lp := zero_lt_one.trans_le geo.2.1
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  calc
    _ = (d N:ℝ)/v N*(log 2*(lam N)⁻¹) * H N := by
      change (d N:ℝ)*log 2 = _ * (v N * lam N)
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right cost.le (show 0≤v N*lam N by positivity)

theorem mass_length (p : Word) (u : ℕ) (ok : ∀ x∈p,Int.natAbs x≤u) : mass p ≤ p.length*u := by
  induction p with
  | nil => simp [mass]
  | cons a p ih =>
    rw [mass,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih fun _ h=>ok _ (List.mem_cons_of_mem _ h)) (ok a List.mem_cons_self)

theorem power_size (x n : ℕ) : (x^n).size≤n*x.size+1 := by
  have h := Nat.size_le_size (Nat.pow_le_pow_left (Nat.lt_size_self x).le n)
  rwa [←pow_mul,Nat.size_pow,mul_comm x.size] at h

def coeffBits (b : ℕ) := b+(b+(b*b+1))

theorem low_height {N n : ℕ} (P : Proposal N n) (bound : n+2≤N.size)
    (coeff : ∀ i,(P.form i).natAbs≤N) :
    (mass (LiteralPhysicalFieldData.low P)).size ≤ coeffBits N.size := by
  have tall : P.A.natAbs≤N := coeff _
  have h := mass_length (LiteralPhysicalFieldData.low P) (N*N^N.size) (by
    intro x mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    rw [Int.natAbs_mul,Int.natAbs_pow]
    exact Nat.mul_le_mul (coeff _) ((Nat.pow_le_pow_left tall _).trans
      (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (by intro e; subst N; simp at bound)) (by omega))))
  rw [LiteralPhysicalFieldData.width] at h
  exact (Nat.size_le_size h).trans ((BitYSparse.mul_size _ _).trans
    (Nat.add_le_add ((BitYSparse.self_size _).trans bound)
      ((BitYSparse.mul_size _ _).trans (Nat.add_le_add_left (power_size _ _) _))))

namespace Focus
variable {k : ℕ} (late : 15≤k)
include late

theorem bounds : ∀ᶠ N : ℕ in atTop, ∀ x : Focus k N,
    x.low.length≤N.size ∧ x.leading≤N.size ∧ (mass x.low).size≤coeffBits N.size := by
  filter_upwards [BitYSparse.geometry_data late] with N h
  intro x
  let _ := x.call.nz
  obtain ⟨d,f⟩ := h _ _ x.call.dn x.call.dm x.call.D x.slot
  have dl := (Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans d
  rw [x.data.1,x.data.2,LiteralPhysicalFieldData.width]
  exact ⟨dl,Nat.size_le_size (f _),low_height _ dl f⟩

theorem leading_rate : Rate 0 (fun N (x : Focus k N)=>x.leading) :=
  Rate.bits.mono ((bounds late).mono fun _ h x=>(h x).2.1)

theorem room : Room (fun _ _=>0) (fun N (x : Focus k N)=>x.low) := by
  have s := Rate.bits (X:=Focus k)
  have b := s.add (s.add ((s.left s).add (Rate.c 1)))
  exact ⟨Rate.c _,s.mono ((bounds late).mono fun _ h x=>(h x).1),
    b.mono ((bounds late).mono fun _ h x=>(h x).2.2)⟩

theorem search : Rate 0 (fun N (x : Focus k N)=>2^x.low.length) := by
  have m := binary (by norm_num : (0:ℝ)<83/100)
  have p := binary (LateAuxiliaryExecutionArithmetic.auxDegree (by omega : 12≤k)).1
  refine (Rate.small (m.add p)).mono (Eventually.of_forall ?_)
  intro N x
  let _ := x.call.nz
  rw [x.data.1,LiteralPhysicalFieldData.width]
  rcases x with ⟨x,_|i⟩
  · change 2^(x.n+2)≤_
    rw [x.dn]
    exact Nat.le_add_right _ _
  · change 2^(x.m+2)≤_
    rw [x.dm]
    exact Nat.le_add_left _ _

end Focus
end BitYBackend
set_option linter.hashCommand false in
#print axioms BitYBackend.Focus.room
set_option linter.hashCommand false in
#print axioms BitYBackend.Focus.search
