module

public import LiteralProposalSupport
public import SharedIntervalQuota

@[expose] public section

/-! Astra 6.2. Compare each successful numerical proposal address on the
physical fair tape with its ideal atom and sum on an actual coefficient. -/
noncomputable section
namespace PhysicalRectangleRatio
open FairStoppedSuffix FairStoppedSuffix.Reader
open KalaiDyadicProposal
open FairRectangleLaw FairKalaiRelativeAtoms SharedIntervalQuota
open LiteralProposalFront LiteralProposalSupport RectangleAddresses
open scoped Classical BigOperators

def g (r : ℕ) : ℝ := 1-(1/2:ℝ)^r

def limits (K r n : ℕ) : KalaiBinaryClassCursor.Limits :=
  ⟨blocks (2^(K+1)) r,visits (2^(K+1)) r,quota K r,r,n⟩

structure Ratio (l u p q : ℝ) : Prop where
  left_sign : 0≤l
  right_sign : 0≤u
  reference_sign : 0≤p
  lower : l*p≤q
  upper : q≤u*p

theorem times {l u p a m v q b : ℝ} (x : Ratio l u p a) (y : Ratio m v q b) :
    Ratio (l*m) (u*v) (p*q) (a*b) := by
  refine ⟨mul_nonneg x.left_sign y.left_sign,mul_nonneg x.right_sign y.right_sign,
    mul_nonneg x.reference_sign y.reference_sign,?_,?_⟩
  · rw [mul_mul_mul_comm l m p q]
    exact mul_le_mul x.lower y.lower (mul_nonneg y.left_sign y.reference_sign) ((mul_nonneg x.left_sign x.reference_sign).trans x.lower)
  · rw [mul_mul_mul_comm u v p q]
    exact mul_le_mul x.upper y.upper ((mul_nonneg y.left_sign y.reference_sign).trans y.lower) (mul_nonneg x.right_sign x.reference_sign)

theorem gp (r : ℕ) (acc : 2≤r) : 0<g r := by
  have e:=pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) acc
  unfold g;norm_num at e;linarith only [e]

theorem index_ratio (K r n m : ℕ) (acc : 2≤r) (pos : 0<m) :
    Ratio (g r) 1 (1/(m:ℝ)) (KalaiFactoredBits.cappedIndexMass m (limits K r n).blocks) := by
  let b:=(limits K r n).blocks
  have ge : r≤b := by dsimp [b,limits,blocks];omega
  have e:=pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) ge
  have lo : g r≤FiniteKalaiDistortion.good b := sub_le_sub_left e 1
  have ab:=FiniteKalaiDistortion.atom m b pos
  have inv : 0≤(m:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  simpa only [one_div,one_mul] using
    (show Ratio (g r) 1 (m:ℝ)⁻¹ (KalaiFactoredBits.cappedIndexMass m b) from
      ⟨(gp r acc).le,zero_le_one,inv,(mul_le_mul_of_nonneg_right lo inv).trans ab.1,by simpa only [one_mul] using ab.2⟩)

theorem interval_ratio {l m K r x : ℕ} (n : ℕ) (large : 3≤K) (acc : 2≤r) (pos : 1≤l)
    (half : m≤2*(Finset.Icc l m).card) (size : m≤2^(K+1)) (mem : x∈Finset.Icc l m) :
    let J:=((Finset.Icc l m).card:ℝ)
    Ratio (g r^3) ((g r^2)⁻¹) (1/J) ((lists l m (limits K r n)).mean (FairFactoredInterval.hit x)) := by
  dsimp only
  have hb:=intervals large acc pos half size mem
  have nonneg:=(gp r acc).le
  refine ⟨pow_nonneg nonneg _,inv_nonneg.mpr (sq_nonneg _),by positivity,?_,?_⟩
  · convert hb.1 using 1
    · unfold g quality;ring
    · rfl
  · convert hb.2 using 1
    · rfl
    · unfold g quality;simp only [one_div,mul_inv_rev];ring

theorem one (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (K r n : ℕ) (large : 3≤K) (acc : 2≤r)
    (a : ℕ) (x : Proposal K a) :
    Ratio (g r^11) ((g r^6)⁻¹) (1/denominator K) ((reader K (limits K r n)).mean (score (address x))) := by
  let L:=limits K r n
  let H:ℕ:=2^(K-2*x.i-x.j)
  have hI : x.i≤K := by have h:=x.budget;omega
  have hJ : x.j≤K := by have h:=x.budget;omega
  have band_ratio (i z : ℕ) (size : i≤K) (lo : 2^i≤z) (hi : z<2^(i+1)) :
      Ratio (g r^3) ((g r^2)⁻¹) (bandMass i z) ((lists (2^i) (bandUpper i) L).mean (FairFactoredInterval.hit z)) := by
    have mem : z∈band i := Finset.mem_Icc.mpr ⟨lo,by unfold bandUpper;omega⟩
    have card : (Finset.Icc (2^i) (bandUpper i)).card=2^i := band_card i
    have half : bandUpper i≤2*(Finset.Icc (2^i) (bandUpper i)).card := by rw [card];unfold bandUpper;rw [pow_succ'];omega
    have upper : bandUpper i≤2^(K+1) := (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ size))
    have hr:=interval_ratio n large acc (Nat.pow_pos (by decide : 0<2)) half upper mem
    dsimp only at hr
    rw [card,Nat.cast_pow,Nat.cast_ofNat] at hr
    rw [band_mass mem];exact hr
  have D:=band_ratio _ _ hI x.d_lower x.d_upper
  have U:=band_ratio _ _ hJ x.u_lower x.u_upper
  have M : x.v∈Finset.Icc 1 H := Finset.mem_Icc.mpr ⟨x.hv,x.v_upper⟩
  have card : (Finset.Icc 1 H).card=H := by simp [Nat.card_Icc]
  have half : H≤2*(Finset.Icc 1 H).card := by rw [card];omega
  have bound : H≤2^(K+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have V:=interval_ratio n large acc (le_refl 1) half bound M
  dsimp only at V
  rw [card,←factored_mass M] at V
  have B:=index_ratio K r n (2^(x.i+1)) acc (by positivity)
  have J:=index_ratio K r n (labels K).card acc (Finset.card_pos.mpr (labels_nonempty K))
  have all:=times J (times D (times U (times V B)))
  rw [LiteralProposalFront.atom rh grh K L _ (eligible x).1]
  dsimp only [address]
  rw [←tape_mass x]
  convert all using 1
  · ring
  · simp only [one_mul, mul_one,←mul_inv_rev];congr 1;ring
  · unfold tapeMass;push_cast;ring

theorem coefficient (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (K r n : ℕ) (large : 3≤K) (acc : 2≤r)
    (a : ℕ) (lo : a≤2^K) : let W:ℝ:=KalaiDyadicProposal.multiplicity a
    (g r^11)*(W/denominator K)≤(reader K (limits K r n)).mean (leading a) ∧
    (reader K (limits K r n)).mean (leading a)≤(g r^6)⁻¹*(W/denominator K) := by
  let s:=witnesses K a lo
  let p:=(reader K (limits K r n))
  have each (z : Address) (hz : z∈s) :
      Ratio (g r^11) ((g r^6)⁻¹) (1/denominator K) (p.mean (score z)) := by
    obtain ⟨valid,eq⟩:=(RectangleAddresses.mem K a lo z).mp hz
    exact one rh grh K r n large acc a (recover z valid eq)
  rw [LiteralProposalSupport.coefficient K a _ lo]
  have l:=Finset.sum_le_sum fun z hz=>(each z hz).lower
  have u:=Finset.sum_le_sum fun z hz=>(each z hz).upper
  dsimp only [s] at l u
  simp only [Finset.sum_const,nsmul_eq_mul,counted] at l u
  dsimp only
  constructor
  · convert l using 1;ring
  · convert u using 1;ring

end PhysicalRectangleRatio
set_option linter.hashCommand false in
#print axioms PhysicalRectangleRatio.coefficient
