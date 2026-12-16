module

public import LateMainSourceRate

@[expose] public section

/-! Astra 6.2. Simultaneous clean supply on all actual late main source octaves. -/
noncomputable section
namespace LateMainSourceAllOctaves
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open MainRoutedSchedule (Bands centre radius windowBounds xfracRange)
open NativeLateMainJointLaw (Tape law accepted)
open NativeLateMainRootTape (originalSampler)
open FifthIncomingPublic (BaseFamily markedMean)
open MainPrivateGenusLimit (Rough)
open LateMainSourceFirstStep (Child)
open LateMainSourceCleanPoint (Bad)
open LateMainSourceCleanBand (fraction)
open OriginalFieldLaw FiniteExpectation
open scoped Topology Classical BigOperators
set_option maxHeartbeats 7300000
set_option maxRecDepth 22000

def octaves (N : ℕ) : Finset (Σ _ : Fin 5,ℕ) :=
  (univ : Finset (Fin 5)).sigma (fun i=>Icc (centre N i-radius N i) (centre N i+radius N i))

theorem member {N : ℕ} {i : Fin 5} {s : ℕ} : (⟨i,s⟩ : Σ _ : Fin 5,ℕ)∈octaves N ↔ Bands N i s := by
  simp [octaves,Bands]

theorem bandsPrice : ∀ᶠ N : ℕ in atTop,
    8*((octaves N).card:ℝ)*(D N)^(-(11/4:ℝ)*B N)≤(D N)^(-2*B N) := by
  filter_upwards [windowBounds,geometry,Dtop.eventually_ge_atTop 200,eventually_gt_atTop (0:ℕ)]
    with N window g big pos
  have cap {i : Fin 5} {s : ℕ} (hs : Bands N i s) : s≤N.size := by
    have mul := mul_le_mul_of_nonneg_right (xfracRange i).2 (Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)
    have hs' : s≤topBits N := by exact_mod_cast (show (s:ℝ)≤topBits N by linarith only [(window i s hs).2,mul])
    exact hs'.trans ((Nat.sub_le _ 1).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ 5)))
  have subset : octaves N⊆(univ : Finset (Fin 5)).sigma (fun _=>range (N.size+1)) := by
    intro x hx
    exact mem_sigma.mpr ⟨mem_univ x.1,mem_range.mpr (Nat.lt_succ_of_le (cap (member.mp hx)))⟩
  have card : (octaves N).card≤5*(N.size+1) := by
    simpa only [card_sigma,card_range,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using card_le_card subset
  have nat : ((octaves N).card:ℝ)≤5*((N.size:ℝ)+1) := by exact_mod_cast card
  have Dp : 0<D N := zero_lt_one.trans_le g.1
  have logs : log (N:ℝ)=D N*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le g.2.1).ne').symm
  have size : (N.size:ℝ)≤3*(D N)^2 := by
    nlinarith only [logSize pos,logs,mul_le_mul_of_nonneg_left g.2.2.2.2 Dp.le,one_le_pow₀ (n := 2) g.1]
  have control : 8*((octaves N).card:ℝ)≤(D N)^(3:ℝ) := by
    rw [show (D N)^(3:ℝ)=(D N)^3 by norm_cast]
    nlinarith only [nat,size,one_le_pow₀ (n := 2) g.1,mul_le_mul_of_nonneg_right big (sq_nonneg (D N))]
  have Blarge : (1000:ℝ)≤B N := by
    unfold B
    have u : (10:ℝ)≤10+N.size.size := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have v := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) u 3
    norm_num at v
    exact v
  calc
    _ ≤ (D N)^(3:ℝ)*(D N)^(-(11/4:ℝ)*B N) := mul_le_mul_of_nonneg_right control (rpow_nonneg Dp.le _)
    _ ≤ _ := by rw [←rpow_add Dp];exact rpow_le_rpow_of_exponent_le g.1 (by linarith only [Blarge])

private theorem unionPrice {Ω ι : Type*} (J : Law Ω) (U : Finset ι) (bad : ι→Ω→Prop) :
    J.prob (fun z=>∃i∈U,bad i z)≤∑i∈U,J.prob (bad i) := by
  simp only [Law.prob]
  rw [←J.mean_sum]
  apply J.mono
  intro z _
  split
  · rename_i yes
    obtain ⟨i,hi,bi⟩ := yes
    have w := single_le_sum (s:=U) (f:=fun j=>if bad j z then (1:ℝ) else 0)
      (fun j _=>by by_cases e : bad j z <;> simp [e]) hi
    simpa only [if_pos bi] using w
  · exact sum_nonneg (fun j _=>by split <;> norm_num)

theorem actual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N →
    ∀(n : ℕ),n+2=mainDegree N → ∀{G : Polynomial (ZMod 2)},Irreducible G → G.Monic → G.natDegree=n+2 →
    ∀(base : BaseFamily N n (M N) G) (large : 64≤N.size) (env : 0<envSize (M N)),
    let f:=base.form
    let P:=law k N (M N) (n+2) large env
    let A:=accepted (N:=N) f
    let K:=conditioned P A
    ∀bad : ∀i : Fin 5,Bad (fun q : Child k N i=>q.val),
      (∀i : Fin 5,
        (∑q : Child k N i,markedMean (originalSampler k N large) (M N) f
          (fun Q r t xs=>if bad i q Q r t xs then 1 else 0)/(q.val:ℝ))≤(D N)^(-3*B N)) →
      P.prob (fun z=>∃b∈octaves N,1/4<fraction false b.1 b.2 large f (bad b.1) z)≤(D N)^(-2*B N) ∧
      K.prob (fun z=>∃b∈octaves N,1/4<fraction true b.1 b.2 large f (bad b.1) z)≤(D N)^(-2*B N) := by
  filter_upwards [LateMainSourceRate.oneBand late rh grh,bandsPrice,geometry] with N per cost g
  intro nz odd rough n deg G irr mon bd base large env f P A K bad mass
  let U:=octaves N
  let e:=(D N)^(-(11/4:ℝ)*B N)
  let E:=fun a (b : Σ _ : Fin 5,ℕ) (z : Tape)=>1/4<fraction a b.1 b.2 large f (bad b.1) z
  have e0 : 0≤e := rpow_nonneg (zero_le_one.trans g.1) _
  have both (b : Σ _ : Fin 5,ℕ) (hb : b∈U) :
      P.prob (E false b)≤4*e ∧ K.prob (E true b)≤8*e :=
    per odd rough b.1 b.2 (member.mp hb) n deg irr mon bd base large env (bad b.1) (mass b.1)
  have s0 := (unionPrice P U (E false)).trans
    (sum_le_sum (s:=U) (fun b hb=>(both b hb).1.trans (by linarith only [e0] : 4*e≤8*e)))
  have s1 := (unionPrice K U (E true)).trans (sum_le_sum (s:=U) (fun b hb=>(both b hb).2))
  simp only [sum_const,nsmul_eq_mul] at s0 s1
  have c : (U.card:ℝ)*(8*e)≤(D N)^(-2*B N) :=
    (by ring : (U.card:ℝ)*(8*e)=8*U.card*e).le.trans cost
  exact ⟨s0.trans c,s1.trans c⟩

end LateMainSourceAllOctaves
set_option linter.hashCommand false in
#print axioms LateMainSourceAllOctaves.actual
