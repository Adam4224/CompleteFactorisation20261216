module

public import BitGenusPlaneOrbit
public import LPPCMMajorOrder
public import Batteries.Tactic.OpenPrivate
import all LPPWeilSupply

@[expose] public section

/-! Astra 6.2. Reserve ten additional orders for diagonal quintics,
and use an odd-point-count orbit embedding on every remaining fibre. -/
noncomputable section
namespace BitGenusPlaneExceptions
open LPPActualPicard LPPWeilBox LPPWeilSupply LPPWeilFieldModel LPPPrintedFibres
open LPPPicardQuintics LPPIntegralClass LPPIntegralAutomorphisms
open CantorPointCountFibres CantorRawQuinticFibre CantorRawQuinticMass
open BitGenusPlaneOrbit
open private traceCard rootCard from LPPWeilSupply
open scoped Polynomial Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem room (p : ℕ) (large : 8100≤p) : (naturalExceptions p).card+10≤p := by
  have one : (ordinaryExceptions p).card≤(traceIndices p).card*2 := by
    unfold ordinaryExceptions
    exact Finset.card_image_le.trans_eq (by simp [Finset.card_product])
  have two : (firstExceptions p).card≤(traceIndices p).card*(rootIndices p).card := by
    unfold firstExceptions
    exact Finset.card_image_le.trans_eq (Finset.card_product ..)
  have three : (secondExceptions p).card≤(traceIndices p).card := Finset.card_image_le
  have all : (exceptions p).card≤(traceIndices p).card*((rootIndices p).card+3) := by
    have h := Finset.card_union_le (ordinaryExceptions p) (firstExceptions p)
    have j := Finset.card_union_le (ordinaryExceptions p ∪ firstExceptions p) (secondExceptions p)
    unfold exceptions
    rw [mul_add]
    omega
  have image : (naturalExceptions p).card ≤ (exceptions p).card := Finset.card_image_le
  have h : ((naturalExceptions p).card:ℝ) ≤ ((traceIndices p).card:ℝ)*((rootIndices p).card+3) := by
    exact_mod_cast image.trans all
  have cap := h.trans (mul_le_mul (traceCard large) (add_le_add_left (rootCard large) 3)
    (by positivity) (by positivity))
  have s := rootScale_ge large
  have sq := Real.sq_sqrt (Nat.cast_nonneg p : (0:ℝ)≤p)
  have pos := mul_nonneg (show 0≤Real.sqrt p-90 by linarith only [s]) (Real.sqrt_nonneg (p:ℝ))
  have bound : ((naturalExceptions p).card:ℝ)+10≤p := by nlinarith only [cap,s,sq,pos]
  exact_mod_cast bound

theorem two_roots {p : ℕ} {a b : ℤ} (R : Regular p a b) : 2 ≤ rootCount p a b := by
  letI : Fact (Irreducible (Quartic p a b)) := ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  letI := finiteRootUnits R.large R.box R.regular
  letI : Fintype (RootUnit p a b) := Fintype.ofFinite _
  let u : RootUnit p a b := ⟨1,1,by decide,one_pow _⟩
  let v : RootUnit p a b := ⟨-1,2,by decide,by simp⟩
  have distinct : u≠v := by
    intro eq
    have h := congrArg (fun z : RootUnit p a b => LPPCMMajorOrder.fullMap R (z.val:Order p a b)) eq
    change LPPCMMajorOrder.fullMap R 1=LPPCMMajorOrder.fullMap R (-1) at h
    norm_num at h
  letI : Nontrivial (RootUnit p a b) := ⟨⟨u,v,distinct⟩⟩
  unfold rootCount
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

def OddOrbitInput : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] [Fact (1<p)] (a b : ℤ) (R : Regular p a b),
    ¬(p:ℤ)∣b → (¬∃d : ℤ,d^2=deltaTwo p a b) → ∀ z : ℕ, (weilPolynomial p a b).eval 1=z →
    ∃ e : PicStar R ↪ ↥(orbitClasses p z), ∀ c, Odd (projectiveCountOne (representative (e c)))

def FewExtraOrders : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] [Fact (1<p)], 8100<p →
    ∃ bad : Finset ℕ, bad.card≤10 ∧ ∀ (z : ℕ), z∉bad →
      ∀ f∈orderFibre p z, Odd (projectiveCountOne f) → stabilizerSize f≤2

theorem published (arithmetic : ClassNumberInput) (geometry : OddOrbitInput) (few : FewExtraOrders) :
    GuardedCantorRecognition.PublishedFibres := by
  intro p _ _ _ large
  obtain ⟨bad,small,exceptional⟩ := few p large
  have prime : p.Prime := Fact.out
  let exp := naturalExceptions p ∪ bad
  have bound : exp.card≤p := (Finset.card_union_le _ _).trans
    ((Nat.add_le_add_left small _).trans (room p large.le))
  refine ⟨allModels p,exp,bound,fun _ hf => memAllModels.mp hf,?_⟩
  intro z lo hi good
  have works : z∉naturalExceptions p := fun h => good (Finset.mem_union_left _ h)
  have normal : z∉bad := fun h => good (Finset.mem_union_right _ h)
  have ez : (z:ℤ)∉exceptions p := fun h => works
    (Finset.mem_image.mpr ⟨(z:ℤ),h,Int.toNat_natCast z⟩)
  obtain ⟨a,b,box,_,ordinary,reg1,reg2,order,_,_⟩ := central prime large.le
    (show (p:ℝ)^2-(p:ℝ)*Real.sqrt p/2≤((z:ℤ):ℝ) by exact_mod_cast lo)
    (show ((z:ℤ):ℝ)≤(p:ℝ)^2+(p:ℝ)*Real.sqrt p/2 by exact_mod_cast hi) ez
  let R : Regular p a b := ⟨large.le,box,reg1⟩
  obtain ⟨e,odd⟩ := geometry p a b R ordinary reg2 z order
  let M : OrbitMass R z := ⟨e,fun c => (exceptional z normal _ (representativeFibre _) (odd c)).trans
    (two_roots R)⟩
  exact LPPPicardQuintics.published_constant (fromMass M) (LPPGeometryTransfer.two_ne large.le)
    ((div_le_div_of_nonneg_right (LPPWeilSupply.discriminantScale large.le box)
      (by positivity)).trans (arithmetic p a b R reg2))
end BitGenusPlaneExceptions
set_option linter.hashCommand false in
#print axioms BitGenusPlaneExceptions.published
