module

public import RoutedPrivateFactorSearch
public import PrivateExecutedScreenTape
public import RoutedExecutedFieldSupply

@[expose] public section

/-! Astra 6.2. The five screens and the computations they actually
launch. Draw the screen tape uniformly first. Conditional on its
observed factor list, draw the appropriate fresh source tapes. -/
noncomputable section
namespace PrivatePhysicalRow
open Filter Finset FifthWindowCase FifthIncoming FifthIncomingPublic FifthOwnRationalPopulation
open FifthIncomingNormalization (M)
open MainTopRecursiveInterface MainPrivateScreenReports MainPrivateScreenScan
open MainExecutedNormHeight (Supported)
open PrivateWindowMinimum (represented)
open PrivateExecutedScreenTape (reports launched)
open CantorPointCountFibres
open FastEllipticPublished (PublishedTriples)
open scoped Classical Topology BigOperators
set_option synthInstance.maxSize 4096
set_option maxRecDepth 17000
set_option maxHeartbeats 6000000

theorem rowCoinsPositive (N Q r : ℕ) (reserve : ℚ) (fs : SmallPart.Factors) :
    0<Fintype.card (RoutedPrivateFactorSearch.RowTape N Q r reserve fs) := by
  letI (p : ℕ) : Nonempty (RoutedPrivateFactorSearch.TagTape N Q r reserve p) :=
    RoutedExecutedFieldSupply.physicalTapeNonempty N (PrivateFactorSearchLoop.slot N p) p Q r reserve
  exact Fintype.card_pos

def afterScan {N n a : ℕ} (A : OriginalMainLocalCount.BaseFamily N n) (Q r : ℕ)
    (xs : List (Option ℤ)) (bad : ℤ) (reserve : ℚ) : ScanResult N a→ℝ
  | .discarded _ | .stopped _ => 1
  | .launch _ st _ =>
    let U:=RoutedPrivateFactorSearch.RowTape N Q r reserve st.factors
    (((univ : Finset U).filter (fun t=>(RoutedPrivateFactorSearch.run N n A Q r xs bad reserve st.factors t).failedFlag=true)).card:ℝ)
      /Fintype.card U

def failure {N n a : ℕ} (A : OriginalMainLocalCount.BaseFamily N n) (Q r : ℕ) (xs : List (Option ℤ))
    (bad : ℤ) (reserve : ℚ) (caps : Caps) (used : Counts) (st : State a) :=
  (∑t : PrivateExecutedScreenTape.Coins N,
    afterScan A Q r xs bad reserve (scan caps (reports N t) printedOrder used st)) /
      Fintype.card (PrivateExecutedScreenTape.Coins N)

theorem completed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lpp : LPPPointCountFibres)
    {c : ℝ} (cp : 0<c) (models : PublishedTriples c) (reserve : ℚ) (rr : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀{n : ℕ}(deg : n+2=mainDegree N),0<N → ¬N.Prime →
    (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
    ∀(b : Polynomial (ZMod 2))(mo : b.Monic)(ir : Irreducible b)(bd : b.natDegree=n+2)
      (base : FifthIncomingPublic.BaseFamily N n (M N) b),
    let A:=asInternal deg mo ir bd base
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀xs : List (Option ℤ),xs.length=n+2 → Supported N xs →
    ∀z : KalaiClassLaw.Reduced N,z∈represented (MainFivePrivateClasses.mask A base.form Q r xs) →
    ∀(caps : Caps)(used : Counts)(st : State z.a),(∀j,used.visits j<caps.visits j) → used.launches<caps.launches →
    ∀bad : ℤ,failure A Q r xs bad reserve caps used st ≤ (20*(N.size:ℝ))/2^(128*N.size)+1/(16*2^(N.size:ℕ)) := by
  filter_upwards [RoutedPrivateFactorSearch.completed rh grh lpp cp models reserve rr,
    PrivateExecutedScreenTape.printedLaunch rh lpp cp models] with N row screens
  intro n deg pos comp rough b mo ir bd base A Q hQ r hr xs len sup z hz caps used st room left bad
  let T:=PrivateExecutedScreenTape.Coins N
  let scale:ℝ:=16*2^N.size
  let f: T→ℝ:=fun t=>afterScan A Q r xs bad reserve (scan caps (reports N t) printedOrder used st)
  let miss: T→Prop:=fun t=>¬launched caps used st t
  let E:=(univ : Finset T).filter miss
  have scp : 0<scale := by dsimp only [scale]; positivity
  have each (t : T) : f t≤(if miss t then (1:ℝ) else 0)+1/scale := by
    by_cases l : launched caps used st t
    · obtain ⟨final,a,ok,eq⟩:=l
      have no : ¬miss t := fun u=>u ⟨final,a,ok,eq⟩
      simp only [f,eq,afterScan,if_neg no,zero_add]
      let U:=RoutedPrivateFactorSearch.RowTape N Q r reserve a.factors
      have up := row deg pos comp rough b mo ir bd base Q hQ r hr xs len sup z hz a ok bad
      have nz : 0<(Fintype.card U:ℝ) := by exact_mod_cast rowCoinsPositive N Q r reserve a.factors
      apply (div_le_div_iff₀ nz scp).mpr
      rw [one_mul,mul_comm]
      dsimp only [scale]
      exact_mod_cast up
    · have yes : miss t := l
      rw [if_pos yes]
      have eq : f t=1 := by
        dsimp only [f]
        cases h : scan caps (reports N t) printedOrder used st with
        | discarded v => rfl
        | stopped v => rfl
        | launch final a ok => exact (l ⟨final,a,ok,h⟩).elim
      rw [eq]
      linarith only [one_div_nonneg.mpr scp.le]
  have count : (∑t : T, if miss t then (1:ℝ) else 0)=(E.card:ℝ) := by
    rw [←sum_filter];simp [E]
  have total := sum_le_sum (s:=(univ : Finset T)) (fun t _ => each t)
  rw [sum_add_distrib,count,sum_const,card_univ,nsmul_eq_mul] at total
  have good := (screens _ z hz caps used st room left).1
  have natural : 2^(128*N.size)*E.card≤20*N.size*Fintype.card T := good
  have ec : (2:ℝ)^(128*N.size)*(E.card:ℝ) ≤(20*(N.size:ℝ))*(Fintype.card T:ℝ) := by exact_mod_cast natural
  have bits : 0<(Fintype.card T:ℝ) := by exact_mod_cast PrivateExecutedScreenTape.coinPositive N
  have e : (E.card:ℝ)/(Fintype.card T:ℝ)≤20*(N.size:ℝ)/(2:ℝ)^(128*N.size) :=
    (div_le_div_iff₀ bits (by positivity)).mpr (by simpa only [mul_comm ((E.card:ℕ):ℝ)] using ec)
  change (∑t:T,f t)/(Fintype.card T:ℝ)≤_+1/scale
  apply le_trans (div_le_div_of_nonneg_right total bits.le)
  rw [add_div,mul_div_cancel_left₀ _ bits.ne']
  exact add_le_add_left e _

end PrivatePhysicalRow
#print axioms PrivatePhysicalRow.completed
