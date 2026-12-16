module

public import LPPWeilExceptions

@[expose] public section

/-! Astra 6.2. An explicit finite exception set and ordinary regular
quartic Weil polynomial for each surviving central order in LPP II. -/
noncomputable section
namespace LPPWeilSupply
open Finset Polynomial LPPWeilBox LPPWeilOrderChoice LPPWeilExceptions
open scoped Polynomial Classical

def traceIndices (p : ℕ) : Finset ℤ :=
  Icc ((-traceEnd p-1)/2) ((traceEnd p-1)/2)

def rootLo (p : ℕ) : ℤ := ⌈((23/20:ℝ)*Real.sqrt p-1)/2⌉
def rootHi (p : ℕ) : ℤ := ⌊((31/10:ℝ)*Real.sqrt p-1)/2⌋

def rootIndices (p : ℕ) : Finset ℤ := Icc (rootLo p) (rootHi p)

def ordinaryExceptions (p : ℕ) : Finset ℤ :=
  ((traceIndices p) ×ˢ ({1,2}:Finset ℤ)).image
    (fun (k,l) => orderValue p (2*k+1) (-(p:ℤ)*l))

def firstExceptions (p : ℕ) : Finset ℤ :=
  ((traceIndices p) ×ˢ (rootIndices p)).image
    (fun (k,l) => orderValue p (2*k+1) (((2*k+1)^2-(2*l+1)^2)/4))

def secondExceptions (p : ℕ) : Finset ℤ :=
  (traceIndices p).image (fun k=>orderValue p (2*k+1) (((2*k+1)^2-3*p)/3))

def exceptions (p : ℕ) : Finset ℤ :=
  ordinaryExceptions p ∪ firstExceptions p ∪ secondExceptions p

private theorem traceIndex {p : ℕ} {a b : ℤ} (h : InBox p a b) :
    ∃k∈traceIndices p,a=2*k+1 := by
  obtain ⟨l,u,⟨k,e⟩,_⟩ := h
  refine ⟨k,?_ ,e⟩
  simp only [traceIndices,mem_Icc]
  omega

private theorem traceCard {p : ℕ} (large : 8100≤p) :
    ((traceIndices p).card:ℝ)≤(14/27:ℝ)*Real.sqrt p+1 := by
  have positive := traceEndPositive large
  obtain ⟨k,e⟩ := traceEndOdd p
  have h : (-traceEnd p-1)/2 ≤ (traceEnd p-1)/2+1 := by omega
  have cardEq : ((traceIndices p).card:ℤ)=traceEnd p+1 := by
    rw [traceIndices,Int.card_Icc_of_le _ _ h]
    omega
  have cardReal : ((traceIndices p).card:ℝ)= (traceEnd p:ℝ)+1 := by exact_mod_cast cardEq
  rw [cardReal]
  exact add_le_add_left (traceEndBounds p).2 _

private theorem rootIndex {p : ℕ} {d : ℤ} (odd : Odd d)
    (low : (23/20:ℝ)*Real.sqrt p≤(d:ℝ)) (high : (d:ℝ)≤(31/10:ℝ)*Real.sqrt p) :
    ∃k∈rootIndices p,d=2*k+1 := by
  obtain ⟨k,e⟩ := odd
  have rr : (d:ℝ)=2*(k:ℝ)+1 := by exact_mod_cast e
  refine ⟨k,mem_Icc.mpr ⟨?_,?_⟩,e⟩
  · exact Int.ceil_le.mpr (by linarith only [low,rr] :
      ((23/20:ℝ)*Real.sqrt p-1)/2≤(k:ℝ))
  · exact Int.le_floor.mpr (by linarith only [high,rr] :
      (k:ℝ)≤((31/10:ℝ)*Real.sqrt p-1)/2)

private theorem rootCard {p : ℕ} (large : 8100≤p) :
    ((rootIndices p).card:ℝ)≤Real.sqrt p := by
  by_cases h : rootLo p≤rootHi p+1
  · have cardEq := Int.card_Icc_of_le _ _ h
    have cardReal : ((rootIndices p).card:ℝ)=(rootHi p:ℝ)+1-(rootLo p:ℝ) := by
      exact_mod_cast cardEq
    rw [cardReal]
    have hi := Int.floor_le (((31/10:ℝ)*Real.sqrt p-1)/2)
    have lo := Int.le_ceil (((23/20:ℝ)*Real.sqrt p-1)/2)
    change (rootHi p:ℝ)≤_ at hi
    change _≤(rootLo p:ℝ) at lo
    linarith only [hi,lo,rootScale_ge large]
  · have z : (rootIndices p).card=0 := by
      rw [rootIndices,Int.card_Icc]
      exact Int.toNat_of_nonpos (by omega)
    simp only [z,Nat.cast_zero]
    exact Real.sqrt_nonneg _

theorem exceptionCard {p : ℕ} (large : 8100≤p) : (exceptions p).card≤p := by
  have one : (ordinaryExceptions p).card≤(traceIndices p).card*2 := by
    unfold ordinaryExceptions
    exact (card_image_le).trans_eq (by simp [card_product])
  have two : (firstExceptions p).card≤(traceIndices p).card*(rootIndices p).card := by
    unfold firstExceptions
    exact (card_image_le).trans_eq (card_product ..)
  have three : (secondExceptions p).card≤(traceIndices p).card := card_image_le
  have all : (exceptions p).card≤(traceIndices p).card*((rootIndices p).card+3) := by
    have U₁ := card_union_le (ordinaryExceptions p) (firstExceptions p)
    have U₂ := card_union_le (ordinaryExceptions p ∪ firstExceptions p) (secondExceptions p)
    unfold exceptions
    rw [mul_add]
    omega
  have m : ((exceptions p).card:ℝ)≤((traceIndices p).card:ℝ)*((rootIndices p).card+3) := by
    exact_mod_cast all
  have t := traceCard large
  have r := add_le_add_left (rootCard large) 3
  have s := rootScale_ge large
  have pp := Real.sq_sqrt (Nat.cast_nonneg p : (0:ℝ)≤p)
  have bound : (14/27*Real.sqrt p+1)*(Real.sqrt p+3)≤(p:ℝ) := by
    have mul := mul_nonneg (by linarith only [s] : 0≤Real.sqrt p-90)
      (Real.sqrt_nonneg (p:ℝ))
    nlinarith only [s,pp,mul]
  exact_mod_cast m.trans ((mul_le_mul t r (by positivity) (by positivity)).trans bound)

private theorem ordinaryMem {p : ℕ} {a b : ℤ} (large : 8100≤p) (h : InBox p a b)
    (div : (p:ℤ)∣b) : orderValue p a b∈ordinaryExceptions p := by
  obtain ⟨k,hk,eq⟩ := traceIndex h
  have choices := nonordinary large h div
  apply mem_image.mpr
  rcases choices with h1|h2
  · exact ⟨(k,1),by simp [hk],by simp [eq,h1]⟩
  · exact ⟨(k,2),by simp [hk],by simp only [eq,h2,mul_comm (-(p:ℤ)) 2,mul_neg,neg_mul]⟩

private theorem firstMem {p : ℕ} {a b : ℤ} (large : 8100≤p) (h : InBox p a b)
    (sq : ∃d : ℤ,d^2=deltaOne a b) : orderValue p a b∈firstExceptions p := by
  obtain ⟨k,hk,eq⟩ := traceIndex h
  obtain ⟨d,odd,low,high,index⟩ := firstSquare large h sq
  obtain ⟨l,hl,ld⟩ := rootIndex odd low high
  exact mem_image.mpr ⟨(k,l),by simp [hk,hl],by rw [index,eq,ld]⟩

private theorem secondMem {p : ℕ} {a b : ℤ} (prime : p.Prime) (large : 8100≤p)
    (h : InBox p a b) (sq : ∃d : ℤ,d^2=deltaTwo p a b) :
    orderValue p a b∈secondExceptions p := by
  obtain ⟨k,hk,eq⟩ := traceIndex h
  have e := secondSquare prime large h sq
  have index : b=(a^2-3*p)/3 := by omega
  exact mem_image.mpr ⟨k,hk,by rw [index,eq]⟩

theorem monicQuartic (p : ℕ) (a b : ℤ) :
    (weilPolynomial p a b).Monic ∧ (weilPolynomial p a b).natDegree=4 := by
  let lower : ℤ[X] :=
    C (-a)*X^3 + C (b+2*(p:ℤ))*X^2 + C (-a*(p:ℤ))*X + C ((p:ℤ)^2)
  have expn : weilPolynomial p a b = X^4+lower := by
    simp only [weilPolynomial,lower,map_neg,map_mul,map_add,map_pow,map_ofNat]
    ring
  have lowerDegree : lower.natDegree≤3 := by
    dsimp only [lower]
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · exact natDegree_C_mul_X_pow_le _ _
        · exact (natDegree_C_mul_X_pow_le _ _).trans (by decide : 2≤3)
      · exact (natDegree_C_mul_le _ _).trans (by simp)
    · simp
  have g : lower.natDegree<(X^4:ℤ[X]).natDegree := by
    simp only [natDegree_pow,natDegree_X,one_mul]
    omega
  have deg : (weilPolynomial p a b).natDegree=4 := by
    rw [expn,natDegree_add_eq_left_of_natDegree_lt g]
    simp
  refine ⟨?_,deg⟩
  change (weilPolynomial p a b).leadingCoeff=1
  rw [leadingCoeff,deg,expn,coeff_add,coeff_X_pow,if_pos rfl,
    coeff_eq_zero_of_natDegree_lt (show lower.natDegree<4 by omega),add_zero]

theorem discriminantScale {p : ℕ} {a b : ℤ} (large : 8100≤p) (h : InBox p a b) :
    4*(p:ℝ)*Real.sqrt p≤Real.sqrt (deltaOne a b : ℝ)*Real.sqrt (deltaTwo p a b : ℝ) := by
  have P : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have double := discriminantProduct large h
  have pBig : (8100:ℝ)≤p := by exact_mod_cast large
  have high := (boxReal h).2.2
  have pos : 0<(deltaOne a b : ℝ) := by
    push_cast [deltaOne]
    nlinarith only [pBig,high,sq_nonneg (a:ℝ)]
  have nn := Real.sqrt_nonneg ((deltaOne a b:ℝ)*(deltaTwo p a b:ℝ))
  have spun : (4*(p:ℝ)*Real.sqrt p)^2=16*(p:ℝ)^3 := by
    rw [mul_pow,Real.sq_sqrt P.le]
    ring
  have proPos : 0≤(deltaOne a b:ℝ)*(deltaTwo p a b:ℝ) :=
    (by positivity : 0≤(16:ℝ)*(p:ℝ)^3).trans double
  rw [←Real.sqrt_mul pos.le]
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) nn
  rwa [spun,Real.sq_sqrt proPos]

theorem central {p : ℕ} (prime : p.Prime) (large : 8100≤p) {z : ℤ}
    (lo : (p:ℝ)^2-p*Real.sqrt p/2≤(z:ℝ))
    (hi : (z:ℝ)≤(p:ℝ)^2+p*Real.sqrt p/2) (survives : z∉exceptions p) :
    ∃a b : ℤ, InBox p a b ∧ Odd a ∧ ¬(p:ℤ)∣b ∧
      (¬∃d : ℤ,d^2=deltaOne a b) ∧ (¬∃d : ℤ,d^2=deltaTwo p a b) ∧
      (weilPolynomial p a b).eval 1=z ∧
      (16:ℝ)*(p:ℝ)^3≤(deltaOne a b:ℝ)*(deltaTwo p a b:ℝ) ∧
      ∀z₀ : ℂ,(weilPolynomial p a b).eval₂ (Int.castRingHom ℂ) z₀=0 →
        Complex.normSq z₀=(p:ℝ) := by
  obtain ⟨h,val⟩ := centralExact large lo hi
  have zEq := (evalOne _ _ _).symm.trans val
  refine ⟨(orderChoice p z).1,(orderChoice p z).2,h,h.2.2.1,?_,?_,?_,val,
    discriminantProduct large h,fun _=>complexRootNorm large h⟩
  · intro d
    have e := ordinaryMem large h d
    rw [zEq] at e
    exact survives (mem_union_left _ (mem_union_left _ e))
  · intro s
    have e := firstMem large h s
    rw [zEq] at e
    exact survives (mem_union_left _ (mem_union_right _ e))
  · intro s
    have e := secondMem prime large h s
    rw [zEq] at e
    exact survives (mem_union_right _ e)

def naturalExceptions (p : ℕ) : Finset ℕ := (exceptions p).image Int.toNat

theorem proposition24b {p : ℕ} (prime : p.Prime) (large : 8100≤p) :
    (naturalExceptions p).card≤p ∧
    ∀z : ℕ,(p:ℝ)^2-p*Real.sqrt p/2≤(z:ℝ) → (z:ℝ)≤(p:ℝ)^2+p*Real.sqrt p/2 →
      z∉naturalExceptions p →
      ∃a b : ℤ,Odd a ∧ ¬(p:ℤ)∣b ∧ (¬∃d : ℤ,d^2=deltaOne a b) ∧
        (¬∃d : ℤ,d^2=deltaTwo p a b) ∧ (weilPolynomial p a b).Monic ∧
        (weilPolynomial p a b).natDegree=4 ∧ (weilPolynomial p a b).eval 1=(z:ℤ) ∧
        4*(p:ℝ)*Real.sqrt p≤Real.sqrt (deltaOne a b : ℝ)*Real.sqrt (deltaTwo p a b : ℝ) ∧
        ∀z₀ : ℂ,(weilPolynomial p a b).eval₂ (Int.castRingHom ℂ) z₀=0 →
          Complex.normSq z₀=(p:ℝ) := by
  refine ⟨card_image_le.trans (exceptionCard large),?_⟩
  intro z lo hi survive
  have low : (p:ℝ)^2-p*Real.sqrt p/2≤((z:ℤ):ℝ) := by exact_mod_cast lo
  have high : ((z:ℤ):ℝ)≤(p:ℝ)^2+p*Real.sqrt p/2 := by exact_mod_cast hi
  have alive : (z:ℤ)∉exceptions p := fun e=>survive
    (mem_image.mpr ⟨(z:ℤ),e,Int.toNat_natCast z⟩)
  obtain ⟨a,b,box,odd,ord,fst,snd,val,_discr,roots⟩ := central prime large low high alive
  exact ⟨a,b,odd,ord,fst,snd,(monicQuartic p a b).1,(monicQuartic p a b).2,val,
    discriminantScale large box,roots⟩

end LPPWeilSupply
#print axioms LPPWeilSupply.exceptionCard
#print axioms LPPWeilSupply.central
#print axioms LPPWeilSupply.proposition24b
