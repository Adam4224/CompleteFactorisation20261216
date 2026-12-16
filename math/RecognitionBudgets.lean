module

public import RecognitionGeometry

@[expose] public section

/-! Astra 6.2. The two distinct finite Fourier error budgets with the actual
strip constant, integer frequency cutoffs and floored prime endpoints. -/
noncomputable section
namespace RecognitionBudgets
open Real RecognitionMesh RoundedPrimePhases PrimeStripTransfer RecognitionFrequencies
open scoped Classical

def err (C b w L : ℝ) (u : ℕ) :=
  let a := ⌊Real.exp (b-w)⌋₊
  let c := ⌊Real.exp (b+w)⌋₊
  (4*(W C (freq L u) c+(Nat.log 2 c:ℝ)*Real.log c)*PrimeAbel.recip a+3/(a:ℝ))/(2*w)

theorem budgets {V b w r C : ℝ} {k : ℕ} (large : 16≤V) (vp : 0<V)
    (cz : 0≤C) (kv : (k:ℝ)≤V) (kb : (k:ℝ)*b=V) (wp : 2≤w) (wb : w≤b/100) (bv : b≤V)
    (dom : (1040+8*constant C)*(V+1)^2≤Real.exp (b/100))
    (big : 1048576*(8*V)≤Real.exp (V/20)) (pow : 64*(8*V)≤(2:ℝ)^k)
    (lo : Real.exp (-V/2)/16≤r) (hi : r≤1/10) :
    let L := 8*V
    let M₀ := M V vp
    let δ := stride M₀ L
    let m := radiusBins δ r
    let h := (m:ℝ)/(M₀:ℕ)
    let l := low L b
    let u := high L V
    let t := oneBin L
    let e := err C b w L u
    let E := e+freq L u*δ*(1+e)
    let B := (1/(w*freq L l)+E)^k
    (Real.exp (-V/3)≤r →
      ((2*l+1:ℕ):ℝ)*h*((k:ℝ)*E*(1+E)^(k-1))+B+(1+e)^k*((M₀:ℕ)/(2*(m:ℝ)*u))≤h/2) ∧
    (((2*l+1:ℕ):ℝ)*h*((k:ℝ)*E*(1+E)^(k-1))+
      (h*(1/w)^k)*((L/(2*Real.pi))^2*(2/(t:ℝ)))+h/8+(1+e)^k*((M₀:ℕ)/(2*(m:ℝ)*u))≤h/2) ∧
    0≤B ∧ B≤Real.exp (-39*V/100) := by
  intro L M₀ δ m h l u t e E B
  let S := Real.exp (b/100)
  have sPos : 0<S := Real.exp_pos _
  have lp : 0<L := by dsimp only [L];positivity
  have bz : 0≤b := by linarith only [wp,wb]
  have v₁ : 1≤V := by linarith only [large]
  have kz : 0≤constant C := by
    have := MangoldtStrip.dpos;have := MangoldtStrip.growthPos;unfold constant;positivity
  have sq := sq_nonneg (V+1)
  have ksq := mul_nonneg kz sq
  have polyCap : (16+8*constant C)*(V+1)^2≤S := by
    change _≤Real.exp (b/100);nlinarith only [dom,sq]
  have sCap : 1024*(V+1)^2≤S := by
    change _≤Real.exp (b/100);nlinarith only [dom,sq,ksq]
  have s8 : 8≤S := by nlinarith only [sCap,large,sq_nonneg V]
  have freqB := frequencies (show 4*Real.pi≤L by dsimp only [L];linarith only [Real.pi_lt_four,large]) bz (RecognitionScale.separation large bv)
  obtain ⟨_,lp',lu,flo,fhi,fl,fu,ft,_⟩ := freqB
  have tz : 0≤freq L u := by dsimp only [freq];positivity
  have geom := RecognitionGeometry.parameters large vp kv kb wb big lo hi
  obtain ⟨_,mp,mM,hmin,_,_⟩ := geom
  have hp : 0<h := div_pos (Nat.cast_pos.mpr mp) (Nat.cast_pos.mpr M₀.pos)
  have dd : δ≤Real.exp (-4*V) := (strideBound vp).2
  have dz : 0<δ := (strideBound vp).1
  have mesh := mul_le_mul fhi dd dz.le (Real.exp_pos _).le
  rw [←Real.exp_add,show 2*V+-4*V= -2*V by ring] at mesh
  let c := ⌊Real.exp (b+w)⌋₊
  have ct : (c:ℝ)≤Real.exp (2*V) := (Nat.floor_le (Real.exp_pos (b+w)).le).trans (Real.exp_le_exp.mpr (by linarith only [wb,bv,vp]))
  have p := (RecognitionScale.polynomial v₁ tz fhi kz c ct).trans polyCap
  obtain ⟨ez,_,em⟩ := RecognitionStripError.actual cz tz (show 1≤w by linarith) wb bv s8 mesh p
  change 0≤e at ez
  change E≤1/S^45 at em
  have eE : e≤E := by dsimp only [E];nlinarith only [mul_nonneg (mul_nonneg tz dz.le) (by linarith only [ez] : 0≤1+e)]
  have e₀ := ez.trans eE
  have g := RecognitionScale.slow v₁ kv sCap em
  have ex : Real.exp (2*b/5)=S^40 := by
    rw [←RecognitionStripError.expScale];congr 1;push_cast;ring
  rw [ex] at flo fl
  have lowB := lowBudget k l sPos e₀ lp.le fl em g.1 g.2
  have posf : 0<freq L l := (pow_pos sPos 40).trans_le flo
  have b₀ : 0≤B := by dsimp only [B];positivity
  have bm : B≤Real.exp (-39*V/100) := (middle k (by linarith only [s8] : 2≤S)
    (by linarith only [wp] : 1≤w) flo em e₀).trans_eq (middlePower k kb)
  have highB := RecognitionScale.high lp (show Real.exp (-V/2)/(64*L)≤h by
    calc
      _ = (Real.exp (-V/2)/16)/(4*L) := by ring
      _ ≤ _ := (div_le_div_of_nonneg_right lo (by positivity)).trans hmin) fu
    (big.trans (Real.exp_le_exp.mpr (by linarith only [vp])))
  have both := cost (B:=B) (w:=w) (L:=L) M₀ m k l u t hp (lt_of_lt_of_le lp' lu) ez eE rfl g.2 lowB highB
  refine ⟨fun radius => both.1 (bm.trans (RecognitionScale.centred vp.le lp
    ((div_le_div_of_nonneg_right radius (by positivity)).trans hmin) ?_)),both.2 (RecognitionScale.shifted lp wp ft pow),b₀,bm⟩
  dsimp only [L];linarith only [big,vp]

end RecognitionBudgets
#print axioms RecognitionBudgets.budgets
