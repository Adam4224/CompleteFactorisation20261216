module

public import PhysicalScoreEnergy
public import PhysicalGeometricCells

@[expose] public section

/-! Astra 6.2. On the original root-conditioned coefficient plane the
arithmetic rectangle bounds control one globally defined signed residual.
The proxy uses one scalar coordinate even when a point appears in many boxes. -/
noncomputable section
namespace PhysicalPairResidual
open Finset SignedCellTransport PhysicalSignedCell PhysicalArithmeticRectangle CoefficientCellLaw
open CoefficientPhaseLattice CoefficientRectangles PhysicalCoefficientGrid BinaryCoefficientLaw
open PhysicalCellCover PhysicalSignedPhase PhysicalCommonContent GaussianFibres
open scoped Classical BigOperators

def interval {k : ℕ} (w : Window k) := Ico w.start (w.start+w.len)
def glued {ι : Type*} {k : ℕ} (I : Finset ι) (w : ι→Window k) (f : ι→ℕ→ℝ) (base : ℕ→ℝ) (m : ℕ) :=
  if h : ∃i∈I,m∈interval (w i) then f (Classical.choose h) m else base m
def consistent {ι : Type*} {k : ℕ} (I : Finset ι) (w : ι→Window k) (f : ι→ℕ→ℝ) :=
  ∀i∈I,∀j∈I,∀m∈interval (w i),m∈interval (w j) → f i m=f j m

theorem glueEq {ι : Type*} {k : ℕ} (I : Finset ι) (w : ι→Window k) (f : ι→ℕ→ℝ) (base : ℕ→ℝ)
    (agrees : consistent I w f) {i : ι} (hi : i∈I) {m : ℕ} (hm : m∈interval (w i)) :
    glued I w f base m=f i m := by
  have h : ∃j∈I,m∈interval (w j) := ⟨i,hi,hm⟩
  rw [glued,dif_pos h]
  have c := Classical.choose_spec h
  exact agrees _ c.1 _ hi _ c.2 hm

theorem residualUnit {k h K y : ℕ} {w : Window k} (b : Bounds w h K y) (m : ℕ) : |b.residual m|≤1 := by
  let q := DeterminantExceptions.modulus b.z h
  let v := proxy b.o b.x w.len h b.z b.U b.c (m.gcd q)
  have lo : 0≤v := proxyNonneg _ _ _ _ _ _ b.cz _
  have hi : v≤1 := by
    apply (min_le_left _ _).trans;split
    · exact PhysicalPhaseBudget.cap _ b.o.read zero_le_one (fun n => (b.o.unit n).2)
    · exact zero_le_one
  change |b.o.read m-v|≤1;rw [abs_le];have f := b.o.unit m;constructor <;> linarith only [lo,hi,f.1,f.2]

theorem glueUnit {ι : Type*} {k : ℕ} (I : Finset ι) (w : ι→Window k) (f : ι→ℕ→ℝ) (base : ℕ→ℝ)
    (first : ∀i∈I,∀n,|f i n|≤1) (last : ∀n,|base n|≤1) (n : ℕ) : |glued I w f base n|≤1 := by
  unfold glued;split
  · rename_i h;exact first _ (Classical.choose_spec h).1 _
  · exact last _

theorem inIntervals {k : ℕ} (kp : 0<k) (x y : Window k) {p : Fin k×(ℤ×ℤ)} (mem : p∈points kp x y) :
    read x p.1 p.2.1∈interval x ∧ read y p.1 p.2.2∈interval y := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp mem
  obtain ⟨l,r⟩ := mem_product.mp (mem_sigma.mp hz).2
  simp only [place,PhysicalSignedCell.observed kp x _ _ l,PhysicalSignedCell.observed kp y _ _ r]
  exact ⟨(mem_filter.mp l).1,(mem_filter.mp r).1⟩

theorem fromGRH (grh : CharacterAbel.GRH) {ι : Type*} :
    ∃C : ℝ,0≤C ∧ ∀(g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)
    (form : FieldForm g n r a) (K y₁ y₂ : ℕ) (kp : 0<K) (kd : K∣r.k.natAbs) (I : Finset ι)
    (l : ι → leftInterval g n r a) (v : ι → rightInterval g n r a)
    (b : ∀i,Bounds (leftWindow g n r a (l i)) a.h.natAbs K y₁) (d : ∀i,Bounds (rightWindow g n r a (v i)) a.h'.natAbs K y₂)
    (outer : Test y₁) (inner : Test y₂) (R L₁ L₂ ε : ℝ) (bound wid : ι→ℝ),
    let kpos := Int.natAbs_pos.mpr (kNonzero g n r)
    let xl i := leftWindow g n r a (l i)
    let yl i := rightWindow g n r a (v i)
    let x := X g n r a (PhysicalPairOmission.zeroTag g n r)
    let y := Y g n r a (PhysicalPairOmission.zeroTag g n r)
    let τ := sinAngle g n
    let η i := 2*(Real.pi*(10*bound i*wid i/τ^2))
    let S i := 9*(Real.sqrt (b i).energy*Real.sqrt (d i).energy+(b i).error C*(d i).peak+
      (b i).peak*(d i).error C+(b i).error C*(d i).error C)
    let F := glued I xl (fun i => (b i).residual) outer.read
    let G := glued I yl (fun i => (d i).residual) inner.read
    0≤R → 0≤L₁ → 0≤L₂ → 0≤ε →
    consistent I xl (fun i => (b i).residual) → consistent I yl (fun i => (d i).residual) →
    (∀i∈I,∀j∈I,i≠j → ∀ z z' : ℤ,member (l i) z → member (v i) z' → member (l j) z → member (v j) z' → False) →
    (∀z z' : ℤ,retained x R L₁ z → retained y R L₂ z' → ∃i∈I,member (l i) z ∧ member (v i) z') →
    thetaError (1*x.width/x.step)≤1/2 → thetaError (τ*y.width/y.step)≤1/2 →
    thetaError (τ*x.width/x.step)≤1/2 → thetaError (1*y.width/y.step)≤1/2 →
    (∀i∈I,0≤(b i).eps ∧ (b i).eps<1 ∧ 0≤(d i).eps ∧ (d i).eps<1 ∧ η i<1 ∧
      spread (xl i)≤wid i ∧ spread (yl i)≤wid i ∧ |coordStart kpos (xl i)|+wid i≤bound i ∧
      |coordStart kpos (yl i)|+wid i≤bound i ∧ (S i+η i*((b i).absolute C*(d i).absolute C))/(1-η i)≤ε) →
    |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n r) (tests g n r a F G)|≤
      ε+(64*GaussianSlice.tail R+8*(x.step+2*L₁)/x.width+8*(y.step+2*L₂)/y.width)+((1+err g)^n/(1-err g)^n-1) := by
  obtain ⟨C,cz,rect⟩ := PhysicalArithmeticRectangle.actual grh
  refine ⟨C,cz,?_⟩
  intro g n r a form K y₁ y₂ kp kd I l v b d outer inner R L₁ L₂ ε bound wid kpos xl yl x y τ η S F G rz lz vz ez c₁ c₂ dis cover ax ay bx by₀ budget
  have bF := glueUnit I xl (fun i => (b i).residual) outer.read (fun i _ => residualUnit (b i))
    (fun m => (abs_of_nonneg (outer.unit m).1).le.trans (outer.unit m).2)
  have bG := glueUnit I yl (fun i => (d i).residual) inner.read (fun i _ => residualUnit (d i))
    (fun m => (abs_of_nonneg (inner.unit m).1).le.trans (inner.unit m).2)
  apply integrate g n r a I l v F G bF bG dis rz lz vz ez cover ax ay bx by₀
  intro i hi
  obtain ⟨e₁,s₁,e₂,s₂,tiny,xs,ys,xr,yr,pay⟩ := budget i hi
  have raw := rect g n r a form K y₁ y₂ kp kd (l i) (v i) (b i) (d i) (bound i) (wid i) e₁ s₁ e₂ s₂ tiny xs ys xr yr
  let H := ground g n r a (l i) (v i)
  let W := weight g n r a
  have up := raw.trans (mul_le_mul_of_nonneg_right pay (sum_nonneg (fun p (_ : p∈H) => (Real.exp_pos _).le)))
  have sums : (∑p∈H,PhysicalSignedCell.G (xl i) (yl i) (corr g n) τ p*PhysicalSignedCell.F (xl i) (yl i) F G p)=
      ∑p∈H,W p*tests g n r a (b i).residual (d i).residual (point g n r p) := by
    apply sum_congr rfl;intro p ph
    have edges := inIntervals kpos (xl i) (yl i) ph
    have m := matched g n r a (l i) (v i) (b i).residual (d i).residual p
    rw [show PhysicalSignedCell.G (xl i) (yl i) (corr g n) τ p=W p from m.1,←m.2]
    congr 1
    change F _*G _=_*_
    rw [show F _=(b i).residual _ from glueEq I xl _ outer.read c₁ hi edges.1,
      show G _=(d i).residual _ from glueEq I yl _ inner.read c₂ hi edges.2]
  have total := sum_congr (s₁:=H) rfl (fun p (_ : p∈H) => (matched g n r a (l i) (v i) (b i).residual (d i).residual p).1)
  dsimp only
  rw [sums,total]
  exact up

end PhysicalPairResidual
#print axioms PhysicalPairResidual.fromGRH
