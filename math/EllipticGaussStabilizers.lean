module

public import EllipticGaussUnique

@[expose] public section

/-! Astra 6.2. Exact stabilizer sizes of the checked reduced proper forms. -/

noncomputable section
namespace EllipticGaussStabilizers
open EllipticReducedKronecker EllipticGaussReduction EllipticGaussUnique
open Finset
open scoped Classical
set_option maxHeartbeats 4000000

def Auto (q : Form) := {B : Basis // changeForm q B=q}

theorem secondCompletion (B C : Basis) (hx : C.x=B.x) (hy : C.y=B.y) :
    ∃ k : ℤ,C=shear B k := by
  let k := B.v*(C.u-B.u)-B.u*(C.v-B.v)
  have detDiff : B.x*(C.v-B.v)-B.y*(C.u-B.u)=0 := by
    have c := C.det
    rw [hx,hy] at c
    linear_combination c-B.det
  have first : B.x*k=C.u-B.u := by
    dsimp only [k]
    linear_combination (C.u-B.u)*B.det-B.u*detDiff
  have second : B.y*k=C.v-B.v := by
    dsimp only [k]
    linear_combination (C.v-B.v)*B.det-B.v*detDiff
  refine ⟨k,EllipticGaussReduction.Basis.ext hx hy ?_ ?_⟩
  · change C.u=B.u+k*B.x
    linarith only [first]
  · change C.v=B.v+k*B.y
    linarith only [second]

theorem sameFirst {q : Form} {B C : Basis} (h : 0<value q B.x B.y)
    (hx : C.x=B.x) (hy : C.y=B.y) (c : cross q C=cross q B) : C=B := by
  obtain ⟨k,sub⟩ := secondCompletion B C hx hy
  rw [sub,crossShear] at c
  have z : (2*value q B.x B.y)*k=0 := by omega
  have kp : k=0 := (mul_eq_zero.mp z).resolve_left (by omega)
  rw [sub,kp]
  apply EllipticGaussReduction.Basis.ext <;> simp [shear]

def axis : Finset (ℤ×ℤ) := {(1,0),(-1,0)}
def square : Finset (ℤ×ℤ) := {(1,0),(-1,0),(0,1),(0,-1)}
def hexagon : Finset (ℤ×ℤ) := {(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)}

def directions (q : Form) : Finset (ℤ×ℤ) :=
  if q.1=q.2.2 ∧ q.2.1=q.1 then hexagon
  else if q.1=q.2.2 ∧ q.2.1=0 then square else axis

theorem columns {Δ a b c : ℤ} (r : reduced Δ (a,b,c)) (B : Auto (a,b,c)) :
    (B.1.x,B.1.y)∈directions (a,b,c) := by
  let M := B.1
  change (M.x,M.y)∈directions (a,b,c)
  have eq := B.2
  have hit : value (a,b,c) M.x M.y=a := congrArg Prod.fst eq
  have hitB : cross (a,b,c) M=b := congrArg (fun q : Form => q.2.1) eq
  have a0 : 0<a := r.2.1
  obtain ⟨xx,yy⟩ := minimalCoordinates r hit
  have xbounds := abs_le.mp xx
  have ybounds := abs_le.mp yy
  have simple (h : M.x=1 ∧ M.y=0 ∨ M.x= -1 ∧ M.y=0) :
      (M.x,M.y)∈directions (a,b,c) := by
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
      simp [h1,h2,directions,axis,square,hexagon] <;> split_ifs <;> simp
  by_cases y0 : M.y=0
  · have x0 : M.x≠0 := (first_nonzero M).resolve_right (by simp [y0])
    exact simple (by omega)
  by_cases x0 : M.x=0
  · have yy2 : M.y^2=1 := by
      have sy : |M.y|=1 := by
        have := abs_pos.mpr y0
        omega
      rw [←sq_abs,sy,one_pow]
    have eqc : c=a := by
      rw [x0] at hit
      simpa [value,yy2] using hit
    have b0 : 0≤b := r.2.2.2.2 (Or.inr eqc.symm)
    have bhi : b≤a := (strictChamber r).2
    have dt : M.y*M.u= -1 := by
      have d := M.det
      rw [x0,zero_mul,zero_sub] at d
      omega
    have cr : a*(M.y*M.v)=b := by
      rw [show cross (a,b,c) M= -b+2*a*(M.y*M.v) by
        simp only [cross,x0,zero_mul,mul_zero,zero_add,dt,mul_neg,mul_one,eqc]
        ring] at hitB
      linarith only [hitB]
    have cases : b=0 ∨ b=a := by
      have n : 0≤M.y*M.v := by
        by_contra bad
        have pm := mul_neg_of_pos_of_neg a0 (lt_of_not_ge bad)
        rw [cr] at pm
        omega
      have l : M.y*M.v≤1 := by
        by_contra bad
        have h := mul_lt_mul_of_pos_left (lt_of_not_ge bad) a0
        rw [mul_one,cr] at h
        omega
      have e : M.y*M.v=0 ∨ M.y*M.v=1 := by omega
      rcases e with e|e <;> rw [e] at cr <;> omega
    have ys : M.y=1 ∨ M.y= -1 := by omega
    rcases cases with e|e <;> rcases ys with v|v <;>
      simp [x0,v,directions,e,eqc,a0.ne',a0.ne,axis,square,hexagon]
  obtain ⟨eqc,e,xy⟩ := equalWithTwoCoordinates r hit x0 y0
  have cases : (M.x=1∧M.y= -1) ∨ (M.x= -1∧M.y=1) := by omega
  rcases cases with ⟨hx,hy⟩|⟨hx,hy⟩ <;> simp [hx,hy,directions,e,eqc,hexagon]

private def negBasis (B : Basis) : Basis := ⟨-B.x,-B.y,-B.u,-B.v,by linear_combination B.det⟩

private theorem negPreserves (q : Form) (B : Basis) : changeForm q (negBasis B)=changeForm q B := by
  unfold changeForm cross negBasis
  dsimp
  rw [valueNeg,valueNeg]
  congr 2
  ring

private theorem idPreserves (q : Form) : changeForm q identity=q := by
  rcases q with ⟨a,b,c⟩
  simp [changeForm,value,cross,identity]

private def rotatedSquare : Basis := ⟨0,1,-1,0,by decide⟩

private theorem squarePreserves (a : ℤ) : changeForm (a,0,a) rotatedSquare=(a,0,a) := by
  simp [changeForm,cross,value,rotatedSquare]

private def rotatedHexagon : Basis := ⟨0,1,-1,1,by decide⟩
private def diagonalHexagon : Basis := ⟨1,-1,1,0,by decide⟩

private theorem hexagonPreserves (a : ℤ) : changeForm (a,a,a) rotatedHexagon=(a,a,a) := by
  simp [changeForm,cross,value,rotatedHexagon]
  ring

private theorem diagonalPreserves (a : ℤ) : changeForm (a,a,a) diagonalHexagon=(a,a,a) := by
  simp [changeForm,cross,value,diagonalHexagon]
  ring

theorem eachColumn {q : Form} (x : ℤ×ℤ) (h : x∈directions q) :
    ∃ B : Auto q,(B.1.x,B.1.y)=x := by
  rcases q with ⟨a,b,c⟩
  by_cases hex : a=c ∧ b=a
  · obtain ⟨rfl,rfl⟩ := hex
    have hh : x∈hexagon := by simpa [directions] using h
    simp only [hexagon,mem_insert,mem_singleton] at hh
    rcases hh with hh|hh|hh|hh|hh|hh <;> subst x
    · exact ⟨⟨identity,idPreserves _⟩,rfl⟩
    · exact ⟨⟨negBasis identity,(negPreserves _ _).trans (idPreserves _)⟩,rfl⟩
    · exact ⟨⟨rotatedHexagon,hexagonPreserves _⟩,rfl⟩
    · exact ⟨⟨negBasis rotatedHexagon,(negPreserves _ _).trans (hexagonPreserves _)⟩,rfl⟩
    · exact ⟨⟨diagonalHexagon,diagonalPreserves _⟩,rfl⟩
    · exact ⟨⟨negBasis diagonalHexagon,(negPreserves _ _).trans (diagonalPreserves _)⟩,rfl⟩
  by_cases sq : a=c ∧ b=0
  · have e : directions (a,b,c)=square := by unfold directions; rw [if_neg hex,if_pos sq]
    obtain ⟨rfl,rfl⟩ := sq
    simp only [e,square,mem_insert,mem_singleton] at h
    rcases h with h|h|h|h <;> subst x
    · exact ⟨⟨identity,idPreserves _⟩,rfl⟩
    · exact ⟨⟨negBasis identity,(negPreserves _ _).trans (idPreserves _)⟩,rfl⟩
    · exact ⟨⟨rotatedSquare,squarePreserves _⟩,rfl⟩
    · exact ⟨⟨negBasis rotatedSquare,(negPreserves _ _).trans (squarePreserves _)⟩,rfl⟩
  rw [show directions (a,b,c)=axis by unfold directions; rw [if_neg hex,if_neg sq]] at h
  simp only [axis,mem_insert,mem_singleton] at h
  rcases h with h|h <;> subst x
  · exact ⟨⟨identity,idPreserves _⟩,rfl⟩
  · exact ⟨⟨negBasis identity,(negPreserves _ _).trans (idPreserves _)⟩,rfl⟩

def properColumns {Δ : ℤ} {q : Form} (r : reduced Δ q) : Auto q ≃ ↥(directions q) := by
  rcases q with ⟨a,b,c⟩
  let f (B : Auto (a,b,c)) : ↥(directions (a,b,c)) := ⟨(B.1.x,B.1.y),columns r B⟩
  apply Equiv.ofBijective f
  constructor
  · intro U V e
    have ev := congrArg Subtype.val e
    have x : V.1.x=U.1.x := (congrArg Prod.fst ev).symm
    have y : V.1.y=U.1.y := (congrArg Prod.snd ev).symm
    have v : value (a,b,c) U.1.x U.1.y=a := congrArg Prod.fst U.2
    have bU : cross (a,b,c) U.1=b := congrArg (fun q : Form=>q.2.1) U.2
    have bV : cross (a,b,c) V.1=b := congrArg (fun q : Form=>q.2.1) V.2
    apply Subtype.ext
    exact (sameFirst (by rw [v]; exact r.2.1) x y (bV.trans bU.symm)).symm
  · intro x
    obtain ⟨B,h⟩ := eachColumn x.val x.property
    exact ⟨B,Subtype.ext h⟩

theorem exactWeights {Δ : ℤ} {q : Form} (r : reduced Δ q) :
    weight q=1/(Nat.card (Auto q):ℚ) := by
  have card := Nat.card_congr (properColumns r)
  have n : Nat.card ↥(directions q)=(directions q).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [card,n]
  unfold directions weight
  split_ifs <;> norm_num [hexagon,square,axis,Finset.card_insert_of_notMem]

end EllipticGaussStabilizers

#print axioms EllipticGaussStabilizers.properColumns
#print axioms EllipticGaussStabilizers.exactWeights
