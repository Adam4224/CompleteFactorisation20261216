module

public import EllipticGaussUnique

@[expose] public section

/-! Astra 6.2. Canonical middle-coefficient residues for actual primitive
representations, and unique reduced source of every residue. -/

noncomputable section
namespace EllipticGaussRootForms
open EllipticReducedKronecker EllipticGaussReduction EllipticGaussUnique
set_option maxHeartbeats 3600000

def comp (B C : Basis) : Basis where
  x := B.x*C.x+B.u*C.y
  y := B.y*C.x+B.v*C.y
  u := B.x*C.u+B.u*C.v
  v := B.y*C.u+B.v*C.v
  det := by
    calc
      _ = (B.x*B.v-B.y*B.u)*(C.x*C.v-C.y*C.u) := by ring
      _ = _ := by rw [B.det,C.det,one_mul]

theorem comp_assoc (A B C : Basis) : comp (comp A B) C=comp A (comp B C) := by
  apply EllipticGaussReduction.Basis.ext <;> simp [comp] <;> ring

theorem id_left (B : Basis) : comp identity B=B := by
  apply EllipticGaussReduction.Basis.ext <;> simp [comp,identity]

theorem id_right (B : Basis) : comp B identity=B := by
  apply EllipticGaussReduction.Basis.ext <;> simp [comp,identity]

theorem inv_left (B : Basis) : comp (inverse B) B=identity := by
  apply EllipticGaussReduction.Basis.ext <;> simp only [comp,inverse,identity]
  · linear_combination B.det
  · ring
  · ring
  · linear_combination B.det

theorem inv_right (B : Basis) : comp B (inverse B)=identity := by
  apply EllipticGaussReduction.Basis.ext <;> simp only [comp,inverse,identity]
  · linear_combination B.det
  · ring
  · ring
  · linear_combination B.det

theorem inv_inv (B : Basis) : inverse (inverse B)=B := by
  apply EllipticGaussReduction.Basis.ext <;> simp [inverse]

theorem act_id (q : Form) : changeForm q identity=q := by
  rcases q with ⟨a,b,c⟩
  simp [changeForm,cross,value,identity]

theorem act_comp (q : Form) (B C : Basis) :
    changeForm (changeForm q B) C=changeForm q (comp B C) := by
  apply Prod.ext
  · simp [changeForm,comp,←valueChange]
  apply Prod.ext
  · change cross (changeForm q B) C=cross q (comp B C)
    unfold cross changeForm value comp
    dsimp
    unfold cross
    ring
  · simp [changeForm,comp,←valueChange]

theorem act_inv (q : Form) (B : Basis) : changeForm (changeForm q B) (inverse B)=q := by
  rw [act_comp,inv_right,act_id]

theorem gcdFirst (B : Basis) : Int.gcd B.x B.y=1 := by
  have hx : (Int.gcd B.x B.y:ℤ)∣B.x := Int.gcd_dvd_left B.x B.y
  have hy : (Int.gcd B.x B.y:ℤ)∣B.y := Int.gcd_dvd_right B.x B.y
  have hd := dvd_sub (dvd_mul_of_dvd_left hx B.v) (dvd_mul_of_dvd_left hy B.u)
  rw [B.det] at hd
  have h : Int.gcd B.x B.y∣(1:ℕ) := by exact_mod_cast hd
  exact Nat.dvd_one.mp h

def bezoutBasis {x y : ℤ} (primitive : Int.gcd x y=1) : Basis where
  x := x
  y := y
  u := -(Int.gcdB x y)
  v := Int.gcdA x y
  det := by
    have ap := Int.gcd_eq_gcd_ab x y
    rw [primitive] at ap
    linear_combination -ap

def Root (Δ n : ℤ) := {b : ℤ // 0≤b ∧ b<2*n ∧ 4*n ∣ b^2-Δ}

def rootForm {Δ n : ℤ} (r : Root Δ n) : Form := (n,r.1,(r.1^2-Δ)/(4*n))

theorem rootDisc {Δ n : ℤ} (r : Root Δ n) : disc (rootForm r)=Δ := by
  have div := Int.ediv_mul_cancel r.2.2.2
  change r.1^2-4*n*((r.1^2-Δ)/(4*n))=Δ
  linarith only [div]

def canonical (q : Form) (B : Basis) : Basis :=
  shear B (-(cross q B/(2*value q B.x B.y)))

theorem canonicalCross (q : Form) (B : Basis) :
    cross q (canonical q B)=cross q B%(2*value q B.x B.y) := by
  rw [canonical,crossShear]
  have e := Int.emod_add_mul_ediv (cross q B) (2*value q B.x B.y)
  linarith only [e]

theorem canonSameColumn (q : Form) (B : Basis) :
    (canonical q B).x=B.x ∧ (canonical q B).y=B.y := ⟨rfl,rfl⟩

theorem canonFixed {q : Form} (B : Basis) {n : ℤ}
    (val : value q B.x B.y=n) (lo : 0≤cross q B) (hi : cross q B<2*n) :
    canonical q B=B := by
  have z : cross q B/(2*value q B.x B.y)=0 := by
    rw [val]
    exact Int.ediv_eq_zero_of_lt lo hi
  apply EllipticGaussReduction.Basis.ext <;> simp [canonical,shear,z]

def residue {Δ n : ℤ} (n0 : 0<n) {q : Form} (dq : disc q=Δ)
    (B : Basis) (val : value q B.x B.y=n) : Root Δ n := by
  let C := canonical q B
  refine ⟨cross q C,?_⟩
  refine ⟨?_,?_,?_⟩
  · dsimp only [C]; rw [canonicalCross,val]
    exact Int.emod_nonneg _ (by omega)
  · dsimp only [C]; rw [canonicalCross,val]
    exact Int.emod_lt_of_pos _ (by omega)
  · have d := (discChange q C).trans dq
    change cross q C^2-4*value q B.x B.y*value q C.u C.v=Δ at d
    rw [val] at d
    exact ⟨value q C.u C.v,by omega⟩

theorem rootMap {Δ n : ℤ} (n0 : 0<n) {q : Form} (dq : disc q=Δ)
    (B : Basis) (val : value q B.x B.y=n) :
    changeForm q (canonical q B)=rootForm (residue n0 dq B val) := by
  let C := canonical q B
  let R := residue n0 dq B val
  change (value q C.x C.y,cross q C,value q C.u C.v)=(n,R.1,(R.1^2-Δ)/(4*n))
  have eq := (discChange q C).trans dq
  change cross q C^2-4*value q C.x C.y*value q C.u C.v=Δ at eq
  have V : value q C.x C.y=n := val
  rw [V] at eq
  have dr : R.1^2-Δ=4*n*value q C.u C.v := by change cross q C^2-Δ=_; omega
  rw [V,dr,Int.mul_ediv_cancel_left _ (by omega : 4*n≠0)]
  rfl

theorem rootFibre {Δ n : ℤ} (neg : Δ<0) (n0 : 0<n) (r : Root Δ n) :
    ∃ (q : Form) (B : Basis),q∈finiteForms Δ ∧ changeForm q B=rootForm r := by
  obtain ⟨C,red⟩ := existence (rootForm r) n0 (by rwa [rootDisc])
  rw [rootDisc] at red
  exact ⟨changeForm (rootForm r) C,inverse C,red,act_inv _ _⟩

theorem uniqueRootFibre {Δ n : ℤ} {r : Root Δ n} {q f : Form} (B C : Basis)
    (rq : q∈finiteForms Δ) (rf : f∈finiteForms Δ) (mB : changeForm q B=rootForm r)
    (mC : changeForm f C=rootForm r) : q=f := by
  have eq : changeForm (changeForm f C) (inverse B)=q := by rw [mC,←mB,act_inv]
  rw [act_comp] at eq
  have p : reduced Δ (changeForm f (comp C (inverse B))) := by
    rw [eq]
    exact membership.mp rq
  exact eq.symm.trans (unique _ (membership.mp rf) p)

end EllipticGaussRootForms

#print axioms EllipticGaussRootForms.rootMap
#print axioms EllipticGaussRootForms.rootFibre
#print axioms EllipticGaussRootForms.uniqueRootFibre
