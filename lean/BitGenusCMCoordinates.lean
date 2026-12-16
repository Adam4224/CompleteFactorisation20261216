module

public import BitGenusCMFullMatrix

@[expose] public section

/-! Level-four coordinates indexed by lattice vectors, with the alternating phase made explicit. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

variable {f g : Fn L O} {N : L.Normalized O} {v x : V}

namespace Normalized
variable (N : L.Normalized O)


theorem rho_sub (O : ValuationSubring ℂ) (x y z : Q L) :
    rho O (x-y) z = rho O x z * (rho O y z)⁻¹ := by rw [sub_eq_add_neg,rho_add,rho_neg]
theorem rho_sub' (O : ValuationSubring ℂ) (x y z : Q L) :
    rho O x (y-z) = rho O x y * (rho O x z)⁻¹ := by rw [sub_eq_add_neg,rho_add',rho_neg']

def valQ (x : Q L) := N.value x.val

def coord (x : Q L) (i : M) := rho O (L.period i) (-x) * N.valQ (x+x+L.hpoint i)

theorem coord_ne (T : N.Frame) (x : Q L) : N.coord x ≠ 0 := by
  obtain ⟨i,hi⟩ := (T.good _ (x+x).property).2
  exact fun e => mul_ne_zero (rho_ne _ _ _) hi (congrFun e i)

theorem valQ_neg (x : Q L) : N.valQ (-x) = N.valQ x := N.value_neg _

theorem coord_neg (x : Q L) (i : M) : N.coord (-x) i = N.coord x (-i) := by
  have e : L.period (-i) = -L.period i := Subtype.ext (map_neg _ _)
  have d : L.hpoint (-i) = -L.hpoint i := by simpa using L.hp_sub 0 i
  rw [coord,coord,e,d,neg_neg,rho_neg,rho_neg',inv_inv,← valQ_neg N (x+x+ -L.hpoint i),
    neg_add,neg_add,neg_neg]

theorem coord_shift (x : Q L) (i m : M) :
    N.coord (x+mid (L.hpoint m)) i =
      rho O (L.period i) (-mid (L.hpoint m)) * rho O (L.period m) x * N.coord x (i+m) := by
  rw [coord,coord,L.per_add,L.hp_add,rho_add,neg_add,rho_add',rho_neg' O (L.period m) x,
    add_add_add_comm x,twice_mid,add_assoc (x+x),add_comm (L.hpoint m)]
  field_simp [rho_ne]

theorem coord_back (x : Q L) (i m : M) :
    N.coord (x-mid (L.hpoint m)) i =
      rho O (L.period i) (mid (L.hpoint m)) * (rho O (L.period m) x)⁻¹ * N.coord x (i-m) := by
  rw [coord,coord,L.per_sub,L.hp_sub,rho_sub,neg_sub,sub_eq_add_neg (mid _),rho_add',
    rho_neg' O (L.period m) x,inv_inv,sub_add_sub_comm,twice_mid]
  rw [show x+x-L.hpoint m+L.hpoint i = x+x+(L.hpoint i-L.hpoint m) by abel]
  field_simp [rho_ne]

theorem coord_cross (x y : Q L) (i j : M) :
    N.coord (x+y) i * N.coord (x-y) j =
    rho O (L.period (j-i)) y *
    (rho O (L.period (i+j)) (-x) *
      N.pair (x+x+mid (L.hpoint i + L.hpoint j)) (y+y+mid (L.hpoint i - L.hpoint j))) := by
  have e (a b : Q L) : N.pair a b = N.valQ (a+b) * N.valQ (a-b) := rfl
  rw [coord,coord,e,mid_add,mid_sub,
    show x+x+(mid (L.hpoint i)+mid (L.hpoint j)) + (y+y+(mid (L.hpoint i)-mid (L.hpoint j))) =
      x+y+(x+y)+(mid (L.hpoint i)+mid (L.hpoint i)) by abel,
    show x+x+(mid (L.hpoint i)+mid (L.hpoint j)) - (y+y+(mid (L.hpoint i)-mid (L.hpoint j))) =
      x-y+(x-y)+(mid (L.hpoint j)+mid (L.hpoint j)) by abel,
    twice_mid,twice_mid,L.per_sub,L.per_add,rho_sub,rho_add,neg_add,neg_sub,
    sub_eq_add_neg y,rho_add',rho_add',rho_neg' O _ y]
  ring

end Normalized

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.coord_cross
